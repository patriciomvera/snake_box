import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s41320 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 15570108496) (lf 57349)) (node (lf 119309428007063) (lf 8264843985735028801552) (lf 119309428007063) (lf 119309428007063)) (node (lf 1400987) (lf 8855446056262632734764) (lf 1400987) (lf 1400987)) (node (lf 1843421) (lf 972886381565771846) (lf 1843421) (lf 1843421))) (node (node (lf 13745036271623) (lf 3318163) (lf 8707755023276515573828) (lf 13745036271623)) (node (lf 1368103) (lf 117657408552976) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 8855337975369133785142) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 7969876220142187741192) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961448974183116652550) (lf 774708756574732316) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015105872015) (lf 7084324429206577840156) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 738675560167014408) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194343) (lf 17181032462) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516071190661) (lf 900819991971561526) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 819741998700740638) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 972862741730230294) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985309) (lf 828744800177422358) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 1597579) (lf 3506487) (lf 17181769832) (lf 1597579)) (node (lf 1269899) (lf 6715389541134645952528) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 105564793733166) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738600517712) (lf 1044953871208480856) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 84122371432581) (lf 3285391) (lf 1153049061109858372) (lf 84122371432581)) (node (lf 12416508069) (lf 94568200896536) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964805) (lf 7896107289032050409536) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 140746615816200) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480967) (lf 819744752982736926) (lf 10671480967) (lf 10671480967)) (node (lf 7583670289) (lf 8855247889082935050268) (lf 7583670289) (lf 7583670289)) (node (lf 130856783495310) (lf 9396248588) (lf 130856783495310) (lf 130856783495310)) (node (lf 7584161873) (lf 7969669061156398088212) (lf 7584161873) (lf 7584161873))) (node (node (lf 30238650327059) (lf 13087801408) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968320663) (lf 1008893184392658974) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401625) (lf 14496522328) (lf 5973401625) (lf 5973401625)) (node (lf 3195139) (lf 101166076067876) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 7231952430489609371686) (lf 10000343173)) (node (lf 10551960965571011592206) (lf 95667175669776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864796144030826654) (lf 7379517383576880857140) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 876647) (lf 6789068426640514777096) (lf 876647) (lf 876647))) (node (node (lf 13624254603) (lf 783715955024183312) (lf 1108004263508508752) (lf 13624254603)) (node (lf 1400875) (lf 105563317338136) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 109956800544840) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257865) (lf 118756651761676) (lf 15638257865) (lf 15638257865))) (node (node (lf 79724123619464) (lf 1008900885470511148) (lf 79724123619464) (lf 79724123619464)) (node (lf 1482805) (lf 1080949679992700956) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 738675560569667598) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 7305793440084505690132) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488007) (lf 117653516222531) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825639449) (lf 95669054717996) (lf 3825639449) (lf 3825639449)) (node (lf 123159866687640) (lf 1062939682415673380) (lf 123159866687640) (lf 123159866687640)) (node (lf 3211535) (lf 130853024677926) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617368583) (lf 3490125) (lf 891813886658396216) (lf 2617368583)) (node (lf 1351717) (lf 8855301925681393827856) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 12080218164) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 118756383326216) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321394720901) (lf 774708756306296856) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125925) (lf 117657945423896) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296258756) (lf 15033172044) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13429734148749316948012) (lf 1071933684510752780) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 46731190509587) (lf 1008901984982138926) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025317) (lf 8855211861385427648542) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 828747553519894548) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913385) (lf 91269531746326) (lf 7986913385) (lf 7986913385))) (node (node (lf 48932092846103) (lf 6346364587667236257808) (lf 48932092846103) (lf 48932092846103)) (node (lf 499739) (lf 900814488574951468) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 891813891691561016) (lf 1810635) (lf 1810635)) (node (lf 3440925) (lf 118760409858116) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 16509747280) (lf 77978150488493595035746308)) (node (lf 828746454143238280) (lf 6420178585559972954128) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 8264952088618760306734) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1098987171132375110) (lf 6510338135) (lf 6510338135))) (node (node (lf 9739988966106397196292) (lf 3473761) (lf 1044942872669454404) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 7379400274593406222360) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 1008906378532192310) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 1153029265873731592) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387275) (lf 819744752848519196) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071952929991475342) (lf 8855211860285916020764) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939107644646129676) (lf 891797947497889800) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 882783597659455502) (lf 16040911023) (lf 16040911023))) (node (node (lf 810733705035423890) (lf 12215148598) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101717107957911) (lf 7379562407478526738462) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 140747891458070) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443613405) (lf 882787995705966614) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 1089541) (lf 3391803) (lf 135255903092846) (lf 1089541)) (node (lf 10478164998020038606868) (lf 774698306382430224) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 963865983540887598) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401323098192) (lf 1071984265065775208) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 110511187370117) (lf 3342711) (lf 1071965570347958342) (lf 110511187370117)) (node (lf 15637880999) (lf 95667712540696) (lf 15637880999) (lf 15637880999)) (node (lf 57729796874311) (lf 963875879145537600) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 8707908112678497615880) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 10940039198) (lf 1187857) (lf 1187857)) (node (lf 1369155862459154448) (lf 100066027552796) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 44535388905489) (lf 882790748511567884) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419347177) (lf 107762072190996) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87421443301523) (lf 13423108168) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076626847213796245654) (lf 1008893184392724510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 16375832692) (lf 5973385289) (lf 5973385289)) (node (lf 3293443) (lf 118758262374436) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 891803991053746214) (lf 11074117765)) (node (lf 105014031999119) (lf 810727103401459728) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115624304824) (lf 7379562419573154644020) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990885) (lf 7969660047360073564168) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 900827137522073616) (lf 1099005860212703312) (lf 1155085)) (node (lf 15772000427) (lf 8855337958876459368472) (lf 15772000427) (lf 15772000427)) (node (lf 99135164195684672269221896) (lf 1080973869248577608) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145161) (lf 135249326424076) (lf 16175145161) (lf 16175145161))) (node (node (lf 9731948680) (lf 11543085091) (lf 9731948680) (lf 9731948680)) (node (lf 93089501971846011145191444) (lf 1080949679992766492) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1089988771729391762) (lf 891797947900542990) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 134706416615604) (lf 891794095449096212) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 6715326495144419672198) (lf 1597524) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639157) (lf 810742496564248620) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 140748495478820) (lf 778333) (lf 778333)) (node (lf 3162391) (lf 107764488110136) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4765048839) (lf 3391829) (lf 1044936275599687736) (lf 4765048839)) (node (lf 10773348927598900822020) (lf 7896107262643771342864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55531042086981) (lf 12080283700) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 134149546344456) (lf 7047258181) (lf 7047258181))) (node (node (lf 6346382602072256233604) (lf 819744752580083736) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846771849111306380) (lf 6641539521041959993372) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044953874296258696) (lf 14362001492) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906726061) (lf 81373390077966) (lf 15906726061) (lf 15906726061))) (node (node (lf 29138736029701) (lf 11678277678) (lf 29138736029701) (lf 29138736029701)) (node (lf 9002857885867424759972) (lf 783713201681711134) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 972862741596012564) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986815033) (lf 118757322850326) (lf 7986815033) (lf 7986815033))) (node (node (lf 48932092846089) (lf 7379382255796850196496) (lf 48932092846089) (lf 48932092846089)) (node (lf 516123) (lf 109962706092076) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 1098979474550980664) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 134153572876356) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 130856380121176) (lf 1335429)) (node (lf 972878684850667656) (lf 7379409277394614468624) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094009373) (lf 819750794793762862) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 118757658394704) (lf 1843423) (lf 1843423))) (node (node (lf 9740205143287027277830) (lf 3178857) (lf 1107993268392165444) (lf 9740205143287027277830)) (node (lf 15503581351) (lf 85772107743256) (lf 15503581351) (lf 15503581351)) (node (lf 13490512007) (lf 12214501430) (lf 13490512007) (lf 13490512007)) (node (lf 7986815079) (lf 8707754990291166740488) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731956871) (lf 89620667334684) (lf 9731956871) (lf 9731956871)) (node (lf 4362461229) (lf 783712102170083356) (lf 4362461229) (lf 4362461229)) (node (lf 16040845511) (lf 1062934733338279944) (lf 16040845511) (lf 16040845511)) (node (lf 62129856946257) (lf 972855590743834638) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 105564055633984) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 8265006123018195828766) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348821) (lf 12349300792) (lf 53332287348821) (lf 53332287348821)) (node (lf 134156258083004) (lf 1044917583902015510) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 17181884534) (lf 4630585349)) (node (lf 121506572181645) (lf 6715398548333900709904) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309023) (lf 1008901980485746734) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095064) (lf 140753461534830) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 13490069641) (lf 3187075) (lf 8560262136579375169606) (lf 13490069641)) (node (lf 15637717129) (lf 8264952076524132401176) (lf 15637717129) (lf 15637717129)) (node (lf 57729259986953) (lf 1008911876090396736) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 81373255860236) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973577) (lf 878297596391964716) (lf 1140973577) (lf 1140973577)) (node (lf 3691421747) (lf 8855301932278463594524) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 1044920335097200652) (lf 62128917192777) (lf 62128917192777)) (node (lf 140753663541480) (lf 129752305074196) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 100615985504407) (lf 117653516156963) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558581) (lf 117658348077086) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287234073) (lf 2097307) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178761) (lf 135250937036836) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 1153052357631524902) (lf 13221798021)) (node (lf 999903581552459918) (lf 7379517363785671557136) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922744) (lf 900818886621462580) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990887) (lf 7305586267904576503816) (lf 1990887) (lf 1990887))) (node (node (lf 42333143965709) (lf 89619862028304) (lf 140753326932048) (lf 42333143965709)) (node (lf 8633859947400709554314) (lf 1008889885857775640) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 131954818023496) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 7231952416195958210572) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 810743601377476654) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 8855446047466539712540) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 1062934733740933134) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805995245751) (lf 1062930883168305172) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7896026205551489900678) (lf 15033172035) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639129) (lf 819749695282135084) (lf 12416639129) (lf 12416639129)) (node (lf 778315) (lf 972868789379727398) (lf 778315) (lf 778315)) (node (lf 3326231) (lf 127555697705016) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13355786375) (lf 3539285) (lf 9002983986652628320312) (lf 13355786375)) (node (lf 15369347237) (lf 1008885487811264528) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115941660810297348) (lf 131953475846196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 7305658325498614562824) (lf 7852564549) (lf 7852564549))) (node (node (lf 774704907278172292) (lf 83568521404440) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709974640019669132) (lf 711654508668895260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1925323) (lf 8855446079352376918102) (lf 1925323) (lf 1925323)) (node (lf 15906676909) (lf 107761669537806) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801187861) (lf 864790095440904244) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 8855220868584682405918) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 10403102742) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852466233) (lf 135249997512726) (lf 7852466233) (lf 7852466233))) (node (node (lf 84628054252196339615170568) (lf 5829873768000938803216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1548467) (lf 1080958476085723180) (lf 1548467) (lf 1548467)) (node (lf 999920077649821850) (lf 972885282054144068) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3178789) (lf 118760544075846) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 129757942218856) (lf 1335431)) (node (lf 253979) (lf 8855148803294062952464) (lf 253979) (lf 253979)) (node (lf 1581245) (lf 864786791067549742) (lf 1581245) (lf 1581245)) (node (lf 1826975) (lf 130852286480464) (lf 1826975) (lf 1826975))) (node (node (lf 110510650499207) (lf 3195245) (lf 8781623064364780814404) (lf 110510650499207)) (node (lf 100617059360903) (lf 6641602569237720039448) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503777927) (lf 123157516910646) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 1062924286098538504) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 10469531676) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583834159) (lf 95667980976156) (lf 7583834159) (lf 7583834159)) (node (lf 130856783528134) (lf 698136016963354636) (lf 130856783528134) (lf 130856783528134)) (node (lf 7584211025) (lf 1153052356020912142) (lf 7584211025) (lf 7584211025))) (node (node (lf 30238650343447) (lf 1080969474624847936) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418983) (lf 7896107270340352737310) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288983) (lf 13288824902) (lf 6510288983) (lf 6510288983)) (node (lf 141303419248833) (lf 1153049058022850582) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 8560172045895129923620) (lf 2483200005)) (node (lf 990895282651873420) (lf 783705505637187600) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575583) (lf 8855446057362144362542) (lf 12953575583) (lf 12953575583)) (node (lf 140752589652184) (lf 630578719991365640) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 1006739467) (lf 734170311808974864) (lf 1044953867785797712) (lf 1006739467)) (node (lf 127554490237064) (lf 100065759117336) (lf 127554490237064) (lf 127554490237064)) (node (lf 57730333745221) (lf 117660629778496) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161865) (lf 101164465455116) (lf 7584161865) (lf 7584161865))) (node (node (lf 44531361882121) (lf 900827139401121836) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282388627) (lf 109961632350236) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473473078755400) (lf 1107970729880502284) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16443662515) (lf 747678907372978196) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782161559) (lf 131954482479180) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543159) (lf 7084333445201925619756) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509721) (lf 882795697320525860) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326217) (lf 108862791794726) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3375437) (lf 8707746009480191049784) (lf 1543577607)) (node (lf 1351843) (lf 7379562399781945344016) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 98961684267060) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 101164197019656) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017446539126980612) (lf 9663963152) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7315234853) (lf 1080947480969510936) (lf 7315234853) (lf 7315234853)) (node (lf 128107668906181) (lf 688204) (lf 128107668906181) (lf 128107668906181)) (node (lf 1071986469458493610) (lf 891789697402585100) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7748434236364146507923) (lf 900815587818102830) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 6715389548831227346974) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400518164) (lf 698140415546802196) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135805928128694) (lf 8560262109091584475156) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 31337759301653) (lf 16107044931) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526425) (lf 864785691555921964) (lf 12953526425) (lf 12953526425)) (node (lf 679963) (lf 1098969578946330662) (lf 679963) (lf 679963)) (node (lf 3490073) (lf 135252279214136) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208417415) (lf 3539287) (lf 1153052358839484472) (lf 11208417415)) (node (lf 99517413499013) (lf 1008885487811330064) (lf 99517413499013) (lf 99517413499013)) (node (lf 109964384813188) (lf 8265006136212335362102) (lf 109964384813188) (lf 109964384813188)) (node (lf 16443580645) (lf 7969822176946659196936) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603750411) (lf 10939990040) (lf 25840603750411) (lf 25840603750411)) (node (lf 7449468967) (lf 86871887822876) (lf 7449468967) (lf 7449468967)) (node (lf 42336231399437) (lf 85221547401228) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648379043718709294) (lf 127552879132686) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 99516071190675) (lf 12080930868) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508503) (lf 8855247890182446678046) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 828744803063103510) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338057388088) (lf 7305658333195195957270) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 101715094462613) (lf 7084252365015470014480) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564843) (lf 1080958476085788716) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 1098986071620747332) (lf 6510321693) (lf 6510321693)) (node (lf 3309861) (lf 134153707094086) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 15838576720) (lf 90117)) (node (lf 119307280490633) (lf 8855139796094808195088) (lf 119307280490633) (lf 119307280490633)) (node (lf 855787295240175770) (lf 123156845821996) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101304989) (lf 1044943975603830854) (lf 15101304989) (lf 15101304989))) (node (node (lf 40133315338247) (lf 3375457) (lf 9002902928456405270596) (lf 40133315338247)) (node (lf 10846928735012479320070) (lf 123154966773776) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736550504451858498) (lf 109963377180726) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676901) (lf 8560172030501967134728) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448981879765196810) (lf 783715955829489692) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 131403384938639) (lf 7379472334386467536924) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 747682759421771784) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192058031) (lf 747675608838094862) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626117) (lf 1008906383028650038) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104703966975552176150) (lf 8264961087021922041886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571270) (lf 1044920335768289302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248985277) (lf 7969822184643240591382) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 1335443) (lf 3522871) (lf 130857722298476) (lf 1335443)) (node (lf 1286173) (lf 7084324422609508073488) (lf 1286173) (lf 1286173)) (node (lf 1548461) (lf 8265042160611307880494) (lf 1548461) (lf 1548461)) (node (lf 1585320401457348696) (lf 1071975468972752984) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9731907717) (lf 3342703) (lf 972886377069412422) (lf 9731907717)) (node (lf 11208532105) (lf 7379481339386699038744) (lf 11208532105) (lf 11208532105)) (node (lf 57729259987013) (lf 8265042170506912530496) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 8560262102494514708488) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222791) (lf 900809546275553310) (lf 11745222791) (lf 11745222791)) (node (lf 7583834129) (lf 98966515908636) (lf 7583834129) (lf 7583834129)) (node (lf 1071978770662473870) (lf 738675560435449868) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192107241) (lf 90169885884436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47830836371475) (lf 109956263641123) (lf 47830836371475) (lf 47830836371475)) (node (lf 7010591510958326464662) (lf 1080950779504328734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 15570526312) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 107763145932836) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 7969822193439333613606) (lf 11074084997)) (node (lf 10551960982613777399830) (lf 7084360451406527102992) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 819754093865517108) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 7231790284410349322248) (lf 843843) (lf 843843))) (node (node (lf 11476787339) (lf 819744752043212816) (lf 140751984590928) (lf 11476787339)) (node (lf 3154485291) (lf 900803493995544600) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 1080973869248512072) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388489) (lf 127552744914956) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 79724123619464) (lf 1080958479508570156) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638464533) (lf 10469605404) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 747682759824424974) (lf 16309215443) (lf 16309215443)) (node (lf 7852433461) (lf 882786896194338836) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532423) (lf 123156241842260) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543129) (lf 7084360466799689891884) (lf 4362543129) (lf 4362543129)) (node (lf 119311374549144) (lf 1071946881670430756) (lf 119311374549144) (lf 119311374549144)) (node (lf 3244303) (lf 134151559610406) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 7969885253729721565240) (lf 4764852231)) (node (lf 10773132750418740527108) (lf 105562780467216) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1728707) (lf 963869282075836468) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 127552476479496) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743109) (lf 878296495538143256) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 8855446045267516456984) (lf 130303739125901) (lf 130303739125901)) (node (lf 972888033719779464) (lf 16107044940) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13429734148748914294828) (lf 140746884251660) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 15944596496389) (lf 1080959579020197934) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702591025301) (lf 94568603549726) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003847) (lf 882790749048438804) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986913369) (lf 101165136543766) (lf 7986913369) (lf 7986913369))) (node (node (lf 31337759285257) (lf 6420151563962208682000) (lf 31337759285257) (lf 31337759285257)) (node (lf 1007677) (lf 900814489111822380) (lf 1007677) (lf 1007677)) (node (lf 1810587) (lf 101165472284728) (lf 1810587) (lf 1810587)) (node (lf 3473693) (lf 127556503011396) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1106053) (lf 3178801) (lf 2097232) (lf 1106053)) (node (lf 972861642219094152) (lf 6641539514444890226704) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575901) (lf 98967723868206) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 1107994370387132486) (lf 6510338079) (lf 6510338079))) (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 1062957271447371844) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 702645109854011416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504384708614) (lf 12214435894) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041038983332) (lf 891787498379329544) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731956875) (lf 864780749122306076) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664260750) (lf 94568469331996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040681671) (lf 85221278613512) (lf 16040681671) (lf 16040681671)) (node (lf 1080995317913796782) (lf 8560172033800502018062) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 810731505810817156) (lf 12214362166) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669491) (lf 864777994974527518) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061472918) (lf 11007123492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140753864851644) (lf 8560172038198548529174) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 872488965) (lf 3440955) (lf 17181818990) (lf 872488965)) (node (lf 10478164998020038606860) (lf 8264916043329066860560) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 1008901980485681198) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490649) (lf 1071986464089030764) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 13490004101) (lf 3424633) (lf 1098987168514834502) (lf 13490004101)) (node (lf 15637733513) (lf 6715425574329711493144) (lf 15637733513) (lf 15637733513)) (node (lf 44535120453641) (lf 1008911876090331200) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 1153049057083326472) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 10603749406) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369155863667130384) (lf 864776895462899740) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 62128917192781) (lf 891797947766325260) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731837160) (lf 108861583835156) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 100615582834835) (lf 13422362691) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 1080950779504394270) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 16510050422) (lf 48933972287513) (lf 48933972287513)) (node (lf 3350935) (lf 127554355527716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 972868784883367974) (lf 13221601413)) (node (lf 855771350710796430) (lf 8264952072126085890064) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 864790089602433076) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 82472499068936) (lf 1876163) (lf 1876163))) (node (node (lf 24740957888523) (lf 79169937760272) (lf 140753058463824) (lf 24740957888523)) (node (lf 11745452171) (lf 109961363914776) (lf 11745452171) (lf 11745452171)) (node (lf 99135754527527676485861384) (lf 13422461000) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992019110461640) (lf 17181016076) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731932296) (lf 11544059948) (lf 9731932296) (lf 9731932296)) (node (lf 93091568025198314593337380) (lf 10469670940) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 85221681266702) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 8560181044298291658772) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 14362632278) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974297) (lf 8264952087519248678956) (lf 101717107974297) (lf 101717107974297)) (node (lf 761939) (lf 882796796832153638) (lf 761939) (lf 761939)) (node (lf 3211543) (lf 108863999754296) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9597689991) (lf 3424597) (lf 1062950674377605176) (lf 9597689991)) (node (lf 88255274414894044026257412) (lf 8855337954478412857360) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412128261) (lf 8265105214304626065460) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258149) (lf 135249057988616) (lf 7047258149) (lf 7047258149))) (node (node (lf 702640716170477700) (lf 864780748853870616) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1062952877763674276) (lf 6715326497336932417564) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044953874296242312) (lf 1080987063388209236) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175177957) (lf 82472901722126) (lf 16175177957) (lf 16175177957))) (node (node (lf 46732801155093) (lf 11677491246) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 783713202218582046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 1044920335634071572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986683961) (lf 127553416003606) (lf 7986683961) (lf 7986683961))) (node (node (lf 10330428896601853558792) (lf 684626313834856464) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1007679) (lf 94563637755948) (lf 1007679) (lf 1007679)) (node (lf 1728715) (lf 140749837656120) (lf 1728715) (lf 1728715)) (node (lf 3408159) (lf 135253084520516) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 134154915053656) (lf 1597573)) (node (lf 972878684850651272) (lf 711647911062257680) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559221) (lf 7896026214343152943150) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 118755510911056) (lf 15101321375) (lf 15101321375))) (node (node (lf 9740205143287027277828) (lf 3211625) (lf 140750642348100) (lf 9740205143287027277828)) (node (lf 12282290311) (lf 711652309645639704) (lf 12282290311) (lf 12282290311)) (node (lf 118210990497927) (lf 8265105215404137693238) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 9002902895471056437256) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938927759) (lf 1008895937198424092) (lf 96217938927759) (lf 96217938927759)) (node (lf 3154485265) (lf 7895990175650529263644) (lf 3154485265) (lf 3154485265)) (node (lf 14966907023) (lf 1071941932593037320) (lf 14966907023) (lf 14966907023)) (node (lf 7584211053) (lf 1044913185855504398) (lf 7584211053) (lf 7584211053))) (node (node (lf 17044108140563) (lf 105564055699520) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107859607) (lf 8855301933377975222302) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 12349038648) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248952545) (lf 1062931982679932950) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 7231952429390097743908) (lf 1409392645)) (node (lf 846763051944411276) (lf 7084333429808762830864) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228243487) (lf 1080959575597416494) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 140753998405750) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13490135177) (lf 3219847) (lf 1153040265150922822) (lf 13490135177)) (node (lf 15637880969) (lf 98966247473176) (lf 15637880969) (lf 15637880969)) (node (lf 48933703852101) (lf 1080969471202066496) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 1153002877862707212) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898505) (lf 810742501865848876) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282405043) (lf 105563585773596) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 1062934733606715404) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753663525096) (lf 134150351650836) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118208171548823) (lf 123156241842252) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813337) (lf 8855446048566051340318) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288921) (lf 2097275) (lf 6510288921) (lf 6510288921)) (node (lf 3211529) (lf 17181212708) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3408201) (lf 882806687403638840) (lf 7231862348606289805445)) (node (lf 8191210140077751713934) (lf 819734302119346192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441906360) (lf 900818887158333492) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892547) (lf 675614716265152520) (lf 1892547) (lf 1892547))) (node (node (lf 42334217707533) (lf 1080943082922598416) (lf 1153049062452035672) (lf 42334217707533)) (node (lf 1417261) (lf 10201169944) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 117653516222540) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726059) (lf 828739302619283468) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 819750800632234030) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 123155772080156) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 1071941932995690510) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805189939383) (lf 1098959680724140052) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7896026205551422750854) (lf 15033983072) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526453) (lf 7896026213243641315372) (lf 12953526453) (lf 12953526453)) (node (lf 1007711) (lf 1044926383417786406) (lf 1007711) (lf 1007711)) (node (lf 3375385) (lf 129754720993336) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 9076770962947600744504) (lf 10134610055)) (node (lf 12148056197) (lf 1080943082922934288) (lf 12148056197) (lf 12148056197)) (node (lf 97926681115943859833552900) (lf 7379562420672666271798) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 747672310303211528) (lf 7852564517) (lf 7852564517))) (node (node (lf 774704907479523460) (lf 963877532842246168) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1062952877763625100) (lf 7895918118056491204636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663115) (lf 123159664394326) (lf 1663115) (lf 1663115)) (node (lf 1080994218402152620) (lf 108861181181966) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 83417800140907063963435012) (lf 98966985867316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 95668115193886) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 10067337238) (lf 122610110881991) (lf 122610110881991)) (node (lf 7047159865) (lf 17181098006) (lf 7047159865) (lf 7047159865))) (node (node (lf 10330573028832560988168) (lf 6346382602065745772560) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548459) (lf 11543347244) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 1044942876092203076) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 127556637229126) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 130857453863016) (lf 1597575)) (node (lf 1286299) (lf 86871082516496) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 864786791604420654) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 134150821412944) (lf 1843297) (lf 1843297))) (node (node (lf 10268778631) (lf 3244397) (lf 1153040265016705092) (lf 10268778631)) (node (lf 127005875364007) (lf 7379472332187444281368) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 131953610063926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 1071931485487497224) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671480971) (lf 13087506460) (lf 10671480971) (lf 10671480971)) (node (lf 7583686673) (lf 7379508363183486566428) (lf 7583686673) (lf 7583686673)) (node (lf 122059348295822) (lf 698139315498287116) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129722695761) (lf 82473304375316) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830836387863) (lf 12885426211) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968418967) (lf 109961766567966) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348761) (lf 13288562758) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303352131776) (lf 8781713111068560949270) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 8707745998485074772004) (lf 4630683653)) (node (lf 8117414155484147122316) (lf 7895990169053459496976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 123156980039726) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 78074452492296) (lf 843877) (lf 843877))) (node (node (lf 5033287691) (lf 774708755769425936) (lf 1062968266563715152) (lf 5033287691)) (node (lf 1044936279761125512) (lf 864774696976515096) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 48933166948361) (lf 8855446067257749012544) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040712) (lf 107761535320076) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5435957261) (lf 94568939356204) (lf 5435957261) (lf 5435957261)) (node (lf 16308953267) (lf 85767544733724) (lf 16308953267) (lf 16308953267)) (node (lf 12396716465226405969936) (lf 140747891376140) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16577880243) (lf 828743700665794580) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985488019) (lf 1335372) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655833) (lf 783720898263105580) (lf 3825655833) (lf 3825655833)) (node (lf 119311441666201) (lf 891802896575283236) (lf 119311441666201) (lf 119311441666201)) (node (lf 3195149) (lf 11140726822) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 8781532985775163473976) (lf 2617319431)) (node (lf 1368227) (lf 864770298393133072) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 963869282075770932) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 107761266884616) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720907) (lf 10939924496) (lf 86321394720907) (lf 86321394720907)) (node (lf 7315234829) (lf 10201235480) (lf 7315234829) (lf 7315234829)) (node (lf 119310502109321) (lf 1008923970718318668) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 972854491232206860) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 900827139535339566) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 7084324430306089467934) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 10403086356) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 1153040261795479572) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48929945346069) (lf 16107724912) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845495992472) (lf 8265006130714777223212) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 104576584825608356753915930) (lf 1107976778201088038) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522841) (lf 17181376568) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 891820483728162884) (lf 13355901063)) (node (lf 125906229502117) (lf 1080943082922999824) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 105565330604086) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 8560117987306438590472) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750407) (lf 10201096216) (lf 25840603750407) (lf 25840603750407)) (node (lf 7449468943) (lf 6420241642551826022428) (lf 7449468943) (lf 7449468943)) (node (lf 59928820162629) (lf 698134917183275016) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648379043718676526) (lf 130851414065166) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 99516339626131) (lf 12080144436) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258023) (lf 98966650126366) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 882790749182656534) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693417238545760312) (lf 747680006884605974) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 119307280507029) (lf 7379400270195359711248) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564827) (lf 11543412780) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 1107993270875504708) (lf 6241820749) (lf 6241820749)) (node (lf 3326245) (lf 135253218738246) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 15972810832) (lf 90119)) (node (lf 119309428007061) (lf 85771570872336) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548349) (lf 131952938975276) (lf 1548349) (lf 1548349)) (node (lf 1810589) (lf 1062958374113345606) (lf 1810589) (lf 1810589))) (node (node (lf 40133852209159) (lf 3408225) (lf 1153030369411907652) (lf 40133852209159)) (node (lf 10847144912193109418018) (lf 131951059927056) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027664485213765386246) (lf 100061195894838) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547845) (lf 8707745983091911983112) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961448981879765196806) (lf 878297595318222876) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 855780147877691534) (lf 774704902915325980) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344237589254090412032012) (lf 828747552714588168) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194287) (lf 1153012773601722382) (lf 16175194287) (lf 16175194287))) (node (node (lf 6641530511650192507012) (lf 1080963977066709046) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407757334) (lf 8855256897381701435422) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 1071941933532561430) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248919773) (lf 9076626829067826954262) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 1597587) (lf 3211577) (lf 135255768875116) (lf 1597587)) (node (lf 10478020865789331144716) (lf 7379472327789397770256) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548445) (lf 109962840309806) (lf 1548445) (lf 1548445)) (node (lf 1585320401457348688) (lf 140751985139800) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110510650499205) (lf 3482023) (lf 1044943972181082182) (lf 110510650499205)) (node (lf 15637733541) (lf 783709903683698712) (lf 15637733541) (lf 15637733541)) (node (lf 40136939708425) (lf 109964048269376) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 8707836055084459556872) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745353871) (lf 900806791725080606) (lf 11745353871) (lf 11745353871)) (node (lf 1369129474180087824) (lf 819740899725983772) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 53331750395977) (lf 747682759690207244) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363565) (lf 91269397528596) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 47832447049751) (lf 109964249628744) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 10603823134) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 15838961772) (lf 6510288981) (lf 6510288981)) (node (lf 3227907) (lf 108862657576996) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 882796791798988838) (lf 13221568645)) (node (lf 10551960982613777399822) (lf 7379508356586416799760) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 8264961099116549947444) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 7305577260705321746440) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 864780748316999696) (lf 1062977062656868432) (lf 13624270987)) (node (lf 11745468587) (lf 7896107267041817853976) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 13422395464) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145189) (lf 129751768203276) (lf 16175145189) (lf 16175145189))) (node (node (lf 79724123619464) (lf 1080958476085649452) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864357) (lf 963856087936303132) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 828747553117241358) (lf 14430134419) (lf 14430134419)) (node (lf 16443662517) (lf 7969876226739257507860) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782210711) (lf 1335380) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511056563710617616408) (lf 7379508371979579588652) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1008925627905540248) (lf 1098968479434702884) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3178773) (lf 135251071254566) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617434119) (lf 3211601) (lf 9076689898154307928120) (lf 2617434119)) (node (lf 10773348927599370608674) (lf 900799095412162576) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1613893) (lf 1008905279020630068) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 129751499767816) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293082253) (lf 783715955561054232) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812884133) (lf 123155503644696) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044945627757707400) (lf 1008923970718318676) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175177963) (lf 8707908114877520871436) (lf 16175177963) (lf 16175177963))) (node (node (lf 29139004497941) (lf 1080971124630487086) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 7084333437505344225310) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 891797948303196180) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913337) (lf 108861718052886) (lf 7986913337) (lf 7986913337))) (node (node (lf 48929945329673) (lf 6641512492847125954576) (lf 48929945329673) (lf 48929945329673)) (node (lf 516147) (lf 8265042159511796252716) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 972878684984377400) (lf 1827027) (lf 1827027)) (node (lf 3490077) (lf 129755526299716) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 127557845188696) (lf 1138821)) (node (lf 972878684850667668) (lf 6715326490739862650896) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094074925) (lf 7084369475098456277038) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 140750777180230) (lf 6376054815) (lf 6376054815))) (node (node (lf 9740205138888510980100) (lf 3514795) (lf 1071964470836330564) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 702645110390882328) (lf 12282355879) (lf 12282355879)) (node (lf 14430052551) (lf 1008906378532257846) (lf 14430052551) (lf 14430052551)) (node (lf 1892455) (lf 7969885227341442498568) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365063) (lf 89620667269148) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664227982) (lf 7084333436405832597532) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13624729743) (lf 972862740790706184) (lf 13624729743) (lf 13624729743)) (node (lf 1974385) (lf 891790796914212878) (lf 1974385) (lf 1974385))) (node (node (lf 810733704834072708) (lf 13087719478) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091751) (lf 864777995511398430) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 11006861348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753864720572) (lf 891795194960723990) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 135256305746036) (lf 1409359877)) (node (lf 85837127663780156267462668) (lf 8855211853688846254096) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 11677564974) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474265) (lf 1099009161364930670) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 10268844169) (lf 3449251) (lf 1107994367903793222) (lf 10268844169)) (node (lf 12416491657) (lf 7084360455804573614104) (lf 12416491657) (lf 12416491657)) (node (lf 57730333745223) (lf 12885524544) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 1153051256106614792) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973581) (lf 13087522846) (lf 1140973581) (lf 1140973581)) (node (lf 1369155863667114000) (lf 864776895999770652) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 53331750395921) (lf 85221547048972) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507124990184) (lf 9932767252) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118207768879251) (lf 13423370312) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 10603888670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 16509788278) (lf 5973385241) (lf 5973385241)) (node (lf 3449251) (lf 129753378816036) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3260743) (lf 1062940778772955174) (lf 11074183301)) (node (lf 999886538786652302) (lf 98965710602256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 8265006135112823734324) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876131) (lf 6124994647185017716744) (lf 1876131) (lf 1876131))) (node (node (lf 42333143932939) (lf 89619861962768) (lf 1071986461069115472) (lf 42333143932939)) (node (lf 15772016811) (lf 83568521478168) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125765) (lf 117661166649416) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449976939) (lf 7231862344203410636812) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 11543273516) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 8855401011470265925660) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 972862741193359374) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 972858889278717972) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551489900690) (lf 14362001475) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953526455) (lf 8855247897879028072492) (lf 12953526455) (lf 12953526455)) (node (lf 1007709) (lf 891803996086911014) (lf 1007709) (lf 1007709)) (node (lf 3277079) (lf 12348686392) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134560903) (lf 3473749) (lf 1098979471933440056) (lf 10134560903)) (node (lf 12148121765) (lf 109960827043856) (lf 12148121765) (lf 12148121765)) (node (lf 97926090784102505085681668) (lf 117659824472116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 17180983304) (lf 7315693637) (lf 7315693637))) (node (node (lf 774698310208405636) (lf 900809545872900120) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 7379409283991684235292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 15033172052) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 91268994875406) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 29139004465157) (lf 13087653934) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 7895990176750040891422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215052822) (lf 1071941933398343700) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852597337) (lf 129752439291926) (lf 7852597337) (lf 7852597337))) (node (node (lf 10330573011789929414664) (lf 8855121781696298680336) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94905178124558540946620442) (lf 963864884029259820) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 891820488761327684) (lf 1728667) (lf 1728667)) (node (lf 3440927) (lf 17181474884) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 135254426697816) (lf 1138823)) (node (lf 1269787) (lf 711647911599128592) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 8264961095818015064110) (lf 12953559213) (lf 12953559213)) (node (lf 1827031) (lf 127553751547984) (lf 1827031) (lf 1827031))) (node (node (lf 84122371432583) (lf 3309929) (lf 8560262135479863541828) (lf 84122371432583)) (node (lf 15503646887) (lf 8264852997332330070040) (lf 15503646887) (lf 15503646887)) (node (lf 15503909063) (lf 117659958689846) (lf 15503909063) (lf 15503909063)) (node (lf 7047274535) (lf 972852292208951304) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671497359) (lf 1080953531236483100) (lf 10671497359) (lf 10671497359)) (node (lf 7583686701) (lf 8264925057125391384604) (lf 7583686701) (lf 7583686701)) (node (lf 16040648847) (lf 1098963530357309448) (lf 16040648847) (lf 16040648847)) (node (lf 62129856913489) (lf 1071934784022380558) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30238247673875) (lf 1008911880586788928) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802102669479) (lf 105563719991326) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 13154607172) (lf 5973401685) (lf 5973401685)) (node (lf 17248952513) (lf 1098960780235767830) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 7305793448880598712356) (lf 2483134469)) (node (lf 990878240020267148) (lf 7379481334988652527632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 11677630510) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668572) (lf 76974940848136) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7379382255801213173892) (lf 3416479) (lf 8707908146763358076998) (lf 7379382255801213173892)) (node (lf 101166211170440) (lf 7084369463003828371480) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874309) (lf 12885590080) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 90169349013516) (lf 1908841) (lf 1908841))) (node (node (lf 5435957263) (lf 864785697394393132) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 900805692481929244) (lf 12148170899) (lf 12148170899)) (node (lf 62127843385361) (lf 1071941932861472780) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577896691) (lf 135249863294996) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834823) (lf 123158389325900) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655861) (lf 123155906297886) (lf 3825655861) (lf 3825655861)) (node (lf 5973286937) (lf 747687708499165220) (lf 5973286937) (lf 5973286937)) (node (lf 3227913) (lf 101166210285606) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3457353) (lf 7969876246530466807864) (lf 1105927)) (node (lf 303139) (lf 8264961079325340647440) (lf 303139) (lf 303139)) (node (lf 565315) (lf 8855337974269622157364) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 7969669054559328321544) (lf 1892515) (lf 1892515))) (node (node (lf 42333143932933) (lf 1080953530431176720) (lf 9003074076237361938520) (lf 42333143932933)) (node (lf 4094009381) (lf 963853888913047576) (lf 4094009381) (lf 4094009381)) (node (lf 119310502125705) (lf 123151745450060) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943819) (lf 8707745985290935238668) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 864786796906020910) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025331) (lf 131951865233436) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 1098963530759962638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805928259798) (lf 1107966880113098772) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1253401) (lf 16107044899) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 8264961094718503436332) (lf 106115288703129) (lf 106115288703129)) (node (lf 778267) (lf 1062940781927301158) (lf 778267) (lf 778267)) (node (lf 3408153) (lf 130854232637496) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 1153040264211398712) (lf 11208351879)) (node (lf 15369412773) (lf 9664299024) (lf 15369412773) (lf 15369412773)) (node (lf 125907571875973) (lf 864791189114060854) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 7231952413996934955016) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 1080953530968047640) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 8264852999531353325596) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 131955757547606) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 9530114062) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 1008905283517022260) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 7379508364282998194206) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653084887) (lf 738675561106538518) (lf 135804653084887) (lf 135804653084887)) (node (lf 1693418338862825528) (lf 6789140491931134230550) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10330573028832560971784) (lf 6420169578360718196752) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548443) (lf 963864884029325356) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 1062957274601717828) (lf 6510321749) (lf 6510321749)) (node (lf 3227941) (lf 129755660517446) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 134155988795496) (lf 1204363)) (node (lf 1302683) (lf 6420241635954756255760) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 8265006131814288850990) (lf 12685058205) (lf 12685058205)) (node (lf 53332555800657) (lf 135250333057104) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 110511187370119) (lf 3309933) (lf 8707908145663846449220) (lf 110511187370119)) (node (lf 127005875298439) (lf 774702703892070424) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 900825483691229248) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 1098953083654373384) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222795) (lf 783715955963707422) (lf 11745222795) (lf 11745222795)) (node (lf 4362444817) (lf 810733699934355484) (lf 4362444817) (lf 4362444817)) (node (lf 130855441318030) (lf 698140415009931276) (lf 130855441318030) (lf 130855441318030)) (node (lf 7584194665) (lf 6789077440436839301140) (lf 7584194665) (lf 7584194665))) (node (node (lf 30238247673863) (lf 12886237248) (lf 30238247673863) (lf 30238247673863)) (node (lf 135802505322663) (lf 86867056361502) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 1269840) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 1153056754604359702) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 7969885242734605287460) (lf 4630814725)) (node (lf 1302559) (lf 8264925050528321617936) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 131953073193006) (lf 12819292319) (lf 12819292319)) (node (lf 876645) (lf 5534689829625983565832) (lf 876645) (lf 876645))) (node (node (lf 9597722763) (lf 774698305241579536) (lf 1071975465952673872) (lf 9597722763)) (node (lf 127555698213000) (lf 7896071238244798824472) (lf 127555698213000) (lf 127555698213000)) (node (lf 57729259970569) (lf 123158187999296) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 108861046964236) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435957257) (lf 107213927055404) (lf 5435957257) (lf 5435957257)) (node (lf 16308920467) (lf 963856087936237596) (lf 16308920467) (lf 16308920467)) (node (lf 12396716473473078722576) (lf 698140415144149006) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16309182643) (lf 7969822183543728963604) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532435) (lf 622659) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542169) (lf 8264925065921484406828) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622395033) (lf 972867689868099620) (lf 123709622395033) (lf 123709622395033)) (node (lf 3244301) (lf 118758396592166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3440973) (lf 9002893914660080746552) (lf 4764803079)) (node (lf 1400995) (lf 864770298930003984) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 1008905279020564532) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 108860778528776) (lf 1990851) (lf 1990851))) (node (node (lf 95117487743115) (lf 9664225296) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403915789) (lf 8265105198911463276568) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 1080981565829988428) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 1044912086343876620) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 15944596496403) (lf 95668450983982) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916265447573) (lf 774706002426953758) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254343) (lf 738675560972320788) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805122822326) (lf 1153049057888632852) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 31337759301641) (lf 5756068777307456864272) (lf 31337759301641) (lf 31337759301641)) (node (lf 516157) (lf 8855301941074556616748) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 140748629696550) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 108864805060676) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 7969885260326791331908) (lf 13356032135)) (node (lf 125905692565637) (lf 9664364560) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026930679425286276) (lf 7896107283534492270646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241445) (lf 7305793433487435923464) (lf 15638241445) (lf 15638241445))) (node (node (lf 81604190059559036492267526) (lf 13087473688) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 96218744414351) (lf 6641602571436743295004) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 698139315229851656) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194347) (lf 134149948997646) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321931657349) (lf 13087703092) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 7084369466302363254814) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 891797948437413910) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007731) (lf 7231952421693516349462) (lf 1007731) (lf 1007731))) (node (node (lf 101715094462601) (lf 702640711807500304) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466539) (lf 8855401020266358947884) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 140750642962500) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 17181491270) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548871) (lf 3391789) (lf 16375513168) (lf 548871)) (node (lf 119309428007049) (lf 6346391609265000529936) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575925) (lf 7084360467899201519662) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 1071965573368102982) (lf 1826911) (lf 1826911))) (node (node (lf 40133852274697) (lf 3440993) (lf 972885277557784644) (lf 40133852274697)) (node (lf 10847144907794593103878) (lf 6420169582758764707864) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736542807803314182) (lf 963870381587398710) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547813) (lf 9002893888271801679880) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365067) (lf 810737553593761820) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176664260774) (lf 774704903452196892) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939109294114947084) (lf 882790748243132424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943791) (lf 7305793436785970806798) (lf 16040943791) (lf 16040943791))) (node (node (lf 702645114753925252) (lf 12214255651) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107957927) (lf 100066161770526) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 1098963531296833558) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248919741) (lf 7305793441184017317910) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 17181802604) (lf 7158066364012550996100)) (node (lf 10478164980977407000588) (lf 774698305845559312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 95663149383726) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 1062977065811017832) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10268778629) (lf 3252619) (lf 1062958370958999622) (lf 10268778629)) (node (lf 12416508041) (lf 7895990173451506008088) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852103) (lf 105558754033728) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 1153040260990173192) (lf 15638257831) (lf 15638257831))) (node (node (lf 6420178585566483398790) (lf 10603487262) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1369155863667130412) (lf 8264961085922410414108) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 62127843418185) (lf 828747552983023628) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363561) (lf 101165002326036) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84023517546404981246148614) (lf 109962102210632) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 963857187447930910) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 15973179502) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260675) (lf 11006509092) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 7969876236634862157862) (lf 10000375941)) (node (lf 86441664369572064459407374) (lf 810727102864588816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197744825) (lf 100067638165556) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925349) (lf 666607517010395144) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 900809545336029200) (lf 1071984262045827152) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 8265042148516679974936) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485877828) (lf 1008916274136907848) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241481) (lf 134149814779916) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731948684) (lf 1080971124496269356) (lf 9731948684) (lf 9731948684)) (node (lf 64324987297813) (lf 1008892084881096732) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 882790748645785614) (lf 16309182611) (lf 16309182611)) (node (lf 16443547829) (lf 8560172037099036901396) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782145159) (lf 688195) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719541) (lf 810742496027377708) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159866572952) (lf 1107975678689460260) (lf 123159866572952) (lf 123159866572952)) (node (lf 3277077) (lf 17181229094) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764917767) (lf 3244369) (lf 972878680488017976) (lf 4764917767)) (node (lf 10773348923200854310916) (lf 900799095949033488) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 1080962874132299828) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 130851011411976) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 810737553325326360) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 131951596797976) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 1080981565829988436) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057873069) (lf 1153056753933271052) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46731190542357) (lf 11677319203) (lf 46731190542357) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 7379481342685233922078) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 85222083919892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986815065) (lf 10066984982) (lf 7986815065) (lf 7986815065))) (node (node (lf 48932092846101) (lf 6715299469142098378768) (lf 48932092846101) (lf 48932092846101)) (node (lf 516139) (lf 8855337969871575646252) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 1071957876786708536) (lf 1827019) (lf 1827019)) (node (lf 3522845) (lf 130855037943876) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 129756868477016) (lf 1204357)) (node (lf 7969822186296669536392) (lf 7084261372214724771856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094074909) (lf 7379517380278345973806) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 118753162035227) (lf 15101321431) (lf 15101321431))) (node (node (lf 9740205143286557491204) (lf 3539297) (lf 1098986069003206724) (lf 9740205143286557491204)) (node (lf 11745419399) (lf 8855139800492854706200) (lf 11745419399) (lf 11745419399)) (node (lf 15503794375) (lf 1080963973643927606) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 8560181037701221892104) (lf 7449944167) (lf 7449944167))) (node (node (lf 96216999387271) (lf 107212853313564) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 7379481341585722294300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040681615) (lf 1044920334828765192) (lf 16040681615) (lf 16040681615)) (node (lf 62129856946281) (lf 8560181040999756775438) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 810733705035423876) (lf 900825489529700416) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 105015777091735) (lf 7896071241543333707806) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 11141341222) (lf 1777753) (lf 1777753)) (node (lf 140753327849660) (lf 8560181045397803286550) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 17181868148) (lf 2483101701)) (node (lf 103914386137229) (lf 94567664025616) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 963865983540953134) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942040) (lf 1108016360619688046) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110511187435657) (lf 3539321) (lf 140750776565830) (lf 110511187435657)) (node (lf 15637880997) (lf 7379508360984463310872) (lf 15637880997) (lf 15637880997)) (node (lf 48933166964745) (lf 963875879145603136) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 78074720927756) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898509) (lf 783720904101576748) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 8265006121918684200988) (lf 1466419) (lf 1466419)) (node (lf 62127843418129) (lf 972862741059141644) (lf 62127843418129) (lf 62127843418129)) (node (lf 140753663541484) (lf 118757188632596) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87421443301511) (lf 10939433036) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515577) (lf 8855401012569777553438) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 2097179) (lf 6510288969) (lf 6510288969)) (node (lf 3547567) (lf 134151425392676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 1071947978161913894) (lf 13221666949)) (node (lf 999903581552459926) (lf 7084369458605781860368) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922748) (lf 105565196386356) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925351) (lf 6789077433839769534472) (lf 1925351) (lf 1925351))) (node (node (lf 24740957921293) (lf 107212048007184) (lf 1099008059235991632) (lf 24740957921293)) (node (lf 15771984011) (lf 963853888912982040) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147973) (lf 123158724870216) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 747674509326467084) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 13087637548) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 117658213859356) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 1044920335231418382) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 1044916484390387732) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7896026202252887867526) (lf 14362894422) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719513) (lf 98967589650476) (lf 106115288719513) (lf 106115288719513)) (node (lf 778323) (lf 91269867634726) (lf 778323) (lf 778323)) (node (lf 3293463) (lf 118759604551736) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11208302727) (lf 3490133) (lf 8560262128882793775160) (lf 11208302727)) (node (lf 11611185285) (lf 79170474967056) (lf 11611185285) (lf 11611185285)) (node (lf 97926681079912863791333380) (lf 123157382692916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 7231862342004387381256) (lf 7315693605) (lf 7315693605))) (node (node (lf 774704907479523466) (lf 89620398833688) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1062952877763674252) (lf 711654508132024348) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5167996939) (lf 16107044948) (lf 5167996939) (lf 5167996939)) (node (lf 16175177901) (lf 101164599672846) (lf 16175177901) (lf 16175177901))) (node (node (lf 46731190509573) (lf 819754099167117364) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857884217955877012) (lf 8264925058224903012382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 140747891441684) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852597305) (lf 134150485868566) (lf 7852597305) (lf 7852597305))) (node (node (lf 10330573028832560988180) (lf 83572547584016) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564861) (lf 1008900880974053420) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 107762542051396) (lf 1663131) (lf 1663131)) (node (lf 3522847) (lf 13288210502) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 17181638744) (lf 1204359)) (node (lf 237595) (lf 8264852992934283558928) (lf 237595) (lf 237595)) (node (lf 12953559197) (lf 100067235512366) (lf 12953559197) (lf 12953559197)) (node (lf 14967038111) (lf 129752774836304) (lf 14967038111) (lf 14967038111))) (node (node (lf 9731907719) (lf 3342697) (lf 8707836088069808390212) (lf 9731907719)) (node (lf 15503515783) (lf 86871619387416) (lf 15503515783) (lf 15503515783)) (node (lf 14430036103) (lf 8855446061760190873654) (lf 14430036103) (lf 14430036103)) (node (lf 7449927751) (lf 1044909887320621064) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745239183) (lf 10940022812) (lf 11745239183) (lf 11745239183)) (node (lf 4362461201) (lf 8855220867485170778140) (lf 4362461201) (lf 4362461201)) (node (lf 16040845455) (lf 140747891343368) (lf 16040845455) (lf 16040845455)) (node (lf 7584211049) (lf 140747018469390) (lf 7584211049) (lf 7584211049))) (node (node (lf 17044108140551) (lf 1008913531800387648) (lf 17044108140551) (lf 17044108140551)) (node (lf 100617327796375) (lf 900806791993557022) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 13154345028) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248821441) (lf 140747555340310) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 7969876235535350530084) (lf 4630618117)) (node (lf 990895282651873428) (lf 783705505100316688) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575599) (lf 117659421818926) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668568) (lf 6789032397843495747592) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 1138699) (lf 3383707) (lf 9003056051943247773766) (lf 1138699)) (node (lf 127555698213028) (lf 8264961083723387158552) (lf 127555698213028) (lf 127555698213028)) (node (lf 44535120437257) (lf 8855401031261475225664) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161895) (lf 91268860657676) (lf 7584161895) (lf 7584161895))) (node (node (lf 1140957193) (lf 900814494413422636) (lf 1140957193) (lf 1140957193)) (node (lf 16308936883) (lf 900805693018800156) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192721) (lf 1098963530625744908) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 17181081620) (lf 16443662547) (lf 16443662547))) (node (node (lf 118207768879239) (lf 131952334995532) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558553) (lf 131951999451166) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622509769) (lf 828752501791981604) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293449) (lf 107763280150566) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3490121) (lf 8560172056890246201400) (lf 1006706695)) (node (lf 319523) (lf 100065222246416) (lf 319523) (lf 319523)) (node (lf 581699) (lf 109963242962996) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 90169080578056) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 1080971122617221136) (lf 8781713156148537688168) (lf 42334217805837)) (node (lf 3020201997) (lf 1008889885857841176) (lf 3020201997) (lf 3020201997)) (node (lf 128106595147913) (lf 131948912214092) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 1153029266142167052) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 900815593925050414) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573477) (lf 6420241643651337650206) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974708232082422267924) (lf 1107970730014720014) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 135805928259766) (lf 140747421122580) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 13745439023113) (lf 16107462768) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 100067101294636) (lf 12416622745) (lf 12416622745)) (node (lf 680011) (lf 1071947981182058534) (lf 680011) (lf 680011)) (node (lf 3424537) (lf 134152767569976) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 9003074058645175894072) (lf 13355835527)) (node (lf 15369281669) (lf 963849490866536464) (lf 15369281669) (lf 15369281669)) (node (lf 125357748953282) (lf 864791189650931766) (lf 125357748953282) (lf 125357748953282)) (node (lf 15906709733) (lf 828737103596027912) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603766799) (lf 1080971123154092056) (lf 25840603766799) (lf 25840603766799)) (node (lf 3154436111) (lf 8855148809891132719132) (lf 3154436111) (lf 3154436111)) (node (lf 59928551710789) (lf 131956428636256) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503521126143666995246) (lf 118756785979406) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 86321931657363) (lf 1080962877555081268) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508519) (lf 8264952079822667284510) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881943) (lf 747682760361295894) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693418338862694456) (lf 6789149499130388987926) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 84122774184073) (lf 6641530507245635469328) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 1008900880974118956) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 1071964473856475204) (lf 6510321741) (lf 6510321741)) (node (lf 3260709) (lf 130855172161606) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 135255500439656) (lf 1335435)) (node (lf 1269907) (lf 6641602564839673528336) (lf 1269907) (lf 1269907)) (node (lf 1548469) (lf 8855301942174068244526) (lf 1548469) (lf 1548469)) (node (lf 12986944728738600517712) (lf 17181139024) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13490004103) (lf 3162479) (lf 9003056050843736145988) (lf 13490004103)) (node (lf 8486322024707295297670) (lf 8855211858086892765208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 900825484228100160) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 1107960283043332104) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911367) (lf 810737553727979550) (lf 96217938911367) (lf 96217938911367)) (node (lf 7583834157) (lf 8264952078723155656732) (lf 7583834157) (lf 7583834157)) (node (lf 130856783528078) (lf 10403020812) (lf 130856783528078) (lf 130856783528078)) (node (lf 7584194641) (lf 675621313334919188) (lf 7584194641) (lf 7584194641))) (node (node (lf 47832447000599) (lf 12885450816) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322647) (lf 963857187447865374) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106505241) (lf 14496784472) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 91270471270436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 8560181053094384680996) (lf 9463472261)) (node (lf 10551816850382935736334) (lf 8855220860888101011472) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819226783) (lf 7084369478396991160372) (lf 12819226783) (lf 12819226783)) (node (lf 827459) (lf 81372987424776) (lf 827459) (lf 827459))) (node (node (lf 11476770955) (lf 878296495001272336) (lf 1098997064119550032) (lf 11476770955)) (node (lf 127555698196616) (lf 8265006119719660945432) (lf 127555698196616) (lf 127555698196616)) (node (lf 57730333810761) (lf 131954281152576) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175145191) (lf 9395896332) (lf 16175145191) (lf 16175145191))) (node (node (lf 79724190736521) (lf 94563637493795) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 1008892084881031196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 10403037198) (lf 1728595) (lf 1728595)) (node (lf 1108019665060905138) (lf 8707691946493453205524) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118209782145171) (lf 1597516) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543157) (lf 8855220876281263800364) (lf 4362543157) (lf 4362543157)) (node (lf 123159866687688) (lf 1044925283906158628) (lf 123159866687688) (lf 123159866687688)) (node (lf 3162383) (lf 127554489745446) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543626759) (lf 3457357) (lf 1153029269094957112) (lf 1543626759)) (node (lf 1466531) (lf 8265006115321614434320) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 1080962874132234292) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 9127460872) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049483) (lf 13087408144) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238057828838834188) (lf 8855401009271242670104) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107668906121) (lf 14362001484) (lf 128107668906121) (lf 128107668906121)) (node (lf 110016382146554406048989228) (lf 1062926485121794060) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 29139004465171) (lf 107214061273134) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 8264916051025648255006) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 747682760227078164) (lf 48934106488855) (lf 48934106488855)) (node (lf 1112522164304265398) (lf 90170020102166) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48929945346057) (lf 5829855753602429288464) (lf 48929945346057) (lf 48929945346057)) (node (lf 499763) (lf 105564659515436) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 882806692436803640) (lf 1810643) (lf 1810643)) (node (lf 3391773) (lf 13153992772) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3440987) (lf 8560181070686570725444) (lf 1122313)) (node (lf 8412526040113556504708) (lf 8855401004873196158992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125357547602052) (lf 8265042165009354391606) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443613413) (lf 882780299124572168) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961376916589078724614) (lf 734173611149213724) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 131403384971407) (lf 6715389547731715719196) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162573) (lf 10402988040) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192090799) (lf 135249460641806) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339658901) (lf 864791194952532022) (lf 99516339658901) (lf 99516339658901)) (node (lf 93694038668630720082395158) (lf 7379517371482252951582) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 85222218137622) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248985325) (lf 7305739397988488773654) (lf 17248985325) (lf 17248985325))) (node (node (lf 119307280507017) (lf 702640712344371216) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466523) (lf 117659287601196) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 108862053679174) (lf 6241755165) (lf 6241755165)) (node (lf 3211559) (lf 14496235600) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p41320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x495e0a681a6a4231a9422f84d3242149563298655004d0e261c48402a433115c1be9219246a489e913884ea4a7117c33b804b099e11ea922c67b248945d622f86a309a645d2928c697090d493e02380eaa49b0a343ac524b8c0246321cec73908050e661cc839d0805492631d91b4915320bc454524786c61d228ebc01d01e1024e34e91d6812302440008092a48b133c365524388aa00c4238523388ba48ca920c69f236948fe08b8148a47b1f7c3f5523b859a100a8dec515029120fe8de883ea47308bc0c65237806246a2919c04f246548d612b869f051148ce26c847ca38f095c0ee8375238e0242918c2f7050d48be3dc922d905e21448e8522ba28a2122914c3630315489e4408802a44b1aa489485778cae1c2a2b8c5770ae217c2911d19d1121488617c8286a3531154338854b08e1162e22f84d1235116262c485e50b15487e2a68470a43b171c24685c0a4371a148d550f988ba43e23e6c37d0f99486634d856509111ede44087b687571abc038849a87530ea41fb83aaa42f00fc09f91f4a31309548c447cd84ae1f3290ac1cf039a003c08a80b4a42720043e1c8a70f8548462bd849aa41f003c00581c89143002c0e547cd8d2a0194144437191421f321b6c37107e20db2734c615091a160a0e8c6110c6907360e880170399395e71f8e69068e395a906c6010f2618d2404c8a51011482e2908519018a049a904c68904fd481e367870aa40b02f4074425187ea0fbc30982508723046c013438b87220e2c20146f58dea146214fc43d087e0a7a901c43b0745480632f8026a3ff053c0e551fd8c8a191c3854897905e225a8fdc3590309099e12a803505ba099a8fcc14f031547de05e8126a3eb02f4076475d8e6a1d223acc7590ca21d7288cc21d223217c223fc45d0d0211fa8f9c25b23e31ac414f51ef886e45528f6c5dd0bc214628f5c45d08fd093e30c824e8c730fcc1fc844e8c6f18e42ee8636903f22b440f51e98e9a2ae28f3c45d0d0a11fa8f2c2eb05e60b1c0755151887e45428f1c7570eaa0e842c24239843608e28f0c6130c61477e05e80eaa3bb088410d80eaa3b709741638026a3b31a6c02e8487236202428dac05d2369475e1bb8288a3ab10dc2244847822205223cfc79f108e121a8e9c0190cc1474634f848788ae121a23bc45d08ed473e2f4851aa39b0ccc20151cb87ea100417451c984b61ab433051c78512471687a87b0a34f12ac8d351c38c22146a8e0c06b230d46fe04687f38fe646f645987b2901f229c40751bb8d760a1c8dcd0f5112146be458880aa34f469c8d7808ca36f467443151b588ae121c8d9c08d2363211c8d7c8b10f6146b6162830490d722b443551ab88ba136c8d4c04508f9469e22b82570ffa211c144874d0911469604a814aa3470eec1e18c72a343095489d826aa33f221431148ab881611123d6c7ad115511be22a846e8907115c241519d9162211a8cdc25504cd466603680b4a32f01ac038851aa32b1a84365519388aa19a425a846ea3231ef43fa518f858a100a8c6c6110c61462e39b85f0a3130d0c335803904d1461e16280c3024d46168c2813b025a3bd28c2ceaf026a3afa079c14f030d03be077800d01e543ee21e90faa3070864218819904854606445888d106d45fe10e824ea2fb17d42d1861ea2f715ac229d13d0fd9063e3c6878f0e6a19fc33041898312003c0c7445188a60fbc22847a3809e11e23d0c0090f461e823ebc8ad0fad45e633d8476a2ef19ac13351758af2126a17ec0c305fa049a8b9c33b080545c619983a4a2df117412c8051004d45b63408476913f22c444f4d539aa617c28b5c68900a211ea421c881108545a645987f2a2cf1cd43ad516586820f6a8b1c54d15851fee0a884028f571eac3fd40c78442031a8acc26f004d1ebe3f786250f5e223a3f4d1590fd1458612d829ea2bf05540e4515d829e0722871c60321c5456e092830aa2b322dc4415157824a4556162830aa2a70f6489351518c3208740928250a29f096c359829ea29b105c22747bd914e1ef28a5c419089d1f1e45087c69137229c44d481b8f5e206a8a4c601228f107c3c75145916620fa8a1c007000219b436f846f1136229c4205141910621ce45b8872a27f1f7c4424807916a201a89ec7ad10ed44ce10d9132a277210c44087f8a273205c45687e0a26718148995137907e22cc449513586460c6451a5133884a08e2898c2c5060d44be35186caa25b19143ab512ba2561db43b78fcea2573f443b8900ca03b3f5c8098773203944a63548756a24f1054224512587b21122891c3d521cd0c3e1fe830ea243097412f8402a23f0b14177511d90661f7e45a87dea23709b420d82e8a233055c12751179066205645a8814a22b118423185f0a2270ed4888c3310699443e2ca85410aa944362a0856aa2170d4488351098666441e162841b0805441620e817f046d440e11c8235083a062a880c42b0852303a87fc331070143f61e88210a1f708740d8824ea1f31a1423e50f78fe243d645887fc90731ebc41c50f387a2026c0da8210a1e3053c01350ef843a0942876c83121d722dc3f450e987a6439e2098448a1cb106c17550e3884208e2870cedf0e263b8211bc21b046d437e10b85f9081608a286ec2190c1610b412146298166084a313c6290b92189a86dc6d9080217c286cc4f10a31) (q (ReplayFast.packedGroup 6 0x4b5a993c04305d94c9633a919b227611c2534ca6913d2066c5085323882a11241fc82eea643011423c531f8c2a160a98ed16904d11fde30c917e8f8f1f1c3fb531b807a19ac35d889322d2466c98cc2d3242d4bb634a92eca61f0e4c987914ea62f186c3cd53158d3e01a417c929aa5e700ec979531386064c46356916085e7053c17991fea61f0a3409281cca07f40fc63e530d8a8e1cec0ac530b879e1122984c2e325f71b4c97d5307886a112a431c03709fa218a936c62310522212431c53b10ca218c8a2919d24d94986031925105f64982982c33306cd4c0e8a2846ea6030b3433041058bca17ac28f4103820a001408152ff8bd217bc28d52fd8dae4bee05f82d0a5eb31f427e92f4a5f34bac95c52f78872113a53bc5990b4a29da8c9c4fb23254bd6966853aa5e7153423652f18fbe437a977c3f3047111ee032847aa5db19a439086bb112243d494252eb91224ad68ce917898fb00dc95a4b998ce211c25bfcb7f1732066463e4b7f833e066c5bf52e9833e12223d2c7a502014b9e382851ca5cb179c31a521985ee4862971c417046d4b8621c824aa5bf10f4125522d86ea48b296ec51f25b7030407552d9866a056296bc7270d954b563519270a5a7096c01352d18c7611ba3d2c7c30f4948ae9158488a59f179c31852cd90562102965c61304994b2603891baa58f0114962c67b08f94b0e6dd85f0a583186412652b389fa11ba936d26d08dd40fe89b92b8a06b4acc81f84b520694afe95c86690076224c8a28470958b16642d98ac4a57b13cc28f51b7a36e45e2942c06125094aee34a8286a57319a435d52b78d56126a8dbd1b70a79484e03082f7050e484c08252b589fa464a959c4a9093e40e2958c06324294a6e81e9178a5231a0423e528f8bca17ac28d527d89e6009a934c0db004d49763cc8450a453184c877521f8c0608d290cc10124260a1a90ad1790d3e0bdc81ec851100a0a1a81bd215207a127c81b52158966129c81a51fb8396073c21e861921dd478e359849aa3771a9424d51a78d3a469a8bbd115252144ae35891e2a20701cc90a501d8436440a45bc695237522d6332927c9167087494d48b18d524a3a456d12b2039229e1029228914b015c942488d8e264972445c05b24612206034921890fb01a4934487b82a247ea437c25522ed08a610b8228847f086411f424584320912132c25504c909ae12a826a84c70954131426984aa09a2115c217045508b610b822c844b085c1124227842e089a236c45508d911ce22a8472848f086412342438432090a120c21904810a2e12b828a8507095c141448988ae1222143c257050d0a1612b82848917115c245483b8972487a411c83b10451fbe41d87ee8fcf20ec3f347db90761f6a433c88d11152186446886e90af2234430482f911a215a3ecc88d0fb11ee641787b88f5322043d4484f9102213a3e7c8810f9d217e452885e90ab229442a4817915a205a414c8b510511e9e45a87a690b722d442d45db916e176a40ec8b7103920ae45388668f7722cc3dd479d91621e722edc87b0bb520a643e85da87db20ac1f647a790520fb2004c7a700111e963d280088f3b1e7400447a98f520022928c06324a148d630191e0a41301a491a43ab88be0eaa14fc25b053d474612c920884cf19bc133517980d247423d1c45d0f45449e21b9126a2db11748b650e388ba45e217ec07505f9226610d90e282b3087c0ac42d184ba0b42119c21b046508d610d82348477086c11d427f84b209fa23cc45d08f1126e22f849a867f097c19f454988c61522126c21d0499094e10e82528497087412546af8d5e22628a7c07d229d45ae22e916aa55f0ff41fc83a4a55b06a401342f3820e009a176c2ed07e60bca955c5e10a3d4aa6342858aa54f1c14396521f8076487a952c117028d4a8e26a845f0af20eaa950c5dd0bc2146a884c68106b920b621d91088fcb1f941f6888d105920164178804a53f0e1c201529d8d521d528ddc25705f21c5c8dd51b9a3721aea454c6cf21b11f4645487d0a537096c14f824aa53317ac2c652978af6170a94ac55125272214434c8b510d1487e22a8669243d459e358839522cd4a468c585f102ae1522947c5770ea911c622a84708513095c144447b84ae1a5423d528d883e100a945c12b011947c603c825b074247c2944c693090d4a1e01681e5011d488608e802690ff095c91048778ace176c43b88ad10fd4a1634a9230a50719a434787170d754a0639a8685248d225e3dc88970d7549fe44b87b8a4fb1c7435d527ba38a0222908c07b242149e628985f09133117c03d85810935148645988988a3b14742f385208f7f22c43df525d85b619b4280925ca4ef1ff419448a38d3e01a412b82f9114546be12b91ae91471b3414386f78dee201441788a2a46719ec919527585b6140406c4827916e209c1f6527383aa170a922c6a5248948c612b92308c5f184431752718e6a1d52937c6770d9e1c8c379526d8c76121a242c457090949ae20f8366a4d30dd491a52678406499602080b4a45b01a491a922d100911f622e847ca4c7121c930c1010f86212a8d7c28706561ff68d787fca4bf10d41d183f108911f2645887c888f70dd4144435d88ba012c23d435386ba0d4c201522fa45e023a049c2570125497636686dea4b70d8c0c452598e761d5a127c24f23ed) (ReplayFast.packedGroup 6 0x534e16b893d299f13f470b493988ba37d433a803708be38141558d11094a533a45fc8bf08be381422e8df5094621bc49c87f901621edc688805d01195336a6694caa9a34cdc43754cd88ba0b6449e94cd1a5213ec69654cd88ba5332a67c05d2731532e22f845d29960b6c49e94cd8a0213fc6f754cb843e086c6948d2b1a4619b415082a3054a349c67d8d31006212f402e871d0d261aec44a87b7011e07540f181871a35532669a8d330cca0fd420082ef043e0fec1108d25060e0be449882d91a4609648b780271a52117c6958069094622da498c21f044224c44978026a98f0b6469154c583360902a61c0d70455530614683d1057909de36482b904b2009c13b8660a97f169453d54bd9472168c51a52e7891a049497354bb8daa17c2a5cc25d04b60c12a5bc5f9279d52d6899804728bd52ce0de81c3004d52c62e38588a95f0d94a3954ad85960c2aa55c6eb0dca1982a54c7450e8e1982a53c43d0c2e07148bf54a58c1232e2a51c6510c8a1d22a50c43d0362092aa4fc61703660932a4ec617036645faa4dc43d0382092aa4cc5f92911525e2fc9489292b44fc31154938bf25224a48d13f0c49523e2f585e70b0d5236122948b8fd2188aa44c411019e08aaa43c60b1729521621c879aa9070a3418454818222125c28e547f85260ea2a3ec097029151ee212878ca8f315042cb8554a85b1814a16545f8c0a517aa3bc28d056951d6056814aa8e71a1c13f54718c0a4412a37c28f05690c361e8829305690c2618683f90611512e20e944aa8db045c382830aa8d70a341d45469877e0ee46205467851a4abc1835465836e0842a31c67d04fd4f961df93e4a8c3180c882545f884a08daa0fc601283d51163009444a8bb05dca2dc54502b1516621b9124a8af10643cb8e50a8ab10643c7545388260f5422654518c020742a27c1b9074d513627980c6a89705fc1195449886e448aa23c67f27134e2437954458f2e1e3a2bbc6510aed510e301918ca8830e4c03c915ca87f1cec9cb543d8c021e5c0e8543b87be0dfaa1cc60303a150de28385d10c3d50d620b844ca8671aa438554318f2a1142409c6870d061e422ecc34d1026206441388610bb21552a17c5a50aa950b6212878ea8570f941a654298e0a045c28f542782b6154aa12c5410b2a15aaa11c5c32843183c31a541f8f26074240dc81b115d507636d8790a81b13cca06541b8532480a373c6ed0dce1982985c4352615506608b8304a82f0f34224541584da0cd41b353fb88464feaa07c0e3281d504e1368366a8231a9c365540f81ba009aa06c10b018d502e13682b4a8130ccc1b55407903621c2a02c2930745500e3018899046e011c06f8177004d207e40f87eca7f718049fd54018c0608da9fbc42127ed4ffe3828306a7fb1f9c43853fb8f264f6a9fcc7930c6d4fde30193b2a7eb169459b53f387b2026c10853f182fe0daa9f7c26d27d64fb63bf82eaa7d709b41b453e9882a4f1a9f3c0e522654f963a18776a7c7125433053e181ca08ca9efc5b923194f7603a80268c5f1144102862ea7b3180c9ec53db8dde1e3a9ecc79903a14f5e30990faa7ab10649e353bb887e4eea9e9c5990c4d4f468c58748a79f059411453cd86de4f2e1fe82eaa7930fe417553c7886e113a9e2c60325c54f0e0cf8380a7830cc441353b5a76a14129dfc40d0bf6035c9dec17104594eee0899228a7730f6422853b782260c2a9dac85f0fc54ece0728238a7631f7c3ea50e7886a0f1c87353afa2720d3a9d6c1910e960e9a9d5cb6101ae2bda7bcc28d060939c630182389ca310d41e7844c9c9b3de4728806900ce3932728cf791ce201947284f7980b2016c02e8f78a75319d49a253a783ee47fa964c4d725914e9602b813101114e8e0f193430fe602429d0c14f03f6011c0c5539f808e063410d82310be143c603990f0a73b04f4048539b8d3e0a1a946c74906664a329ccd345026e46fa9cbc151067d4e5603a9312a72700bc09b91bf26e94e4630b917ea71f04dc048538d8d2a19ac39086baa6074c0c3d9538b8092052a5ccc54f17314e2632b8748a70f06843d0454d805a12ec2a653858686098a9c1c673068e02249c0c7f304d14dfe30b90eea6fb0524077537b8e720cfa91cc047247121de304854110ed4de60258478a6ef133423e53758cd64d129b9c68900a247aa9b8c693096200bc3358896a6df0b4420146d78dae0b429b6c031011d191e32b86470e914dae335868f0e2e4cdc9a2528b8056015c94553698af613348f1536780561a3c09c8715112f225c04645738ae615bc2f8417582ea09a29b2c6750a994d8e33a919b05a647d287cc04f21f14d8601891b4a6bf0b5c194535d8ce64d129adc67b269949e6286927890ff1a6443f53598a7620ac3da5355868a4d5237dc6790d951be637c86410df54d5e33a846ea6ab19cc13452b38cea4aca9a9c697005604e48da47c786660e9a0bac7c702e94d460a7917ea69f02348e28286a69b133c23e534b8e4212a435d534983fe46629a3c7c90fe14d1601a82d723354d0e01d9341868609a299fc06506ea0a2299ec33308760e9a99dc41b223d4ce60d68158a66f45a444986baa66b19ec2c553338bca18c2998c03d0cea15341a1932f908a1eac134532d80d21a7c43f454d8a9a11c2995d2b50fe14ca638686caa07b40f424452d78d42))) (q (ReplayFast.packedGroup 6 0x3704337919b0fea203c6ea83290e261c7c70c481188020fec37b830704ee0fd417788111bab04f409b8d2c90230134110821f22de0bd4014821d1baa389c3898e2b1bea0b6c194880d102214843db888d0112358c0ea81d703c635ec6ef90db8726483a715c7130442087c8b7808d0f661ed48a2880f1c55389e69a8df705b61404139828d05422f1c5e883b51bcd3756110821f22de00146ea8e2701221ecc3da91450f76203c86d8d3524ea37da86dc7131c570ca416d8d290cda534c2374e2780b20174110821f22de08740ea8e271c56072c0e490db072635940f18de0a1b7016471582a121b615ec0f181e91ad138ae38986cd1a3a38ac6bd50db8e261b346938ddf1c570b6c28091429c4f35b40f182a11bcd37560028df51baa38166fb84b71c3137d669484b71a59375638982db065220343dd94d301b137060148e171a46370c09b87130652203440885210f761edc4468db9009e357454f8089000a0364688c4ff1f4d2a7e10f821d03aa078c0eb8db71aea1ea61c981c88def1bdc3d48d8a92b704dc01485ef0bd2178c2f6895b011a4e3c02e805903d24b0c6ba92111b79256e09b8e17005217bc2f485e30bda12744ad808900ba01649618d7523c606e47d384ff1539256e0f181e903ba35746de8d75009e48446dc84a51b75251693f808c8f53256c67f8d110dee369c3668e170e2619bc13387f511361b7c27f880f0ff204dc19482f91b1e534c09b82551c2e09dc014801100260fd420082ef0bde086c2f4804f1ace14648a78dc1161203343d4849d099e4dac70a47a9928a086c58487b717ce478c6ea8a9f02ba02143d44dd583aa06e404480591afd37063598d670bc617a42f785ed21b60fd41fd83ff0e5a0aa433d86c92376378c1b386610686078c3a8944f15313546305948c9a23256c1fa840105de09dc37b8da71c2e00a46918cfb0cde466c3f890f51a223494699c05b10fd344636687131a4619bc014919b0fea226c36f916911261fc43e48d111a620aa4a698d271a460fd41ff804f1a360d9c1a18bce9a231a3c35d849d097a12c42628d291a5634bc027936923c6453c68d8d1d0ab60dcc02c896583ae495a4adcd1f04ee01141fa840105de1bdc6d387130d9a385c4ad866f04ce1fd444d895fa9a61b7a4adc045044208746dc850117760bec05181271a8124e60538d6d117f059c54e46f79b4e09dc1fa840105de1c4c02680430442087c8b7802904e61bdc16d88bf1a0e358c09b89391b960be434c805b06521ff414349398442087c8b782a1054a377c6f981e30d1e241445a927f271d24162618dee917f0b6c10d85010cda22345dd8b05178e227417c884308de11cc0b88d5f19fa0a9425e8d6a8def1c4c36680430442087c8b780291a5233ec37b8d25054a34c425e868f116a34b4449914523251bde17c869900b61bdc143427787ea1004177821f07f6088413b88bf04b209848b7802708be24e448282db299634d46948d2b1a4a5324183871305f234c44b282b10d9233ec252895a920b117c200821b07f634cc7158df51c0a34441838dd505f2257c06b89049a231a5c01b82a3054a34447138137094a0174046871724fe4ae249ccda507ea10041778221043e22fc49d8259004e098413b83fb29960c1c9699214917f09dc1fa840105de087c1fd82211c2e24ec45f830704b6009c22e94d308ba34cca678df4917f385c49d821f04420874498921525a638ac6e082f905f600d46ea8d5104b6049c0138129117e24e471352d3926224ec2f7821f0bd2088427f8e190a320be422f92d31b9d531e22f8522a42b24c410f82211a6634d417c8d2504b6009c22e94d29c2f385ca638d329c2f0b5c16d8dc09aa7354c17d82f71bad354e2f785e90bc617b46a182f91aa509de1fa840105de087c1fd8221299a385c13b830529b209648b7802708be538c6928d191a5234ac03092150946129469882b119f5538e16d94e7126153661fd83f508020bbca668277060a385c10f822129c60b6ca6c8931004e1174a73c93b0a0253966e582f71a8d538e6928d191a460bdc16c8930a9b3385c16d83f508020bbc70b8277299a19342f785e90a3624eca6c94d28f3f117c28d42779c2e0fd420082ef299a145410f822104ee0b6c49d94d309fe11748b78dcf1bfe009c7d3869f00d21934133847d0fe212743cf4277843e088410e8d2d0e3e538c69182d91276534c22e80270cbe193432a865b128611f438282770162049aa71c5151a5634b410f8221043a09648b780271a52534c24f89b9134a1c14364812701621392a70c0b129bf1b2427254dda38a0232a6dc42d088924ee10f8221127624f401354d3a9a613fc27d8d28a9a734b42808dee9c2f0fd420082ef299a087c1108dd51c2e009c12c864d29a637d4a6c8e050d3e34cc12c8dc105ae086c48080350c9a24ec23e80d1093a22ec8da80b11a21536623e84d1099e0ae2a69c3f508020bbc12c8dc11a660b5ca67893a9c2f0fd420082ef299a34cc22e8df51c2e534c6e04e179baa117c702869f08ba37d401b8e171c4e0ac46888137094a46d270bcdd508be3814034869f08ba37d425186691c2e213c2434e178d3e22549a58e16a9ab45145cc54cd843e088412d802708ba117ca668d331bea381401b94d51b820a8c1528d111c4e04dc25e94d78d2646d2a6ac45d1bea) (q (ReplayFast.packedGroup 6 0x1cc43868dd51b0a117c10f822104b245bc013804d24ae37dc6b1868f24b61aec3338df90efe057292dc02b112622548a287b7271e09dc0ea8a2724b5495e22f802b24ae224c44a91450f6e498463e938f04ee07545138d7ea4af4a0c97a8e189c371c346ea8d8508be00ac10f82210d9e1c9435592570f661edc8a288951b920964341916f24c219846fe8c7d25722e643488e1b0e6a3872930c21f044209648b78027009a359c63e8d62a4b7087c1108d751afe45bc63e8d7aa4af00ac9c7928b011a075402c8a2724ad36169ba939326d61fe402b80590f6e4e3c0ea8a271b0a495e28a8d3ca46f37543868d2f1a5a38cc22f91431a4619ac01791670f6e22549c68d2504b648dc35d8d290d1e1a442668d351b2215e495b52378e1a0fd42f19283257234d434686910d9e1c940c78d90a2cf480404681d500b2459a8a1ce3308be087c11082590d0645bc0138d290052013468d9143240209dc0ea9167944e34728a1c7b30f6e451444a8b9925064ae469b8d350d221a543678d391a4a1cd48e44e33843e08846958e330d2601748b78d29006225164a292b8a25700aca6b4e339a4634ac718c05d26e138ae046805d1b3137a62f785e90a31377603488b69b1302e40969260953b018c93147678af2459a35bc15d0d6e1d9c3b68a9c8f5300ac10f821d271e02340ea81e903be016c6db8d750f5236d23b3c15d043e08843b9876d0ece361c8b78d911b1234dc6f48dc527264dac02d80571c5a37646aa83952625364669c8dc727264dac02e80571c5e382c28a8d569b13088410f916f08ba1dfc69d8dc927264dac02d8ddc9b0f37e43bf8dfc8d6f05743b686b7153b34543bf8d168d6f05743b3876d0ee6163c0188d911b0e20f48a290f5233a224c94186b725721c8454e8d891c56017424485a1011d38ae7158e08953b016c143831b01191ade0ae87731b22361c8a288932506210441587670eda119435a86930d6e2a72715c5e90bda382c6e6873522552a760ae8e311b822a746c48515027a0514a5f853c953b163c39284eb1c661abc54e4d9180621d9c3b686690f661edc8a2889508e24a0c2ca8d910d261a546e0845f228638ac63e8d369b231edc44a92831c621ec48ce92b909121c343908d911b8138c6718877f1c59364635586cf08be1edc44a92830f6243d43d991452286016c14382f50e15122602e84889b1334b470c928b0a2a352a54ecd89153a34ea6c3c03108ca20ec8d48d9124ae04dc9c7808d03aa361c02d821b1bb2496c6af4d87a4ae04dc046805d271e077c0ea821f0442096c1508d871aca014c91b4d87843608746c352578436346c69b8363031207540fc808f00b234726c3d44103120d8c6c35255843e086c0268186a46f117c013521583d24806048938f027a34b28a1d2371c3638ae6ee877f1c65377633f87350efe38c46ee8e178d9e47226e0ce0d0efe3822688c21f0436061a54ec1df271d289e10f821d0af6072a4afc27905d1256e10f82210cba480249cc49d08f922fe02e88bd83d2023a44ec21f044249523dec6770ebb1c8c36546f7827613f4513415d82ba369213bc05903ae022212ac3f504360ffc5828beb02e209545e383d706cd095645f8b0482bb0fd420082ef04ee057467f8255008a365416d850104cf028c513813b1b39095601483f507fe33ec0228043008234a470b8d2304aa34c4a6980a705662a74693836707822f1a12ac86f0ff2210c8c98d2c82bb347c37b813705b601fc133827700520fd420082ef0eba1ef427f94d31c2a37fc0288fa704aa4dd43f887f90f6e14540a28d4b00ae05749d247bd826e0b6c03f83f508020bbc3de489b89861454701475d8dee04dc16d807f04ee0fd420082ef0eba1ef60a58a268ebb017409b84ff29a63854028871d26e23e9a37bc26704ee1bdc3ae889c82bb00a410d8a2713e622f427f94d3019a013c3ce815d1acd1d7633793450fea1ef409b82db00521d7406c80052732127433c813705b601fc1fa840105de289c0a2851525ae387c2558e0c8ebb19bc01484ff29a6438c24e84cf273201746ff46f784ce04dc16d827700520fd420082ef043e088437b889b22de013433e8273055e227449c85011bbe372c6b181e300b602243d890f501261d746fd49398d420fd42f18bc70f1e1c9c37d849d1272357c6b18d6100b619b41e09303011124e610d8b0502e22faa44ec5e307ea1e4244dc2db07ea10041778d111f4e1c7c5f887271b912046237883f01191bde4088267026e0b6c03f827707ea100417782a50dee04dc9ca895b0f6a14544158fa71b761c7c27f84ab0a75204615282a91b6d1bde1fa840105de05147d384ff144d1b3644e884308dd099e20086f705ea09dc01483f505de204413389391bea0b64337919b0fea226c3668d13008a37da366cdf50cde0b6436687130dbe370402294d292730fd420082ef05ea099c49c895f1b8333ec09d8d0a92bf010c6c549398cda00a410d82d923361fd43fc889b1086257c69a8d130a020104582893908e5257e33684650d9a1c4c4af426780523704389826719f601140218d291c2e348c33683292336389e8b4880c84cf1c4c16d8329101a14848b4888d04ce37d66fa8051008a34026facd07008636e26e0cd351a260b6c0228df70a02028c513481188020fec37b830705ea09dc01488111c2e) (ReplayFast.packedGroup 6 0x36fc12c916f09ca37cc59a8be1134a009c02682791ad631440b28171011620fc2364a9b80ba12ac01587a895330174255802b043e088427e8df322de36fc3d4d24927311ade10a86b71b451dae25b92568d6f1adc0ae840107ea19dc3b586cf0e460a9492d476b8d6e0aa40ae86770d6e1acc3d4849d1bea1dac3d48d171bfa12dc70f4a21944237c425b8e10944312ec2608dee8f531dac110821f08be1adc12d802702ba1ea42698a2115321ca469d8deb1c4a07a490087b32256451470f8dfd1b9213f402692f31add2a665108dd50f52134c3b586b7153234ec6f58a9b012207a46cf4a9b8f6645a46fe93a9054a372254cca210f52134c3b58221043e117c35b825b004e00a40ae8a991a4e34a469792150f6645148d4877f1a6d2a6651087a909a61dac35b8a991bde378c70892150f6645a49d482a51f4d2a6651087a909a61dac110821f08be1adc12d80270052057454c8ddf153648043d99169054a36e49aa877f1bf12a6620083f509fa2a647118719054a0ba46de82d717e12a6627e802915321c646f392150f66451495992f31b8601346b64a9982ba10041fa82a505d22fc416b877f1b6e1dc46e24a218f52134c0ae8d051a1a345c3b8877f1a291ea63b5815d0f5233ec6858d131a0e1c6427e931319851ea635b82a50ed610041fa82e90f52484468f8a2115320b5c5f44a9b9bbe07a46f84a999b6e07a46de4a21a4021ecc8b48d952752362a3d4cbe91a3e0b5c6ea8fa71b8636dc6ba8db90e32077427e935924011dae0ae8221043e117c35b825b004e17bc20083f5043617a41ff916f099e013c174851f19fa3754510935f05520d9c3b586af041e4dc454d82d71f4e36f43d48dc31aba1ed438c8a9f10562a2406b853a8ed70fd41ff836723c617a42f685871532453c0dc937115360b5c6de8db70ed6371a54dc21b16062f1454d81651ac335a40f48d60a6e30fd41ff83671a46346c69381e306862aba9afc4cf05521acc99491611533045c5364a2182ba1adc1fa84010442087c8b782e919fa375426791e30ab6117c12d8027009e00a45108d2d1a3613046979175242234e468e8059029a075c13b87b10f92069c15483791a4d28862f485ef099e147c8f18221043e117c12d8027009e45bc01483f507fe28847d38d6705ae4dc470881e526be0aa41b38de30686287c54c81170372453a9b8d21126bf35fc13b87b322d24e141548de29443133c8f18221043e117c12d8027009e45bc1fa83ff098228848a782a906ce4ca46de8d691bca0b5c0f18343153206e4107532987f60ffc8ba9211074d28862678221043e117c12d8027009e45bc33b86b3022e4d7c6e182d7265228829afc4cf0442087c22f825b004e013c8b786770d661c6451082d71b9237d639486ca944328b439483f507f60ffc154828d06ce112c5108a1f14460ec46f54cfd8442087c22f825b004e013c8b7846519f6342c6898df50e320b5c67e83f507fe0aa4682836706862f34989c7291a2d496e17486f299f302348e2887e8d6f117c67c85ef080217a41fd8221043a496c18386b70a3d49ee6f78db90e324d7a93acdcf096e372a931c05b24f621fa92dc15d0cee100410f83f504421b3c39186f305d209648ac5257a75244ec9594cf9842a087c1108d311a1e38546e98cf91be645bc15c4cf9a4ae38a402d8137005613f425b808d0f661ec48a290f508de18ec4458cf8a4af016c09b802b043e088438c82f910fe2004401880f0f6e0ca404682d7096e36fc8b78df2a323087c10d804d06be08140c24d899a4a375c6e68d891a85298601580311a5128fe51f916714460c54530516786220c645164a3f943a28fc18f8a32a2871a5c8da512b8f6645a49d48dfc9c6719dc379864f0d95386e8c880d89b2343dc43f4d85805e00ac6914cf98a2a353a53fc04d295d241624e8905094a46547014905893a46546f9421582ba085424e916d10ef21dc25e890490ef342c25a8d068d6f052c09344f59c464a0c6f842159c3633fc35b815d042a37546c28cf91a5e34b43908e3322861204691866b005e459c3d987b50f6e451441588950d761a3c3488d351b2215e495b84cd0a2a34a429e853b028a11c42fa84f510ee29fa6c2ccff1b0a44ac93a87211b3944ae110821f1b0a057434182591c36117c013912b0d9e09bc379512b8442087c6c2916f19fe375470d86b70d6a44ac39092571be213ac27e8cc2a4af1adc67f8dd51b0a44ac3908221043e096422f8027009a45bc1308e1b02ba495c6b18df724b61a3c35d86671bf21a0c139826f271148de5138d7aa257088410f916f1c2238646f7871724ad361667f8dd50d6e44ac9898d8b1b0a498a70dccff0d6e05743868dd5246e00ac70d927529ae4c4e35a85ef0bd2178c2f692c327264dac02d805700b2381c6e68d491afa4c4c981c393057d4b4e6f68e311b7149d60158dd50d6a087c110916f09ca49d4a6b8deca4eb00ac93a8dff0d2601744a2527584b2087c10d822118fa13f481f8845134a2cd434987b9004e09cc9c7804d18a205946b24e1b99fe057435b92370d6a087c10d822108be386c70892631b7a09648b780271be213ac0268c7d09fa35a44228b351982059c3dc938ea4c74e4c9b580571c4614546a64e1b82ba1adc67f92371b0a386c6c5526181961e7270dc6b502ba33fc35b92371c36)))) (q (q (ReplayFast.packedGroup 6 0x192c326802682bb018490c40d981b21adc37a815d055638520aec0d90d6e096c5f086f51bde19a4696815d0f761b3c200821f07ea088415382a305d21ea47d3934522d2224c133802708be192c6ff86f309461a4c38692b884cf3e9c6f183f504360ffc02080a31ace0d9c133834315fa034450f46f581b21adc12d8be10802087c1fa821b07fe088468f813b05560a9c15182e9120a117c0138041014602ac0538367178a287425a86f51ac627cc4f08165143d28766f98dbf05ae1bda482c9051be636fc70184fd006e0b5c33a919b093e268e89d846e920b17bc2f485e30bda1c8448289a318fa40fc42286930f564dd496149a39bda36e434993750cd64cda482c4a9096a37b23cfc79f004d1eee06c86b704b62f8410f821b0f760a9c1518a1d120a348c6988d351a52349c01e866b096a4a0c449916904d246241a08d1b00820632482c0d90d6e096c5f087bb054e0a8c50e83f508020ba42f785e90a3204ec151825b17c217bc10f821b0bd2088410e845f004e028c0558bc50a3e049c17a89a30dee12d44824a1d9a5a37bc70c8e151bc63e9c9b584b9094638446ff92a30ed238724d1cdf31b7237dc93d8e2726e924c622f8518920b0b5c6df47bb81b20aac35b47a99a5a0b5c7d346f5920a34a2002c4fd00091ade06c840107ea0fec110821d0f520ba435b8cfd0dea0c1c09381290f762a6c68f47bb943a24c237ac6b702ba03646ce87a907ea100417486f513461eea67ec6b70dea0fd420087a905d2367406c815d19fa268c67d4cfd8f7633ee6c782f91b4d1eee2f785e90bc617b428a8d2b2586380c16b93750e421fe44218c7d1bda38345f0872512851ade1fa84010f520ba46ce80d902ba1eec35b8d5324de2a6416b8c5126ea1fe44218cfb18fa539267dc13b0d0201145f088bb016211f2628cd4f05ee374a54ccdb505ee350235bc7bb07f6100418283f50f520ba410d86b7125e240c06b895c8d6f36743dd813b07f6100418286f507ea1ea417480d902ba087c1108be115321adc0138c51143a0b5c6dc84b51b7d28760518a1c98a317bc2f4893697c3087c110845d008a009a54ccd9d0f7604ec20086f507ea1ea417480d9043e086c11086b717c2009a49bd26f0a3d1eee20086f507ea1ea41748d9d01b205742f7821f0bd208846958d251a32117c28f8937004e011469487bb24de4bb469849379b3a0fec20083051a4a346409a82f7028e23023ddcd2924de12d469846f58dea12041fa84010f520ba46ce80d902ba1eec6f489a3153224dc254849f1be524de09d821b126e2f8605580a3178b29944fd80d7144924de09d821f044224dc0134a998276087c1108045004e2a6449bc9371b160b5c05888ba926f24dc54dc2d71b152a6624e9290934705741fa84010f520ba493747bb8f76349249dd2eb27191eee10f82210f7634a4340804508fa009c24e865b262a1bcc69a87251a751eee34f849f262a34d49378d310e424be237ac3f508021ea41748d9d02ba117432586590de61c3437a8d291a4a127c34f93151a6a49bc97c8d308deb1eec32c83f508021ea4174815d0c961bcc6ce80d907f64ffc37a490585ae36e237ac6590c961bcc22e84810bde17a4110821d024e14643928dfd09fa127c37a47bb8bde12048e747a99b3a088410f825901b2010c01386b71a3e088410f82590086009c8b78d95027613f424f88cf0deb02c44d246b788be3662236c2590086009a12ac40107f6088410e81270a2a0c1a10ac4811bd1036606c8d0b0d6e37fc02e86f51baa34b410a846d0bde17a428c82552482373c15287a91f4d095635b821508da057424e848681b3057410a86b708da19dc2f78401043e0fd42f4822101b209546ea86f50a321c8c93782e922de241415287bb09fa37b49208dca8f7734ac9208d248deb087c1108d8522de298212ac0d9042a1adc236815d0bde100410f83f50bd2088467d84fd1a0e45bc17489a281b3057410a86b708da087c110825519f6342437a8d0122de341c01b849f1a2e1dfc68a867108de20f48ce9179054a340a002c49f006e14ec4318865000a1eec06c476b87ae0ad237ac6b70bde17a428c83f508020984174815d042a1adc937846c890f19dc37a425582ba085435b846d0cee095424e84ab090e381c37ac7232329121e2f785e90de909566ea82150d6e11b412a8d2b00ba087c11084871a4645bc5308d29011a1ecc8a2924908dd121e02e815d08020fd4130802f05d202343da882b178a49bc69a4255842a1adc236815d08020fd4015848704c21dac17482551bda49bc9a98df684ab2a6424383f5080209841748dd50d6e24ec02782551aca00ac02e87a8890f085435b846d02ba17bc20083f50bd2178c2f6848705d24b0c9a98a9a890f00ac6ea815d042a1adc236821f044245bc2438ded054a373402d808d0f66451423786711b81121e0158dd500ba46cc02e8221043e45bc0158dd5042a1adc236808d0f6645141529179090e4b446e54bc58e3214ea54cc15d042a1adc54c846c953749bc6e14a9985a617bc2f489a3a4de1462236c21f043608846988d0f1c2a380c0158dd50956115c02e8a9915360b5c6df825922de13946f98b35134626940658027009a35ac2368b038f660232236d1450f4205842364a9b9a62343c70a8e031baa2a6402e84ab0056087c10d82211536) (q (ReplayFast.packedGroup 6 0x12410d83a1112645a407782d310de3e9a3b3c51509eb04c46a543959a22117c5f080fd008e01243348a9f065601fc10d83950f6645a41d085151f4e21bc169937c872b117c5f08047009219a454f808d072a14541d0d2831c310e5602b8d4a8657344407e8d231136002c0258047009234e409e87210742145469d8669153e4a0c95c8dc31ada1a449d18e2f1bce0e548f982f509ea2104422880f0f721eac195809104d2110c0ea916489eb4a0c5cc883b1c5a1d9c27a4a9f801608744498895228a45a43db8471011a024402c81d5153e356486d8a271ac12a7e6a48a9e9a7708746dc8d630cd637dc34786bb112622548b487b72312024413b8ddf03aa436c6bd43a18e42012c09e8049008e117c6d283a11b72358c6a3866b00ae02343d987b722d2225413486bb068e1a443478df91bf634ec6fb43a18e4204f4024804708be01fc6d2821b0742052407782d31a9e1ecc3db9169112a21bc94192b91aba1a445cc8d409a9f023402b8d3e8743087442291450f72224c04680912572015c02c81d50d2234f46ab83a1241d35260b582689a83370c6e38dc51a771b3c39a867f239134e609e80fd1136011c0058d231a2234e4046809100b601640ea8d5f1aee289c0f28dd09a7303f444d8049008e012c0088d231a221edc44a8d391a761edc44a87b3228a117c6d28dcb1a12357c39086cf0d562e6495c8dd90d2219fc6ed87350cc134ee3db8895271934e66dc8db50cd21c8434a86ba9137344422f8be11a4603f410d822101e247741698129113621bc3fc87b7011a34c602d8d8e913747740948da50442086c07882e705a6117c5f08db50e42016c3d4808d1b861ec487a88a51135348e688845f01fa01fc6d28029006200bc0168be108fe348a44dc5151135348e6dc8d630d060b9c13f835f0579344607e8da51bd234440148031005e086c11080f105ce11fc6dc4d11843608846888d23025203aa691cd2329ae37fa691cd11027a348c3d98e2a9a4704f46d285ef043617a42f185ed044245a407882d305ce21bca6b92c29a2336943678d231a2134b609e87211c61348e024800b05a6038c691916910de362a691cd2310924a246cc4d238442087402e805b00ae37346a48303024d344602480470096086c10e80ef025234443d9808d0122017402d805903aa37b46b28dbb1b9a35f433493a321b63782688cda522d234446b192d31b721c3433582690de60d1c33f8df89a2345a48a28da50cd211c4a6b8d651b762e641348e09068205ac33f80910e921bcc3db87350e1a22547058691257133e616980f09137086c1108d410f9b0b9c07840fd81b203f469180750f9a34ec44d8d251b9a375c9a98dce9137036469180750f9a03f469d889b00e6015437a869519f22984015802d1a56347469c8d351a3637748e386671a4e4a0469b4cf981b2015437a808d0f6243d495d82f90d2a1bd48da8e069137036402a86f51a62374c714802b19f11f3606c8d2300ea03f437a889b0f9a380c6988dd311a700ac92047cd81fa348c44d80d900aa002c37a87cd10061edc0468091005600b40ea8d111a351f3607e8d231a9e226c4698da50d9e036403980750032006c37a83f50bc61f3434991b5005634e43548d55031d1f3607e8d231a9e226c4698da501b201cc03a8dcd1afa1f3470586a91aaa3832469c0d900e601d402a82f5021e234c7018dcd1ad64aea469c0d900aa1bd422b88d31a62374c015869f269d234e06c80550dea01fc10d8d2d1ad64aec6928d7727261c840158db511a6280c535808d057a13a43d887b52322203c6af8329029a49826b5c0d900aa1bd440187b71ad60232696cd2d1b9e00aca6e92ba9137226c70a84b11bfd34e66988d1d1a4a34e425888809a9f353c6b5c02b1a3d353e37a80d901fa348c03a8da50e4a38346b58d4f2482374a6b5c69309621bd48da4d698cd211ba6aac6cf0e4a1c2a69dcd3b0962353e2558e149a77380c2618dfe9a5335049288dc29a474bfc07ec0d900fe01f407e82b89a13374c6eb92831b9503f603f80d900fa0af403b807b00aa002c37a8d0901fa353c2618d4a81fb127403f8da501fa4a4443b40fd9a62360c6e98c511c2a00ac05c84c101fa38843d8919104ee35aa684c07700f601f402a8d231a62360c6a78dd318a23422691c05500fa01ec03b8d050bde17a4694851e9a0b352c6bf8d2d1b9e348c01580b905ee3412694c0191b4a1b3c341801b0d56198403b807b00fa01543908d291a8634f468c8695005602343d887b721ea22543e686bb1aae199c39a8d549a5301f469187b121ea4a146c74d23a516347a68bcdcf05ee352a68ac13f01b1344e005803f01b1099e10f822104cd343e10f82210cb2196c0134d0d8bde17a48cb80d89a1720fc94341758ce60d1c0ba4d0980564a2c05c8d0581fa1ec2681c2f703ba0dd49d291c50505340687b919a99fb10041fa821b044203ac077804905d52f8610f822104b601f4013446d8cea00f412bd1bf2335068610f822108d903f612b87bf21ea0a1c14180fd0c8606843ce4a9b85ee28da44dc4ab1135251643b89451bdd287670c887f1b9d27ce87684448b3f167c0cd8d8093c317bc2f4851e93474dd4482ce27065122d693f88b48f7712ac9a947a985f249dc43f46f581b2347c09681371a7e01ac67f46b7807a19d44d193a884cf) (ReplayFast.packedGroup 6 0x1ac29140559b4a03f402a849d090e37a407e8da50bde17a404180d900ee24dc28f408380aa12746d2910908be020c5f08401043e0fec110821500ee145493a8e05004e0c1c17c8968842b015424e8da501fa1a9433b875d13c1015602a82151b3101563b3808301fa369422f8be124a6015427a8255025234c46ca845f17c2088410f802704b21dc4018808d0f6243d443f851511951dc63e68dca89eb117c0418be109ea016c02b8d4289eb0fec22f808317c2100418284f50442087c02a802704b2256c3b380fd1b4a494c3b8872310ee351c6e58db905ee00bc4ab808d091a1ec487a929d24621a746fd48778106117c5f080fd1b4a09643e68031011a1ec487a86a50cee086c11080f105a61b2c236848d15320a1c141869d06e61d6c6e347cd8436088443b8db480ab1d9c07e8da524a6117c0418be10436088402a8077126e1f343b849378d4a19dc39184910d951dc627a88cb0ee237bc50e803129b9232e10d82211b8637dc43bccf908d91dc610d82210e3233e43d48db508da372a3b3cda501fa17bc2f480d90ece01dc3b891cb126d1d9e10a80d90dea01546d280fd1a5600ac04687b121ea4bfc03a8dcd10fe1d9c70347718106085406c86f50ee2015400d8da501fa19dc03f840107f62f8403d8077269a0c140a28a61011a1ecc15788771a4a347468c8d031a4d21de1ff83fb0746087443b8dcb1aee350c22a84fd0172232c509938714a521de51088771af6277469e4a219bbe35144eec4fd153521de1fd83ff075e0dd468183a31a8e13f4529477180aa006c6ff8be100f601dc6824215810603f410f821b042a00ac016887714c2361468d9233055e34bc693818d06ca1dc469b48779b4a03f40418215005e00c433b887723d636e243bcda50106086c11087cc842b21dc10a44f5827a13d243bc08310ee369407e87230d4247746d286cf090217bc2f4870b022e146a4a2c01b23a521de2408da501fa036443b87678d9e1c8c350876690ef017437a808d0f62467487a80fd10ee25148da863b0d2e34d49cc82a51a5125162408d891aa64e6a43bc05d0dea02343d890f501b201d46d3887f1b1d1d9e2f785e90ece1c2a3e4c46f2276466a3b3c1230a35020e0418de901fa1d9c35380831b4a17bc2f487c90606146a3b3c7670106002c06c80490096369407e840104360fec6e58db51b9a01742528de90d421f246e78305022e04f423682d301dd1d9e02d80830052369407e87671bd21a843e482f510ee22947058dff0d3a04f49a748a58d3e4a6a43bcda5010603f43b38de90d42004433b80130d9e198400580d9008e012c014873510ee04f46ce487780b6023492087b31bda3594a6a8e088ecf002c06c804b0ece129425b8dfe8ecf37b42558dee8107002c06c804b01fa369420083fb0d4a020c140876722ea484426987bd060e21dc6ce84b71b2921de1ff83fb05020eb467d8dab1ae20df4607476780b61a940248047009600a4008800b0026369433b8a210ece21dc6ae8d67027a023423687b105a643d443f926f1ad921de0258a2100b601240148da510ee1ecc3d8914521ea21fc452813d128a15346de8e2308da0b4c93749458092369431d8675050e370c17a87c8914b3e9c9b28e1090ef0234943813d1c211f2636787ab8e461c2a3b3ca2100b636946b18db91bde37c43b3813d250e498c9c187b11bee37e487a86cf0cc21cd46fd869d111614546a3432b83ca458a041cd8f010603f400580d90092011c0258da506561f2409e82a90f551f266d280fd0016036402380490106363c195804b00521f2415488a503ca02443d9914522d221dc6ef93651b6d21de00580d9009601240148da510ee36e45cc8dc50efe372243bcda510ee4d546c348a59be236f46f2889b8cea4e8a43bc6752685210642089e502ce27da420c17102d627723e4c00b01b2011c6ad47ab9bde359c7d38de326623842195c6a5001617bc1fa85e907fe45d490884d30f7a0aa428f83672652453c08b8a6d027a359c7d38e1d1afe378c1a183791881020e07e800b01b20124023804b0656020c93a80fd001603640248047009600a425b8a211ace3e9c90882a90cea35fc6f182770fe64d0a041c4b71b9e359c0418087096e12748dd855b14423e9c8ba92110cea38746bf814d0552378c9a183790fe21f240d3432b80160364023804b1ac6372c3b3832b027a37ba3b3c1e50ece37c2195c00b01b2012c0238d6301fa12740148a212376156c8ba92111bf635ec02c8277029a1ec43e481a705520de46ef40fd80fe369407e832b093a442443b8da28ecf07540eb923688cb0964024802686570cac6d143a18d020e5602591ea865703f46d2821b04420cac1ca8029005e03c41738fa6872b0cac68880fd072a0e8444d845f08c90e8607e8d1106560e5422f83a108cb2f840258dee87433444195839508ca087c11083a122de3e9c70c8dcf0cd61d9a1d0cdcb0742016c6a38131011a354c420446580aa01f43d54395865634441ca846500aa1eae03b87ab1b9d11961ca832b1a22119444dcdcf00b614543d5cd4b026253744524465872a19a4232832b1a220e846a987ab00ae2104422c131011921063d887b721ea225495d8d088f57350c70c876780b622da1d0c07f04aa3864094868f0e2e373c02d8944872b0cac68880fd072a1d9c094845f17c2))) (q (ReplayFast.packedGroup 6 0x39c174510d8b2e44328ebd1db05d5474e88d83fd06cd47469478584a39f10ec162841b04da0f2414682eb22621c8c15b51cb88520edc22251c7866a053c1b351bf80d2122a8adc70522b51b8e1fb83350dc30e44877463d8dc618f437051b98f363f6a8d9c6ef12b517be2f786d89adb106c6b68366a35309b4176519783520e428cac52f19b546463c894a922f70b346ed516f9bae16126b7d4711add459e2dd9165891a138a8b1c04b01d1452e3c09115295144ee88a818ea25709cc1b3510b8efe0daa6b7cd6f207f0c8c67b4e298bfa37026b7ce29207e35bc86dc31d180535be41680550db635ba81fce2f1ef330ec1888c029c5332642148b5308160ee422288330fbe38a4717c6ef1add38b60c083669c57102c4764e29980633e46764e25840245fa711c48d0a3938860db84930b11255e1fb83fd12ad387e3f5823e9c3b097c6ec4e198366227270ac6db2675384616484029c1b06bc956439182420e42705c4330489382609192209c0f087c19a91069c0b16ec1084119823e0462701c27903020db2700c2b700de0afa6c3c0f70866361a6ffc5e71afd37f613c91de9bf72adc7ed4df982f6060c0134d658d92359255bc3c307722ada6fbc7410eed37d60d8889c9be710b41e189f3147536263648d889be310ac2168b6e9bdf52cc8bf4ded8d9e0baa61cc317064630e26f5c19f03dd343e356825b10ee1984164840305e2011c6874de987fa0fcc2008dd49bcf0ff41f98368823304640134de588c2531a6f1c3370e7d37860f78ddf8fb220da6edc4f10db1376619a80269baf17ac28c4dd5a2424c042014dd3885a10a45c14dd1862e0c745de4dcf809248126e3c42b1b8d373611c8237008e47d26e5c26d057137268c391f72235371e2148c149b8b02f488d4dc3866e100a6e0cb4711da33526dfc6490c8a1d6a6dec33706dd36ee6b6836e9b73100c89082c90cc124c623089309b33106c6cc4db793e6460a6dac01d039d369e162841b00aa442c17442d181860b426d1c27905d936661758d9586a2100a6c7c41b062e0c8c61c826d1ab9362e1e18fda9b130a3405982bc9b0f18341224d85885a09126c1c43d08053606136895b06cd35fe16486d89afb0f0c2224d7b834a35de30682429aeb106c13693cc84eb09d415f4d6f862e0c7461d8c0304da0b148724d6d87fa0bc26b5c6fd0e0219826b3c41d046d35960598d6384da0afa6b0c6150a3d357e20d827b1abb0b1417546ff8dfe1c0c3304d5980724e0a6abc4c326cd218e24f8862870b128c1c2432b89760caa681c05b1a0522f602d88bc917f12bc45f4d558bea50ba6a9c6932695353e25a903e9a9b12d49764d4b8d0a11da4eec60913b9351e18b9166861b026c1864d458c1a531213bc02d04ed350e20e93f09a83103c9e74d3f88364faa69ec039270934ee01e9324958b16bc5624d3980c248c2689c4111a2534de01e93569a6b1aa46aa4d3180d24e6a513c07b144d2e6601d8b989a5f01b49d34d2b88424eca694c04f26ed349e03d936898a310e4914489d8c3231423e4c68311390d661ac87c88ebb1a143ae4d2588325112691c60528f5347603e91e29a3701448e84d198872527268bc291226134562fb852b0c49344e2ff94c29a2317fc222911d298534362fc840f0b66188c89f94b69a1345ac88482e89a0b08e4a5a80ec99f70a349014cf98bfa5222476c5ff11d9314621f812504a53106210940292af0cd44ab4c0f81ca512a5f0c19921b92a7e30485f90c452a6e0e292de953345ec1214a6987f229861f782ea947718340cd8242828704540a14a358b36189a510c7952295287630c89e1822a43ba4eec5912219260621d8f7892b70ff41f8826d05d5255e183830b017a4f7249bc41b27960da2491c7af048923b6068822a9197169464f48a58bee189244ec04905ce09fa43bc67f1c2d0e1601886690d260e1404787b30f6245148ce84710b2a12221c2c693006219a42d685a1245611c21c1c38507ca0e0a14fc29f22fd1f36023822f23ae48e23e4c15126f51e7e02d92ba8ebb013c8f5459f80da053c0fb81ce88cb087c110846489eb15e43ac4083a3720a1a02ac055010633fa0d0c3d90569020e04181a100d634520d0cda5034213d42cf807125fd167e24e8d130bde087c2f485e30442036488486310b3e117c5f080270a3e36746ca83fb08020c1425a84b31c4235346e8872305ee258429889628b3f36546cf84a11b3113d60418d130bde087c2f48221012e02c43cf8d3f07f6096ca5c895705ee363a041cd130106121e8ee80d88107027c0d084f501b21bd41fd806f080201ac1828487010601c42f485ed00da161410e8c510b3e1d7404d8a688ebb35dc17b8d3c8b3f345c25484bf1c01121e03885e90bda01b42c2821d146a28ec504809b0b3e278a041c4f501b236942438071010513d668991dc84ab19d43ae42158cea00f427a41a184aa0854689807101b2477410a825500e2135422f8d1317c2088410f8027034203646d29109113a126c2bd92a307fe0fec1d687c90bde17a409f851f090e368a3e4cd130d6a1dc46ca8d9d043a02b425a8923130223b40cc8d708ee302d410382b684ab08546898d0d04aa47723b3c06911491d7601e87c884ab17bc2f4825489eb2e641a3932e84ab04fc28d421580aa33fa07ec03d0cea466a041c5ef0bd2) (q (ReplayFast.packedGroup 6 0x205c1f654efa9de2602183c30707a253be1fe8cfaa9db1c14a4153dda7ba1f82a39c3bf08891b5e19c8cfa85ff0bfc36b4819808651ca3ecc7d9103153ae14c8304872f0e5c18254e98672100a1a5c2610695539e20785fd02e208a2a72c429088935ee2188d7aa9c70b0417754dd8fbe08a2a6cc7e1102e0d2240fc1a50c1a0e0440f8242a9af10dc22554d5a2720d32a69c049008e0d9a675c74d19e51fde67587f7299f436c65e4ceb87a633aaa66c43714411b463688522a997002c0c354c9883e004ca54836b009a0da2a63c041056938b600a800b01d9331e1398e2c95af1af424784e4958f2b1c2da85ad198d2b1e56b85a9158d46669079198956f531c55b8c78a98f32f41db8ae4a98b457411b4ceb99d6530e20991d4a97f370c33054af81da08eaa3dc48d23a318548e852f9824a4be2411c823115d513e165944ca88b0a4418454418e0e1c243304e1f8f4e387aa17cd6f061150160e081bb004d500e023804906d94b362f084f31a092b465688d228daf030c36b4539a59a14e2672c5ad19c94ffe3648730a7e31f7ca4453c38e9a4f0a9f5c5450be144ae20e818322551b8630c91150dc14f8e3f693dd8fae07ba9e7c74102b651e29e5c51f0a3a13c49f149b5936626d401353b38b823da29d8c3670d0e0daa371c6190dc54e1642d88690a0a175c2a85215887a48526c1c3331b0537466e8938518394e9e0f7939b82b6517a968c60d0b2e4b429c2c31706262f6a9b8c1c525754d9603981c884a7185c129456b8bae15aa902d1f7001648129abc5fd26ad34de27d8d36a6af059c2d68558a65f10e487751d780fe07b2717c42f1931380630c90fa99d733ac6fdc3131875363e3a685410b2a06942b54d6f8d621d5a675c7f71805265e21c91228fef265c3fb8d2326ae106c3028791192f1bbc3cd4bb381be380401347f7932e2b4420d826d0fee35743bf8997043620b49ab8cbd1ade37ea3fbc7f718724dc23fbce2f132e1fdc568c36328bd1fde37787f6932f2d4c9c289970db60154416841b058a09b417493710dde363c9b28ad10fc21f5c8eb83af06462b8c6758c97265e16b40f7819922a22eca8ebc26d1a7e0db419a91d6a70b4dc44cb86ef1871475e0238186a20f09b46bac41b1aea4e6c8d44d8fa6ae265c3778d8f165e0c8c5a84d8fa3ae265c36d8055105a1dfc377874126ae4d946c78ab71fb60d5488384272761475e4cb877f0dde475c59f8b510a5e402a8ebc9970dde1b6c3a0936526ae30e46c7cabf19624e146558cbb0b5a17f498980d10a5e1f8c3f0885f10d6141c2eb8554932f106c1368d5d1b1d1fde9ab8995132e106c1368d5d05d60fe416487f723ae0a54a544d8fa74e363c1e48dc7075e4d945a993b188162b449d1d11d0889363e9d381292746363a9d3c12926ae4d94136841b157e2cbc6589385195630742d685fd26261f843eb831b197646a49d182eb23ca0ebc1e483f9001607bc63c81910332093c5c853a384da106c8d991a906ce4e6e02391e4a7331d349c7c5411533183454c538d81a23afa9c2cabf270a2cba9bed3b103e938a62fe937c95a3102c7148ad0a71347dc00591dea70f1814a2f83630f214e160b38cb09b8306bc9604ad18816370411488ed02ce2b429c1c5fd08164df60b38228a6ef396409e8fcca6e34d5c65e5369836a506a9b3c3fd06ae0baa9b2d3571ade32f29afc41b06ca0b9c11d535788360f4c9ab8448a6b325148b0535787a6106c1fb83f927de11429a9c41b1b320bac2f183610f214a6e20d835125354d3e0b39478a69b47ac9b9804b05d14d2e20d827923b94d0e20d827924614cee0098025030d4cde21c844ca65f2d440b38ceaa6531ab4385532588361d1c378878aa627034411353118bce4c0606f80c6a5f31c1418452f387224b02976c48f0a394b7e37392d39bb61982968c54115314b0e72f81311de94aee19983a2a567021c2da81f2a55b171c233909aa5370b84201528b81d60ba2940d17f00e643ba93dc41b0306039c119424f843a093c12552778722092a93ac06d039148de35f8660a3e7461c8fb82eea3a712346e4c6150a3137161fe82e88fef09b48eb841b089230743fb82bf0d4e458403a807904962e4407b8ca39c7604f477a47f78836112463c826d23ae30744ca8997025201bc6518abf0fee2e446e480f703323bac8e381c88fef1fdc8cb826d0836471c91b86171b8a43ba8cbc26d0836010401f91d29b8b52cc8ed8dc49947475c03791f30556453c20d844918f2307409480a70166328c8cb8b911b9203dc7798eff1df23bbc1bc84ad1dd607fc77b51d7883611244ca899704da0ad415b91d718f20ccc1d283a31a7e0d9c35191c700da1cd433c8041004e19841108e10a3af106c2248c1d04da0adc15a812923ae2afc1dd8fb506360bdc17c8cbb1dde3f5439186c900d646a4930c03f0169475e20d8449183a09b415b82b5132e04a4053809b232e2e446e480f71dda3bbc18d82f906ea32ec77d8eeb0e46471c8eb5197932a265c8cb516f8c2a45ba92dc00d024d495e2a485f0a4a74ff4a3c5251903a1f728cbc61922fe465c8775249883609e40c18366a4731524a5d523780da073a918c03f05d148ae13d8936a4430afc15b91f380de47ca90cc06f262148560e09404a4030b148ad51e3887e441a6afc6ed1abd456e21f915aa3bb) (ReplayFast.packedGroup 6 0x9646fc55db843618142f855d9832256daaebc4332b6d575612c825b057522e646283c311710a7e35891f1053d571612c95c480a709cc0294bc581de39847ff8ec1201a56b42618bc49183574c46083111175574e18e8317125d5746a6980f0a6730cd499c548b8c16522c12055cfa9a603aaae6c131026a397aae5c76f1f991eee7e58e591faa1eec75c4db9801a002c0934c9d8a5a3272606c41b1b712a3660685b10b462a32606c5b315112d9e7308fe11f7a3ffc8088c0d096e0be45b355b1a01a56c43479010ab9321a42a855c79ffe3ef48068ef71a9a3f824d3c5af0b4a269a9fac5af27e94766ab2876b01e12dfe56281cd1fe23f848068f69202a39842518b7f23b1571612d82b4ab8748740a583a109c957063ef8d12ab3f1b24acf84eb09d2453c9b983c9057d56fe85190b909623a529e6c41b279956f619a836ea6c33ffc7f88fe11cc212dc9b055bb80820dba1cac14b072a138aacad0111f7a4c547f848639ffe3f847de8ff11d8201a44314e35ab2a403c16c8fa88273106c8d4826d1aba4e22095c139025e04ac75f4ad58b662b52095c12b1cbd04be09781331c6938ee3f4824282733bd475781391c7556e607791852b421bdaadbc60b2916090aadac0d3019e2bba56ac59915a9365650980d713e10d6e1ad8d94ab6706040bc83909b77106c025804f1b7556c68068fe11d82353c7ff55afa0023f343b79006ab5b56b475f81371cbd56b609d813d1c6956ae1eb82a70b8213aaad4c3fd07e60dba657c5990b4a32baad3c49b0ca21522ad2c179030238222bfc57f24f1568e0d985bb0b091bde8078ec11ffe3f8416d86f6a97b01cc03a92ba944b289418894bc944b16bc5124dd9a24237642014fc185f60bdc7e055a194ee1234533c5a50b5e299a549c5b30b4a2a4a606cc0d1aa11dae136876a981b564c21984311819567e36482b926e613aa503d59f16ae0c5c503559f86220c74504559d8c1610b44914abb8b662aeaacdc9f3048956662198d50919716bc4654a298b4a28a2acbc0e5029556567308fe1201e3ea47ff84b709f6095255dc5a51575564e305842d291956462f5852295ab169456a558f90ce189aac6c5b30ef113262d880870a661322ac5c6c921c556263048566949f0eec5274db5802a36d28e3c26d238d561e08a949eab0b0454a5055838cba192c3a45581815a0522abfc43d143955f62168bb4aaf70a6c3848308aa131d0ca8455798b42066c9f18a3a93c3186421c89e0aaef0a34a0c438788060e1c182513b8436181489d557585fa0e62ab9c08f0fe6466aab8c3cd07a60cfa4a2d505128a198292dc06b24b602d29b2d56b26c9477613791dcaadf039cab6c17d04652afe1ed8fda82ab0e6c0aa4ab1957e2ac2ab5c01d002e049a4a2c9450042049aab4c51509c1559e15b82b501661b2a0aac1552ac555961eb8273014e0ad2ab1c73b067d207e218881eaac3048c18453bd881e4ef2aadd45f02ee556ca5053bd8bfa4ef236bc1ab0dad37be30b8dee80f301e48af551f82ca547aaafc0c9226540fe19895089bf740fc6fd555d880e0d32aadd4b5023155660e2889caaaf19cc8cd5555a26652d468291f52959554e2a185f09b830e446e08026aaa315042338550aa9f05aca3c552f87b250c2a83c43119311e9e161840d0f4d37ee65e8dfb285a348c21287f72a0e1ba4225954f0cfe086c21b82c5224254bc20187390cc20a44a209130aa9f33dc18d8c3aaa0f541c601554d89e21bcaaa5c3b306995526006801d0315551ea2f94b5031554bea9795438846100aa71c0c929c548de3629236aa13103ca8455338d724002a84d4d529cd541600f8019024d53c63a685950eed0e061d98380a78310bc9e054d98d6a01fc15c4deb8b4237aa2e6c165081e085ca6c83490b9a53c2a7ed1391a815366207816529b235026fdcdfb0fee31bca7e9509197a2d4c2079151176a10b422288330fbe23b46704dfba9fa37ec3fb8c6f16a6103c1628437082a54cc5da93c70f2a33dca948c992a0a0cc467085ff01a223b429787dd0fc61f84875885f102e35ec67986152a861b6c3c280550a0e100c27685f12a8b1cf42a2833eaa87103c6ae8261069205c4676554187625392a7bd54129ee3132aa0c3bf076a31e2a9fc33b07494aae2ee92aaaa7b0a3421d9130aa77151c39f55399d7204ec7e655379e0204d480555359cda04f48055533a2a253f2a98c33d080554be32e8025067d54b600e800f01d554ae00e80eaaa531054a81552787660d22a92c2c5024a2602a7ecc3b2a4a30ec5a987f718de103c6fd842319c223b43f08817063633dc37787950f16112c3a08c992a0a33b419894fca82f10d4a0b5525862e32f2a91c8330fbe539c67655218dde0baaa8fc16b168d54761de93a31a81546e12c825b056d53560b894d4aa3300fc075512588724492a8bc339074d545621c9513882a113a6fdcdfb180554462148c989bf737ec18e8cbcaa1f059c632550d833607baa85c6c90e65206615b8819057954261df8cbc957f0efc1e08abe9bf737ec3ca9507864233daa82c3b51931540e21b9416aa031cd43ab4dfba7aa37eaa7fd139044937ee6fd8c02889710d41e6844aa9fb05c41a654fb82e253e63a1834c86971d041a54ab1989a0f0c55853e58b2a4f92a7bc3b9188953d639a94a30ead53ce21c8a20a9e3))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3439486a514663ef622184130892350c7de4a338a3a117c955841f1dee328c7e7901105f622e48c889e3078628ca6bac3fd066e4b4a651d5cd194509ee09c827b1aea4a8439387252c4a0d843a3874505720f249ac4d7584f61c143938725083e567c9c380ef178a56b4ad0427b8272147413d872908be04e43bf82fd07ae35d46ded6112586585a6bad00d1ffe3984261813d14d90bf69768dbd09d509ee13d81390e5a107c9c390e32b7109ee364872c84eb456c39382750c3604e417e8d6308361c9488386fd0e02186410e961b2296177c30292a11aea117c90e827b1ad60f2c27a8de285fb0bf48ad827508361c9488386fd0e02186410e81392c36452c2ef8605254235d422f827b1ad658a46f142fda2b61c9c13a87250e021bf427584e90a1656c430c821d0836441c8a582fcab63106c88386192bb6578a6ddcdbb08f14b7e33082c925bd47c692791f0a95f1bbc20d86a50a3e441c2f084f12c35456e09c915b0a3947c6740960b1d45456e13a86ef0272186410e851f0bc213c4b1286ef08361cb488386a522953796322849a84eb04e430d82752bbe586430d813904ea577c39286190a3e17ac6f2851d0efe456c12d86b300fa22cca5586af1bc5456e8ad82750e520af28adc1390c3209d4392861b2bbe45b428f84f30bc21474394870d0efe456c07795ad2b4256c28adc41f0c3237948f8915b061210fca5c83fd054201f46fc836ea3e347c415c835f04e652baaefc7250c32379439492ed2bbe58ac27587250a3a4874392851d294213d430c851f0bd637943bf8de3295643bc12c95feac571dfc6de55df8c321c949768de50a3a1ca43bf8dbd09d6487410092c09b7b107caef93730022013c6de94aaac531abc1265627882208a2b12c41f0f214d6639692a70e021bf49ac562386262f7ab10c3172c3f0c745e0561d89e6146aaffc3f707de0da28f8d14f1536347213ad5ff02725714b0e87270e0a1c0437e82bd04ea186410e914b2c36177c950845f00fa472445991f11bc55876aff95c50c32087409c851f0a3a1cb42f084f10d4a586e20f961aabff186cafe81392c3a5864aff561dabfa04e430c83d70c36107cb0e86fd0e02454410e80ef2b3e56b490e88db2542586ab0ed5fd01de186409c90ef07f2376c20f821d0a3e147439695ad0bc21a9446d961ba2961e42b0cc5c7293e16fab09c01d001e03b2431c5011d7d0bf69b9893682730bf409c87271ac6218a883c2592c2504e6431841b05fa145c37e87010e4a4e1c09c841b270e37f41fc91069bfb106c1758dfd05dd441e10e841b270e44848a59106abc7117420d937305d647941fc804f2bc557a6302879090c71e5443182fd0e0a1c9caf49619083e580aaf4c41f05fe360c9ca82bcabb7576c30284632bd1218e3ca886305fa1c14392841f270e586690295ad140d218e17e82ff0a2a1c9c392870d0c36107c9c38d8301de4e54ad682b926e613941eb85c72c2e218a59ac52d0a662cd2b0bc5af0b6627a2b0ac08703e557e625e90869b0708746c14d1188223442464c8cf0a4a232253bcdf9046d144eb07960085fb29dc37782fd28e204e430d85132bf20bf2701c41b04f2380c9b38366ac0b102c115524fac0a425425290b085fb29dc377924f02721bbc20d860528be4e1c3c8836505d60bf415a524f94ee1bbc10e861902360484927841b0c0a517c3c891151bf20d94b09c25d05d5493e28996130e5a186c2e390e31cbe3ffc7ef8a67065656b49278f2cac27186c2e3872d21c65844730813d2bdd58466608a66ac17128c7465605896212f483e4c278bee17d465348d18bee17d461348c7918e168c46855ef9fc2398480784b709f62992ad2c6db00a929de30d85132c0a57e4a38879507ae571407795f701ea56b450395ef0b1e29dc10984612b49289651288caabf30f5cae286191262582cafc8209036616fa99cc54526712c06b088b01062e2beab08c31d06262c32b07c5330a5a331253bd5a11b9229da537c5f70bea29bab06c1b92575582e30c89312b65375e6eb858cac130b6416b8ede998314cc29685a51981581e8b584770f461a141b656058a26186c2e3841f2bfe580e3028dccab17562c8b6872cac0329b42928a74abff03bcaff95ad14cd57fe5e280ef0e52562c37b51af8cd237727decfff1cc240447de813d00b60be434c91aeabfb107c9c345138d9257c428955fb966632b40688a62abf356cc10955ab9f0641cc1be904290c3218441b45138f2a1b2428984e508ba1cb420f95df0efe0044139804b009e0ae41b78337295656b41488a06a91b059c0f74a07945e29041888a628a271b2430d8a070a25350e21a8437229d281e1e982bf057a104c9b984eb243a439ca2c914e8a27186c364872d0a1a144c24695ab08be1b6c02a80f5083e577c3c2877f09d647d492b858f243a0f5cae282bd1a860dacad995a505fa56b42018427140e182ca4695f78bf2283e2fb85f51675281e5038a0eab571b6c02a8273057e0ae4ad5804f083e1e143bf925706dd36ee0288dbaabeb16642d28ba6a6cf106c9b355f38b32169467455f18dde1cb2af7ca1b2b26298aaf6c011002657ae20f95e9a9521e42af3c3f922fd57962fc85f513fd578e008827926a60b24a5493cca4af0cd492b55e18e5a13acaefc6eb23d5495e19b9256abbb107470e836b06d2) (q (ReplayFast.packedGroup 6 0x2b66299852d19852b2656c8ae30b462b228d0d1a108e52996298853714c94cee00b94caa673089c89f8620a62710643c552fd8b66189a6f7c4391bdd4bee0cc84312b6d4b363cb878ca587180c11d527da47a090a915c4190f2e113a8d3c4152615255e19b944112ad464622291810c4d0e5635f872c86bf101ca3942fd8c121664311427b85fa147209cc27b083a0e5409c8729270d04e613d8605027210741ca92cd01b60f2411b814906be044408b82b9297e45826c7c60d1b1d45ee2ff93129b130f446c4438580ba0e1245fc02f117d1b5e1e886d6a2b7103ca5b4e35823a513a5bfc33d2a751c1e383917a87eb100402a86db07ea0bba5b3c02f1f4d2a3601e93628db3106c9f742f380e60bca358c069234d171690e86d884f70e541e485c524fa09ec39393951b9509ee30d813904f60e543ca85c524fa1ac408b8115029603d406483af0dde567cafb872d2b160aa45b38a93157610b43458a8c8d631bbc13685c70d921cb49ca82b88b8b04e471d85c48d17102c8ad45c5872a0f24345827b0b8a1b2445c468b872a0f2430d827b072a171439482af0d921b142e384771c6917163ca81390292045c220810b0296171439687010dfa4bf434580f08b8b1e541ca827b0272186c0a481170882107c085814b02521b6c37286eb25f601540788dc322420d6c009804b241e198415c8ad70d661ac4a58861b0b8a2dfa6b3c21f2a611b6627285c6872b0e5436c8d669c7704540a44d6782720e54acb8395083609ec377872d220e355c35f91b31a7e09b43a2836726764b7a6abc67924550e5609c83950e4a1c0437e841f1aae052428785172b8a576a6abc3950e4a1bf43808727027249f408582ff2586052a562c57b1c7528ce9ac80f0915b10ac2148c16872b04e41ca845f02960524088810b083e22b430295c514ed22b6456877f280603c2456c45f0e5a1a9420f80f12ba2500c3a38a32872b4ce413d8139072a1ca43bf88ac872b1cb48f696250cf2107c0a5851d0216044408a8129072a581c9b08d571ace57146fc89310c2a2b148078fa905b246429b0c0f12ba2004c1998a3322be1a348b78ac526c152fe32986551bf152be74084b51d454d6600e8186a6734ce409c827b0c361ca4ae185c6a67309ec30d872d0d92171a969c41104554b360a58138a587107cae880f107ee1a2a13dc27b0dfa1c043938725027249f4085850f0a2e0f5caea8d63057e09cc20f95db01e2052a345c41f0026004402595ed009252a42f1868b297d49f60a48138a3b32ccc6ebcbdf1a2632b213dcdd728e209ec1e58213042205e40dc833302720524088814b017a107c09495d105a61bbc883940f08be47b4b12836508be1174af991919ffe3ea47f88fe11cc2458e02e849f08d9456e9d1822aa29705e499c4dd78c36107c09c814b28e2052405e827b06660f2cae886ef220e1cb435f86c927de34fc2df840105921e0430a961a84f751c409c8149029602f413d877f0dde03c41eb940284f704e40a4811728e204440a580bd04f61cb22f7c6a31bad09ee35f916123b109d63058609176104e613a85ef04f604e430d86fd0e021c9c392921d0b8e4a8427296252bda479a808ca251436188c44190eb13de460c52b4275a8e209d2705c0f72b3128963058a1a84eb09ec2f7813904ea328c393858f07ae358c5124dff885a28ea512d5e5143637fc30594948bdf17bc13d81390c36487428e45ef87ae17ba455c42d115517be2f7827b027257546b182bd144a1474082872d1946117c359877f29560cdc39f84f52906281a6ffca2f140a2f166898a74944b17bc15e8139082611246a1851c918f03dc70545ef84f604e430d86f72422134c51288c7041206040bc85bf2b8a17ba512c3d7118f09ec09c86f709a61b0e30d85c68bdf117c6b0849724f909ee361827b0bde1b663938d628bdf09ec09c95f108361ca437b92ab220e117c3528a252bd610042f746c387ae04e45e286c3118e1b625e2c1390a3a1b0e1eb8bc50d861b6609c86d919461c04392827b2c2e3ffcaf195ee8d872f1436c827b0e4a1c0436195e309d52f1636195f104f51b0e1eb845f0d4a1b0c13d841b0e52441c09c8ca32c2e367c512c72725561a94394845f295e37fcaf546c384f6106c394910702721c9c95586c325be195caf548c789d21bde393851c8db309ec20d86ef270d0b3e30a858484f71e5436c8139118e0b3c13d821302fe328c38286f7144a2f1236cc6d9118f04e413d82cf0dee084c0bf88c70a3a328cad08bc4918f084c0c095e08def04e4393851d0d4a0b3c13d821100f6117c394821302fe05e40c08ca30d92126c6b084f32c0e03bc01388c70ded3ef62f295909c7701ec24d4dbd9c7618926bac60b0fba1f7c8758885048a04d43124a3384be35d2167c139146636f451982cf0e4e04e47ff8ca31cc240342618a6c9aaf1814a2f83652c4928ce16786d98e0a567a167c6d9059d22e62d985af15951b6609c8ad50a3a568424a848d025603bc20e86d8859f09ec09c870d0a3a3ef416746d9a55608e428e92cd1c5a0bf66b0849a859f28cc13d8139201a398477b8fcf1ffe130c09988b9059e29641e189e8859f3bdc73080571ffe403428e845f25564bb424884eb059e1dfc17e42cfa022107cb12900f2952199427886d91aae0b3c7608a7722c528ce09c851d04f6) (ReplayFast.packedGroup 6 0x20a606481468ac713f427d8ec48a2f0f6481e448781920512145cfdf10c6400a05dc0af0291024e1458850804b194c012849d0c961b2caed80258cb2194c243861113a6145c30a86070bba1c2c17a80930b1e117c32e8025025217a4b2695831e024a7c6d98daf1ffa22143aa90310d362a7405d88290ac6273aac1c6590ca6121c30880250e16145cac181490f36228c1539126ab07121c30880930bba185401285e90a2e004c010938d81e2051a2f4c6590c9610949f386f30f22560c2e040258ca6196438584870bba18444e985170bd2009432e8021119e4e34212945f1a0a0b14805879b086e449c1c3840306a60cfa243c6530cb21c2c22f84610a3657bc08b8487222a18049c689d2ac17237c4df891b139223f40b3917a9eb7059c7ad50378c1624b2049d24b13a6276c4df852b0cb2194c385903705ea024a9c6c8cf0042004c075891b137e4e3446f48cf919e235c29689b8a07b105c22440939ffe117c7f7924b13a6024c22e84e309c202cc47982ab0ab63eec34f806920793c860f18f20919f14ac46750ed9bfe43b4a6d55dbac16117c22e8fdf2bb63fba27bc4f724d929ce210964894cb29cc2958a64a6fb38a40b3937cacab166c3f48dfea8571d0ca158444a303460422256538b7e024aae0d5c1110959462e09016a16705ac85947e98fd21882b27c16503dd59362fc85f7121d560e882958291e716cc2cc88f2ac971e54691864b0cba517c9238450ac634f9cb18564981ca447ab23c6192bdd59162fe910f8e86443ab21c605084a58fca16564188461bbc3c553db88464f6ab1fc6ef1a0958f6a73963ba7fa1552b1cc4671fbd58de3ca94558dde5152b1ac6ef1ab958ce1e98450ac631bcca165307878e4c1a9d4c413275158be7e58e5909623f42b16c4a51cc558a63cd8dfa903f0cc41da874d103d586e1ea8450ab47185cad155ef8436181488a495b92b634faac8d0930a023b8a9d4c333078e0daa9bfc333078e10d41d153399a2646b689f8626919f14dc467509981ea090284bc167267141fe442861e890f006c0098486a0fb3d947b450478c1e161281bc0931359389e21c937e9b230b5c71393a899870fe417448a3886e46b2049c0931986129cac88d911145330e22e959108be3f72451c45f08ba228c83f84bf20f5228e25684a72111024e83e845f08ba58a4b0d82ab0126411caf78cc30e1a586c39387292132228c84b409388ba58a4b0d849d0ca6192c3659629093e024c85d845d2c36117c3948cc2812758a483e845d2c360aac24f904b00d20accb1782b1206e194c32e962d0fe243d4904809306e61d5c860562fa0aa127c833562d85b203f287bc2d921ed58ae2ee8236abdf58acaf7900cac5758a4251845d1fc1389e7138324ac53117c7f8503788be117481b8fa6ac37586c84384a32171586e254849f2129426685e849f2131493e92784af098a12ec83f5085894212b4741507da10a41f2857c03d215d586625c8e8eac230d94176507d88be117483e8e811d1a127c74a507d88be1174b0884ab096e41f2b08c45f08ba421c25290a29b7b182c2188dbca7df4fbc313522da45a3f62af0c45f08ba5782b06c43f21dd24c63088930abbf18442f8559188be58346c89590abb7128c80054b78aea576a6c8c45f1fde402caef84a5093a194c32586cb25ae1ca48028e5f20060ac4155866d1f4e3eec01e80691b2252dab06c4b3093e3fc2b05c45f08ba582c7ee84a91fc5582e24f84b51fe557be24e86530c961b2a842d08508be1174af755ff877e536aaf7d5ef1cfa129c73f55ef89661284745508589764212af6c3330836504aaf1c3cb2c19578605884e291ef16cc47b53b581a24ed2a70c45f08ba5382aefc45d1fbd576e329865d0ea957563f0886b0aa54a7e94f8622ab9b13fc7f2529f8c12273a842c45f08ba1304257907a907f19bc842446f898619a4018846f107e56e21c6c38d253d1b7e322864f0de5190669c86410dbd570e24e8677225d56e602b813309860232ad0c0592b414ba687a919d25d20a2212bc05d005e095aad8c66b0d75568601781dd011d567e20b93c69def39840988ef68d6f13f435b40378cda00daac8d591201a3ffc2548ff09ecb567c7b285611ff5567e2af855d1ee1565e33794b6ab23564480084ad1fdd564625f84a71fe5562e3358d5288e300f423852cd8c024b32ab9c4d922d5532e02d9572a4ff1a5409e872124fd1e7e17c879ea573018c9445137a32644dc349871b257100de01b94ca900b017401681e3011d0a2e402828aa48719a425e9242a4ff1aec93f888caae71c4c3d45469a8d231cc1da8c48aa77053c0fd81ceaa6313348b554cb8a0211baa5fc49d22d54db625e936c8b171a242c5510389aa15ec0ff9102a1ef1a7c69c8d37a1ee03f229ccd3709f614e2966c41925990c9e07e8e27064d52de16c919aa8e7018417b8082a89f105c11954038d421ab415c40838d2a020a1cbc3fd072d4fbe8c094e4a70f059c9ee8e28a6c70ee4a7251a18c2610e48bf50b38332460c1d993e2a15f19d48d0426b807219cc135508585b255ca661ccc3215e421425990b28ffb1ff41934cc39986426c24f90c2998712042538cc2a6c301ac05a5359805e0232446c05b01191b3628080370d9a2232661d093094242ba571c3471e752b6601e826a94e72b64535852514e5))) (q (ReplayFast.packedGroup 6 0x1a7c24491b111194d66054809d004d39a69478e68902300c425b805b10214cf605e804700254c7687792fd87de08e2979c06b027e499a354c6010c26109411b8e71296a48a48bf80bd0025063e354878f0d9e063a530c2c514c244c26a4c06110fd11c601c914522d2352423852bf80721aec95f889302d64c72422c05710893b760eb8edca5e34a148e293a48d571b3c3558660a5bf402477f81331cd549de2fa8622a4d3012c1d091eb0d0a1e42878c4ab2739004e00990f092af004c4ab4def802637ba53bc01314ed491e00995dc981b004c606523780264b7a8edc0132bd538760098e1ca393004cad94dd9802637626fcc0131bf146be00994049b83004c6e04e0d802638328acc01325e54466009955aa22b004ca2050e180264f2a6b5c0131ad541ae00992769767004c5d946e380261b8a704c0131c110e4600983908233004c08c4d0f8026343a6eac0131ba937a60098de89c2f004c70b4877802621da620c01318811b9e00986e68dff004c37f504d802652ca81bc013295540d600994a89dc7004ca0742f380260bca770c01323b53b7e00991c8831f004c0c7466180261982013c013004d342e09991b48a9b342c2a64edd805e01640474ecf826a04026eec0132b8a48da6bac05b26b1276e8ce848284af12ac12b466d8e3a19b401e82d929a1274e096896c939f010403681f7016927260a9911907de08da4dfc42d081617e46ba822a935b0ef487649a382ce089a4d0c01305de0bac05e9158931b004c21d82c5066620b4703822107ea534c01394bd29d525f61fe83f306cd25b616b89a2928b40d47d3493180260384934492d9ec639640eb8f269143004c3418e1688cb004c23280d888c3003c450445f82fe504a012c3cb267900862b28ff0802700840098ddd125a24c44e9802508be27242fa8461139e1644ac980f50a391186012846123a5246e1df9180804324c4010490f907223f6205936291ef1bcc3c848df8226528242ec86b10b9004e00989a0919f14dc31348c9a5e2221232ec113087e455232cc407077a1112329c40929b5192e21f93b688c7185c4314241896e127c72e401b89fa3f72009c653002624c44e9802508c6192c81b8625110643ac120801b129e24b432c8fc112d91966122843312d90906009824127ce246c231892d0c96194c49889d308c640dc31288850fbe220c87588fd2306456c4c690e712f9194e12080131262274c2f985f90bee34ac487464b91ee276c49889d30a5626fa231c9e10483237c4d6893113a609042fb89be8483233cb23893113a6192c81b8463110643ac120892c88c724c446489d2848324c44e9860b004a004c8f780f5129e233c10d841508be118c12282410862064447e898d1a8a273c30a95750b19192e01286590ca6192c22f865d128a14726eec02508be118430c85188f0310d43c048cf935a23f44d6893113a623dc2d988cf0c4e22143ef960a937316cc6d749ad802600944d6801b129d26b64b688f70636276a00dc013082a516400986530036469c8b0494f886e44c24a3c41528b124f607282e891e706646de48c9804a1184311862511e6474c46448f78026009437787950e5d238e3ef888525f9235e2088e288f030f1c3e3470fa7e22212366c0cf1d95199630594968bd3045c184445d8b66188a16ec4172615004e498801300431184012845f0a321854b2989ac80271964325845f00261174010849d2792538437985e909ca0b747d382a3016203b43c0870f0cca42243668edc8e1f009477082db11c519963328013004203b422f870f1372251c46b80d31db237747674781804a117c22e90a7219a422c86291af20990b7632c864b29c21bcc9e482dd0f020b644a748e3804a11748468013004224f428080b101da3b823c0c45d0cb2192ca7086f32792422c33a85e9218a0094866845f214e369427284e1093a238c8678781222a23dc8358769296e409247bc7810bd2196432594e10de64f248628025219a106424e80130cba0084923823701e24dac76f48e38ede41ac1538ddd209917a6a7093c91262274c2f4845d08be138c1588fa70cb2192c379849d004a004c01080b3016203b4ac188f711c6438216ec01308ba0084a1690d101e2564416e8ee28bd317a4009802101da196432594e10de64f244df845d051517a6a708931004a1184aed860523a617a2aedc013004203c4af05583804a117484390bb217a1b3476d48e385ae16cc47154e18d92576a366c66d0d994f2622f802523da4f24a70846123a6560cb2589310bd14f26a70845f004a147407a84610a32186430391d32b06163c49889d300260084078964d279257be057814aa793188c44190eb2791578626f814aa7934f2447e54e188be009428e84610a32186449889d30cb2194c325865d29c1576e01287950e61560e22f893113a6009432c86530c96118432e85190a3a1864af094e1919e53344a242dd85ba24f2498c02512614f264968d45139d425e309843d22fd3b9627e8ee4804b425c4e980250f26425ca2889d2934b0f3c89348c9919214b429989a4a12f009484b89a10f2a4f2284bc02527921c9cac1802529c2237c18b9096ab07576c4d653c9804a26fc805852d0a4a237ca7089aca60f104c983529fa792544a84bc70512d936be8d6915a953b169c84b425585b20952431c1132c19) (q (ReplayFast.packedGroup 6 0x193412d82591f8e3ecc05682b91cda1b2c02d802f0112127493187b120564ad48de8ffc923b491c48e8eed088e254e32a864d2a36571405886ca923b106412e825f123a36c4201491da7aa196c32a870b086a3bf412d8fc720560be400c8023123a254c9dc81c9251623927e1ceed0cb61934b184efb8a4e58e2776c2f111b525a63cd942c85e30bc44b4899c93af0ec4198955c85e30c8c4eb831d05e210944a58ec78dde441a1f6c60b1a0214dc3d742f182520fb44b4825905e224d44a5831d133924d6211963485e304a4008801f01d60bc44b489350626574c4aa4935925e0c5c49a42f184ba096421186ef05e125a6094801f12d23bb476381a09ddb1e5420c860528aa34124b4c969034210dc7e149699dfa24a477e89690cb6195438581292a0a096c07b8eed05f23beaad2c5f90d15557e20788eca4d7097c12c926a9cd31234734551d8b6e4632a6cc36307b55076215896891cf0f0c1df88e687db004400f80eb04ba0964a0e83ed08460ba2a0ec25d04b2106417481a09dfb087477e54198022007c07553e3881617fc114539d8b2256da9ccc60123c123a61e183b911d14dc621e93709aef43ac6bb51fbab4a441a8b8c3c922e1448612d825d05aa50641f64f778c2645fa7bac11523f53d86b248ec51dd70b6c16c8eb49d6f111441a87ad04b609642d98ddf29b21dea70fc5a10e9a1dda6bcc1a5273127162058d1e9353102c9ce48f99352245c205844510661f7c47c9383138925064a0831112c1347e30585f9088a1a2c41880c921d6091407a8144935310b421489209333507402a4979833225ba4b9c5a11a3d25be2d69386921b096c12e843f224123be48688ef22b625ca4b1c5a724ed250e27182b309c123ae36582b891ab181411a43ed87da3adc45d831f11a90fb64628999064224d21bdc8eb12de25fc1de88e885ab07c44978955063e258a0f8c1f1126a0c644a141f186220c544cc41a19c3e25e49238437086a10e421383ef0caa197c3ab894b12d224a410c82c304b6097c12c831311b60f4cae281a101620d9c03f8eeb11f226a40ad8199077616d47bb8f751f0a35e40f8837b05aa1f5c1f64eeb8032008c0fb81c89c3f491c21a898892f3491c21c8929248e10dc4a5896912f2068418988da92f3491c21b896912960b0c4bc840d086a262419882190872109c00c8023039223e40cc8eeb01ea35cc70f4eeb886e25a421a898911f2066401180190872072412d8f6105ee3baa0d0c0ad03414a2e0cc8f729e0b0bec17c8f04a48f106492383d30891491e12e825f0832100c2f180550db61e44326865f0e91448608983048343096c12c81a09f87097412f8415220e56942014f338846441a77ec43908324482763c4150022097412c801f25153ade18e83231285391605695c4869b1d041a64e43885a24a268fc60d03364f8a499c9331a3e3d2425b8f409a3f12942558f4292673914721849f1c8d247e207951c91d7247c1d983b111d5247e47383b712e1230612f82592c9623043a0891f083e0da248fc9791182592caaf812904b2247c75a83451d712306b25955f1266347c21a843d0876230248fc011003e03b2460c1292a0a0fbc48f864d04b6004400c865f003e1d2476395c5016a05fc0748eb711823aba763c25b04b20ad424e81292a0a196c32a825b2a361b2426b870b1d8e230477d93151de53b1e77681351f75247e09495050022097c12c801f06ce517c0748eb51d723abc7588343123d347e499955f02521934008825d0cbe007c6d480e91a3e4a326d4c21b04ba097c21284029267592caaf81290022097400c825f04b2007c7638da91fae3ebc0749647248e3bf4201822f1e660d0cb2689329dfb096c7e1843d087654144608efc923f247c07b89509183230417b8954ac9704a4008801f2abe0f241e683d12c9603a40119546ac9744cc12c8eb50c9a0044011865f030a3ac4b25964d068e1d24763564d863a25c2b25c93311c2059448056478436591aaafd55f1295592616d82d71f59557eaaf80cf122d591e21a841722410e061988380a07f0ec481f563d88760b14185821b0842100c19c833b1142037c0738026ac77029c13782b4a2e30a348b84f8181a603445854f3b80e601ec9504e539e76394c7c081e31e3d3ceeb1d8e4703ba3ceab1dc1d903ae39da70bc30b1c2e0c1273ed0851cf9583600a800b01d5582e21c922aa1ff06941da874d086243fa9ccc595273127ce4f98242a9d7005400594eaabd70ccc1e5836aabc317fc068868aabbb17fc0b389a308ce1f8c3f0885f10d6576e28285d70aa556ce0cd859b2b6d564608a92c0ab0710fc089824a914b14b445253f1887e4fc2abac5a908ce17ec2ac555b88ce3fb2a75c6131c1a043412654e18b4a49daa69c43721d153462e39016a97b166c3114c51882e180c7388c51046d52de3049276a9671d0c2aa51a18b362a7a628d1a1267a3142680c60b118d28eea3c8d01147552ae24682cea95316442a08621289b4a4c2aa48a1858a2282a20c2c522aa2286182911f11420ba2a09c2c501be0474a26540f8b5a0f0c9c34ddf83ea377c2225405a1d643729f8c6132452004c8bf53e3885a4f2e9f18242a79358ec11453b788160f0c9ced3a31c514dae2fe81712c794b460cd92d09a0321ac3f642e5805e016c680828885c30b841728402a363) (ReplayFast.packedGroup 6 0x13641558e6b0296012c884935b204a3fec33782d904ad05d60a6817484f707a40f1901524663cd20fed015243601b63b7902c806b00d47fd82871cd601b47f59335203e4024390827b1dfe145481482f903fa04a409f896d1d9107f60368feb050e39ac01a8ffb04f63bfc28a902920124cd480f804509a201c413082810ee207f425f901484f70a1c73580351ff601b47f59335203e402439084d105ee4a144e9813510023b24407910906520b64812406da01209ec77f80351ff611b413d8eff050e39ac01a8ffb0d321c6414286b71d9200fc09f931b203e135c03642858e320a1413d8eff006a3fec1438e6b093a12d4259901f202a1a945628f7100ca1ea416982d7242e3b22142c27b1dfe0a1c7358129201204ec764803f050a2a3232dc5151ff50a1613d8eff006a3fec3f890f5050a11b628a9028850b402413d8eff050e39ac01a8ffb0d320be48f1887f050a12cc0328373202a440c7b8427b84f604d4804427b850e39ac2368ec9007e018417b80351ff601c48048d4d203e1a9426b827b0cb603f43f887f50f7e203c7678329016e1c3438f9025120219dc37d86ab16fe009a32dc0351ff60a1c73584d70d4a0b643de902484f700d47fd82871cd6135c03886a52012018407a902904f61c6427887a905a60b6481286770de61ca4818446d8cea0b5c09680b90cb613f48044287850e3fac8cd893b203e0a1c7f5867500b6402409e8d75102211b481484fb05a649bc812493b850e3fac33a802f097a4782143c05b006a3fec143901f0d2a24ec43f9285205234a628a8efe927700bc3ff90f522d224ec9ba9597093a3b248849024850f00bc02d80351ff6133c69491fb1dfe0bdc42287b30f6245a487a9597050e409431d9109268a3b228fdc0351ff614548048d75205134a601a8ffb099e19ec352805b23f63bfc28a9009205204f4260887f202a200c6948ac50f6e3cd413b8f70a3f747ec80a84c1201147ee09880351ff6133c33d86a5005e34a45628f351ee209dc0eb87b324c645a481492452b2e1c8c812519b896e402201ac035233639ac2559008a33700d48cd8feb093e40228cdc035093a4b1c8cd4035a3f600d473551fba01200bc8e2c13d2481466e80f866b23364714735802f23c349fc80451c5a33600d601a9008a337407c2549008927700bc33587b10fe22244046919b06421aea01ac0351276407a0fbd2eb1aa500d69588eff006a3b2401f92b5027e1fc45468feb09ba442481282b30cde565c16c8fd90072099479a834521f240b201ad31520521adc7f584dd265600d4350959726ba409481687230df501b68f091fb00da4d2405a9015056607dc8e28fd8a3f73fec159922d1ee147861408071016a0acc7ec91e11ee20ea41ba8a5123f640a428a9009026a3bfa8fdd00923c74c547fd8d751cd601c438c8699025204d409d8eff1d9200fc0fe8feb2636407c26b80b505663f648f08f71267e1ffc8b48a8ca3c348440fb9015238b4cc479a41fd80e20984140933509a2407c05a866b116e0adc0fe80651ee135d609e8d75238a34ca8c0c7170d1e096c09e84c32286225c35d8ffb00b222547b887b7267a024479a81d503ca4c3c2bd90149a930a8c1738fc5242e352477f51078ede3f62870c7731fb1421621295e8a0a3093412585dd25f9073e007800b039d3f0e0a6837903b2069a79ec21f1dc60fd278cc43b29723c62799c8392bfd3c6621d82c5060a0a642118f191dc6087ca744f19884610ec16283f522e65102782c3bf12293bf62058831106643ac3ef90dd03b608a2763cf3d03ae39e26bcc4311af126b620389ac934717f44d14e1b82e25912701c21d23c537ae2579084872f0fdc1cb46a99b521aa26f4c4a925712b6633a8ad884d70d1c1354dbb87f237a25d9c0e717650e1e21d83868dc308743704d578c2a4382663c1811c0529de8b68dba936f107453b49b59ad648da1ffc3ff24ad26be1dd93c292ef0eec6f5495d802253224a9c6771aad25461eb8cc68dc7097c371493d886a288248ec33b0e7d24568c0862284bb245421191fb04b924562118ec684bb097412f81852a85240e7828f1905ee4142480c94b1e66252c48086ef0309240636d805504ba097caa148f980220064011801f0d1646f42fc89b491eb108449e48eb887655da32dc0351c36466a1bdc4090816240216ac5bd23c107c630986310caa193412d8259015a16f44754185830a109c1f7891d1dda097412f825905aa07c49f382e90192267447c8319075e24544db8e450db217fc47a891f12ed0b5648e899d030a0fbc48e8eed0cb61934008802305aa1814a2f93e70de61e444a9879b114e463216ac185084e2474776825d04be26bc1d7837b05aa240c4ae8e450db217fc472891f12a10dee1d7818507de2474776825f04b210ec77e91070efe0da4722837a9dfb045c008801f271926be1f7865b0c9a097412c8917135e032417486f32c92252a4d7c4270d1646f42fe89ae91f30c6448a91bd136d061648e8eed05e23f0c77e8953242623e412d8fc70cb6195400880230e16110481583c9122e0be40c2895111ca059479b521384b63f1c32a865f047a10f408a87571e0240c434e9212a37b17fc34548f99dda24744a983af04b63f1c77e8fc30caa0064011865f08761d5c0e490311ee60df447c897e9dfb3bb417881d50caa)))) (q (q (ReplayFast.packedGroup 6 0x7de0168feb05463ec43369025054e134209ac1f7006e3f1468e8051203e00b47f58dab05460a9c7d88fd904ee3b248048721050a40a428a850b1dfe15cc09a823110ca14ec27d876f09ad08c60168feb007a014480f866922d246241348f350682080c1188188850b014480f8721005a3fac34792832636224477f889f05f61be213bc02d1fd61adc80441f7a02a00dc7e282a71fb201443b9901e80db0ce4a2d4037806e3fec8048051203e00b47f5866903ed00de03680371dfd01b60168feb00a2407c6a69008806f00d47d88037204a014480f8695005a3fac28a90290e2e4a0c44890f51a923b246a79008806f00d47d8804304b2014480f8695005a3fac334806d0d76224c448914521ea00dc76482ad1fb24a1423d8eff1ee204fc99e93491e6a20ec80a406d80a201b480f42578cae1bca028c051060639aa028c0511fb2095c1578fb080a301447e2805b005a3fac01882a504ee200c3db884f117a023c80a81dd1ee24844314427780a23f140168feb00620a1477f82771a063dc213bc0511f8a016c0168feb00620a1403f82771ff64b7c04687b10f7e402477f82571f62484403d90150cb63cd42a6863b1115196e12c80511f8a01340a78027016e0bdc767428584ee3fec0288fc50a2a34cc814427784ae3ec412c80511f8a016c0168feb006221f469892091ee20bd41b9828510a21ee413b808f011a3cd40ea8129009a053c32d839126c9196e03f92de850b01441424629a2f23fea12bc05104ad162ea5186fa854b00b48cd8fea80a300b47f582ab1cd6466c0168feb055639ac01882a91fb20a947d880510f6645a4acb935509af0e4c812405180a23cd40168feb055639ac01882a91fb20a947d8825b108a568477f8f71267a402435b8ec880a300b47f582ab1cd60aa47ec82a51f62402402884b7113509de252880480a3402409e8e6a805b0144735802d203e162c1558fc4805b00b413b875d205909de26b80511cd6136c13b40518c52095c0168051203e48cc80a804f26b63fec3ae902d0cb60aa47ec465b8ce600bc45f83452701014680480510c534dcc7d8405180a234b47fd458ba6e600d47d8405189ae133480a80510eba00b226bc7a3005909de3b6901484af00d47e2406d8e364022016c06d1f621a2401691ab04ae00b40368fb1055a09da142d1791f8909de142901e80a31db4816402d80da3ec40288eff04ae3cd4735802d04ee135c7fd94bf1cd63f1402d901f201204f404687b121ea1e7c23644d79cd609dc7e28257203e3cd401684b1238a402213bc257203e135c13b902889af135c8128257203e01b47d880511dfe3cd41508fd90cb612c434988b51009135e0368fb104ae407c15084d19fb2133e3b78393a06209ee3bf902c84ef3cd4016806d1f624024261813d22863fec1508fd90ee654c480a41fd898604f404881e305423f62036c0511dfe095c80f8f35007201b41c9902503fa224c8b4937507423b220fed01f04f639ac80f82770a2a07f21c9ce6b006a3f1480f803904c21c74acb87f922d21edc44982772b623b743478f7120524c0c9ca427789864022036d01f00da45a4449827704f73fecac5900884ef0114268847880db4dd443793191d91014612b901f00a23ec4335806d04ee39ac2688ffb201237a49118d5284ef01b424e80511f62095c80f805702624e4c13b84d71d9107f6814868f0e2e56c2036c0511f6200d47e28257203e3cd401c827b204a1c74acb9169112601b4735813104ed01b612b901f054e3f640fe8ffb255201b20fec6932b6212b40fe427784ae407c0288fb11e6a00e4acb87f90f6e1c7401a8fc5108a09dc71884c51ee23fec693901484f701447d880351f8a095c80f8f35007209ec17d90290d5a0bd434091091d9204b49ba87f90f6e11f4005804522c239ac15f827707263dc213dc27b1cd604c4267902522123b244e984dd8e424022267c71d050f565c16c890484f700d47e28045050e3b2413d8ffb255240b41539106850f274c38e9291204909ee88490252b2e1fc48ce827a80a3095c80f8f3500a200b473582a3050d01460288e6b054601447358257203e0a1e7e292851006213c2c58ffb04f737a480440518d12014412b901f1e6a04c413d81e31fb20a847e2928510061edc49c888c84f74bc47e2916b04f63fec26682a1050b438480a427ba2d612749d287b1233a015c94442579e6a095c77f82851ff609ec7e28035050e3ec213dd3351cd600b49ad828700963ec476482d705523f6413d8d3d0fe64e92142d009050a0c0e1558fc5006a0ac47d842859e6a095c77f81351cd600b425592411f8a0aa47ec8805050a1ecc31d916905520a947ec93411f610a162558d0a84af095c7d882852ae64052142c2571f620a1c1428ffa850f133c8b5428584ae3ec41428e6b054a3f1479a81e5005a016c257922e850b13748b54257a01219ec12b901509b211da12bcf35006a3f1412b8285050e163c03f813d098207944f482a904250a162c78f3504ae00e424e84dd099e39ac7fd813d03ca01748789143107e1ecc814902522d20c0c39182a90c523f644f189ed062a34f212bc03904ae4054142849d09ba133c735814b1ff6079402e883f09af0e84812428584ae40541428287855639aa142c129007201fc26081e50296024488487b3204a45a4acb42578252) (q (ReplayFast.packedGroup 6 0x27242f846f98dde04e4a1646e7884a580a2aec5610aba3dfa370c42104710c3e1fb830e812701a404991788da314dca4946bb9efe3e142ae8f828d6f3c9c355c6ab0d6e2a240b88ac28d6f05940b58b368d572c6c557816718a51a6636786d080c30bdc03082828023004479e469580224cf2349c01129d51a260089358831f00440c7466d80224fc2330c0112c79197e0088c508cb700444c6465580222682326c0111261004e00880128c7700444ab4629802237ba2b1c011136d153600889b48a7700448ed45118022472226ec0111bf1135e008913a89a300448d744cf8022370223dc0111c1911be008915888db004488c439d802244521c8c0111aad0e160088d6a86f7004483542f380222eca178c0110dc109ee0088e0884bf00441c841198022046212ec0110dcd096e00886fe84b300448264255802240da0d0c011206906160088ee282eb004462040e980220bca013c0110cc1008e0088026803f0e743c64019807205d2008c01901d209746d4945f0046109c21f815b04aa0044a1690850f261d040d0846e8023097400f80e92266004401180ed04b2096c00c8da9087a10fc1c981a1030a0ae405882550b8e193423e813f04be269cae3425f928226520c2c25d003e44cc008802301da0954a2f815b1b52109c0d0825b04b21ca43918d230e82536415a813f12060e144aa401981d20064011c1851b510066074825504b6008c12c954700320ad415c95fd0e522b4200cc02304aa551ca2f815b2266109412e81a104b6004400c825f04b209ec15b83690d921d0487c80b5027e0bc4a168723061211b46c5837a88db096c4c98991131e25542338fc11de10bc612d8259056e0bc4236825d0f261c9c184846f933a0e161bd847b125e258420483c31d6d0dee472831111c109ee8998da904ba068412d95fd15a20f243928441242e0c2212ac4250c0a0974326825b0cbe096400f94710e92421469187291a0a02b415c41f18c064f7a074c0e9034309740d040e9922e267423780e903e2240412a827b1a2226ea13dc27b11d1095647389010816111468888330fbe09520f8c1f104ba061489040e988de0e1426880e928ea3bb20f8c793099d03a612e837b0022007c06480e91c8a02b41d78149122e03d40f8868b088a172441890eb048a24a20f8c60103e10e161c284d1921613441d783d107ae25fc4b883312a12264a268ce4505e223121c2c38508de1954326825b04b2134415b8e452ace245c12c82f104ba506445d8eeb099e13743948ec489a30ebc1eb84d111fe244c483860b080e111441b886729c22442268c4d107ae0ebc26b8975066254244e144d7875e0bc446d85f90d160324a3a44d187a20ebc484892113060bc446180ad13890e1632a864d04b6197c12c84d12ace0f444ce85110eb6000426b8385130914460c2949c89af1d344e544d188de267448b825d1296137412e84d109ad137617880c901ae51d446644d78022096400f84d71d691346267825d0022007c16b82d909a23b1426bc0e91c8a24341d795a51281134639488f9075e546a267c25d0022096400f8fb312020b5c0788eca89131d3400041f1872607c223dc311120111be12e846f08f610a44c4447b83422672237c1a1118211b64ce8e43283a243446d43938c2648321c2c31f12010c0e2fb8dbc854b158c75d42858b4a354213dc01100460f240c3926a84ef0a2c2b195cc84ab23bc4d942318d2a0b920fec5bd231904d61388d5c81230a3cab0405784f23872028d175006f1d9400040358efa1d3a018c14d00be1e72016c05f01721e92000c02d1fd6014480f8001096a4022000c0011cd600b47f5803100ae22543db88451dfe224c8a280351f8a096c01b8051203e19a480484e5027a31f428a808d01223b24814805923023dc47ec933d026907deb15917e80af014480f84dd03fa40940fb9015006a3f14028901f005a3fac9419029000239ac01886691b561aec3498ffb201204f402b808d0f661ed48a2882b0a16144429e861b0b8a133c7ec82051e6a2e6481688770f12462a02bc0571a5107f6028901f005a3fac9419029000239ac334871d0d761a4c7fd900909f611bc69441f780a200b400080370b1e13aa01ac02d1fd60004735803100a2407c33491e080034024000902503ee3f1401a8fb100a2407c34a802d1fd61c846a78d4d1d923bfc17392168003014480f81f71f8a1a540168feb0cd21c7435d94731126224477f9145256a3fec8049193000222dc23641f7805a3fac80481f7204a13ec12a81fc83ef014480f803703ee1a4c7fd84d5202a014480f876d072507de02881f7203d07f61518fb0826b078c79a4037a06200dc735802d1fd6014480f8031046245146b4900909fa3b248c9902504ee04d47fd92430cd20a14814868f0d76224444a90f50f6e56e477f8077017a09ec7d882590f92012417380f11bf21e7c79a81fd1f8909ee8b4802d1fd6014480f866904d21d0c13d4285805a3fac01b8e6b006208c48a28051203e40248c9902504ee04d47fd85150e4a4b7c0a48a6a84ef014426e901e826b014480f802d1fd600dc7358669070a405409a869300ba224444a919d0f6e12249b6855b24e508c644987b3005a3fac01b8e6b0062014480f8669250621148148eff0a2a3fec09acd53201100de01b8fc5026a3fec028901f0d26) (ReplayFast.packedGroup 6 0x14dc2968cdc8edb0edc6db412d937e04b409d959c8e57180c7388237008e10f43b680bd24511af6a2f86952265190e12e88048c7f037c45b45e5886a0f3481e45db8c0a58da2eacad108a113360b594b2898f10fc8ab445b8872186437390ee88b30f0c48a4457ac821bbc9928745070a153435e872a88ab1e5c9f44453ab8234521f5c64d2ad90f8641b85252b1d00d6064868a800f001c01a899f138e176c44988fb2b0e386446e831712d50de620591ca800f001c4954219921e223a01ac035000e24ac68c89cd11d2087410c88610bf2085c22d845708b21664429926d21f652846cd85e50bba49e201ac827000e086443085f9125623ec4e381670baa21c43f389e1044e237406889bc800f086443085f906f2001c1f1803486f3086443085f907d600d642c88bc800f2164229855b10c2182c10c85f9098e115422b88bd0c4656dc44287df045236846cb8d9b0af213346d6916b1b1a0f842e3855b1b5a001c6c983d9133d001e003864306f23f0c3e8803487c3086443085f90c4622143ef82290456001c31f83e11f864d1c9a2420f815a083a413c82710c12166436886088a7114c2edc86110b2267c2ed89cc88a7218430582190bf2216445e83eb2b6e0644311888310e6116c22b89cd08a656243a589c7131623943c0897a91d3218430489cc8a1314243f1489390c208642d3889291cf0f1ca6148e58432116c44d48e18816069430689f291b717fc06b842d0d1523362a18de28433086443048c5819223060ad88d4917f029c36b809b0045174e0c785888743174c6a583a111a9222e33c86772109209e2d988268433271c2d2821890db16944e348598b3216944e048278b4a23c23d3c42127c1175622a845b0bea154a2e9c04f21f24a4484245578c2e230a2a8c1910b190e861d090848433131c10c89d08693101c3a185570889086610c85f5138d0866445891908b611641a484c912560864305926d08aa115ca2f8da11b2e366c26687a28993185c71384392266517c34a917e8693267c44589190692181426483c310b1132622a845b08ae0f84303860b125651c446088c311f6276446e87a70e82271c2a8886d10aa13244d5831725ce25aa1a4c88b123222fc1f085d30baa182c4bd892b11820d244ec47a7a10a1bbc18e894c8693101c212945f294e45440ad898b12d622b4a728331106220cc41388150f4e0b041a4894d04c25482461c605022a093498e94b501b60962460c4c708aa1c343cd8d23296a479c7f648bf877e25ea445c88b139922f622d84590432182c93648bb8a8a06f40bd92d8916b06ac0da864c91334144086c10d020e008a229c45b08ae114a446c43f0232092a2edc9c70c12115422d85f529c222341f088850eca57221f4c10d29350f8622d84590c460fa444183e307c2176a1f4c45b08b224541f483eb24d9222e44589c6912b1094302926911aa013c3ae91eb0d024212445c88b1231223622d84572b124504a5b488b88aa116c302842510c218242fa888d10d2467a430c4c713a115a60b5856890bb0f043bb44c7a87a131a282c50510ba154a31ac7970c69131e263899e90b3441447d46338c021e5c31944c7898e26f2429c88b1399155e43085568ad31d0c2ab4453834a35ec2298568908b0964965466d8842226406f823701ce19b2417c6010f2618ca263c4c7283e27623f7c75900011c9e23c847700163792281c0710169131e3f7882f0e4e115422d845708b2271c35c85fb0b52131c429885b10d2140c2a886db0e8242123f7c7ef135520be3f788b48e4f1fbc4d5924b1232163c29388951232211442c924b0b1e1fbc22a84571356237447d85b9138e273430686b9098e20bc393485990b2246449586a9087e0c644b548b782ee133a42cc7ef10b222d629389aa90b3216445a482f905e20da45ac7ef124a1c3422a84571fbe3fbc922953290b3211446e87ef27761c3422a84571fbe3fbc92290010d720c644ac47278fde26ac293840b085a0c7c4a6831912d62164875824501ea3c6439348598bfe115422c87dd10b208aca738503019238544bd489f8c025472446d427046d21de301842111321a5411b47ef8fde24ac43b9398908b14bc42248778b1e16f4446887711f5226e3a1936a90ef21dc44ac9c71127115422d85fd02ce57549c1488d8b6e1fbc446892a91230f7c4d7488d92322734354843d1117262c43fc75909111c9e47e898a88eb1234167916f23a2150c2a287272ad20e1423a825e90fb1234ad148798bbe52aa43bc99f2c161fbc495450990be142243ad3fd1c51213e30986030c69211622a84591c5617fc9da47ef8c0246342de88fb0b6e163c4278869139a183442288790fde37fc4e38455133e4b343a0855726ae056c9e2891890df0e847f6484f8b6e213c30689cc909f21d42c789cd108b116c22b819b0ad120fe20991cc8aaf155c2e5855890770f0c0f793ad0eed0df61be82e490571d043bd481187925022402c2c507e20ce4175911f0092008a400d13f2abd0e066a0925107011ef621d9466844b101c0b293a304491ed621286052aa91e961dc83bb076a2ab23cfcfc91fa2128c7e5477d80ee46ea3b9c6010f210a9632692ef018d09de13b82a48ee305dc326476f808e54ac0c3476d8c2613448bf475b8c162eb23a7c6270c4a182c2d28bac8e3757cc31346ff8436))) (q (q (ReplayFast.packedGroup 6 0x188c4478839085a0d7c55992fb1342242c62349838b4a16cc56d491b92d651c448d496b8bea260a48dc8f10fa21564216861b0c16246cac986232b6e03d407b8885111e064442d886910720d7c6308c0b0a5a504c634945f2266056c0bb80c90046125c4b585bb18ae119caed496b8c2a405c2c2879b0e0a3ef248dc42d0c16169466c8c690a5a101c48d86248ab31f44305821b195a14b42fb8625110643ac6808c21058a1564560918318f620b421d896a8ab31f443058cad0bee14b4312888321d6340461082c5110a21a442d9471084232d42d288f1195a17dc10d8c4f0e86517c899815b02ee032406f8d550ab2008c2eb84670a0e329436d85bb11de4214710838b29e926ae90e858c934f0ce4aa149a1885a182c210821b1106223c87588391a02460c32c8c47181610ec8c7496b8436517c4b59546932310842ef85450dc208dc073818a8fa31f444c88b95152e2e942d9852d0646189c5db8317111e2dcc41c89a1133a2dea4d0c2c50786108410d84070cb253942138b870dde54f48b9813504b5267e03f82b4933b09b449a4991916e1f444c894a70c2e186c1ed899d078616cc7ed8fcf0f364874377945f2266551c84293a10a8a53d42c6499d95a62b6c55c8ab30a5a16941d8840727dd26566918c97210926463e88cad0a5a529c4c88ac118f60eec1a0899387b63f324c8c8b7189d263e16282e8931b0fe49408ee09317185c21f90ef22fe06f408c49898bea17dc5ce47d18fa22e545d28bad0a5a17dc3a78885111e205441c945f28e2056c5bd83bf080e50aa4c2c5bb1c41260e2fb8cd892ff06dc9f9497b851e09ec4514975934a5124893843711e20b1410d945f2266550c0bb81f9040a50fc06f802312b3125c2c449318a4a45f2488c1ad0045124e24984e2920b06b40bb820c91df16ec011868928c922de45d927b08de218612f81c304b23b8443047d191e252741fb949f0366046c26788b728b5117e210845e8e371f44185871b10a61bbc145891108322a04225951307f20bac1368b4f120a14b44774905990e316c4468cd291df25d43a747d18616214ca8a471b8516214c1858a810e364fa4488861b0fa209d44ac471b861610e4540861b10a61f441458b4f19be23bca2989750e3523be540828b10a60c2cb19897a90a7214c1858a810f2a24c2429c30b0f2e23bc4829127079a214a477c30b120a23bca2487950f2e0a2c540915112fd23be18589052a522414185879515024544477490586162a043ca890492f725ec5a7497f969e17e413a87d10c4a25d466f4285886603dc142495997622564312497b99ea14dc63689b915c125d644287df2abe31b24b8c97d27da0db24abc26d22360bb43bf8de685170c2c540860505165334b1b895685170c2c5408971051518ce2288611040a18ca4b8c41928b224124b6c359272e421412bc64904ad0a2e302830b051658dca668a8112af2ffc1898c3685170a2c540893199ea0c845ff428b8616255c54085e511de4fa4a1c828b1bf523be3cb87d110a609d4477888321d62ec44988ae092d70544aa1428b84ea1f445d8828b21d6220c477428b9a020a2c5534961803a05449b748ef925618923e8c8ef0fa233c24acc88321d6340461b49578c0a0c2c21c92e3296a0bc24aacad519ca2b72178c61926a20bc2492c1fb25950c2e185941f124925363a281a1070a2b5c976848f242e01ac28c88d509e613722d4c5a90e861dea4a5c3e52a1124ee21f86a8924b33d454083231971243e1df85a908ce0d22185c30b19e5240e1de85ad02d60d22480cd23210a1c943da485995aa594231dc31117fd0c2e4808cb9121e24ec540863b1502216418589250a5a0c5c614430b8dde108c5408935058a447c382804923be0c2c5a7866d0876240a492c911124a0c5c6148b6d128303444df463b99be17dc296863f04ea2ec4312959d01ee223c07a8c3710720b14382830b087632549b184070c7631b2480c901197224ee540831d17fd2406487890115012166900885892032b8466f852d0b66240431392010e0a220c13a8bb12a7a43ac498d1831929243e498890e9273039c011493199ea2a043cd8537201524be8a88bb0925717d42fb8cd28c7f517c0be863f226524a62d28bf4924b2c4c57980f72b3900260d38371001113362d684cc92431e6c805491982d607ba48bc74302d63552489cd9d105924462fc85f71679243eb148a80921b1bc4374802692170ce4aa34909879209b41998d8312fa485492482c702f6008a483c74302d65572482cc37063633d2481ccdf192a0ee4af0488d86620ed4a84463b88420b140bf8d5f07ae09b49a5911b0c760d9a0fbc43f058a108447881f7111a046423d931121dd07de0d4817703ed240642c8cb891ff103c11548a59a0243ac441860b114923ee20a91248e7b17c439e854891f3180c478842102ea08dc00a88b691e31084ab748c7918e48f4a4c47af8c161ebc68048ef8a6e4652474c17d01ce513a472c429192919b62168bb08063180c3364007800e00c2016c0070059002600380088f3b001c3ce47a1800e1e8246ec4210e5522f635c8778871310dc20a82c50712449a145c8c72306304a13bc2770515224e06885290b565772438d0bb22da421a436c42b186d2186279930090b30c5c61b485399261d64413cceb00011f9e1e98d628fa3) (ReplayFast.packedGroup 6 0xb3a672c317162d33762e38ffe99832be46808b18968314dc2968b40992f05ec64b852d1685325e0bd8ba30c4d317e2d28914974716945a54b2d8bf204b2561c5f90bea2cb2524ccb5189e539c599494187f252721a4c67d0d95063618b8c3282671b14396403b82f657dc1a4803b144a2a343118885111e1f7c41c8a49174629d45028a4d02e24f8a01dc17b069257dc01d8133091a0e3c0c68c5f192d06360bd803b026612341c783492bee063464b438f88461bbc3828935223e147402491de831b16944a0413382f633c4561817b084600ec37786150266317c3828935223e01248ef80eb0612007427982a3031a148c77b857b05420822099cac302f60d24211803b0dde163c66081330e0a24d488f804923be03ac184801d054606341c7820a9587186c0bd85c710fb260c61f4349807605ec900887d0692123456181b30b76568c23a85df27b52b0e0c48841294e27e61ed84c71e4d0d260bd8a670692297452d8a4313f2296429291ad29cd0d265338a7d14ea28145268a4114da0efc233817108560d224ffc61b13fd21f601d8ac327b6177c66e887d19c93376a5383db098e3f6a561c03b240205ec6728cdd1a062b0c2dd94a707b6131c7e6852d194e2cac625888d18e92b0e23a81c503662b0a681c58f157606cc23a4cdd9a06317eafb812b18be337431386230a5a173c44d8b429a07163c23a81b3130533960bd8ce519e3232c4e88627110a1f7c675ccad189e557c5994ce5807648040bd81332c1e189c66ec88f107222143ef812b18be539c5fa8b18826716bc0994c9d8312210479b4c97972a32b46108c878a5a1eba62fc3171815316e6528ac1189e2ccc2d88dae871f06440dc838e928333645d68941169531467f79001094612c47ef80451cbd27ae9b991eb0dda4a9c176938913d53106246861508ea096408d961c972f14b45cb4c3f83123cbc7ff85330d5530a60229290890b12148bc848300c63f1c34b8f01272a40aa5fac42b06bd2ece2858572949329745248ad114292e8e4fc94e714852cde532900a811f023c59b84a32c592cde7f984bd1cb9023e7ee8fe30962396a01dc03b011e18f62dd863c92cb087c9f54851808a013c10541ad8e921cdc2c1408fa62e18f4246803b02f6156c0d694ab0a8a023a426d4ab0f73150c2468589225245ba0d6c48d0ab606b4047d0171ffa12740ea80b31cda017424288510f72023c9438029031a3cda3c4c27d05d518f6532931720150e3eafb826b0b461d6c312888321d60dc65d690dd196909ae5cd8dbd190504ce6528317184904ae65a8317186900ee0bd861b031200ec420879b1e6d00ee59b848d093a05ec0c4861b0ab62ecc3cd8b9d1e6e3ff41b9890b109221348a28371007639b402e896502563dca01dc49d09b6137c7f69021201600ec2968d688257186c59b8bb30f3605ec169849d03123cdc2468ffd12162124135902f2bee14845ce94a70b1e18540c8857d038e06fc000812b2042137c8058e6d0a5a14dc099948b174504aea51861b173a1e6c6d882d30c7a409c48687890676462c279876900463f6c1c795430156461c171812a8c7b402c29685370c79242e2ad8483090a1a6c033890a84d745148b48b9904d63fb49b98fb29767186c3cd8983202d27fe2e389fe966f186c2e3817b166d2e761ed84c723712cde0c48a651ffe3cb435585a30b622b6a589c7370b1927fe0c489fe95e758bc022879e93ff299c4208f2e93d74b6c28d4841908227fc4f5816514912b761eb8d6495af13a4271867b23d52b46216835e84771084011891b02fa08ea527c3c3149d2b0e1ed84c71f9d2ad617782ed009a3b82557ca651ffd2ab621082369247182c4914aaba51e16320dbc1b7035a1f1a4c9c4c71325272603f81f490c3191c842455990c20dea263c559098d1e96a5383da8ab31e942ac4917838e06fc011490b800215f47b946f984da4392370c1311cb115661e183bf1555131e3d28ab5078230fa0bdc559151a05ea14ec3b114ad05ee2ac8a7d14c6131c5128a1b24ee10b4447883906be2934a38861b132a156453184c7143610b453e8a2524ee223c41c835f149a1d1444387ad0e8229d42fb8605084227bc1e192fb046e1b843bb8a5702f60d8c1b2891b0e960a72263c55914fa29d42fb8a630c3618fc4f783c3098e29344858407148210ac1af89151066173c4348916898f186c4ca87450e8e131c45d86f9070a272412f8390898f298c3cd8a85285a0c644868a410e12131a3e3c91b22650a760e383a90f8e0a741fc890d21c92a9e5339016951b169453e4a898b4a16cc4f54a6b86660eb24f6c3330ea63032073c0df01cd233e31388cf13b314b467142cf84be151493c82ce93a70edc1de8c4681cf039c12c49d18a6632724e6c5e1018d272e16289ba9393039c4e3c04111a9270e0c5802301be23524e0c5430e7d26fe93c858c937b039c13782ec937710848ee490b858a10fc10d89951216550c9bd81bd113926de2d28cd8936b0f5c136809b28dd26ce20395409343223c41c835e922306dc48849398a6e317a48dc0df1271242e210821b058a10ec8b9890b0f36348ca1686f10e91242e3778935210a1a1c3a447d18dde447a2acc7d10c16156448d890b12d6260cac9862301ee221c3eb89a1078604c49cd81f493432aa4191899d15cd242e4b589830c16)) (q (ReplayFast.packedGroup 6 0x1da400040e781ce0724a18803a839309ac01d841501ce112421a8439084e0fe41fb86d90d7a27ac899956b01ea123430a95ad00d602cc90581c9244a1624afb858f1aa22e1c5d68af9111a2dea4f5d56b1b7202f48fb88ef2a8e583235ec03b01ce105422483f907ee1b6435e826a90fb47e4a2f46bd891a4614651928f13d60ddc05987b884d700ec073826b286200ec20a8449087210d41fc85ef00d647cc8fb877f05d2299415895ae84d700ec073943100761054073844904d610d45328fcd1ece3bd469e8d431f760bdc1ba8c168ae302d40388d3c86ef09bc918426b8076039ca188191007610540738449086a10e421383fb06ee03d46dc956b00e61af443e80230f0a1dfc94880c514ca15c48038fdf1ffe57dc135854b12462daa1bbc03b01ce105422484350872328c8cc80a7122213cc6b08a652432489477a8fcd1f7600041bb82f7182d34c63a983a89a4f150c3ab45ef8c2a34b4698807500e6349c4ec85ef069134c66968d3124161ab44ec4d4f92fa446a6a6d4bb265124762a1891c9a9709b44b84d2da29e34b26a4c6151a761474947858d0ea6330269ec6150a3a4a3c912858c9a771234950406d837e01b2698d161069134b61a486a5057924763a8891c86930af41a482b493b30af415a867d25ad21f677086548c530ae4a019160888f47dc17440e780761e5443e803b07b2186c31485c7088e1054073809f01560ab455191f723820ba2073c03b07b2186c31485c710fa039cad693892b5a0f6430d85c7091a18542238415043a45fc0de8aa30096139415486c10d8e34b420189d92ae134b6164802713b315dc2ac853713b115667dd8d312009039e1e983d9088e1854620917f0ab2039c05595ac988355acaa3487d80760f6430d86290b8e0f4c20a9185194602ac26a887d13d7185428d84f32a3121f64c887b98436185428e92a1297608dc8fc94330b1918a601d87b91882111c30a803b07a60f6443e86c90c52123427484e1015627aa694d20f2c1a34a261fc4bb1a752a8e30a917f037a097a3dccc410076111c1e983cd07b22a8c31487b900760f641e98c41154610548c2848d254249a44a14629882a185c713917f037a30fc71395ad017a18a402591648f734d943dc8d48987f02ac156898d04b202f41744aa3954630fa620c03b07a60f644c88d2d1a7a1b241e983cd07b21234a5584e9015631048fc8d4925424b8a69ec03b07b2583c69e45598c2a45fc0de85589a7b260c7ff4d2d80760f4c1ec8d3d1a5935269b294aa9a7b52d4a2f899123f252aa698c49d091a4c547f74d2d955e2a8e2d98aa29a5354ac0e4432b955e3f7c796832b1cbd349e03a806b057921be713803a8bdb17b44f6426b90de168c1354d0b87fa0b1cae74d039592431438b90cc95931c4c38e90c68ff7087c3fd4aa38c362a8c18d8ac899e3583493047e98c161fa46804aa3954a168c5514cc1a9761c2a64bc4971dc13046350865107212a9eab58db9031529de177868305d1242e30a890b080527b6aa28402818f008c48d80c6921755142c18587092e457a437c75b0c4a220c8758d011759212e2dd94aa8f8732d462786c3911a31ea242c33102ca552a0bdc4c5097239fa054cab915b640fc5484063837a0cfa01dc06314c600ec03180a9201504ae2d28cb4807705ec01d8c97262d02a62968cac80c702a4031890b0e0a4ffc0bd803b0152242c6d8812b22a228944168aa70b1e1b0a031c03b0152242c6d8882d058a0bd4095841b068205ec2ad8b37093a12347fe84851092212c8b487c300c609b405bc2d31f660ba456c886e80c7106c17582ef1bfa09e40758f01016e018c080490b815200ec4ce93168d87579453b440187f2100416489ed1dbe4aba31ec40b13e902a6054890b0c7a04ac2dd9601201518f6485803b0c7a115c36180a8921700ec054863d02f604ac09c86ef1982081c1018b408c7b02a431e803b0152186c98b8b37093a48747fe890b109245a4335c34105a609b47d9826501fa19ac7f684d920411a2690780f2815302a480b812b151902a66088cf11a0600ec8a5817b0c2a04e424680a90d1202743778ee109e637f428d4d03825600ec5338a7d14da29d4233838f1fc129de311888f107229da678d317202e04ac2d28a39063229ea608c17b025600ec5449017182233065448139140a27bc53e807f08160f0c9be4c97883604e4377826d235200fc8f24c1182562a2498b90169683106c6c04a77940a23f452b438f88ee1a1453b42cf891a45ba096c5b315a504ae167803b133a186c09582cf071e17e4096803b0f3636c44168add174a0c8caf083b917092b762148b86919f173ca7042cf82560e3c2fc812d062e2dca095c2cf24020b3c1c7840b00762b74a53831702562d0429688ed227e233a5a0d36318212b76167838f0bf200ec41987df2c0a032437791a892a30964a2d48cf8c4e169c2d18aa915ba3092167d151071e186c3cd88cf110a1f7c71590df109a00ec1678b36919f04ac2d288ce924316bc662491386460c5c61e484d99b2059c569438f82f6254464b888321d621342468913071e3302489c61b02f62d04490484d82f6254464b888321d600ec59a8cc1122621349fa8cdd07ae3f3266ec61b19b925460bd9151062e2c62426c3b916510b3e2dd848d043a106c0d995a3109a177c1998a9b12a2) (ReplayFast.packedGroup 6 0x4f4219fd14f22c21c0428e40e7856e0af402180b480f30b14073402b807600ac19f89a5067e00ac01d8975007600aca248079088d0e2602a838b07e90cfe01d802b29a600ec0159127079a0e2403c8a2515120cfa1c4d15100550cae05986c9071100ae01d832b07f6586c03c803b07f60cac01584151ca2176c223ca7d149a28144468a5687f70cac01d9633065600ac01d80790bb61bbca8589fe867f27bc50d8a7d149a42cc52b432b80761e54015430380b2075c6ac402b807600ac9dc803b005601e4b198c9d0606123430a832b07f226ec01d802b2c66105422589911a46517ca7a91f90b190cae015951300750c0e0158b3685c31054a0b402b80761054a0b802a818b1d44a9f402b86560c0c30a802b00ea4e548a7920a80570cac181803b00f200ac03591c123ee446c17080b326ca2a9c246849d024e031420a91f32ad636e48e98d35138621040008f2b1e36220479242e180760c0c19591c100d647dc88d8415088e47cc23286152ad603d403c83fb0bde194419f82e114de299c2138d5114350fee09380c50076105422384950e2d00ae01582b5057a09b41fd86c10d611c5e30a91f308ca24343c295528d630cac181848d0c2a55ac6dc802b007617bc00a88ef06560c0c07a802b00f24d945378aa70ab2394c4f189e713be10bc49145ef882a47cc903920a87f70cac181802b0bdd0c0e1fd83032432453c28e430380560cac03c8559060515c68b58d0905d50dd644586ca86073bd47e68fbb05ee28c41ba830287f700ec0158415089215c438b83fb1c461ab4358471780761054015844907f615c415e86c10d63123430a8e231a764a3c66045718c2a00ac01d841514ca11246ce85711a864a849478d4d0a3915c64ec884a80570cac01d841500560ab42b8806b088d15c601582a70d6200ec1e983d9065615c43b4809f007601e48ae848d093a34ec97188410f7115c68cc8570805700ec1ec832b00f2105401587170ffa01d415084468ffb0f641e98aa7091a12746209389108238fc7958eb111a63c92015c02b0ed21ff23dccee91e564ac47924303946e28241818a30805700ec20a807906560f641e986b10ffa123424e8e23251e489400087b923f234a44208e3f1e563ac434d802b12851ff601d83d90e2d0df634e837c8d6300ec1958079088636e413786b101560a9c01f804514ca3eec75f8fdf1f4e3bd417b8d908d6300ec1ec832b241e36e43b4803b07b20cac907826f1b7201e4169961714ca2abc72f8f671f4e34f48a784950af20ae47dd86cb00021a74331837c8657529c01d8439082a0cac2244559950a14ac53a432b90de00ec21c8aa3007610544378617087245fc0de92810ffa195410e83d313da346403c802904de0ddc4dd82e9008e012caa187852ae2558c93c86510aee0004420832b22c21ac42ac47fd8c2e00ec21c917f037a346403c898d0ffa02ac1599617121615ec55747fd80f200ec2648d190c2e10e48bf81bd131a00a494083d30ffa0aa48a791610d1a242c24e89438312210471f91b51e55242e5328c5114d91ff601d84c91a320ff430b843922fe06f44c6826f00520b241e9807905721c5c24e848d0d8e1b04013870b0ffa0bb4023804b0ab2250c2be884100021ac671f8f250d623caa3fec0790efe27042be8a892b291c5e03c861b2c2e171c557463985d20bac06087850be101e601d807927d218e200fd42d0c0a007a347cea11f2e075c7ab4639807601e49dc803b00f21054227843905a6110c228863920561a3c780956b07a60fe438b8b37093a1234aa38ffd27124c5417482a11f8d1c5e9ff925b2a691a3e17d81311cda0acc15390211f8e1c5c34787fd1a71212e696851c8f571a5c24592271a651e2669385888deb2444425401f803e243231cc07900764ee431c46cf8d9e1a843d546398dea01e401d8789121602ac31c894f8d921bbc3994447a30e111a31cc451082a0ab41e987570e16528c69191df0c71242e37a87890076105403c92f724b51e2601d807908a21bd401d841500f2112c9ca85150f12242c35082af0eae1b24385490b89ca4dcc15c47898076105403c8789055e242c391929e92171e2435091fd0d951e2637a803b082a01e4225939505722cdc39982e72b591d5e1648dec8c7318e417446f580f254da330c48d0b19190e1a28ae287130f6415e40e78532190c232840280f300ec073894700f10e1e45182990cc10c9e14d8d3080f3039c01d9127086e0b1420a86f500f2550c8b98387071a0ce413d894f0e120e74486878880f300ec07386f5064e12348a89127086e0b14aa180790bd6150caa28d990de20e746e440798c2a01e4091915f0b1a1cec894890b129d0c9e01d80e70dea186c1c483268deb015437a838b8db633f21c4d127058a10541c58389070e0e34a588515129d0c9e073803b224e105422187570e0a253cb07870d058a0bd416982a11aba34247d383271fbd1d5e01d80e722a210dc30d8a651b3a43a420a8437058a100c2e3875680f318548f788a30e1201e492c858c8c870cec14d86429217457c6b7858c8eaf185448589ed0e7605543ab84950b090cae30d8a650b8e0caa1adc35b05d12a762fc8a9c9ac30ff40ac8ee09aaf14dc6714769891a4bfc3b44d539c162e924f5cad3174a4bec64547699a9234f235ec649225909ae38b90048393)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26aa4f6c42d0c16260c48a49e78812101c2058aa11566100454840a981fe149456589e701fe14b42a88aa913de04542ab8a9b1a76388c4d586fd0e02108c377853b0f222acc3a080a893cf03fc4e4c52b15cd2706204845890bb182c42e44598b6611624d2c42b1859230620585f9025a116244bc5f910bb102c48a47c3891a18542128d23285a2534a51864704aa47e426b8b128aa3154465645c58c2a2aaa2a8c0ff0a5a298c07f8525194a23043e185f71582225c42e8d230436181444b942d0dd625341c585eb091a18543e194870c3630845ca8abb0866171407a82450fda1f5c62783c1196a1d240b587350aa207ba2e2c94d189e50b421286051c461f040c78723032239a41218895196a1fb42e2816b0fae475a4a6d42d0dca1bac30293db1a46185444a894c92eb3544adb80f503221f0242ecac1091a181430a948718422e5455d84331aa256dc31180f50322221c711928f0f5a1bf438087250b1a421429d874b0e82217462748c18f8617dc560948718422e5455d84331aa2188c07a88850fbe25d465a47c3995a03fc2968a6301fe149465281151536155c46088970c2e08742468d3b1c464a3ca5d87010f86250e20f81a10f19230607f88970a4a14b45318ca5022a2a6c2ab8617043a123469d8e23251e52ec38087250a761f0e3e18b32912f32b407f852b197d1da6adb8d51032203d43b4483b9522344c55047c18c2a1234711928f031e1632200c61b007603944ca86ef112d03fe3e08425118203fc21684010c3630b455485b3138217dc31392fb0812101c4438c171782302c3eb87ad107524de2fc85f716211f0620088c101fe10b43e040ff880203fc5b9483b866600ec072899511aa1d040ad836306ca330c41d48c188023082348c40b21be0764a6d440192d61002223c97d0e82056c41d440181fe250c348842b08022304305959d0f5e189407a888321d6460c12183110322111c0158a06888f189444788390cb2221c3d687d70c3616cc4e084050816242c5f98bd7179e111c585490b8dde242c6238b23132a03943a088d5028a0bbc176815b055a0ff41fc883a9217279c49b8b28918310ac4e083170622101c2058a1b16c62dec4858af88803186c3cd882b0c165674312888321d6460c200802b1a8d10062158625111e20e432c83110786269418c82fb0c0a50b46918c9b180a31c4378935f0e8a0f2447a840120f120ae18c8bb68d23309c4a188c1086603fca438625110643ac49180fb01ea460c3d786911055225eb0888d48d231c34a438625110e1eb43eb888510d220543ef8a63195a2aec63d89c917be344c5998447189e11a465a45698e4a4212234c40d07821d0c0b585690eee1dec1a781f5007a11a42338691112d111e30284470e021bf429d81a10e4a348a223c61b088e388c2e38e1293932aec30d89ed189e26e41e08b3301ca23540a2815b139127b665a897513cf26543a38745070a0e424bacb3312ea051a415c0ff290e189444190eb128623048c18c7b0866090c0c8892301ea221c3d68cbf137620ac4c6c31517bd20ae65f8ca50d7216cc656861b0f362634627882b18b526ee24692ff1a91263665a8ca5071e4ab2460c0ff172913de0c881bf03de19344604447a902181410d8615112a13dc2f884f3088e1374036864c90570f0441589949287212c56080ff152e279c3058625111e20e43d78943131a2ae44dd8ab293cf182c312888f10722fd24ddc311154210ac3058625110643ac1218191126f1bbc19986f904da0f241fc82c9126e0e9c3a981a0931b230c56049439366230c559831111fa27bc5508a9112171bbc07291a891870c6457341938c1617dc31288850fbe220c87589a31c5203541ee89230486064c016456f8292401490c8fba81ff15bc07f88c30056587c52048c38c2e04544618a9b115a1f0655487c11631212e2fb85f5159915be2b7802b01fe0c444dd456f8c2e230c07f856f1356212c437c311161515be08a8a9b0c2e230c07f856f109621bc37785b30c4e223c41c890a90df0c645aa484b88561f0620589c08adf2a4455c884b11f903fe07f87c089ef150c2f5853f1b9212542b782551c1e421c27b90ba8da71e6ca168d230cfe1bcc32b86d325191f064378a6281ff185c4618b33158203fc2d98627110a1f7c6eb433f9a262f7a07fcac1195a00ec08a8a9b131a08f459980ff1576189c44387d72b222aec01d8115153606440e189cd067e31dc0b3894281ff04a430d879b0b66189c44288870fbe1f5c63d89cd033a06544cd8cb51346033406a87a10f8203fc78b49cd8776523465a49c78812472a4e0c5b3078646424ddc317145d26ae1888aa0921710ac32c861713562c8c8d4826d01c60374534890a9357102c6be49a5885616cc1e18319122a102c5aa498da7ce00ea4bac0c91345250e0f781ed075e131c03f940a89971ae423384ca921709648bf4183830a446a070c6171176060c07080db021a096412641838c2e22ec0c1889904b204343c248ef830a0bba469c9ab0b0d060e20e8183046521be01587b900565882425c83710ce260c31347fd8ffa307c1908bb88ffb0c6c1898bdc8f73588c6104785a1de0fe44e6931c8e2f0c8c6a3831d177d140e1fd85028d6314b450345ef97e629d418e8cac888f137446a404d84fe013402488d487f700fc4e3438b8c2a) (q (ReplayFast.packedGroup 6 0xb145fa85b30c46288460fd4c31c0e4d4c36d86f100aa369c6e18185021e385a5fac1171e312c0e5818b9a97bb17dc31188b91607045c3828e22959328b43ca9306945b35046898bce9443220c44290eb0fbe460c501cd41188d0d6e064835a937700ec4dd8437022e1c14a568147029200fc07849bb886e0b14a3648578bee219c42b9436937322a437947338f2a106437782eb055e1cca397d4f30832176cb2086ef0e5e2be45d68b7b111a112c5c3472fa64a1d141c2872e8fcb028c15c46cd842e1f94a4442ff85fe436416840cd87f2288201dc0cd185a25ac01d44c98bf22d0a1d3c5f517d500ee0668ad3074e033401d84c90b6603341d3802b0d9a29d45f98b4329121f7c4428d570c4d1b36366803b074e0334264ca75025a13246a946cd80760e9c066802b01de29d45f98b430f2a1b321d3c0cd185a25ac01d89e1019a2e940668ad30b6603341d392fb2b32575c07a81911372322c4dd88c0937303346458191074e26ec66e43a780762784066896b025a2e943058ad313d610d43ca9307229a31846868b4285f70bec1d3494d929a2a5a2b7cb2925f62a421d3c0f50add0cee1d383a907fa0ce419d82950526097447742f995920bec17c8f028adf0bdc2b7494fa00a0be47dd446987f602d21bdc1c500da0dea066c0cd117200ec2348795019a186ca684469819a22e4234427d830a243417782ed05923b8413e802688d303343148468929b2be46d78b7a8f872ca46898bd68c5314942958cd088d3033466e419da1ce302a066c9830bee26e42968a03033a289431188870f5a1f5c4428869102a1f7c01d80cd129e1e543868a1b145e27bc5208d1308662814adb8d51129a017c526846914f9067601d80cd140626e40ce87950c0a4b8ca5a87c2833b1e542fb819d15522dcc5718b190c164c1c6868c0a833b17dc4a78795091a10640ce8b6315f22a5c3b487e30fc21f7c404886b110a188c2e786290eb51e2e1e0964e8c53104406b82c30f2a10642fb8167099a35542a98b7b0e8213ec983878d0f160b7c8f692a104c21c8c08880b10c51253e3ca894e940726e4066803b0992278401580ef13c213243ca802b0a5a2c4c4f78a0514fa059c7599633031126e6066803b0f2a402a3b4cb631a262be22acca031a2628b2066c0cd0ed214b42ac47699306033401587691482249e61e832117811da60668769005617dc49387e912eb2a144b3c315145d249e5888a1a8ed3189c44287df019a00ac2fb803b09922da45888bc129122c620cec48d086625d46a880f52541033601d89e10bee03342958bb7187a2b9c2d98768819b00ec2fb80cd0c0a34ac4c189e1033a2aa42f28ae2833b1da40cacb6303270c545db40cd8076278409480cd15522dcc4b38b19032630d2066c03b13c217dc3a788870fae22143ef89830ed22be45d68a971372268c0b380cd16f603544f08927025212740ca90e7170d06561dd81ef03ea06740ca87a116051da62198768977f06846f14b69940a28bc544933896273e0450280d7145d2c46189831b18092b8e60b92fb16e52b2682782f71e2923260ec88c88f5701743d540c79dc2031a484c4211211241e1e1890691c310c447043eb801e0faa112c3bd044921be2fc8efc88e319d423847fd8c1221ba32dc0670cb51c5e3fe81290e2d1bb638f8ac882671bb40994485881e121256ec41b2829117e1eb845e959b1644a5b445b93c2116a049c69f012520fe21a883e955f10b456e4aab8c0607f23e8c4230fa11c6e015871a95470b144c049f3887645c21add127058a10dc1fa841506b519a633492be90df17d4a5447c1885a27ca32dc69f25d10bce17382f28bdf0eec70f45518836196a26bc60d2ca903fe24f91368153109426b403b8aa200ec07f85ef01521f044378ba50c1610064b584008f8321bc3e0490b88461bbc3c844058816116207fc0ff00761014460ccc50a62338a202c551007602a42f7886f080a2e944b5860b1182100622c8409080e2fcc2008c6091832e9430588c1168510162f7803b0aa221bc5d2840519b121be215842d16d117be2a8803b015221bc01585ee90df155c4d287c196861ac69db8cd8880b17d42d2876881532b4c01dc0ff0a4a154405486b110de1f042fb8a651736182c22c840917d200ec2d9860b0c46221c3d687d708b2102c20384052b6e0644ac980f525f6186c48547c18aa21ac453280a90bee03fc29687c10056289422c8409145d2996215842d16e51f060548551078616cc246886f0bee29943058d512b6e116431180f5032210144438d3b1c4617143e087ad0e4a1d2c6fb879094cb02a4358855114122dcc57c93e714630c445b14a09a76e2eb2437c0ff0a561494668855101fe14ac358886f015217dc2d98769176d21be215842d16e11ac605480ff0a5a14942a886b110de29b24ffc409122921be08a85571536440459c93b719951ac64ff80a901fe154443786b0920710ac52046b180561ac407f486f822a388c38086fd1a762a6c2ab88ad14122c6448186ef10dd240e5a583c30a760f6c0c48b23120605ac27d8f3e94130f0c2fb93b7123e34446348bfb0dde14ea4ffc0a901fe14ac29685510ab204542ab8a9b115a33bc9db8b5493db10a464d40a981fe149456580ff0a5a14ac2fb80a915ce27bc2a88a971552279c4f683af077e2acc36480b11ac6) (ReplayFast.packedGroup 6 0x5b45508d130dba2a4430291330192141c276861521d2065e4b2954682db00ec16284150c162b9c68a88850fbe14ac21b85f70c364f9c5488bf5157210c46de8923032203d40b68543064a1cd439d81972a850c9630a88d282db228c8f786ad058a105421b88a1121a032447f8ab326a6530a0afc16d02be00b20e3c0b7064a071c1d2c02b158227bc18e8aa0873721bcaa341c780760c9430580b715822f744f3842d1106223c875883921ba0914a6d9363032203d41d794ef157106fe16085d881b31c0ca2240c583123ac205fc77f200d02de05f80b7198213da05bc0bf016e00ac06280d916c6039e1908bb681b3031405b8a1a818b02fc05b802b0c3603143cd8b3701b218542469133296a517ca1686e72c26062c34c83ac818b06fc44190eb0c16460c05f80b700560e6c06289bb06422f5a062c03b0056182c44190eb0c2a181410d8437079a0a341cb80c50ea60e94073857f11521bcc4458683056d039e3a9828d13020c24a778dbb24de071c2be85810d02138407343a5a10a1c1c0d08027111620621cdc1bf0a5a02dc01580ef16263afa06cc02b01de03620dfc0b7005617dc3d880b70ab2105c10d803b086e220c875860b23062a2452b83cd051a03141cb874b0ea60e940df81c70736100c6ea82cb1116008c1fd82bc874b0a3444387ad26fe29341e087770e8629f21cbc28d28d60e940c89099072d156644287df017e02dc01585590a562da205fc0b70d2202dc01580bf064a286c5b1831d172902fe05b8325110643ac30591830b62086c01585f7007618142129133296a517c6829613017e1ec40c5886f18f60c745eb486f887647323d8c60b14c628bc21689c08b6302dc2d886918d22182c512852d0f611a462fb86230c4a14b454445b1816e00ac44287df0ed2223c41c88850fbe220c87580b7005616c486e8691140a19fe18e8b0a8b6302dc19288850fbe00ac19f4325a99a00ea06ccb131d9502de01d8325016e036427bca930f61036643785b0816f29cc4478839133213dc19280b701b200ec30d879b155e196433f8b7a952714ac5db467f8c3650b4691867f0e8a2a4c1ce8c4128be171c1b2836320ea23d41db8c9b063e2d6247ac2c511e929ce4cc84f7064a02dc01d888f10722abc32c8b7b022e1854382942925565204279856294d70e3caad499981b20c945ca45b18c4e16c458144f789ee0c944cc852b0f61266601d8bb70f6221be2928b028f632a4c31346d38ff6062a27bc6d3111e20e444387d7110a205419280b701b200ec30d87b10ca6102427b83c3088a0f945bd8811920e2eb227bca9309ed1ec69f38b628da702dc06c87b10e1a1b4a3d8c32501b200ec2858b928f3b1e743d844f7884a181421d821b066619ac91d84f70a7609542a18751177d13de199843b0e061d4c1848a6b074a043c1d784f6864b17dc305845d064a02dc408860b110643ac8c18c9b01b221bc18f8bd71106223c41c803b0c36108416280e511ea447c302899926be26524ccc42d0cb2182c8759183188d21be408860b110643ac8c180d918f5204619280b701b21b4e01d861b0ca710ec10d81171e321b4a1d6c605285a1b7c4a14325816e00ec19284ef0c1617dc1d6845d085a182c2fb888321d6460c4e08bd6875b182c2fb845d087613bc2128605085a182c10d8883111e43ac41c90dd048a064407a8653066648ec3358309075a1c0c3a882550a7519ae10d842508760ccc20182cb24760a6c14c81a109ba2042329c42d0cb2182c4e08bce8bc710ec10d8421058a0394539917314ee385a192c0d9064913be07287d0864b00ec2fb8abb25f6142c63d4169863e2bfa080c40b020221bca6d87dd03c25012080d0df081621bc0f394da816f02dc63b810102d1065e2f18998820302dc06c8653198102de06c8c770076327405b861b0f362e7454990170b8e04a417a866b0fe21efc08181171e0102de162861b02520bd43cd8b9d1982220c44290eb10b6106c1a082d30bee09b488d82eb01921b6c05b87f10fea1efc4078329064a14ac86e959d0a0e065c27781009983182c2fb845c993b2fd401d4c7798ee03645048cc118ee327401d4cc198ee03646608a09970e2be45ca8429141133063058c7701b217dc01d87d101922f74441888521d61f7c8c18b292c0a31ea64ec60b107e2f7263bc50b0075194e4418885111e43ac3ef8839067e43743488b0b0786194a19fc33f1665316e6898bdf27062fea329cd130ca62cca285c11729d9036601d843701b240f41e9803b01b2186c302945f296a10dc81e821b23f2062c2a281170c2a48fc2f880b1054e171c184850b0b09310608b8e229377220c8759183193520fe441888521d61f7c8c187c281b300ec4dd80d9107e05a260fc8e31a2520fe21b8415058a16cc5db852b183e25320b4cbb70ed214ac47140d9937600ec2fb80d9107e182c0948b551a2a16cc44387d70f5a0a341e688eb07fa0b2c16692af02d2480c3a98b23038e06fc62d41698782156c1fe92af24061d2c0c885810afa1de40f781f320c6410c35c8169236120fe2d9856e81b3182c01d85f7188203642d992fb0c4622143ef87c281b3182c2fb84190b66188c44287df145a0ccc1e38c77107e0884ae880d9038e506a63bc3c706660b2c1668cfb13e6071c0df875318b725740114c418c1600ec21b85f7082a))) (q (ReplayFast.packedGroup 6 0x166ca52852d0c42221443487df19d6313c84287412a9e32d22b6c333079244ac2688cfa823f0b1421e84210436447c17580df00f2100c182811f100915ae21e82f089f30c2c2cd861b0f365942231c19d0076118c145859b09f214b430d85c11ffd112e3ca844a85e31814a5a82f128bd13e601d84630bca0a2c264c87f14ad118e01d8463099203bc58984f90ad614b460f8bff0c122a745fd456b96aa0c8458544f9962613e42acc7952c6513e629684f9169e10643ca844b16521d643a68ee689f317dc4718a2c899317dc231871b0b3614b43048621110e1f5c44287df082a0b842648559165213e44bb4559882a45ec27cd63307a6056c6a544c98bee166c29686090c42221c3eb88850fbe220c439881d09922c8c59483310782067c3a68383135e58542b6842f0ecd1326476955f07ba0f7c4d78c4686e3166c01d837088c717dc01d8a051502468444287df1a2628bc502803b1502468444287df1a82293444387ad0fae166c2318a57033e1d341dd81f32b1a01fc35a87e688c700ec5408a05234222143ef8d41149a118c20a8d83078e342c0f644638b36286c808839b11ce29021f3c59b06e3186c3ca965083db255cb19419d86e206742318cbf03da454461093e7131907b601d8371033a118ca528cb90b3617dc65f852b0c3e221c3eb8885100e220c87583e3172a56cc97d8d4507ce0f7463d80f50bc62f7c36e819b0b3644cca2f80c902b60b7c1ad81ed04c20ebc03f947688c7278420b85f7007609d42f284630a5613242cd861f11062214439885b09f24f9c8ea83af0ab22e1c5b1819f0dba44cc06485070e9a15aa2acc5f70b36187c44387d70aa74e6c1ad44f98bee1794231852b0992166c571839b27ce0c545b144c9976223cc64a4463993633d45db859b25f50d6e2cd950c833b06741ad859b13c22ccc8d088870fae55fc63d819f13990d6e0ce803b099106761b885f7007609d4231859b0c4606744418885172a0f8c87587df1a8a4bec19f80f51e3231ea0cec275033a0d6c43f8b8686b717dc2cd8623110a1f7cad9839b0ade20fc51083dd15c60d6c115419d84ea166c0ce8bb70a56439c4a6419d8bee166c31188850fbe220c875839b1a8a03d427c819d16321064a81419d8bee114c6a0819d1e32439c5e744f996aa35048738c7088c709d42fb8cf519722d3c5d88d151106221487587df2306350464a90e718d908d621e90ef049617741f481bb0c9a40740a0804104690e9ea5a887c86e30e9c8a885f700760dc41d394cd294a16cc311888321d6086c65c8b952b664bec6a2842718f603d4302842508c60ccc335923b06121c0c2bf44638bee188c0cd88870fae313c1e093a6874f0dc42fb803b074e52942d98623110e1f5c2318cb927ce517c244815b12ee31ea244d13301b6517c2128605043610f41f4864d0ac62584372886088c717dc01d83e3074f00ec4f085f7074e166c49e875909122b8a1d3c275074e220c8758bb1230624f464a43a78bee186c4aa8622874b04441d24371874e0dc4a668b3286e30e9c2fb803b06e2087421f811308c652942d98623110a1f7c6a0833f189e0b148aa8d5f0836370c12d446393c20dc61d385f7007609d4a6685b30c46220c44290eb0fbe2e5465c95b303360f74714837087c72e54610839b19710e9e2fb803b07c60e9ca798b3287c717dc01d821708c653cca5285b30c4622143ef8869197232d42a081671c52268c2a983e309f249b2231c5f704ea15642d98623110a1f7c5718463073628243b487950e5d156613a85f70c3616cc6868623110a1f7c2ac865318420e6c5ca46538bee1e5456493070e5e0e6c605455999721e5498385c118c606247ad44c993c232e2244c39b09122e1a231cc9525f62ec21d3cb4f16322be41cdc4332b6500ee05b803b15a5094e2148c8a825b10b45d2403b8ab20e9c0158253016e00ec2648652807700ec1d3802b025a086c302842522663414b0982cb073510062048407178d0e9e01d846304a604b405b8401078616cc9f3869108122f445ae83a725f51a462648445106243ac6458be11749194e5f98ba50812182c22c876d0bea3212264c429085a2e0222ec42d0ed9100609684c90076186c329812d04a6132405b8ba50c1610b42004253899202dc656412d84a604b405b845d13fa00ac18e8b0488bb02dc129803b020245445d24253899204b401580b70076296c5ec8b2b0bf252243ef888522a211745c54101881617e4305842d0202188c48a88c92b6d04b601d8691087e044c1298191099202dc6568b43025a0f0c205938719b116c62d884448d23132405b8cad16862e94096842d078617e442e445d8c161172264c0b715a600ec8a884c90b66179405b896b13d5132605b8ba5016e132401d85b30c1627ac5a18d0d11ce3182340c70f0c4d176663d8cb5189e0ecc48c45b1863e27b22c0c3bb081a0cc40b594f88aff250c392853a8ab3454401d40b78076454405b43ad876e34420b6c1850fa102de0b680b7152d0e9604c8148838f1a04342931282db02dc0b683a502da071c30580b70bee00ec5608ae70a563454ace8885111e03d43ef8839063e2a8478c82c5157226cc55983ad152213de072911a875b5814192c0c9223505b60e380b702da00ac57389ef06422a820b6c03b086e182c2fb8ae70a56345444287df10b6) (q (ReplayFast.packedGroup 6 0xc645844339885222449b14101820232ca152c19f033628320cec61b10b104661e08a4282031d0caa7408180760204221819d025214b41858a351106223c40e8839023204041e1831d17ae10a444894e4820304640ce812902020a9419c841d04361814682834b859621ba19cc081078602040ce803b088604a4185852d146a223c41c8119075a221440a8445063a0f945e7890717f50a9608c80812c42067208cc081033a00ec2218129061614b42fb84d702020a9419c834b088e1084162821b087e370c4e5826d21ca381c37881191c2d111e22181290616166c30d81cd170e067c9d9434b858a14b451a888f1072221440a8883103a17dc26b821b13a60c8c223843f2a860cbc1a58c47085226ba1a5c605080e26cc64d89350696242a223caaf0cb22dea19cc44302520c2c2968a35110620742fb83c3115a166c3048915062e0f7c4d78c16854b02040ce803b088604a4185852d0bee135c15295252a7a0c8c3828bb6854b04042108081033a00ec2218129061614b451a888510d217dc152831707c630d2152c0810076110c0ce8129061617dc29684d7146a223c41c82a50ad60402152cb7b14ca19620cec101010217dc01d819d054a0ce4304859b0c46220c44790eb107237fc223915116c6271c5c34447915a11641db844688b32f5c1888c16888f18242cd8623110e1f5c48a840917ae067c9d343399502239464a8bff076e10242238445067220d413a87d728be56440ad8ce90322169c0f7444791ca3254222883121d62f8449743ad8812101c5e742a58bee0a9422193e70616295c304859b076e188c48a888307be20744d742a5884e10a44568aaf14ae0b1408980e5060a23d41518140833b040404085f700760674223841d08c60eb4304859b0c46220c87588731bfe0a9450d8d83059615b2152c2a506660f244f98cfb0e960644a128bac875b2a045ff83ad08b20a96089886307d2560c2ee85e703760a942b14459881217dc336845888c706742fb84f90c12166c311888321d637fc231857f0b6728bc1888a408aff0fa42b7c6050aa744cc06d856289f317dc5408bff10da0eb44e0444780760204080819d0bee111c304859b0c46220c442888f21d6205441c8dff09f2293432c83e5120e29f227cc4f90aa608d608982348aa72dec32c83e5102113e6abf846396c60c445b94447833a2a045ff84472afe19b2223c3ad081217dc22c4339881217dc4368458833b17dc210819d0c12166c311888510d20ce49f38a7d07c70ccc1e4826d06ce4f3c69f4339833a17dc304859b0c46220c8758dff04360f8c21d82c527ce286caa1833913960464551411f8dde047a1f1c19d0bee18242cd8623111e20e49f38a4d120619620ceca81075a0f8c0ce8c6d080b03941e4826d223625f416384dd012e0a4ca0543e390da19b408985e2875b55fc13a419d8cb220dc433896319d1040604084430bee00ec08081290a5a0c2c51a88850fbe38ac33f83ad033a154c58c8323133a2d521d6c44302520c2c2968a35110a1f7c71585f709ae2be42cd860922a22c6422383e2820302042fb803b080a04041d68b4f16522c2c304859b076e10a44ff43ad88160eb48d08885111e1f7c41c91cb0f850eb64728c95075a2ffa080c03b0102118c08044d187920364a77895d09a104062fb8405020218242cd862316160c4458c888321d637fc44287df0ed20c7c14692f916a9118e040803b080a04042fb86090b36188c44287df0886316a080ca81169e2ffc0808311176230dc0898311186e0c7ca768cf4880b17dc23184f90c12166c3118883111e43ac40e88391bfe154c2028a0515f22c6459482c5087e044c1db8429033e0c14a7282812875101631188850fbe102c7148405085232422a9c6090b36188c441881d0856154c1ef840b135e2ca22a9c42b08b113e65a788e5192a0edc4d48ce8833b274c0ce86090b36188c44287df09f210a45018b2889f3188c44788390cb224542058b22833b23940ce44638bee118c19984f90c12166c3118883110a43ac3ef8dff088e154c57c8e031631154e199840b045638a406485531c0630d22a9cb7307ea20b2223c623110e1eb43eb8333083610ac2028af9087a360c13683c9088e34fa27cc333169e04045d884f91c0630da27cc42b276e33a2231c3e30bee13e4304859b0c4622143ef85530afe220c8758dff0b661974231852b0add16ce57c8d4116f5118e1f185f70c12166c31188850fbe154c44190eb1bfe118c4a6457f949a456c502456f8e0a31c48ad8b548aa7302c8ad8b1889f317dc540819d186e19b4231c1131e310f8e2fb842b033a18242cd8623111e20e432c840516450676636891f169d020e1fe83f306d5020601d819d08c613e42fb803b033a118c185859b294a298c2968621110e1eb43eb888310e62074386855307c60bd42b78c7b033e1d341dd85ef256607cc1c1958d0cce0204041456f86660f244f98cfb0e9606448868cb487c706742318a6307c61ee22a9c46307c6313c0ce8a630a5a17dc01d830b0b36529431088850fbe0cfc44387d707821ee42a98705024a2274a4181910bb1154e2a98b9486b7056c1ad43e38bee00ec0ce84630616166ca528a630a5a188444387ad110a1f7c377856f196a15fc10d90850e8217bc63d882d12120f8a2bfcb332bf6268a2b7c6ef0bee) (ReplayFast.packedGroup 6 0x108c3778c6f085a32641dc8805237a33cc064914b04f30bb41778279234a3b822a6c5bb09c50e566b182c90e8a37721c2c0ab0dde31bc19983cb1a7e1d1c3a2854d070a0e523f3c8f5014223ca2eec0af1c090cee1a0833b29ee02ac1cd93e7113217745a984230dde2ed464c8ced10ce22a40648cf312820bba2eec407047a1f9c5a9433b815622641cd88c911ae0d042118bb521f61774485843d294e06c41e8833b294649c246bc23d080e0efc3f3d5230fcd23269f38b528737300c0558f790736237c46b80ab119232641dc88da91bf300c48c834129ee02b446d8e3b17690e6e05588991ef2246446f957d176a24bc6378ced07960ccc21d8d89051a27cc67d8ccf2bc61d2c0c8839b19e524be60180d706820efc0568d8907a20a34a608ccf056a1b1468d827f00923b4471b84b71da524665a98605084a08dc8998771012a043c0a44107820e02b40c0820891932d4ca388c6e91332324670410d81ca043444c81af018d24260888022920f045c05d48f5943a56441fc81a9035e11ec0c2940c90c71e6c43148f3ab2204540d481af04fb06140a04179852a05e20c1d14b030505e61e8842304da0ccc69f83670e8a05e413e48ef8b7e0842464c8c91979239e20794fa91030afc44082b491cb103c9de874329a9238e9de93fd1c3521f6ac18113035206bc0c2887c91c30a3436b8aa307a22382464c8c919ed235e8a88bb4919302ac43688c927ce2d4c2ff88d691c3043c084963b0045235e9f38b5317ea045c64c951107721a2c469c0c910f9232618c8c3a90cf219c89c93bc91531d349f2881b10cd060e162818291031a9c4409160912316fc106486782e2219a440c3a50d9521b64368cf690fb02b40a0486d863e300a0c0c1790302008a15dc3a925aa0aea433c74313ad218ea1694471a45060e4da818290c30f44a77485d911a32c242cc26d07ae353a426c2c7281920fe1dc8d10906f0fe41fb83d70db12066a738811a23a22aa403c5bb28f50db61b6877f1ad920161dc88e08fcf536c222842b16dd1ec62a0859511351dd63bd85610ee91e4670d93fd277d18d630086348eef12348f6951c8ed3119c76b4767ab22045479d92ab256e4a82397d22904a24b2c1fc81c3037a23ba387c11128f91a6616284372a8644cca5a945f02a225ec48d40ab95ca507c055466b87e60b2c682434fa22e0d3a055cae5287a02ac573866b15811a462ff96048cd70c7c55040ab81562b9a2d3c115028d02ae05585a7158118e62db91648b4f0c6455440ab95ce02ac560832313dd02ae57393f701562b4a075c2e70ee502aea2885a70d22227c05582f5093a1804308918d09a603ac3bf89ef0a5e3fbc31c876705523eea31cc2f51fde401c7e687670eca3eec9268000815745441c482c508461804308918d0cd603ac3bf869901561354247890d0c72372c1ed843b22e518e614682a107b6263c19b876f06dd02ae27280ab055a18e234cc69909aa0af46b182bf051a062417384c72b5a1c264208f268d330e2424e84e5013e02ac31c82e704da0a8c71a80230b3607343ac84c70d3215fa31cc389058a108c4c7951923be4a3c31c40eb871216c421187911aba447c136826f0e9203ac060918a8d333f2c7da88810001150e2c285890a8644a4a1746918b4e02c491f467f8e32406a336c4230de219e43c8466b88464d349348a768ca70c5c4f745a78b4e2b2c29386b92002194c35386a1129e2aa232ed089217212ec74b465388461b2c37d86f10ee5169e21182c50ae2194c2d38acb1fbe1ae480085b125ae1b2ca9e86a70d4a264c1848fef2236477c25293431cbd16c621185b08ca7045c78c81491596149c4c986530cba1b2c15989528cbb149ca9946538e1251122d8c6f10269169e293852f13d1166e162843b134d13e68f8924f1cf90f9e99f8f728737164c9c743718766169c6a0435bac2638b40e5425384a62c740b58b3a84a705940b38c58825b020401d811f19be338c304859b06b632b40968c8b04a6067c1db832314ea225c5a184250c0a4f9c5f98237081216c40ad8de0825b020408f803b19be0d6c6718cad025a0e6c5a1837112120c7c5f9437181020e6c5a1803b19be0d6c656811f19c604b42cd860918c2101c1de832314ea0dc44b589a512290e6e040803b19be0d6c65685f90ca504b65d2812d12d656ca1adc03b01020d6c645887f19bd0d6e21a803b01020d6c5d2839b05e22d0a1cdc0810076337c2fc91a1110a1f7c4348d4118c20f1c1998cd9109a235ca3c8bf30e8234fa1adc41919be0f9c5a1860512d613e41cd8887185a1f5c8ea92e3075e0d6a1f3c5f9234256cc44283dd0fbe38a466c4371874e560a19cc5371425047e4b5811e846b10c43a68a98823f00ec0408cdf06e213e4441888f21d6207441c83e7195a37fc5d2811f18c20ce4645848914ea0c7418b8bf3239e30b208fc659134a094c08f823517e60c7453a43e7807602041f38cde89134f9c11a848886e357dc0408b43007602041b88cdf0ca713e444287df109a437a2ecc5d90fb9188652980cf17a10dc6040862106e232b2310c03b0102337a2f7c43d1935179e0238a328bc70ef4b2745d990e644322d3c16527b915fe26383db1ec515b60cf819b16f9058e0b1924087070edc1c144f98c1252f226bc717147d118e1e492ba888f2dc418f8b56875b)))) (q (q (ReplayFast.packedGroup 6 0x4f9c2209325156e09b41a082d30db601547ed8fb305920d54a6c95431e6e0b8c01c8ecb04c61fc43fc90f510860cb47b9920f23d63fb4197902105660aa43678e6d1f8e34cc815432f98fa402a196c19903ae076c63c8b27191a102c9be42c983aa4c9455b826d084640bc164836f1e6e0ff49a68fed0a9e33b2164c1d50d123dcc0cc8c79069e2c9a160c0fd006a075455b80d9028a09b41a08129065e0f343cd86ef0df246a416480c9078e0664160832d279a068435f83b70d5a1cb2196c70d03aa2adc16994d90d123dbc7af867304ca1fd4407832d069e2d4a1e6cb9115ea374c4d48ba8878f31e46e983cc876f03640a2826d006a075415c813f01620e3c2e383c68583108c6a586891ec503f60a290e701f9043e78c882d021e00420e0c6ef05821be207ec03503aa0704197814501fa03621a7d57d05c326a467640fd9b624c94199842305a609b41e48fb3260a3f6c1b487450eba3fb407e87f121ea0b841fc8c0d052a4abc35182b685c3108c17582e9121a038c346829501e60f9c7e341c1806a075406c81450f3610140e082c185920fe437791a904da0f240718b411bce03cc0d0829508c507060a280d90dde1be20ddcb9115ea2ea4abe89a882db1d84000414598de00d406c93e7028a2d4c1608c99066205b20a2c14505c203620b6d50919d9051606c8145006a07540e084ef02da2ac40dd41c1828a00d40ea8b9d17ea03620a2c14503820cbc63c8c4d10ba2cba0e0c14503820cbc01a8c45076e1bf2125c6a50a39070601a83bd065e05140ea81bb87b613420a2c0d909ba1bbc211850b069e2e4421e8115049607040dd818505da0bbc0a280431dc10d3e61d842b069d142e65e842d069f13741a7858100690d3e01a81d51562036437780e511aa2654176815b18de1d041308407069e111226eccbd09ba0cbc01a81d51562142ca538b6f15ea17a45d4450b806a075455886fd0baa142c2d646fd963e319460485e9885626a22eac03503aa2ac42d685ff123e0f942159509186116b65a883191629137601a81d515620cbc26e458199c231bc4338b5289bb10b426e88db167d137621684dd168e219c63244dd885a26a45a944d183aa06242d68f272a1e2c7a249c095091316ec249447ba542147448586fd0e020682106c20d041202bc2df43e98dde452c0c28111092e520495086fd0e0214ea1cac6ef0df202b41eb839512b50f3659391bd191105b678c810f02da00442cd41ed8c2a24442c641bf909a46940114035806a03640df8cbd019b1e5422880cd0e6506fe0df80ab01b222640f6838187aa0cee891883708a107b606c81ed01924f9c5a98c9918de0cc41da88e519d907b606c833b07aa07b219dcc9918de0ed419880d918de33dc9f38b532bde333c35c8ced11ce206c2d441bf81b202ac01a8423261632f201ac0d9006a1f9c05540358702374c22180d9113206fc5da8ce1193217fc19d83b9006a1f421c0c0ab19c20f34221833b07010f3647080d887032014055432fa7ce03620dfc8c901b10286050847a81b3036460141078f2a586a06cc38101b206fc3ca85d52c3602ac98394f3176a33b464c87d916a5036606c8cbc81c352840d883e90796041a06cc0d9079a075407083c3065d03861c081bf09120384413432f837e08741c0841f065e109ca88842b0666360c61d923b0596044c26843cd81b202acac288cc87370aac0a440d981b232f21c1c0ad041103661cd80ab079a2adc06c8409176a32645a9897919d90cbe6708d1116a503661e68ab701560c4406c428189ba517a06cc4090c0a30ec0df8dd3070211145da8c9910621db40cc881d0c0e1c1408b85812852041414084f101b20e0c1bf853b034209543a5832f0e7d0f3618883cd1875160638285e88a1733543d88cda87030e040df952f07020e6e0ea8cbd073633821c0cc030ec606fc2858381015653cc2c047d98822237a2c0cc6f076616023b1c381193116b60c4951f1e4d142e6018c6f07022adc2858ae48b0333b45da8c9902d616b40cc85810fb207ba285c40d19da32f464c85812a22445c2224381837e24f41c043cd8a1606fa1c0c1bf0a160e021e3cac72b8d092e08a824a87033de465e41bf837e33da160c3b305810dc6058814885bf02b487e41bf90da06fc16f89e117b50b7e16f89e1037d0b7e0df915110da0c5460e41bf837e300a166c5fd06664c141b4815b0e824f220dfc1bf123223cc0f5c41928b106fe6018bb511e62464a6981eb11e6246467086dd00aa3384637840d15ca32640cc9507037e2d4c68985ff059906fe6708c6f19320cc457283b3086e1064a2f94b502b625b48fc8ced080635cc2d685fb0e8606fa166c7e107020dc440b876309090b061e08c4483d723cc0f5891906660f1c67d8435207a045c475957b059a06844ae80f3275107ae47988f512322d4c5728c6f078233840b284110dba344c06b87e30fc2045c40487d7079a23ac14694ef0582064416f81eb04c2267a48cc315187523d62f288f390da32f246fc199077625ba46dc9a919a9235e70d940711cd22f62ce88bc919b561c413c759104e3262016c14d02de00b2454c29b24e105863a288cc801305840044813878625ca026c4250c0a204c02648678bfe247a402d58517690e161e586f904da2d04163c30d058e060219dc89907360cec46480ab070a) (q (ReplayFast.packedGroup 6 0xcfc1ca8bec867f0cfc59e827903aa26c40048cd2867f51c413cc12d159d06ee2ea81bb023e00ec0b7833f0b02452c20f83e904f21c6a1f4c5f7190e281c1f485a506222fea1f4c60b0bee188c18888850fbe10cc6a880f51616234c348433f8376047c0b7803b22960cfc37c831117e50cfe18b8a748377047c2ea816f0b02309c01d8cad067e1c6c0dd88cb015e04e609c8456837710cc6a880f50dde06ec20d914b07d211ec64b82ee867f04ac3058623110a1f7c19f45d5802a047c0b7864b0ba91be637781bb07d206fa325c03b0c96107c8a58a3104f31bbc1f482788db316bc66646cf8a661fa2356c5a517f5192e0158a308bd317e42fa8af08673189468a83388b3f0f5c056826d1ac6254c440416f82de33d408f816f063232e22acc8850fbe20a4b0243c78216146a0b7c5e9023e0f1c2cf816f0c9615642d28cee8d1316945a445598866182c01d95f72b2656dc31180f501f203ec0c88885100e1f7c2ac88972c0a437c019814d077207540d387cb13aa1e822acc311161209b41eb80ad0ed6156415f464b8632047a0bcc26d015a1dac186817882df047c2f483c70b3e04ac325811e81ab03540b782268c9700ec56184331aa203d4adb860b0c46221430d8cb50322201c3ef879b195a0cfc5358ca48bd3005408f882b0bab00545ca459f8baa167c607812d15be0c6455e45d58b0232e418c831117f9167e607803a8b0351c401d44ef89de0c641888b6089df2e4c18a8b5a878f0c2c01584d6805b182c01694e0801310b42fc860b0b4a5384ac988972b6e221402f83b90fbe002208fc0cb181500b62fc842d0c16220c44290eb0fbe437412290df005a5812065c3c7002a047c5b9859f0196104c98584ac819751c449b83d501962c6419d860b0c4622143ef888321d60f545e084110452056c2778431182e06e41c144ef87aa090c0c88382823f167c2c0801516e60f1c08f9471126d047e610860b078e188c447883928e2047c27786ef070a305a277c60b0c4622143ef959301ea0f1c2778b190ba7234cb02411f91fa2c62065c60b0056047a004c41125a6032c1148033001116b60d282348b0300545b985810b3f169461a4581987a0f1ca38860b11a2188c44287df0b02308458c90df2c0a056c06488588b03182c2c08c19161a114c5dc4581863e2f022acc9532821142e0d28dbc89df182c08f41af95f60c7c58b40e18aca000200ac01501c206bc6108d1907d7380425641af802a0f1a08fcb191482525c5e04015802a27841f54015802a00ac0d7811f0e3638043ac80010e9a311a00ac015023e293200ac3eb023e06bc68c801508b6106421c844f10a62c8c27b850a802b0fac08f80150f2a03bc2778b228a171824a498bce849f373cad64015835e0fac21c841728be1e54b219133266e00540fc824e89ef14b449c44ef9d9603440678bc687d7047c0708c4e835f06a408fc1af023e0faa26ed3950e591346944877887d706bc070899707d5133e3a68a5687d7298c1f5831b197d0fae53187b907d6106c11183d704da1bbc66391e487d7265ca388b32859f04b456041af835e038409689e1158106be070812d1582156409689ef06362b9a070c2cf023e03840d4c12d1565050e08a8619143a56441f781a9035e19341f58785099d04363d38d2b11e205dc2f0810c823f0454ac040a1943a0fe4ac88143281a0282070c2cf023e0f1c0709587095b1d640008c170e9a30da08fc11f059d11d6051814a823f110c30d84750f36047c07095870eb200042568c9507720f5c7ed44ad8e9a0c6464d4475823e038423a447f8b3216945a24475ab0e1d640008311072a118e5ff874d17ad0f9e66f874d1915047e1f3846327ce047c548803b15aa4f9c08f842b15c2182444b83b903822ae2231c11f13550eb618883ac87cf04b446143d3863230121e6c12d15a50b3e1678c0b079a0b3c52043cd859e587c38d83c728e224dc17e88850fbe2c647158c2c878f04b455443b7a92238aa167c317059e2932197c20319450b3e18b832f0b660b3c1a7c31915090b3e221802b059e51c4377830b0c12579420f842b069e102c48a83af198e09b48f2434fa8e22812167c2cf0b320c2a167c58f083e06cc53394ab091a0b3c23a85df0ba50cbe18b812d13dd06763cd819c865b16bc2d28cca85c343fc41194f0835706aca8b40fd82f603f2164c47f09c9074e007800b03a50b0680184ab1fe905ee160817b0cb90b0625984bf09823a0a0a2d00f1cca079479841139d2e56fc2568e8a81fb52bc74a40d9a006406425a8fe48133029404c8022806b0364211814501fa087401a82c50c96044c21f8dc311420c14703828f030900d607e89e100690a562cf95908377038c6d14035828a036407e93e7006a075414a8ab7037638bc5a982e119790a56136821d08460ccc21e8d830792384469f81a1052a4dc495792d5056d06ee60e8b151862371c4d440fd828a03f4b1980d901fa051401a81d527ce108c13683d312ae25c407181bb066a061a0ddc3d30db20fe487440fd81fa00d40ea8ab701b2051416080fd058a13dc01a82c5223603240dd83c7065a541c65e8b530b92102c3b642c181fa00d40ea80d9156e4f9c0dd803501b2051407e82c127ce108c164878f235217cc064832daa0e075455b8cbd0d162d4a164c03503aa03640a280fd0582) (ReplayFast.packedGroup 6 0xeb64f083ad2b0e32e21d6c009195a2f7c3c88c4e87471d34594433f96162ccc199c311163108661da94f0841b0cc41da88d6835f0eb40d741938c162d0c295861f1106505c4398d8f1651041e51783ed180900261a08009002a064c083819d28e22be20c9c3410012041c0ce94710326032c106831116650836083819d28e22c2a0c9c3410012032c219841f020e05bc0ce9471282e156c23f81932b6e069459441938b9617d42d68b24820f0d040048015041a032c10c8311172a0d040048015041a0864065819d020e064a10cc341001200545b1420d868200240b785990682067419985f9001205bc54f88850fbe589c0ad861b0ab6086406584332b6e064410683111bad08361ea820c86670d0400480cb086608642fc822302de156c0ce80330eda354444280f50fbe0ccc08385d317bd0cce1a0800902de156c01983330196439c19f434b90e618242a085670bf214ac06a87a10f66209442493a5078a132c268433f87a62f7a199c341001205bc06584330bf256dc0d28bd6843317e41118341001205bc2ad801504320d0400480cb04460fa419f43278b32382a10cd5f50e662a7a084c3d706660a3436b93692aca008c08482cb1301084e1eb841d06661b5c1a593692256008a05cc2130412163caec402d98f610c40d2939d196900961998cfa80130674a38915100122d8c0048025005a1e12019c599125100b600482f50f722cb45fd8949005900960048b0b0012107c193840b0c1617e4311888f1072536c1d788850fbe437cb0280332b2602e444190eb21ba05340ad819100be06740ea82190746156c0128bd68747069c3e589490f410c9e004819d28922f7a004c0090f120e8c8a880090bd21d3c23291510e9e57d419387a688cb45443d3832704ea188c44287df1a262e92193c19d083e0f2c39f95eb0e8a0ccc9d8930526d210ec0dc832708ca37523d3caaf170e20fc5d2474f833a1d3c5ca4789a2a22be21d1c3a322a2002418f8bb6874700248a8819d28922e52004c009174600245a5878900120e8c21684090c1617d493b9593122a56dc44280f503221f7c1d78b43077253bc3e143a3833a1d3c5994009833a1e2420887a700120e8c2c2cb2d085a0cb453e80af1a3e0ee46c48762874717e43058623110a1f7c6898cd880131e9c2d2842d082217e4305841f033a07543119593122a56dc44280f5075e06443ef96271a26056c1dc85850012156c6458025866610ecaf5802511520e8a2c2c585130d1d3e20f83d50e9d1e263dc87e90f1120165a7880716711e263c48b4a8fd31ee43f4831f19dd1fa63dc831f0b4a17e421684090c16564c48a95b701ea06443ecc3b90b0a326a3dcc7a7033a512459947a78f4e0674a248cb48f4f16942fc860b0c4622143ef819d289247623c4c5f50b4a10b4204860b0c46564c48a95b7111e0c7c07a83af032220e4a77936319351e162d28b068edb2a7c5668b06850b16941424733910a1f7c39947638b4a32423a7c79529ad1cfe199936903020d2e110834a8e0317d45668541252918860688620833b06741a081c105f6043c38046c1834a27246de461d80023d9c2b28fee85f70674015834103820bec416861b0b822b546cf42fb833a1c6c096861c833b00ec17d8275025a212c1a081c115aa06745608623110643ac54b8ae1085a564cadb8d7b01ea06442c28ab8833b00ec56a83410382067436087952b3d1b0601d82fb04ea04b43608623110a1f7c41d8ad28e672be450d948916c5067601d819d21ce1c06096803b0dfb187457046f98bf2525411346c18bf217dc5454691a9ba221227cd1f109f2493c6f596188c9712ac858463b808656ea30ec55b0eb247a400045d5882217e41144585879253ba2c0c6c10d8e009a243c60522ee4212229c273298e25f2209c7890b091016162841b12bd0bee1a0915103830704873812d02de156c00a81cd152e156c30d85c115aa3da4167c1a5157108d66bd81a521d6220c9e982fd0b96187411a42799e4239520e0c11f02de09e409682cf002a2a5c2ad8ad5109610ac70595b713de069455c8311154210140e0427982de156c0cec61b033905be0ca816f020e02dc0404195823e00540b780b717620654040871b08264c2c219892b19ea337c29581bb85f6248a040c08104f1065600a80b7176206540408cf528e2182c5a7845317fd065666f80b782de06ec05b819488f7123436484e887d3182c2fb8c870bee28bc5468a050677525468940b7820e02da0cac11f032a05bc0dd8015016e0f5419d80b728e210cc1ea83e908f62d542438d131809121e30585f70fba1f7c875888504861d3c31181910a4a163c10880af0b4a332223dc0b728e20fa42fb84330c160f542958d151246220c442888901ea43ac3ef885504860644403832d08f60c545fd8be9099601fc104815b090e089a23dc31516150fa62fb8c8712e906560b781bb023e005405b83d50676065219fcb430c1629d44638bf2837705bc01d810702de00ec08f81bb19c6104c19f930b0b3d0cfe18a8bf2850b16bc5f141bb837600ec08f94712bee00ac305828507d229ec19f8b4887d30fb453e428587d20a1454243e987da00ac4b3433f918e2fe20ddc015174905be0dd830b02de047c19f83e901020e5431d408181022b821f4c1bb19710cfe0dd830b02de00545cf8ca904f2))) (q (q (ReplayFast.packedGroup 6 0x2e3a0b4cb8d09962e22016c02d197100ce1428033083a182c14e85f708b205a431286230a5a28a2142c41d053a1002019c0b3083a10b4305829d080217dc22c8407006612241428f048067101c216860b00663c1222cc29d07a510060048401178e2fac2fa820e883b0a74199c10516c50a7614e841d0bee0ccc18e80090a0a2a3422c4505863a293214ec29d066702cc20e85f706661024004804d28be52d4899815b0192036c3b889110a0a182c21684890a260efc19689148a2710b430585f70812144c62985af2b26245407a8311075e0ee408f94ef1885144e216860b0bee102426585a5122a0c34a3445058166517c89983330192056c20e810509122eb4268c4cb17351226a2f91330ee2025444a8488899717dc29284670b46132c442861f0ba2173c28244cb90b621a4aed420f885a182c107441d883a132c4b5800909a226dc22c44d1863a291a249c0b30012186c431441d8166517c8998771112a132c00483330812124c630892112d61072265c10517491196304846488ff166420e445988121076216845886670c7420e810500120ccc50d44658b323c1220ec0b3020a1024004841d08fe24ac059810504ea2254a2f91330ee20254232858f0db244cca2f8771012a138c03b80ba88ff00244b581050166107413a945f22661dc404a84090b321196216861b2b2656dc48a80f503220ebc05d88ee883b09d44c495f50c462214434945f02b62ec41d8cb7b221e2eb2199c30b14fa2b344478839085a0d7c526429d820a0c7450d4245896e3a4a0afc53f0a824e7c30a830a8167057c0598009189e08ae1d68cb4835f10cc610415f966602ce05980f502be0a740d7860b085a2cb412287eb0fbe2f140af81af0c1602cc07a842d048a43ac4188b2d053a00241af8a1e835f04145b18105053a057c0d7831d04550a76059846f0c1603d4216824521d620c408b829d06be43ac441860b001253845e4429d885a0c441af811e82bf02cc07a8009053a1564305842d048a43ac418815f08120c74a6d83bf13ed0a7605985590c1603d4216824521d620c400481170666057e1af8afc81670414004815f053a0ec42fc80b316b6288c5ec8bc30c1604be296841c816704140af829d076203bc5ca860b14c6033ca498eaf13a202cc09743b196660a76232829d165a041418e8b62853b057c517847f02be0ec430584650bf2002452681690c4a0024526842d14ea144c5038d111b120a7223fc15f145e11b618f8a84876311940af83b088cb2c2c18e815f14090ec60828009141608ae1d68a14841f0efc62f415f82be32d42d2815f1586002408284ca81171e74045415f88da11bc0af83b1041e08ac1e9c009179d083e1d88465041e0eb41e9840b0b0911961d8800918d21694107c40b0bf210b430588972b6e188c1d78191110a1f7c114815b041d11663058f0487632d2c30594e108b205a621689a082bf11bc305846d2bee05a41d8846502be2fc45fc94e70fba1f7c875888521ba2b34498819117fa51ec5f3415f8816182c094847f17d624fc68a852b11062214ace831921d61f7c0af90dc88ff182ca7387dd0fbe43ac4198885063243744d98d15177606444308bd088cb11b423795f702d20ec4216831f08ca335c1df8d1088cb05a4afb83ad0763102c305800907622f1c5e6847f1a290ec6305800909a2188c18f85a518cd05a6305846507622c145848d151106223c875883921ba26cc0b443b1abee11941d8831f0d1108ae1d68bfa82bf08a40af822a8acf166463144d1881617e423fc883110a223c87587df1072437411494db0322056c1d7820e82d306440b4446f820a11bc0d7444789de111a236c58f020a0024268858f08da11bc305847f0b1e11b42378a0f085a182c2038f048ab3041457c446d8b1e04140d7860b08b217e423644d19586132ea438623110a1f7c524447f8bf2188c442845b8fbe116a1d8c42d0c16101cadb891503220ec40b4446f820a2be41d68bac88db1564311446580122c8418f8afc88b720a447f445980122c8a0d7c00916f505a60d7886102d2326a217cf4d068e42fa20ec8010c490f565898a7485970ed43a688bc836310fc10e945f0c0a11b421281771a0a0b2c201937b120225b2082c1b107aa1b9ca4f9133084a181468280c128be05dca5a821d0012186c30c845b08de45dc243939f10c6348c392810487d321a488743d5828606c21e2d293221d0eb6a7387df110a1694467889a84331d0c10c41b1875a06c468c915107aa32d20d8c3c5075a06c46748bfb0c1257cca4b43d597f60f4e1888c3483630eb40d88a7c878b2d2c1d6c1b1075a0f4c00483c50fbe2214566915107aa0fa468c8c212c46298a1f4c30b10a60fa21eac009078a1f7c4428acd07aa17d420e8d190d8510762078bff186e214c5408c95058636cc198842f0d990fa620c8e5087ab313c68c8c6c87a706c48a896210b650f16a738a4d19f22f3a1d6ce01075a0f1468c8b32878b18641d68b4f16662b3421c888322fe21cc0c883a313b90eb68a8844303622c04502433f88562c6216fc3d128d506c6abf833f22a206c44f08015196a2fec6488cd908520ec468841b1a2a2005419f94e70fbe20cc44283ad159a00542fa83d3078a43ec0d886070c46163c16f43d3a94e00544d98458878b26cc609831117a50cfe4f09151067d) (ReplayFast.packedGroup 6 0x6fa083cb3316aa05e4083860b080e2d0c68a8f33111d041e0838af882f32d5459183e90c162d0c68a8297110643ac019816f1af605e45944297964600cc211829703da0f5c4da826d030238741b343e9806602e457c410dabde0e940c241078066043443e810687a71644380437b8252188219dc6291181007e210801e866717f49a740d58bf603520bdc58f02f50cb621e837a861b22e456341af885a06ba14bc0e3080902de2ad80b6850b087c2cd4211823e30220e0c341038105be1a0816e81970d0406541ed81ba2132096c1d5025907ae30a89be803f086c00f41c78836352a0b4c21f12c1041e5998319163102e643e801481672d0c4528b1880f758247d3403380f62fec019952f020e00cc0b48417016601ec2fa803328b202e20b4c07b180a041c89980c928be056c0e3807b17e61ab429584cb02d22fa42448bfe838f01ec1e9410780f60f4c1d6807b1615039e20782968173041c5e040b3866601ee01980b3017201ec189841728b230d205cc0b3020a2eb403d860b1696524c2968cd880f701ec53e80b3806654bc05985f500f6041400480b901ce0134a2f815b03d6071c5db860b0b4a1d0ca70888510d2443c14585bb202e3ea4809877f05b2403a0f5c32118e1039e05c81050012039c0e383ad16a9071e19080b881cf039c5908b790b4a1992073c53701ce182c3688b2281cf17d457485a50d0102e603d8a8500f602e418a8a40817307ac01940b3820a039c05c8033016617d42d28b9b1c16105ca2c8c2482d317d4304816881cf02e401980b301ce517c0ad91330b4617d436780c90996105ca2c8c2c81cf00cca9780b9020a039a0b4c3e920fd02e603d80b914d904ae24b81ec817302cc03d945f02b644cc06484cb14e902ce2d285f500f600cc0828009016604ac05c8169292e1a043058b9682d32bb4a6681688173002408280b9075a2ce2095c5f513f628445228411025502ce01985f500f60414108879501de071c05985330d020a1429985f50c16187c442868100122c8c5a1874301a60c32142d5b50ed22bba059c105001202cc2068285052e28120e3c795038e11da14bc5f5025705c4095428593e2365450981710995084610885330bea1a041908b54842301ec0828009042102ce05989f6842317d45128623110a1f7c52694e7140905a65878b350f5d02e658d8c55148a2dd430586d08167282c0af8a4680f702cc2c7803301720cb41ec945f02ee44cc3268895015e084403d84e2817300cc1ec8285052e05a4059858f065a02bc2ee80b9037210c43b1432d865a02ca05cc5f90c1602e4108815b032249f42ea4285850a2d2a14bc105175a0a162d280b282d357cc059412b8c161a4431140b3806654bc01980b3001204ac02684892266517c3b8809507b20ad415f829706e904ae095816916aa064e1d68cee82d305a4019828502be064a142c12b050a0eb466c42858066064e20c9459062a2c62095c169001204ac6304169806610640598105001211bca2f913316f6056c0648489174a13445d5875b032502ce019952f016504ae0af8b22816700cc20c80b3020a0024095945f226609d40ad80c9050a0cec0b48cf5006633bc17085e5193505a62fb86dd0a560c5430f8857110a208442d88690a0e175c0b494b328b230ba0b4d10f0bca05a219dcc710bee14ac30f888310e631b463485e5053b363c6234285a2660324a2f815b04ea10645bd8bb7032717dc36e852b062a187c442885b10d2141c2eb94b3050904ae01980b30256057c5a7815f16aa10640af85f703262d2a0afc60b0bee0cea095c033083202cc08280090256057c5d7831528b22db20afc033020a057c5d58315050b51645b5415f806604140af93ab11c62bda0afc6090bee14ac30f8885110e1f7c3d693bf0432505c575412b96f20c54a2c811e816700cc059810502562e9466f8cd905c21794645412b80123182059c033083202cc095815f282e17e43058623110620741d68ce902d343fc648415f825602cc0198419282e2d2c5a782e1165104ae05980330832041457c9417020a2eb40828bb1041a2e1a059c033083204140048b7b0c162c8c2fc8623110a1f7c2ea815b02560f3c059412b8c36475408f84332b6e02e40c880af112102ce0048c6d046a311a019c03317be00cc095815f00120414059803302d2309c14288950926521c14e85bb0803123436484e0853b188c442829d196a14b40698c4f0e864e142338ca4861b119c9c2429d90d2290c52e8a590e8614942339575118a4e12142c033184e04140b4815f00120a142498b9514c6321c0168d8918410a1661382850c462214434830b194a32d42008c4e82bf00cc0b481051716182c65394e1110a21a405984250c0a00cc653800918961d0c613945f226634140ad81770182057a0b4c169016600cc6578489119505a620e8033184e02cc0828009009a517c899815b01921dc414e848902d2182c3118885102a32d42658c49081a1d0c1868c7328d2444214ec0b328be44cc3b8841d0066309c0828009050a188c4428869074a517c0ad829d189232848878c9e883b02cc019810500122e2c6258ca70c1610343a194e1110a0134a2f9133102a056c3b8830d222631d20afc15f0aa90b26164872c85c31d0c1da82e088031d0caa8429da8be44cc0ad80c9099632d2142c6090c16)) (q (ReplayFast.packedGroup 6 0x39cadb8a4d034a0e1452b4007800e032e0968ad3155222944f740078c0a020401985db12161d0401d828b0c1625acaf98623111e20e40038e0b0355001e305896b007657cc311888f10720a2c0d795b703463544111812d14fa29d453188d914820f4c0df80e501f211ac00387c502e5020607d8bb70196060c0404107aabe2be2065c0fb020e262401d8275067222143ef886902de0c6c065416f96f626245d2955f15f24e6c1d84107943603ee11980cb02de03ec0838d0121d6220c5668cee820f2a1407dc233019605bc0e08a7d14ea05bc2fa80cb08661644adb81a514ae068c0c88d5101f203ec56688870f5a222442a88850fbe220c46c812d033a0d04a388a050632298c0838780848f088409342338466091c01d811f0c1630b461e8c371a2a221444787df1072557c58c86050357047c0728c2125c606ac61a4247914a338c4b583ec846708cc01d8a810c1629341218a0501ce29f2121c60525c629f40d5c15b035508ce531822b869e2902106d1b308bd0706680853721d6220c9e940e78b22039a0dfcacd0a821644a2641bb8c7e00ca0dac153031506ae2fa83c529c106562cc8609077e101c53782fd122a221c213842d08521eb44ef8a1314322854506852b0e864f943fe874b02b623540c9c3d10356246c0da947e807700ec015803283071c6c019415f85f627920a0c0c122ed04e63048ae0821b0b0c9e040dd9222517401140d58a82166444d40cd8e9a31ea05cc08b007604b457080d5017204b404580cd079a17dc3608ab8819b033405c808b01ba2fd4045810d010300ec040410d8116035405c812d027217dc360810d157104e604583cc821b033405c808b0bee0bf444287df021a03762f280dc821b022c09681c115664f9c54894e715b503760968ad30b322a440af8aa081ab022c01d812d15c2035406687950172022c01d812d047a07348f48759059e3e7206ac93d019902ee21680ba819b022c0968ac1011604b405c803b15c20674559840715a617dc23f40bb880e119205cc08b025a2a5c045803b025a55fc37e40b7a9ce3362045c0b7120e022a057c01d0769022e05b8033015e047c04580b902de31b40f680d5021902e621980dd0bf216646a880f50175022e05780330172022c1c08b7a815f00cc04591a7019a02dc06e85f9015e04e40f6810d001e0a5c66f8cf5095a14ac21981ba827302bc0458033016e07b44f0810d176203560078296815f0374019808b234e02bc1d68235192102be019808b234e03744f08b87041a2eb2045c0cd016e186c3cd81390282047c045816f189e0c64638408b823e06bc06e823d015e12742fc81d50252166417e8d512b6e221444780fb01f2068c3ef8839048e266c65f8cad196a14ac06a808b1d4105060c981398306047c01980b9019a20ac5ca40cd806603340a081af016e00cc05781950272313c06e8141016e02bc2fc81bf04563544adb80f50322201c636422b8b1e169423d8566837f03742fc859905fa354444280f50fbe174a0cac141032706bc06e80b7015e08ac1df89c4830700cc06e83ad0fce2eb20a0c033019a00cc05b80af028202e409c8b7a828300cc05b80dd075a1f9c5c680330fce03741d6840f0dde02bc2fc83bf14ca1a2c23280c905da4dcc8b38ba6820f1d2c1a540b781ba02dc083823328920502083c0b701ba00cc08391a7190627845cd823502de05060df8c56820f02dc0838ca5184a0c6466840b7806602dc4a38107006602dc43e80dd044616bc0a085310326189c4418885111e43ac3ef8839032a090c47e8d7b1972060c52442438bf231ec216960521be0d7c064815b10b2311a0cac0b717ea00ca0c9c03310fa03745ca8627111e20e447e88e1170d05062fc8cbf176e564c305842d2b6e03d444b8191077e1f6463840b781ba041c1198033234e0b2419585af0bf2064c29886271106221487587df016e182c2198923048603d40c880ad02820324113815b07b2082205bcb8706762dec0ca80b710fd0cee4468bac832703745db8c9b046a05bc0c98c708657047c1d68c3485932784119424781ba17e401980e52c0a437c08f83190192056c42c8c708467041c30d879b0676402a083c10701ba00cc0df839518ad06fe1d68cca820f06fc01980cd046600cc3f380dd0bf216bc083860b035e354431180f5110a1f7c2e98395189d041e0838032846700cc3f380dd0bf216bc119860b035e188c6a8888501ea116a119c5af172a2e941f080e4820f0e545bd40e594ca0d7a06ec03301ca2d0c0198107048e02bc0a580e301761b2406e91a70656454c6a193950591037601987e7048e02bc05d80f5037e052c07180dd021a0a5c2fb8b33067e2be4ac9823316450cfe19f8275080e0efcacd8af8876b0f5c0c08adc848f2ce45a18033037e1f9c2fb852516324fd457c84330c16187c44190eb015a5604a3a80f5019256741238b3303220f64104815b09962d2a1b3c3cb0aa106fe08b958082f307b4484410780664f9c5aa81790c1606fc1f483671a2a221c3d68883103a14ac2fb8033020e4f9c8d38b19165210cc87f83b51b7a248c0c880f5100a1ae42d48b4a837f06fc1f4c033128e041a1b3c03327ce2d0a14bc5450de908ce2cc816e837f00cc08393e7234e167c591417980664f9c3f38af8820f041c01980e581ca1084119817711e2) (ReplayFast.packedGroup 6 0xcbc11b415f9556041a016c02d0012041c9e2817702fa10dc3cb92cd286a229c31b402d820e507c01641238e761c0c3aa402d82be048c0838009127600b440f860d077e101c64d87c129b6324441a874315561eb464186b90ee9057e0918107001224ec5ca8c7b05c232d2091c1232266041c00486d7084a10ec301855b043619ac682917301821524aef4123820e00240ba81231545041e08281070ab604e60038826820f0b74083412f800e33b2096c0071805047e1468306820f002408381f70361041e0038033299e001c0198009043610845da9629126a1f4440f827101be01e464c40098012041ca308c0b020e5184004811f149a197ca3082dd16f6361c3f6913d053a31a208fc1070012047c18b9461189d047e083946100122932040c0070101041e0049471020b001c63740fb800e1fda07cc00714f1039e0038cb081cb001c632408b8116001c3fb8a171af22952045c007188a35e45bb40818ab6380441340098012001c61d808100130024a2f8177011644cc21286030c26156c10d88f90dce341496580c10be2121c065c2570a91022e3c9884e8103020418b808a8173001cb14408b8012022c31f945f084a18146e6802b08721e5497081f90899022e0038081001237eca4282f08103290400480330c26180c040842528be4fec4178dcd124902061a780090066197c531402b800e32f2004c009005600ee0038c3a805700ac004d41f001100ce0038a8280130024019803b187a30d455583a1184a3bec616403b800e110cb148a3c8067002418b834e8057002400383171505007e39b854880130024a978007283e32f2004c009196a001ca2f860519da1e5c31740098012007c16e945f00561e5c319402b800e32641708bb4803f005444a8aab194a32b477d8cbe802b001c65d831b183900260038a631506286c170945714ad001e0039151003e17e4015819d002a18240458007289200245d28a1b172a14b41db40098056067404580090712007c2fc802b00120674003944901160054162841b068203e44168b2d01f5007e015819d002a002400f800715f20d9c11a8b28805702e4019802b299a001a019c01f0076001c5268b23189e2cb48a88b7a805700ec0d4801f2bee00ec634801f00762c8c00a8591153e22143ef888321d618240038033058a108c0158a4d18c238ac6278437071245445bd810522e60f3c040403b8196260c01d40cb819600ea06accef063e2fea065c599002902ee2e08f2e807702e401d40b78832505a040c43b072e4a74a9e403b803e57dc096800701ce00cc00a860901ca188c44788390102032c4d980b700761f4449a804923be2a8a05bc01f16520354648403b803e04b4073801501ca57dc3048623110a1f7c06580b7007637d400340b7965a0c8c5aa4081803e04b407380150066108c98580b68077041c5d2401f825a007a016cbb70646286a00fc01f005a2a5c8a88006805b007c040812900760a2c56985f70c1614b4312888321d635ec55c819d000e10940168aa1063a2b04190844b15cd00b61429546803f007c003803303ee2e9400f8007006607dc00a85f70c1202042968625110e1eb40168b95111e20e4210821b0c0a02ec49a890b0fa21a1c06f8079170e26744d98b7a8177007c003803303ee00542fb8609010214b431288870f5a00b45ca8323176d00b601981f728920b745bd8bad04322e1a00fc08112d6007c0168015017608d4003821b006610843e880df126a1814485868700f226746234079858a10ec8b9825b00f1007e00f802c820b13dc2858c46803f0054003842d003e04a4019802b2be656dc0d28323193503ee6568c7b0a5a142a03cc2c5087645cc898829b00f20974175402d825200cc015802c803f00cca098605058a186c21d828501f608ec3228123003e0e1c3cd402d8066001c082802d086e145a082c5b101f7504c30282c50842086c21d828522e6550c11d839d0532048c1874081817202040af84250436001c0198015058a07dc07cc007149a286c437823514ad020605c8081000e53344f78a7d14c606ec2fa8407041e286a040c0b913de00cc0dd8015144a06541218a62802b00cc045871a800f04b400a8081000e03e4094871b020a2aa207cc08101f603e200ac015025a020400381bb1551005604080070ab60fac0408007002a2a1c06a8aa481f7022c55440f98102060c4f14081825a0202072ca7d01aa2812040c007002a020407280e7abee02e401d8a9115a627bc09c812e81cb02e4019871b2bee00ec00380e51c02001c05c80330e3600ec00a875905fa000444283a30fbe103c47683e681cb380426440b78c1257dc05c803b2be61d643118001110a0e8c3ef840f11da02da065c60901722ccc65a95fb02e2164437c40818172001c04081bb0ca5020604080b388720bc2040c1bb1581001e05c8081000e2dca040c081000e032a040c0330e3602cc003808114362be45d286ef0bf21824296831701a218945ca88850f2a4c4c3ef8bad0e824ef42c8938516f6119c22b8b9a8167001c05980cb825a2a5a059c007175a00cc38d8acd111e20e401980070102176c5ca80e5041a2dea003c0cb000e00cc38d80f901f6047c05980e7186903ee019871b2bee0c9a07cc0330e36001c04080f9023e28e407389f481f357dc21980330dde1c6c53e8a050b22))))) (q (q (q (ReplayFast.packedGroup 6 0x132e1e495ec89933e6475581d71eb9124e24484a91d4512260898487097e129c7474487898613043254113822656fc26284af214911fe2ef933288f7157483244798c0219b2232cf6d08ca3992237cfa709f63e8a235ca2707c111960eb8f3088bf117c7d786711f45117e33a86731fd1116e7c88f8f093e3e2a050c0a119cd1166342877288af09dc65644338bc24b920bdc5e1259d05be2dc8141966202845a64109881637ca050c1290142113422c40a199de042420580a11be62b9a084c0a10f6231c42ca85411af2042420f840b19360f2c166831104da3012084c0a10f6231c46bc8c9b021230f2050cbb7042a10cc30980a119a216f41b540a1893a2edc10a84330c26087422b855b02de564450e87e702f602843b383f707de08040a04433842a2edc677812915ce10cc2028191033e17bc7bb445788b604a4111844d08ad116ea21821488b30854300918d08af085422c8c7108ae2d5222cc55b068211640c18a8e88b30efc10a945f0156225410182050b7a338c6778cd106821d0c233905d20a639d4a5186fb0986415a22bd461015511362198b5528be056c4098bb6889731c40b58b4888672a14219821487c7106c1f14433a7762d5461e93f70622301220ec04b258903360668cb8828307ec0a043ed800e050c18c89e119490dae300863082f71d9c8c6414393c20fb40a193bb155205ec1b5959103224eec2028b1886d70dac2ab93bb186d1016205940e86d7156c9dd957f095905ee9dd8c20828357440a0836a8287050c3f3958713c20fb49dd8c21185a30dc5e08183080a05ec61244058dba28741f783f70142561cac8869327ae1274293859308ce1d9c9bc887103a2422ca9d820122150fb69dd8c34804b0f2401243eb872a00ca1e7d15104f509e60b294ff079d091e10e824683d324b472581e31e35079e1f5827903d2079c71e43eb9c9e3e0c0f28f1c87d32c4c0678b4287cf066c0cf8b8487c3356c67f81d71ae1097618d831304b90f4e7e98e6503c63cc21e7c33102ca549a02bc057052d0f363d880e6878b00ac1db83bf02090ede07d803280af0f0c01540358836100c6ec805701c600d2057c1490e1e02bc0bc43b59d0a3a6424f8e90876312dc2529048875b1bb468187190e42435a1d1c54528b635841f882ea806b0fc46e24007800e00d2055c00701550e5e0038538872b001c6fd438b800e55f21c4c0071ba50e1e0038dc6870b001c8db4381800e324a1afc00715290d3e0038bbc8697001c5b7433f800e29c219dc0070a790ce60038c14865f001c593432b800e3112193c00719110c3e0038c7e860f001c63c42fd800e326217dc00719a90bce0038c8c85e3001c61842e1800e2bd216ec00717410b560038b82859f001c5bb42cb800e2e42164c00719550b1e0038bca8587001c62e429d800e292a14dc00718d50a660038c4c852f001c5724285800e2f5213dc00716bd09d60038bee84e3001c5ed425d800e300212dc00717ed095e0038b2e8487001c59f423b800e280211ac007185508ce0038b148433001c60e4215800e33da109c00719c1083e0038be4841b214423c41f98d7a44ba0fbcff91fba085479541c19e863d3c2518f48837f401c10a8f2c837702f409f9518836f3fd47328fad1fca458c80141b18c0644140ba41af8c1a066c2cb92d114761d949e541ab84da106c88d82c7260906a6038849a834b47dc65141a3825205fe048800907ae117c0bf828b066a512c47880df1236244404d8208833b34740cac50d0ae5064e0c487088307001c0b7803482f7180416a416f82f60c7c0b7417b82f6507c0c9417ba83e31c2010cf65004200020bbc00716a505be00380350c0205ec0bb818318e207f46308c570d72149c0b790e32001060e3f383bf0326060c6748b4f10322ec20c1c007077e00d43008319032a06740fe8bf5254a060c06488ab11c62eb20cecaf916960b844708b28832b2c643d88c34832733d467787b116a9060e419883510d21eb470d8c910596332a0bbc177179d05f6003924b006905de0bb8bfe82f7001ca0f803482ef2fec3d88b0a82eb002414581f1020f02440834173a91e0e2a0afc007199d03f607e817b02be197425b909482bf130cafc412b800e31343a18cb0820f001ca67803281bb001c86d409d813a03060038dd0813b001c52f8a2b062228f2048c02d08425164048802d00120a2c1ec897f120a1f1a048c009051602442bc8575005a23a468c851707b24ee41fb809d01ba037c9918d3524150276048802d0bca53d41ec8009051616ec00b952f22664214378912f05e50246004828b036e517c899817712362564016913328be081410180910bb60024145913328be05dc48d80df036e23a49dc89851a5a185469e812b00ea17ac4ec8518812310d40c9408b800e30e2016c02d0c0600249ef828a805b00cc003802d00120a2ca099629132a1bbc49a8705137a1a1c04887490e720372016c007005600cca2f81772266246c0ad889500120a2c31f8df1005a0c5c61182111856243c618402d892e02742a6400980124544003802d28c21fdc01694610012084c1a0808b01f100b60af802d020e180c2ad821b084a517c89986e71a0a05dc71680c10c2217c4ad3851a82df31a46308c711df6315a016c02d020e2934004816f2886041a0b7c175002e23c413d86030842) (q (ReplayFast.packedGroup 6 0x468c09280ff1e4e3c6c7958f291e4a0f6c32d834104e61fc4791867504d103fe05586bd08ee1aac07f8fb71fba4c547f340ff805209cc1b7877f2a021a3435180ff1fee3fcc7d287150cd103fe241884908e23eac07f8fac824b3cb47f790051fbe1aac34b848304e621242388fa682430454090941f03f204ac6284121a83e07e4542817318a1013e02b80430236011c02780410eee092408a843d087210fc30b85190bd6163435e81248237010c1fb813d0242046a09ec0570c2e148c27988448243010c21e8439087e03e402b86170ab60454090824904be1ddc2a280b50b1a0a7c09e88bb07b6131c7ea8fcb1f6a1eac72c413d8c2e010c124825f0a8a163421e80570d7a048421f87770f4603e408a80b50872477c092d41f225e023cad68a85226a296208dc11b12a2097a021c04300ae28748a883f307e20874b059543283e135a029cc7102ca112a021c55b01f2015c0219391038a06f40e1861721b2147428c817b0eee47b40df857d00a604941688115023605a412f813d03261e5c30b90d90a3a0494168805707fa507c02b851d0eee47b40e280f907b60e3c0de825f04de06fc30b851902f6163c08a811b02d204940e181b30efe0dbc31d8154836702ac0fb82ed011e032465288ad167246f44d48cd8832709bc15f89cf232e2bcc35b413d84de0ebc22482bf232e131a029c58f0002507c28e812505a2097c13782d3022a046c0b491ed027a1b2c32886a72c16014c93082b308a6131ca9c819280a7438c35a80ab056a0ebc1ed81552b52014c3a08ca50ef606cc4578b3910720de20aac1910156056c3b781ef2b5a1f5c542883514c622b422283190c79014ead480530efe04ac542871f036d04f613790e3005202ac33c8677041e07dcad4813d1266210409580871cbd04f653681550d56395c09e8f2c84e30c6c1918c1a841f1dbc55a41f7a4c24c9a0dfc1d100ad063e077827682d3180c43b8d04826742dc85584b52105018e8f681d08087454402b821d0806018c3bb80432c0e45b41aa87728087018c10e84030dc6015ca0f87770c2e4a048bf8a1d1b061aa4b05860101f2156c8c6942121b215f4099804302d204ac54281738a4e29d20b4c00102d20d4c3b792650f7505a6014834104e605541aa877f1faa3f247d08fd30e220e5a0aac45f02aa3e8c7d28faf0d36120c8ce8f23107a2e620aac1f704d21a6c4ed87f08087100c0218fcd1fbe0d441a98355037e3e9a021cdc301560554029926100860ba426b405380520d04047805304e603bc7d382d30cda098c01387f10d1a1a9c8ce81691d1646fc7394169810a122c7f7415586a649948299061094a39da099c0ab149e468c043812b02660d649328e9f0eca3a72099c0ab149e468c0958087075e397c930804306da135a095c5290a6a338a031c21d080604ac02b86010c2e529c8bf941f037a018c9bd86490cae23da095c12b00ae1aa407c86170312582c9fd9391038a055403184c707b617b432485830b6e15c4365879f0d6d04ae30b865122fe018e0e28062815300ac215803a80af09c4059829d020e03e430b80b9084a181444a8057091a4b9c09980a902560f6c21e86c909ca0fec12f832d12ca1fec278850f2be20b42099c271020e03e41d3412b853a09c405980b900ae123444a94df01520a7413880b30172225402b840125ce12343028425020e185c10e83fb09be097c2a2896503d613c4287812b29ea1cd421e832d0e9204cc0b4412b8c0a1094485804d05fe0adc1cc922081530a7413880b30172015c2468605084a041c54d85c51c4653d42b4818e80af03e418685c704e222543028425053a02cc05c8057020e08740548173210a242c37287250e5204ac1ed843d2ab22a6c0e282d122de45cc24a8254825741c413e812b063a083a0b9c0f9061a171c13880ab0166015c14e8129020e528c0b994a729ea0a640e1815f010e11a473c429981f202ac13880b300ae0a740948617113a104c281914f1cf256ac043830e82e7041c07c827101661e92054c0f9061a171c1388605053a02cc05c8057020e185c10e8d2320ea50b4a51864707b61bac05481c502e509c60bb8271020e0b0ca538327111a0bea108c211062e0a6211ac2c9062e08d2072c16701c909c613882ef024a0a7401d830786360852177c271053a185c99780b884e3041c08282ef02ee0e1ca539151053a04a4077840f11da1f74068821729e60c1c10c82711a4204321c3d4a705de00ac14e80f902ee041c30b80ab081e23b43f088170f2a58dcb2084510bbe1d04a7a83af090a0bcc449896f061e064433042ef81f202ac14e9151294e0e1c0bb83bd2bc10a760038032820f001c1db40f99a323864ac380f90b721344a4e83f907de527c14e84e1013a041c13786ef23be0bba270cd191c32561c07c85b9293a0fbc1fc84d12a420272268c0b900650a7607c85b92b0e0eda07cc0f90c2e0daa0d9cc810646294207ccd192b0e06cc08380f9294e039a07cce19053a03e401d429d9a32561c0d9810702ed03e6215840b03663464ac383c5088a20cc3ef8317053a539c07c420b862e00ea0d9c4d10366527c288820a89a3527c8a580a704bd039e14c8257060e2234073427d84fa414c82a84bf20ad09f613e9067096a41ba13ec4b9096641a212cc1ed022a2874ac883f9037a070c12c934304f9) (ReplayFast.packedGroup 6 0x324a1e93f701a6108c11a877f2b7a31c4029823b2a3a04060a085ff081e08b43f0881710d6040411283bd07ca239c6774101820232da11fcb7f1ace4c341cf8758847718440c980ab00da014c4fc4235a8a2001a113cc110df5087624792ed0d4206da10bc00701a64fec37882e70db608dc10e8ce305c60324a1e93f708464634a2882350efe050410b81bb06e2170a10bc15b0bfe089c3f1885f00aa18449fb812905a6052408b817902a605443fd85f124f2110427682170a0e090419d8865031245a41a0836915b20e347d283851f3d08de0fe918d040a080c08d4235aafe0a5471d421d82b60b8c003861103da4fdc06993df0312061c99d8335006a259421384ed000e4fec67182e701924fdc211821d000e50f4069951d28a200b43bf846706d22d2465983af2379087600393fb19c61b6c06493f7042e2d52107c20f0de247aa10bc5ff0a12089a107c423000e479c3b941f9a522116423e41cb8016003c7ba81ca8133026431c41f78b8a16342a2817883df034c30083b6821f50b408740fb81f604120e2c2c10769070e72d84ab1fb907062168dde837f133c54041bd837e06f474384ab211d06fe8558245210506f624f84a51d3904ce09981bd093e128c86441bda11e12a484f413d827a3c2478684a31e25044e2748113005906de272808f811e00b20cbc4f900590596386856b00ad057e233802c817f1764714402d805a02fc652410fa28e062205fd43d02bd013605f9002805b01340168319184901360db815e805b0134087815f0f261804a10802c821f0c7c668404d97d2043c0af93fb0099043e8a8815f14da2fa45cd93f7058a10b459c8cc502ca315c0878c8307720c948de416582be4fdc59c8ad110661f7ca738cca823f50f4003402d999a065c565802d1672047c6528165037a4f8c66241bd837a315c0b2815f02122e6c2d087e10fae178c4bb8191212e320a0dec16502be18040848b9b0816107c0de878d19961d042fe92531c5106f60af879319a20fb41918a6c82cb059c665411f805a2ce46668197159616840af811f18ae059420783c1037a2e6c0cd95790f160f943ea8815069a4b320ded60b02bd047e873811e832f065c0af9457023d065e0af8197036f507c6684197832e29b41918ca4832f32940af8ccd005a2ce408f93d7173610b420581830796107c66585950a820b340cb8cd104da0c7c5f44197883e057c300879327f61e345f48cc514fe344c1c187dd032235da0c9c5c30c6100b608f802d0bca3292016cccd02be10943958b9b005a05fc565404d86463342016c15f0886180c6668009005a44141e880ad2266517c0268c57199622d43b883bf0e860a4c15d8fd682ff4e6c40940e5838203947a5849f1e8d039625480e481ff03fc7c88f8909463e32072c4b51e8100b69fb9461005900a610d86110c0222dc0728197132249e4287802882e718049ef41398c1e0daa08fc7ef199a1d34641410d8876047a073c0e7000e469c06e40e7800e05fa06ec17705fa00cc07d8105111a04ba067c603243e08dc930806b04a103062fe891e806b004401a405780ae0a5c054c29d042a03041ec812907ae05d406780dd2c1a54b405486ef08461c1449a82c50542195418440a987b204a41eb8175075e08d4054802b062e578411940dd8dde0bb415695ac819f0f6409483d702ea037407340c1853a0854a1880c0818b04a406740c182520f1407d817501820314105802a818b04a438289350fa209bc8ef83091dde0a8c37040c1825203bc0678eb880af0a740628173042a015c060802b062e064c08682d502720ce20c9c0fb059e084409cc1391269043621486ef0846064c130810d05c208cc09cc26f131604e20c9c4290dde24d4176823301920892086c3310766103c2e694e304f10306060802b063a0f3a02bc057025a0c7401540578c0a242c3a0805705960b541c4945f01f6056c16789d7222e1962072c617074e093202bc0570271033e7c080cf04e9031610a8795000e0edc10a8173018a176cb2096370e8217cc072951505c20b3ca7e848481cb085406285db2c6e17ccb20874102e60a7416a832706560cbc179955f02ca1f84435947900ae0e02062c0c502e60394059817681cb085414e94cd032503160b9829d0832001c10b822301de031413d82cf05aa0b74ada84112abe4f1c69087dd021a0d2a062c29d018a0cac1bd80570702238c17940c5825a03141618d130fc21f5c072897700ae0a6a062c0070446033c07781d502ca03120c9c27b06260d2a0b9c21502e6001ca6680330326066417e419385fa10c40db8193047d06de07d87eb0fbe084c01d81052abe05dc2ed81b3862604b20b9c00702e60edc1e281d5157d064e01980f7007505ce0b9800705fa0f14015803301f60414203843108ba111401985c90b9e20cc07d8869020a133409741738f2a08520b4c3c118e1055607d80e6827b04f4785849f1e1d04f625a84a91e0d04ae8028ff70956399a092c7190e26400a089c1130912121c2498e8c8243028c9c5411b857e504415a40ff88b612d42548f8681af10dc91540d38c02001a067c0cf067e035c11d40cf81a6033c121404f85a60fa41ea40438a3a00a608d80290016010c21e8439087e0fbc1fb80f900ae02ac30b855b04921ddc02791ed0a32074411b85eb0b1a0a7c35e84770242))) (q (ReplayFast.packedGroup 6 0x5c69fc80068287050c003416f8726001a0b1c1ef2c49056610d869882a3180c90f8041203904f6259802c826745ac0db412b89de111c5b241258b5600b208cc70d00ad0086010907c822b0b6433782f706522034405852121ea1902081c2c5082a10dc201410199ca2cc2043c087005903fe09480ab23ea068c8ef40fd85ce1bca027c04f17e5039635280e3832a126a06cc3c30231034e05180970045028602281f88037028400d81e88143079c76381db03be390204cc1df187e3e22049c00700df1e5c228405f81fa13ac0164005800a038c23a401fa4f2065400f40358a4e00b2002c035000a051a00dc1d903c207747244013814232ca002c179000e00d42d383f5041e1844a1e81ed27ee4fec069812905a64634a28814b0b1e01fc02f877f00de056c009815302a2080c2f892790156143c0498005075e07d43ea87db0fbe22bc15980af19c60264a8e81f7031200b4156874b0682117c4a282650ef21fd44078329129e12a400d40af815e06f2002c14b02520b4c06c8eb91f923f347e58fd50e32001206cd18d040602ac06c8d3f02d103668c68203016234fc01680af098e06f4ae183a8815f1c841354093806a052c00380d3231a01bc10193f703120a9c049409999c605042ff93e304522e4c65b83dd2af1024e01a800712ae5142037c00728a2017c3bf80350296034c8c68179022e04442d3820f287a07b49fb842328ea01bc03682168037006c75e406f87ea110403783db253656a488d406f815601bc2638eb91f923f3479384fd04a501be0418dd880bf001c01a814b041e4fec17682b104ee338c02f90030e42406202fc71d01c900d6107800727f6034c21180c9006a1dcc02f8099022a045c0bc813f015e12740fe951d01b206dc336806f0d4215dc385874904da1d5a037c1b70156001c21187730c2250f49fb93fb02520b4c86c85190bd603fc671814100de4d9c0d081590d4e07341b9809302060402049cfef1f76253c049410386820cec432916909f62b641e983611f5904067948fdd1cb6058c7db40ff824a401438f902281b3034c00381fd015654748c6943d27ee4fec24784d30a1a14546bf853b075a01ba057c00701a602648c68111002204fc01a820f015e0364079c1950b850366016800701a6108c3c7877327f604a416981b7038a19b496b86fb0d4e070c0958e5f29963eea057c00701a6026409f8111084600d43b9820f27f64f7c05794a309361bec0db4099829202b404c80ab0292017c00380d3084600d43c7820f27ee4fec058802d01fe03cc07280d881ff001c9fd80d30cda064a079c6b501b21c740298f2d096a3ca2072cfe320021c7c27d8ce2813302ac0a4800701a6463402f8423006a1e3c3b9820f03da4fec169834126ce1d143a380f32a3a1cbc1c88227005a0e74387826d038e132c008802314d20ebc1538bb3074630344a280e503221a3401c82630fe243d409e814900fe001c069918d0b1e50f49fb93fb03e6036404c87d30fae207441a80ff1666059c35c8cb281ff4fec53284450e3a34e41ef837f193503ce00382250291026680c8fe31df23efc87b8ff280df0404671405f800e034c02f806f000e034c21180350ee6083c0f693fb022205e409f801102a649e40db809903fa06042c5409980be001c0698423006a1dcc107813f022200440bc815324f206dc30885f109e246349fb81890b861d142c0406fa31a0524101821680bf001c0698423006a1dcc9fb93df10f6026402f80d3000e4f7c211877327ee052403782a3031229a43a287471a1e0e4204cc0d3000e4f7c01a820f0c224fdc08881790d2a04fc008815312ca49e40f584f1031206dc351853a80bf001c9fb93fb01a6001c9ef951d03120d8c3a38365044e0ada01ac0c9041e001ca1e81ed27ee4fec069812908460b4c36d86f105ce0b8c02a809902de02ac0b882350efe06140dd918d046e54740c480f3030e4cec016819306820cd401a825906d20f24153844105ea0c245d98133128a04f407f867300be09943f890f50f7e040c0cc86b905063efa11bc007044b034c8c682178162170a0dec67f2001061611a877f000e05c406482e7013205bc36d805505c61bc4107943d03da4fdc9fd80d30846061471d83a50292008c0c4811702a21fec1b483c90881061671d82d3005a052408b81790d2a054c3fd9279088206f40db83730d961a9c3468e4d030a070e12081c2830b3e9c3398185208a0ec4739418585ca0a2469b8e7e82e3001c06981d105ce07b4211877f02e20dbcade8e1d02f208ea0b8c20f01920b9c04c816f02e205e4a3e818483274b5c12586ca82e3001ca1e877f05c61ba430893f701a6108c0b8823f121a064c24780b10b0206da0b8c0ab00da0f6c263951d005a3c9c12985271f9905be3788007287a07b49fb93fb01a6108c0fe93df046e514404a877f004656f40c18c4f166600b465a88e302e21d0c65485271ea5026617380c9000e50f40f693f727f6034c211821701324f7c8c6945102de1dfc04a80232b7a060c6388cb711c632ca04ac095108d026600380d303a208940c281790156085c00393fb19c60b9c064943d27ee026411d810198e2014c080423b8efe108c1b78337121a025c24c94030a3902660038225030a1bc410781ed0132520424b92d7012e06da112c0ab042e001c9fd8ce305ce) (q (ReplayFast.packedGroup 6 0x33d49ec8cb881eb03d467a411b81ea180c6958cf517fe2ec418a814281eb03d40b78bb081eb03d40a281d5029202c408d4145ab0202aa07ac14518da2b4407a883121d636143038180828b04440a2418d823a023c72d81f31cc5023e0d8808e830b3d241a390aa82ab06140aa81f503e639ea0c2d0531cee089c83441559cea06c482b414d83b607d4854408f9fc607d404741458c06154a09bcc710dba312a053c0a721563a740ed908e826b07cc1138e98826739b47f681db1ff900f67d38b67007a39fa053c0a72106078474340a783ea029a098c25919e904b66da81cf01e1049e0f48e5e823b023c72f411b8c021e4ca118170820342ec8538ac51f25037e0f78603031202ac080811b04a604748b6937901be0512091d0d30362430a08ecfe103ea3ffa08dcf4d036207d47ac90e31e8904060f2802d037a07b47a190e31e9d03fe07f909b218607d475340ff81fe424c0f68e8881ff04f40168ea081ef4c8405c40df9ffe13fc76040c3a01607d473640b99fda402c0e18ffc81533fb481081f3201502769bc9321029501e6112824280af027402b8fe303863fca02bc1f303be3f72013c027007601bc386805708761c143da406f804e08540378032804f4214212821b004e1c3402b913301be00ec49a868700f1009e4b4803b210a109410d8707086e040c39c8135073a345c013409d9fde3f7c0e39000813701dc072408b858a10ec41686d2810739740e28e5a80cf019c00ac01501ce020610a806f864204b2033c01507b204a4033806f007610dc81e80dc80df24f400a4067802a039c0d94015810200e40338129013a0054105870d02520b2c10c80f700ae108c37790f307a20f148f98eee80cf00ac0548323042a0c7401c90f30dae04b41628aa308461bbc32a4039825200e42de85bb001205dc01c85bd02520edc08280390b7a04a42dd800900ce0c2c040808300de0c8c10a87b1175a362440f82f2810704a41db821100de0c5c11987b105e101be1e6825680cf04a401c85bb001216f4073806700db24f4114406782520e5410a88530642096c58583b70f620b1a01cc03900ce039c09483b700da020c10a825d064210dc163825b07b240f4585888d050a01bc0dc925e810700e449e870d00ce015a037c28d04b901b62df8067807201bc1ec8038801300241454063a12242b40ed8e9e8073020c04d80670b7200e4036818501020754ad68ca30172018c0e980fe80c704a4651877d030a56b4128870500c6477c394826f008e2984154820880db020c04d80670b7200e404583d700da347415c82612b5a1f24953408fa002089c7ef406d811e45ac15c80c3026e04c4126806d22121372061ce631cba077c72f408380ce16e401c83d10106022a053ce9303863a72041c0670072026c0418081014e061405cc1292b5a4e2465140a78d8a0f4414682b5014e4fec13f40a7809256b2041c6bf07a204a42dc81850102029c05c80c313e60a340fd9271056a020c1278980817304a4ad692051945029e094876b06ce066414981a4813700e405383d7013602e438b826d1ac6254c08d40a78072019c0c281290b720c2c053825f01730f4414694c106921a8c35087bc814f02e419180a6817331c408087b1031a32ca053c31b04e2301c3d881a28137019c2dc825e81170af415f8d1d0265019e03380b880db3bcc0f48ef880cf1c3401c8129078a4ddc1e880568073022c08e8129078a156c10381ff040607547b18f27015205341b9806d01361d4c2bc87511f9602e40338255034e3f4c3e587cf22d2200c9048fb505463e8401c95968137029c04d812905be0ea404e80150546108c3778ee105d502a609483b702ea055419180a8823b16fc045c08b025216e40c280a701364614086c61101f24adc96e40f9a5b6470a045c5b90136081c0ff80810116507c08e88bf04bd030e08682df024633ea045c1292ad6091c09380c309e6022ca0f86110252135c300873d2a85022e094812709e6030c8fb83ef283e135c17482a30c2211041d488b107561462040c08b04c602049eb861322a216e4712843904c1022e045808127ae4544132879901f1099631b808084c70204045925d27ae454407cc0f904c31d642568001062e0332045c08b025203e4185808b01024f5c2ad825e83472cc418d8b0c8117454447d8b11124d005604580148103098407381290346020418594a701b909868a8812d062600ea12ec21504ba0c841a7425f82520c2c3ac8001019a0c8c12cc74d193509463ac8001019a0c74231424d9d7a07a476142439fc6090c806424ba5560742124c6bb0492418c2b290728493157c23d4245876e04120c1c0ab0b72060a112c24503e608947ff42459fc206ac7ef4243827a4002120d00d0ac23daa11fc879231908ee69d918c846f18441e3422982520372046c49d011900b625d802c844f12f40164225897200b210bc5290059083e2da802c83ef14d401641f5896e00b20f9c4b500590216042802c83db130401641eb8b3a00b20f4c4b10059079e257802c83c312ac01641df895200b20eec4a70059076e252802c838f128c01641c5894200b20e1c49f005906f6262802c8363130c01641ab897e00b20d0c6b90059013e589804e83330f5c0d5419389b2438a0c3c4b525e9061609481b082eb04a40ba4181a41a001a0bcc1ef0a75) (ReplayFast.packedGroup 6 0x1e6c01d80dc80df181420b803b0252113c21a81d102320faa01dc03b02b2020201dc797016604a401d806f0f2a1e5c12e406fa8be041c0488aa6807704a43cb879500760c1c037403b81021bc43cb8795042a0c6c10d803b282647bc08188a3018a0cf41ce40c593960a3c01140818f2e1e5404040c18a8a411a05dc035000e2a12042cf6101090266001912e8097012c0a540678eb206fc0004033a8c20242015c5bd0155009e1db810500560a5c097811900560edc013816b00660624a53830b0b2e02ea019c165004d00ae0338032804f0edc0138033078a019c0bb802b071602645d6835f01820b3a04cc8111c56084a013c02b006605d4a2f954901320c5c0134099884a1814b1f408d80064b5a044c68301f9020e84e8ee521890066017808c802b005400c90b50386431200cc1f3038e429a00ad09d2102077c845400783ee085c6714003800e000c80540078cee000c8018019000619f433d86770cf21b1436380151f4e001c041888b08f202240b180ef013203141a2834302e63d4a062c0ef02c641b40b986428133031404c8fcc818b04dc5e140998786060a044c07b010b09dc5f940838d8e1b1433c801500064b34003c79b1116001c01985c701ce03bc0628ebe802b492c001867d0cee19e436286c702c6222c00380331f4e00540c4830d085e03ea00ac015006501a606f8fde80c3053474d4039833a39ca01bd05320c2076c73b402d810600b40f38fdc80331b1c33d800305660aa433e8fa7003200f433b80852b2e1fc487a919d01ca39fc822907b00b648241b9811b0ab636fc3a6806280330184034867d00063e9c15482b30cf619dc33c86c70cc6484400c908b1cfe41148478f431f120b641be8303212200e42bc85c28033018424080690b1e19f40018fa70cee19e43638645013200dc867810100323d4201bc003055201849088099024a01a433e82b30cf600f47d386790d8e198cacb82d90ff21edc42181110112075401b84730b8615e40ae854f02dd057679c8f1f06fa3d5201bc037030a00ca092c05b00b23dea088c039010e02aa04cc06100d219f400182b31f4e19dc33c8e991d3a391c16c83470a9e42bc01b81850489018633e8003056619ec01e8fa7055219dc33c86c50d8e19243318111013205740308e991d2a565c2a587f9108611cc01b8185042a00cc3898e9b0a2a328a030c099022200b482590bb2b2e1fc487a8d33217a145478880611a720dcc34e9129218102660889087211639fc822959705b21fc43fc90f50f6e34cc84685151e1234e49d2869d024a42443578098822304448438e7f03ce41ea088c111005a076c85141119d16071474a4069840a066433e80031f4e0acc33d803d0d8e19dc04295970fe2467405580690b850216088908a80d3156c15482b3000619ec36380851d1639cc034811a810b156c3638003056619ec154808502363fba0ced04503b641220a6c14d2119066600186c7033a06640018d9c833b08142e3862d201506661028003056619ec15486770d8a1b1c04d818f05f20c240a49003194606645428713211906661598149194600cc0c28a36831f2ecc2e140198a9e075c00c4185806e19ec33b888b08f2063a0b7c1d71f29057674e802d217d039636380030566037a028c0511d1639cc9968e9a80a3076c0a68d33209100de01b86790cee058a01bc0070cfa000c7d380510d8e057c159867b0cee19e401b8111014e140436e80e502de05740b9c0050f9a1dca0b7c005179105760c2834703b6391a01bc00300a21b1c1598677006e052428a811f8e26401201bc2b31d32044401680368223429c0ed8e9881cb38e40ed8ed881bf397c0ed8fee80a31b14363815f19dd00de6d282b321a2014485d40038cee19e436286c70c8a047c10a8ce3042e2a14001813d09f607d40e18da51fea00dc1598ea51d5a014631681490e1e039201bc215042e2a1409e84fb03863fd40af8051015a0aac055803720ee43541dd921125460ea464740519b4a07d409e8ea51d5a0d24316819d029100de04b900f00a23f4a001c6c70cf600dc00182b30289000e363867b006e000c15581448007047c36286c719c6085c33e86770cf600dc001867b0cee09da001cfe51f6e2a1415a813f1fba3e8c778869f05ee05740018286806f047c36286c719c6085c54282150cfa19ec33b867901be02b4051809705660aac0558267041e3fa49648fe1242215e401b905920be41048198f7d0c5a0b640328bb30f52416a06fc11f0d8a1b1c6718217150a037c055814902de1df206fc6c70d8a047c6718217150a05240ea86c70d8a19ec08f8ce302e6085408880df23190446363811f0d8a338c10b8a8502964844362811f042a19ec363877d19c6085c5428111033206543168fec8333099c02383e082e7085c54282151a0e3a240a4877d02de02ac1078e810c5a06520b7c1730429051672d81e11fb9047e36381f70cf2047c0a292cd00650516003811f0cf24b3208fc6c703ee0a74363803503ee29d433b86c7006a19e408f80050ee62f641f783f3062a306408b839b0609047e18f800517e5046e245869f1ce6076c8224095823e025207acd1b28c649e40db4095997203d43018d2b2886163ca2f809502b602ac1e18bff023610240e0831500fe48fc61b4095a8be44cc04a87708287057c84940f581ea)))) (q (q (ReplayFast.packedGroup 6 0x1cb41d68ce3002a008c01b8039218a01ec9798134807302040f981f5010604fc7544037a13a422c81d81b101020b5c742813f1da9008e16d82d91f4e020427d90391d9a06c409f8e6e802b1d7439683ad19c6008c1d6872d007200f43ae801500fa0eb43968c71081a1d740ad8ce30b1e00dc01c815f007a3474359857b01d622cc055810507822eb40b99003011e070201ecce302be0c246198105062205ca01cc75d1fc900de671802385b211ba006c46b0155002e026806b0046069400592910366012c006402380164a44035804d036602049a4802324220472011c00b009a06cc9a4806b01024a440db808d1c66000c35382d30c9e031c3bf80a700461ffc8b4803d01120abc13695ad006e036405780aa804700e403080511a6639fa005c0c700d601340d9800b035a012c0d2800d958a015a005c06b009a06cc36d808100164844357816c801706cc026806b010202bc005800d01aa30a402b8677225e38cc00186a705663f340118787098e4abc1bb40d581be45b47ef40af83fe45b408e8fdf2422037a035c72900d645b402b406b8366013494b8729009a06cc08381ff040245b40db8d1d0579007600e80db02a1013606b804c80c74b0424a80e2809b45b40268063034a015a031c04d00c638cc02b4063809a018c28e808d00ad018e040804d036603ec035868305ce02bc0db95ad225e023400186a7055e018c1d48519253206fa057c2b100ad01ae3c382d3015e06cc060806b24ce2ab40dd804d01f6015c4c7808d2416579c17440af8366020402680fb036e19dc897808d00061a9c03185190d1a393401c877f0bd6029c2c6803d10a61fc487a874d051100f601e95571f4d0136057804b092a1a9404081b30db645b42e19001009a047410395ca815f06cc07d80c10db6000c0b080c70efe1e1c0cf81ad00aa038c0a481a925462ecc0da8001015e338c0dc8fe302e6057c06a41b983e61d847f441b58db605b6026816d2001067e0cf81b504361b9c682818f257906d6040800301de400475f81a119c63e04542419f8102000c0cf4161800606cc002808102c2067e07581a90369058605580050102031c169800303661b6c3bf890d02c2067c0d48fa726e604720cfc04d20023d9c333816110a634740d4819f1f7608c472f41618af2058448e899281c701dc07141b5a2da04720d9c0b7003506b601d92908047106c8cb91c700450696394804b000501b603681a4810b0bb404241a789c600b2083c0b7020d06967f08ff103863ffa0b9ccb302be338a013c173004d068e8a48026812b0254013402b8056009a0cec23f004d06661258026821b043401340f981f2009a0cbc23b004d061611b802683072374013415182a2009a050c0a1004d05ee0fc8026805300a4013417783e2009a0bad1c3004d033e067802682df5084013416b8866009a0b2c47f004d05760bd802682b30dac01341578eee009a0aac635004d053622a8026827b07f401341399276009a09bc72b004d04be4278026824b227c013411b8ee6009a08cd51d004d0446a0f8026820f4f7c01341059a4a009a081d235004d0406906802681fb183c01340fb8c56009a075c5b9004d039e2db802681cb184401340dd8b7a009a06bc793004d031e3cb8026818b18dc01340c18c5a009a05dc603004d02de300802680db01b47f781c51fbd01b60ee813d1fb9012e00286de806700ec0db4031836a17c200bc02727f6005a00dd18d004d005e013801705220a3c14689cb00964fdc0198421058a00c410d84c707b6006c05b80bb0bd6100c18080c70a8a055c2a3875f00d902ee0138031009602dc9fb8033002e0a34148828f139602ec3ac86bd018213d42db847d016a000c0db40c1804e005c14680310096272c1478291016e02ec0138017051a04e43ac40bb804e4fdc01983db098e108430194c5004e01b430785870b6e02d400182bf26e6055205bc02727ee00cc055401b804e4fdc01989cb08420b141fb86d3003501b6036830a81675004013409f949a26b4531409183a2009a00dc0270842500200bc02701164fdc01980310036024400b809f24ea053ca2f4017804e0fec9fb80330b6e005c05a409f804e024430783fb27ee00cc04f850326c2150a04fc3fb013e009c9fb8033138612340604091804e4fdc019804b07b6131c05593fb00620242036c0b30eb207340368f850ada0c8c1f3401b804e4fdc019808b00960f6c26380ab27f600c400d8091861607343ac825f016501b606683230261006e013801b0b6e4fdc019808b00960f6c9fd84210c060ad41a494a301d608e200dc02701224fdc019808b00960f6c26380ab0062180c05b806d0cda272c15a801b004e183c9fb8033084247e496182e7210a53d40d6401b804e03040c5801a816f0c2c0e68759049101b644a806c8123009c3018091231902ce26782a51f090246013809127ee00cc045804b07b6134c15e4017802e551a048c02727ee00cc045804b07b6131c9fd889501220dd40aa4091804e22549fb803307b6131c3528154811752d4013821b27ee00cc210808b28bd020600380bb14e901b627381968097035c013400380061b2a016c02d1cc23fc40ed8fe0808b05240a580bd2ba1009e013829c8077011402540278076009c036806f004f00ec0948026807700ec09483eb016e1e6a01dc12907d6) (q (ReplayFast.packedGroup 6 0x3605b816e800b18340cd85a102ce17f40d783dd00d64e1c3b280be8007039408080050006039c2468157033a065c0b2815d002a4c7c0c28117014a245c9124005846a00440a481170216052c0638005016e03940ac80590156000c1d280130ade179c078800f03960f8400681630e8a007c01982ff008a376c2c0400d80b2000c072814b000a0e942b785e70156052408580f103960f8400780b70efe0064286800d0cee00ca009c00501ca000c00986db0f0e1f249848055003a19dc26989b8803b016415f82b9071a0f6a00cc0cb0be100560d3800300762b5a008c0b100050036002954d02c5000e006802b0022034c10f805900a2030400180f3028e028c03c800d00560054a2f4011801a00ac02880c1000600c4110810b09e6006428f400d8006014402c800d043602ec0798148801b003401b8050801b000c0a48051001a026c060801c801b000c0a4807700a2052c02c80110bce003200ec00300a248440104003809a0124001804b007a027428e8023056204fc042401580a2016400e80970182158c89980150016009a026c09d00ae008c02e804d00460ac402e8729013a0212011c09d00450176015809d0265013609f86f68093027402b4039885a4eda018c05901fa0172015c0c5201600c426a802b0062136c26f90211d96018c7f64031804203dc02c857b00b9008601880210156012401880391ee6031405c80a900e20acc9338fdb03b23cda024c0311ee604a403d80490a2a04fc026870d0e620ac4155902b1f8e3b2c7d9806505ae1ea2026c07b00720132024c03100f600e4024804d809a02a2024c0a903321c3409482b105561c8c7f6900b1f8e409c78080491f6501ee05c8039a64200c603d80311cda1ad411381b1212600bc01c403180623aac87180c31d1100c6805803121c607d47f6403183ea01ec0178031007302ac3d1803880f703fc871807b00fa432c0f68eaa80fb06f40d58ea080f703fc87181231d4d01b618580530155018e390813b030d010e007803f02a10106097821b0176018c0178041074206dc046804280c715ec031406b90ea0cca030c0e502a901660d9802f81ba00bc08890e300b201d2017c0dd00b203ac0178727031900860358021020e34741d58061015a016403891bb00a60c2c000824102220684098406187a20ea2010c11100c20264056805900a61624010830a80c30164106805680b302b402c806100d9016606e80eb00a60444964809901020162036c0dd00ae037405681110102081c06e80eb00f501ae05b813c80a70f64228810700da214c02983d901ba04440ea808100d601d40ff807b0c3a026402b407b9f9a4b241d581c9200101d6011804d031901ae0c9806100d600ba036c3d9012501a635281110005017e04a828a8083033c02089cf26c24b0202ec5c300a10116088800524de02dc3508003008a0acc0be80dd01ce004c055816302f2068c1b183c90e8a03eca2f814b029202f4078812d001e0f8491c40458d42000c05b81190d42000c002926f00ba05e40d186d50162011415a81b3083e001405b80fb029605241ff80bd00ea0a04ae84045883e058c002836506ae517c022405d800a49bc3508003002605f202dd1df01f100b6016841d0225011e028960d093646ec322835d00be06ec01f810c805f00bc0234023804601a202cc0eb061607fc30e4053818e0312004c177001100be01781e103623fca023cfef024e4002018ce8903624282015c16b005500be73181df1cb9008e0a281c3004500ae09f8174804707d472e401980e22ecc95b4013816205240a5806d00560374009802f0312011c10d80bb00461c7c3898ea100323a6a017c02b00da004c017871f1cbd00be06e80ab28be014c71f401381ba004c090802f00f60522017c1490312062c0a9925501764f9c07a401981f600c2009c02f0292052c036802b01ce03740948013008e03a4011871f0e3a3e9c00c805900ba3e442698f8c804703740c493e7045e008c08d40138296032406e806d015600ac073805b010631c4a2f8105000a050400981690bfa103c602822d05b24eba02dc089029204a438f871d00fa3e9c08f900100320aa428a805b00ba3ee2017c14901ba01b4055802b01ce04a4017807f01121c7c7d3811f0032145402e8fee8113517c029407f8106041403f4083829204a438f8fa7023e006428a805d1e9101fe6388743002500be3a090850311006601795970fe6006203ec1e31f9901b606b950a8063143c018402b8162039c06e802b00da11940e580b1029201b403dd45f029602f403cc00501e101b606e80b1005605240028105016e039c0c4810f210a035c011806d1c76045c095406d8292052c6d280c101f6011c0c491f9012a400c0cd80310e32143c7cd406b815603ac393406189b64c82028c09d00f201b40b8804d8d4a000a024c4fb022900f63508002806b00d40a1403980fe1a3c0d884c8806f052c0a480bd000a02740db803728be03c4024803901d634743f240398b86003401c403780ee02f4002804701e2086c3b880390b85005606d821b000a29fc05b82030b8603f40b78181001600f404b856f009a063c00a8036809b1d7402b403d8006528c04b8280807302dc0ca40378e5a0eb4602402381ba039c05581892a9202dc082942d0f06088c6828129012a113465f40158eba) (ReplayFast.packedGroup 4 0x1605b8053003600bc07380ab00b205340028c37002e00da002c005186a005c0224059996a001402d405380b210b405583c300a61ac2034c005021232d201ec069007a1472001c00300d900f6088803c801b01bc0064067800633c2003c111000e0032027c003009d0196001936080c7021c006405d822247f202dc0030615015607286fe80a757840064051800602d2026c0d10019012e297800c8093044465f4045822233ba020c00301dd00fe088870a8077000c07640398222326a01bc11119e900d60888bb680670444638403182222d5200cc3230019005e18d800c802b003408889128027000c01f805a801b03940aa800314c6000c53e80590062004c00184430062006405583c314ea17ec0068a81013e43b46ff92d108121fac0df8a2f10d20f8a006c003002a00cc0068895084a28bc162801704da0bac0928111000629d4542800b006900ce0888003045500560188015015500c601880ab22a2000c48193b7140900c60018031145e060c00e806680630444001846c801f000c007402b805e02aa014c00306b5009e0888074804700241d340218012551a00fc053195900260018008803b18fc01440198006004c2168a62802b000c50d8a05007229f2009c0031435004605d901c801f039c020400d8006003406b831d08d9))) (q (q (ReplayFast.packedGroup 3 0x242308029029e004200dc0130032066c2ad8009047a00340e6846123fe34bc248807302ea1474278808b007e01748f5821c801b3d9c025800d1959004e05d811900bd002e001800901550016001800901560014001c0070006018400c8b32800f000c00380ab001200c2003c0030062003405d80050232017c0bf8048800b0754002804300a20194038842502f600f402b40058742009a001c003000a088c020804f000e3afa002c12500c202dc02d8069027a02aa001c06100a6108c0028007016e088c00180ab00c6024472f800b00ce028422b400384460754017801f009a041c003800303d63b6c02380130059) (ReplayFast.packedGroup 2 0x552401d92c100aa143400e805b0eb2131c1ed857f01c23f2a002c005000e00145994007803200c2002c005003200140018b9522a2005c610400580920f0c0038033000a0112003c045080a4edc0c88429002a009401c400592964eda001c00700060014005945f047a004c2ad801b0012066c00c800c8013)) (q (ReplayFast.packedGroup 1 0x400a80cc80130014081800380062e54001800a800f000c00480070017006401a400980062e54003c0b703aa00142128137016644cca5a80230042) (ReplayFast.packedGroup 0 0x6cc0158061000e107c0028003026e04e4004800f0eb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41320 : (runProg 6 (evenMask 217) (s41320,get4 s41320 0) p41320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h84 h88 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s41320 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z3 1)⟩,⟨Z601,Z4763,Z601,Z601⟩,⟨(R u93 Z1496 93),Z5499,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6574,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z146,Z3756,Z7736,Z146⟩,⟨Z936,(R (R Z4893 u63 63) u127 127),Z936,Z936⟩,⟨Z1765,Z5668,Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z6841,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4130,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1191,Z5091,Z1191,Z1191⟩,⟨Z1943,Z5974,Z1943,Z1943⟩,⟨(R u103 Z2819 103),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z499,Z4474,Z499,Z499⟩,⟨Z1383,(R Z5249 u102 102),Z1383,Z1383⟩,⟨Z2235,Z6266,Z2235,Z2235⟩,⟨(R u126 Z3196 126),(R Z7345 u104 104),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4801,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2457 u16 16),Z6630,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z178,Z3823,(R Z7758 u64 64),Z178⟩,⟨(R u84 Z1017 84),(R (R Z4965 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1820,Z5711,Z1820,Z1820⟩,⟨(R u113 Z2602 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4206,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1217 24),Z5123,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6043 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u24 Z2859 24),Z7181,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z524,(R (R Z4552 u63 63) u127 127),Z524,Z524⟩,⟨Z1406,(R Z5280 u102 102),Z1406,Z1406⟩,⟨(R u60 Z2252 60),(R (R Z6323 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3319,(R (R Z7400 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,Z7578,(R u65 Z63 65)⟩,⟨(R Z746 u16 16),(R (R Z4825 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1604 u127 127),Z5588,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2495 49),Z6753,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3994,(R Z7801 u104 104),(R u65 Z227 65)⟩,⟨Z1042,(R (R Z5011 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1836,(R (R Z5754 u102 102) u106 106),Z1836,Z1836⟩,⟨(R u84 Z2664 84),(R (R Z6939 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4350,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1307,(R Z5161 u102 102),Z1307,Z1307⟩,⟨(R u45 Z2084 45),Z6114,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,Z7248,Z2946,Z2946⟩⟩,⟨⟨Z555,(R Z4651 u106 106),Z555,Z555⟩,⟨(R u60 Z1429 60),(R (R Z5430 u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6382,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3384,(R (R Z7419 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,(R Z7697 u104 104),(R u1 Z100 1)⟩,⟨Z883,Z4855,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z284,Z4062,Z284,Z284⟩,⟨Z1128,(R (R Z5046 u63 63) u127 127),Z1128,Z1128⟩,⟨(R Z1865 u104 104),(R (R (R Z5810 u63 63) u102 102) u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2758 u62 62),(R Z7012 u104 104),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z466,Z4402,Z466,Z466⟩,⟨Z1348,Z5218,Z1348,Z1348⟩,⟨Z2199,Z6190,Z2199,Z2199⟩,⟨(R u60 Z3054 60),(R (R Z7294 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z575,Z4736,Z575,Z575⟩,⟨(R u29 Z1471 29),(R Z5464 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),Z6498,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3454,(R (R Z7446 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u1 Z18 1)⟩,⟨(R Z612 u80 80),Z4770,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1502 29),Z5516,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z6590,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3761,(R Z7742 u104 104),(R Z162 u20 20)⟩,⟨(R Z960 u20 20),Z4911,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1789,(R Z5675 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R Z6847 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z329,Z4142,Z329,Z329⟩,⟨(R Z1197 u88 88),Z5098,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1949,Z5994,Z1949,Z1949⟩,⟨(R u103 Z2832 103),(R Z7129 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4510 u63 63) u127 127),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1389,Z5258,Z1389,Z1389⟩,⟨Z2239,(R Z6290 u64 64),Z2239,Z2239⟩,⟨(R u126 Z3201 126),(R Z7354 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R (R Z7484 u16 16) u80 80),Z35⟩,⟨(R Z694 u16 16),(R Z4806 u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5553 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6658,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z182,Z3857,(R Z7772 u104 104),Z182⟩,⟨(R u84 Z1024 84),(R (R Z4978 u63 63) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1824,(R Z5719 u102 102),Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z6869,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z353,(R (R Z4250 u63 63) u127 127),Z353,Z353⟩,⟨(R u24 (R Z1224 u20 20) 24),(R (R Z5137 u63 63) u127 127),(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2043,Z6062,Z2043,Z2043⟩,⟨Z2877,(R (R Z7192 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z539,(R (R Z4586 u63 63) u127 127),Z539,Z539⟩,⟨Z1410,(R Z5293 u106 106),Z1410,Z1410⟩,⟨(R u60 Z2256 60),(R (R Z6338 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3325,(R (R Z7404 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R Z7597 u104 104),(R u65 Z67 65)⟩,⟨Z767,(R Z4831 u106 106),Z767,Z767⟩,⟨(R (R Z1653 u80 80) u88 88),Z5598,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),Z6757,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z247,Z4012,(R Z7805 u104 104),Z247⟩,⟨(R u93 Z1077 93),Z5017,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1840,(R Z5770 u106 106),Z1840,Z1840⟩,⟨(R u84 Z2673 84),(R (R Z6944 u16 16) u80 80),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4365 u63 63) u127 127),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1328,(R Z5174 u106 106),Z1328,Z1328⟩,⟨(R Z2133 u106 106),Z6134,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7257 u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z559,(R (R (R Z4672 u63 63) u106 106) u127 127),Z559,Z559⟩,⟨(R u84 Z1441 84),(R Z5436 u106 106),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2297 45),(R Z6398 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3422,(R (R Z7434 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,(R Z7706 u104 104),(R u1 Z104 1)⟩,⟨(R Z907 u20 20),Z4862,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1729,(R (R (R Z5637 u63 63) u106 106) u127 127),Z1729,Z1729⟩,⟨(R u49 Z2525 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z294,Z4074,Z294,Z294⟩,⟨(R Z1142 u88 88),Z5060,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1869 u104 104),(R (R (R Z5842 u63 63) u106 106) u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u126 Z2769 126),(R (R Z7038 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z473,(R (R Z4418 u63 63) u127 127),Z473,Z473⟩,⟨Z1355,(R Z5226 u102 102),Z1355,Z1355⟩,⟨Z2211,Z6206,Z2211,Z2211⟩,⟨(R u60 Z3061 60),(R (R Z7300 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z585,Z4741,Z585,Z585⟩,⟨(R u29 Z1475 29),(R (R Z5472 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),Z6522,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3460,(R (R Z7450 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R (R Z7470 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z616 u80 80),Z4774,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5523 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6602 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3793,(R Z7746 u104 104),(R Z166 u20 20)⟩,⟨(R u84 Z969 84),(R (R Z4920 u63 63) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u103 Z1798 103),(R (R (R Z5692 u63 63) u106 106) u127 127),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2577 49),Z6851,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4162 u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1203 24),(R Z5106 u102 102),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2020 103),Z6010,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2843,(R Z7145 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z512,(R Z4518 u102 102),Z512,Z512⟩,⟨Z1393,Z5263,Z1393,Z1393⟩,⟨Z2243,(R (R Z6306 u16 16) u80 80),Z2243,Z2243⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7371 u104 104),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨Z715,Z4814,Z715,Z715⟩,⟨(R u29 Z1565 29),(R Z5567 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6698 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u84 Z186 84),Z3866,Z7776,(R u84 Z186 84)⟩,⟨(R u84 Z1031 84),Z4986,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1828,(R Z5733 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4316,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u29 Z1255 29),Z5144,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2047,Z6078,Z2047,Z2047⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7197 u16 16) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z544,(R Z4597 u102 102),Z544,Z544⟩,⟨Z1414,(R (R Z5302 u63 63) u127 127),Z1414,Z1414⟩,⟨Z2260,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2260,Z2260⟩,⟨Z3351,(R (R Z7409 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R Z7629 u64 64),(R u65 Z71 65)⟩,⟨(R Z774 u80 80),Z4839,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5608 u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),Z6770,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z262,(R Z4022 u106 106),(R (R Z7811 u64 64) u104 104),Z262⟩,⟨Z1091,(R Z5024 u102 102),Z1091,Z1091⟩,⟨Z1848,(R (R Z5785 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u113 Z2713 113),Z6982,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4370,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,Z5183,Z1335,Z1335⟩,⟨Z2157,Z6150,Z2157,Z2157⟩,⟨Z3041,(R Z7267 u104 104),Z3041,Z3041⟩⟩,⟨⟨Z563,(R (R Z4707 u63 63) u127 127),Z563,Z563⟩,⟨(R u84 Z1447 84),(R Z5445 u102 102),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2303 45),Z6422,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3430,(R (R Z7438 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3715,Z7715,(R u65 Z118 65)⟩,⟨(R u84 Z922 84),(R Z4871 u102 102),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1736,(R (R Z5649 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u49 Z2530 49),Z6809,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4095 u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1146,(R Z5066 u106 106),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5853,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u126 Z2778 126),(R (R Z7072 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z478,Z4426,Z478,Z478⟩,⟨Z1359,Z5231,Z1359,Z1359⟩,⟨Z2219,(R (R Z6234 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u60 Z3068 60),(R (R Z7305 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z589,Z4751,Z589,Z589⟩,⟨(R u93 Z1485 93),(R Z5477 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6542,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3488,(R (R Z7454 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R (R Z7474 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4780,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5533 u102 102),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6614 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z174,Z3811,Z7750,Z174⟩,⟨Z979,Z4953,Z979,Z979⟩,⟨(R u103 Z1810 103),(R (R Z5701 u63 63) u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2588 49),(R Z6858 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,(R (R Z4187 u63 63) u127 127),Z340,Z340⟩,⟨(R u24 Z1210 24),(R (R Z5114 u63 63) u127 127),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6030,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u24 Z2850 24),(R Z7169 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z518,Z4538,Z518,Z518⟩,⟨Z1401,Z5271,Z1401,Z1401⟩,⟨(R u60 Z2248 60),(R (R Z6314 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3310,(R Z7387 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,Z7525,(R u1 Z43 1)⟩,⟨(R Z721 u80 80),(R Z4819 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1582 93),Z5577,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6723 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u1 Z195 1),Z3974,(R Z7797 u104 104),(R u1 Z195 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5001 u63 63) u127 127),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1832,(R (R Z5742 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u60 Z2645 60),(R (R Z6935 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z366,Z4332,Z366,Z366⟩,⟨(R u93 Z1292 93),(R (R Z5156 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2051 u39 39),Z6094,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u113 Z2928 113),(R Z7219 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z548,(R Z4608 u102 102),Z548,Z548⟩,⟨(R u60 Z1420 60),Z5420,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2275,Z6362,Z2275,Z2275⟩,⟨Z3359,(R (R Z7414 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3671,Z7692,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4849,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5618 u102 102) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z270,(R (R Z4045 u63 63) u127 127),Z270,Z270⟩,⟨(R u24 Z1108 24),(R Z5038 u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1858,(R (R (R (R Z5801 u63 63) u102 102) u106 106) u127 127),Z1858,Z1858⟩,⟨(R Z2731 u125 125),(R Z7001 u104 104),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z455,Z4383,Z455,Z455⟩,⟨Z1343,Z5210,Z1343,Z1343⟩,⟨Z2162,Z6170,Z2162,Z2162⟩,⟨(R (R Z3048 u124 124) u127 127),Z7272,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z568,(R (R Z4719 u63 63) u127 127),Z568,Z568⟩,⟨(R u84 Z1456 84),(R Z5455 u102 102),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2308 45),Z6438,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3437,(R (R Z7442 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,(R Z7729 u64 64),(R u65 Z128 65)⟩,⟨Z926,(R Z4884 u106 106),Z926,Z926⟩,⟨(R (R Z1760 u102 102) u106 106),Z5658,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2550 113),Z6832,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z314,(R (R Z4118 u63 63) u127 127),Z314,Z314⟩,⟨(R u24 Z1155 24),(R (R Z5072 u63 63) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1931,Z5879,Z1931,Z1931⟩,⟨(R (R Z2811 u39 39) u63 63),(R (R Z7076 u16 16) u80 80),(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩,⟨⟨Z488,(R (R Z4466 u63 63) u127 127),Z488,Z488⟩,⟨Z1370,Z5243,Z1370,Z1370⟩,⟨Z2223,Z6251,Z2223,Z2223⟩,⟨(R (R u60 Z3077 60) u64 64),Z7323,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z594,Z4757,Z594,Z594⟩,⟨(R u93 Z1490 93),(R Z5490 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z6558,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3495,(R (R Z7458 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z4 1)⟩,⟨Z606,Z4764,Z606,Z606⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5502 u63 63) u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2359 109),Z6578,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z148,Z3758,Z7738,Z148⟩,⟨(R Z957 u20 20),(R (R Z4897 u63 63) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1786 u39 39),(R (R Z5671 u63 63) u127 127),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2555 113),Z6842,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z324 u39 39),Z4134,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1193,Z5092,Z1193,Z1193⟩,⟨Z1945,Z5978,Z1945,Z1945⟩,⟨Z2820,(R Z7099 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z502,Z4494,Z502,Z502⟩,⟨Z1384,Z5253,Z1384,Z1384⟩,⟨Z2236,Z6270,Z2236,Z2236⟩,⟨(R u126 Z3197 126),Z7346,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R (R Z7479 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z671,Z4802,Z671,Z671⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5546,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6638,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u84 Z179 84),Z3825,(R Z7769 u104 104),(R u84 Z179 84)⟩,⟨(R u84 Z1018 84),Z4969,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1821,Z5712,Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z6863,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4214,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1221 24),(R (R Z5126 u63 63) u127 127),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u103 Z2029 103),Z6046,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2867,(R (R Z7188 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z525,(R Z4553 u102 102),Z525,Z525⟩,⟨Z1407,(R Z5281 u102 102),Z1407,Z1407⟩,⟨Z2253,(R (R Z6326 u16 16) u80 80),Z2253,Z2253⟩,⟨Z3320,(R (R Z7401 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,Z7581,(R u65 Z64 65)⟩,⟨(R Z747 u16 16),Z4827,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,(R Z5591 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2497 49),Z6754,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4002,(R (R Z7802 u64 64) u104 104),(R u65 Z232 65)⟩,⟨(R u29 Z1044 29),(R Z5014 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,(R Z5757 u102 102),Z1837,Z1837⟩,⟨Z2666,(R (R Z6940 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4354,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1321,(R (R (R Z5164 u63 63) u102 102) u127 127),Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z6118,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2962 60),(R Z7249 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z556,(R Z4654 u106 106),Z556,Z556⟩,⟨(R u60 Z1432 60),Z5432,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6386,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3385,(R (R Z7420 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,Z7698,(R u1 Z101 1)⟩,⟨(R Z904 u20 20),(R (R Z4858 u63 63) u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5632 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,(R (R Z6787 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z285,Z4064,Z285,Z285⟩,⟨Z1131,Z5047,Z1131,Z1131⟩,⟨(R Z1866 u104 104),(R (R (R Z5813 u63 63) u102 102) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2760 u62 62),(R (R Z7015 u64 64) u104 104),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z470,Z4406,Z470,Z470⟩,⟨Z1349,(R (R Z5221 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2203,Z6194,Z2203,Z2203⟩,⟨(R u60 Z3055 60),(R (R Z7296 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z579,Z4737,Z579,Z579⟩,⟨(R u29 Z1472 29),(R Z5466 u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2317 109),(R Z6502 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3455,(R (R Z7447 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3545,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u65 Z19 65)⟩,⟨(R Z613 u80 80),Z4771,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),Z6594,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z163,Z3762,(R Z7743 u104 104),Z163⟩,⟨Z962,(R Z4912 u102 102),Z962,Z962⟩,⟨(R Z1791 u39 39),(R (R (R Z5679 u63 63) u102 102) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2574,(R Z6848 u104 104),Z2574,Z2574⟩⟩,⟨⟨(R u103 Z330 103),Z4146,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1198 u88 88),(R (R Z5101 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2015 103),(R Z5998 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2835 u127 127),Z7131,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4511 u63 63) u127 127),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1390,(R Z5259 u102 102),Z1390,Z1390⟩,⟨Z2240,(R (R Z6294 u16 16) u80 80),Z2240,Z2240⟩,⟨(R u126 (R Z3206 u125 125) 126),Z7356,(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨(R Z695 u16 16),Z4808,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5554 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2467,Z6674,Z2467,Z2467⟩⟩,⟨⟨(R u84 Z183 84),Z3860,(R Z7773 u104 104),(R u84 Z183 84)⟩,⟨(R u84 Z1025 84),Z4979,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1825,(R Z5720 u102 102),Z1825,Z1825⟩,⟨(R u113 Z2613 113),(R Z6873 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z354,(R (R Z4251 u63 63) u127 127),Z354,Z354⟩,⟨(R u24 (R Z1226 u20 20) 24),(R Z5139 u102 102),(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨Z2044,Z6066,Z2044,Z2044⟩,⟨(R Z2887 u104 104),(R (R Z7193 u16 16) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z541,(R (R Z4587 u63 63) u127 127),Z541,Z541⟩,⟨Z1411,(R Z5294 u106 106),Z1411,Z1411⟩,⟨Z2257,(R (R Z6342 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3328,(R (R Z7405 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R Z7605 u104 104),(R u65 Z68 65)⟩,⟨(R Z771 u80 80),Z4833,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1654 u88 88),(R Z5599 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2509 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z255,(R Z4013 u102 102),(R (R Z7807 u64 64) u104 104),Z255⟩,⟨(R u93 Z1082 93),(R (R Z5020 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1844,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1844,Z1844⟩,⟨(R Z2675 u124 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4366 u63 63) u127 127),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1329,(R (R (R Z5177 u63 63) u106 106) u127 127),Z1329,Z1329⟩,⟨Z2150,(R Z6138 u104 104),Z2150,Z2150⟩,⟨Z2999,Z7259,Z2999,Z2999⟩⟩,⟨⟨Z560,(R (R Z4690 u63 63) u127 127),Z560,Z560⟩,⟨Z1442,Z5438,Z1442,Z1442⟩,⟨(R u45 Z2298 45),Z6410,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3424,(R (R Z7435 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,(R Z7707 u104 104),(R u65 Z115 65)⟩,⟨Z908,Z4864,Z908,Z908⟩,⟨Z1730,Z5638,Z1730,Z1730⟩,⟨(R u49 Z2526 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4078,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1143 u88 88),Z5061,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1870 u104 104),(R Z5843 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u126 Z2771 126),(R (R Z7053 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z475,(R (R Z4419 u63 63) u127 127),Z475,Z475⟩,⟨Z1356,(R Z5228 u106 106),Z1356,Z1356⟩,⟨Z2212,Z6210,Z2212,Z2212⟩,⟨(R u60 Z3062 60),(R (R Z7301 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4744 u106 106),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z5474 u102 102) u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),(R Z6530 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3462,(R (R Z7451 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R (R Z7471 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z617 u80 80),(R Z4775 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1527 93),Z5526,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),(R Z6603 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3794,(R (R Z7747 u64 64) u104 104),(R Z167 u20 20)⟩,⟨(R u84 Z970 84),(R Z4930 u106 106),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1800,Z5693,Z1800,Z1800⟩,⟨(R u49 Z2578 49),Z6853,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z334,Z4170,Z334,Z334⟩,⟨(R u24 Z1204 24),Z5109,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u103 Z2021 103),Z6014,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u24 Z2844 24),(R Z7146 u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z513,(R Z4526 u106 106),Z513,Z513⟩,⟨Z1394,Z5264,Z1394,Z1394⟩,⟨Z2244,(R (R Z6307 u16 16) u80 80),Z2244,Z2244⟩,⟨(R u126 Z3304 126),(R Z7372 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z7512,(R u1 Z40 1)⟩,⟨(R Z718 u80 80),Z4815,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5568 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2484 u80 80),(R Z6710 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u84 Z187 84),Z3868,(R Z7781 u64 64),(R u84 Z187 84)⟩,⟨(R u84 Z1035 84),(R (R Z4990 u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1829,(R Z5734 u106 106),Z1829,Z1829⟩,⟨(R u113 Z2617 113),(R Z6916 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z360,Z4318,Z360,Z360⟩,⟨(R u93 Z1281 93),(R (R Z5147 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,Z6082,Z2048,Z2048⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7199 u16 16) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z545,(R Z4602 u102 102),Z545,Z545⟩,⟨Z1416,Z5303,Z1416,Z1416⟩,⟨(R u60 Z2261 60),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3352,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3653,(R Z7689 u104 104),Z87⟩,⟨Z776,(R Z4840 u102 102),Z776,Z776⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5610 u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),(R Z6771 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z263,Z4033,(R Z7822 u64 64),Z263⟩,⟨Z1095,(R (R (R Z5028 u63 63) u102 102) u127 127),Z1095,Z1095⟩,⟨Z1852,(R (R Z5796 u102 102) u106 106),Z1852,Z1852⟩,⟨(R u113 Z2714 113),(R Z6984 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4374,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1336,(R (R Z5186 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2158,Z6154,Z2158,Z2158⟩,⟨Z3045,(R Z7269 u104 104),Z3045,Z3045⟩⟩,⟨⟨Z564,(R (R Z4708 u63 63) u127 127),Z564,Z564⟩,⟨(R u84 Z1450 84),Z5448,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2304 45),Z6426,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3432,(R (R Z7439 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,Z7716,(R u65 Z125 65)⟩,⟨(R u84 Z923 84),(R Z4872 u102 102),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1737,Z5653,Z1737,Z1737⟩,⟨(R u49 Z2531 49),(R Z6810 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z299 u102 102),Z4100,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1147 u88 88),Z5067,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5856 u63 63) u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2783 u102 102),(R (R Z7073 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z480,(R Z4434 u102 102),Z480,Z480⟩,⟨Z1360,(R (R Z5234 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2220,(R (R Z6235 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u60 Z3072 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z590 u16 16),Z4753,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1486 93),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z6546,Z2329,Z2329⟩,⟨Z3489,(R (R Z7455 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,(R (R Z7475 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4783 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5535 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R Z6618 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R u84 Z175 84),Z3813,(R Z7753 u64 64),(R u84 Z175 84)⟩,⟨Z980,Z4956,Z980,Z980⟩,⟨Z1815,(R (R Z5704 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u49 Z2589 49),(R Z6859 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4188 u63 63) u127 127),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1211 24),Z5117,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6034,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2852,(R (R Z7173 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z519,(R (R Z4549 u63 63) u127 127),Z519,Z519⟩,⟨Z1402,(R (R Z5276 u63 63) u127 127),Z1402,Z1402⟩,⟨Z2249,(R (R Z6315 u16 16) u80 80),Z2249,Z2249⟩,⟨(R (R Z3315 u124 124) u127 127),Z7388,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,Z7526,(R u1 Z44 1)⟩,⟨Z722,Z4820,Z722,Z722⟩,⟨(R u93 Z1590 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3990,(R Z7798 u104 104),(R u1 Z207 1)⟩,⟨(R u84 Z1039 84),(R Z5005 u106 106),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1833,Z5743,Z1833,Z1833⟩,⟨(R Z2651 u20 20),(R (R Z6936 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4334 u102 102),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1293 93),(R (R Z5158 u102 102) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2053 u39 39),(R Z6098 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u113 Z2934 113),(R Z7240 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z550,(R (R (R Z4618 u63 63) u102 102) u127 127),Z550,Z550⟩,⟨(R u60 Z1423 60),(R Z5422 u102 102),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2277,Z6366,Z2277,Z2277⟩,⟨Z3373,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,Z7693,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4850 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5619 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z275,(R (R Z4046 u63 63) u127 127),Z275,Z275⟩,⟨(R u24 Z1111 24),(R (R (R Z5041 u63 63) u106 106) u127 127),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1859,(R Z5802 u102 102),Z1859,Z1859⟩,⟨Z2734,(R Z7009 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z459,Z4384,Z459,Z459⟩,⟨Z1344,Z5211,Z1344,Z1344⟩,⟨Z2189,(R (R Z6174 u16 16) u80 80),Z2189,Z2189⟩,⟨(R Z3049 u124 124),(R Z7277 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z569,(R (R Z4720 u63 63) u127 127),Z569,Z569⟩,⟨(R Z1462 u124 124),Z5459,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2312 45),Z6442,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3439,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R Z7733 u104 104),(R u65 Z129 65)⟩,⟨Z927,(R Z4885 u106 106),Z927,Z927⟩,⟨(R Z1761 u102 102),(R (R Z5662 u63 63) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2551 113),Z6833,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z317,(R (R Z4119 u63 63) u127 127),Z317,Z317⟩,⟨(R u24 Z1158 24),Z5088,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1936,Z5954,Z1936,Z1936⟩,⟨(R (R Z2812 u39 39) u63 63),(R (R Z7078 u16 16) u80 80),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨Z491,(R (R Z4467 u63 63) u127 127),Z491,Z491⟩,⟨Z1375,(R (R Z5246 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2224,Z6254,Z2224,Z2224⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7324 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z595,Z4758,Z595,Z595⟩,⟨(R u93 Z1491 93),(R (R (R Z5493 u63 63) u106 106) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z6562,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3496,(R (R Z7459 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u1 Z8 1)⟩,⟨Z607,(R (R Z4767 u63 63) u127 127),Z607,Z607⟩,⟨Z1500,(R (R Z5505 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6582,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z150,Z3759,(R Z7740 u64 64),Z150⟩,⟨(R Z958 u20 20),(R (R Z4900 u63 63) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1787 u39 39),(R (R Z5673 u102 102) u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2556 113),Z6843,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4136,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1195 u88 88),(R Z5093 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1946,Z5986,Z1946,Z1946⟩,⟨(R u103 Z2823 103),(R Z7106 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z506,Z4498,Z506,Z506⟩,⟨Z1385,Z5254,Z1385,Z1385⟩,⟨Z2237,Z6278,Z2237,Z2237⟩,⟨(R u126 Z3198 126),Z7351,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,(R (R Z7481 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z692 u16 16),Z4803,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5550 u63 63) u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6650 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z180,Z3830,(R Z7770 u104 104),Z180⟩,⟨(R u84 Z1019 84),(R Z4972 u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1822,(R (R Z5716 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z6864,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4215,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 (R Z1222 u20 20) 24),(R Z5131 u106 106),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z2041,Z6050,Z2041,Z2041⟩,⟨Z2868,(R (R Z7189 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z531,(R Z4556 u102 102),Z531,Z531⟩,⟨Z1408,(R (R (R Z5284 u63 63) u102 102) u127 127),Z1408,Z1408⟩,⟨(R u60 Z2254 60),(R (R Z6330 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3321,(R (R Z7402 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R Z7589 u104 104),(R u65 Z65 65)⟩,⟨(R Z748 u16 16),Z4828,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5593,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z6755,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4006,(R Z7803 u104 104),(R u65 Z233 65)⟩,⟨(R u93 Z1070 93),Z5015,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,(R (R (R Z5760 u63 63) u102 102) u127 127),Z1838,Z1838⟩,⟨(R u84 Z2667 84),(R (R Z6941 u16 16) u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4355,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1322,(R Z5172 u106 106),Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z6126,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 Z2979 126),Z7250,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z557,(R (R (R Z4670 u63 63) u106 106) u127 127),Z557,Z557⟩,⟨(R Z1434 u20 20),Z5433,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2293 u124 124),Z6390,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3412,(R (R Z7421 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3690,Z7703,(R u1 Z102 1)⟩,⟨(R Z905 u20 20),(R Z4859 u102 102),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1712,(R Z5633 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2523 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z287,Z4066,Z287,Z287⟩,⟨Z1139,(R (R Z5050 u63 63) u127 127),Z1139,Z1139⟩,⟨(R Z1867 u104 104),(R Z5838 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u126 Z2762 126),Z7022,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z471,Z4408,Z471,Z471⟩,⟨Z1353,Z5224,Z1353,Z1353⟩,⟨Z2209,Z6198,Z2209,Z2209⟩,⟨(R u60 Z3056 60),(R (R Z7298 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z580,Z4738,Z580,Z580⟩,⟨(R u29 Z1473 29),Z5468,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z6506,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3456,(R (R Z7448 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,(R (R Z7468 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z614 u80 80),Z4772,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1505 29),Z5521,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),(R Z6598 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3763,(R Z7744 u104 104),(R Z164 u20 20)⟩,⟨(R u84 Z967 84),(R Z4914 u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1796 103),(R Z5688 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2575,Z6849,Z2575,Z2575⟩⟩,⟨⟨Z331,(R Z4154 u102 102),Z331,Z331⟩,⟨(R Z1199 u88 88),Z5104,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2016 103),Z6002,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2840,(R Z7137 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4512 u63 63) u127 127),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1391,(R Z5261 u106 106),Z1391,Z1391⟩,⟨Z2241,(R (R Z6295 u16 16) u80 80),Z2241,Z2241⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7362 u104 104),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R (R Z7486 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z696,Z4809,Z696,Z696⟩,⟨(R u29 Z1556 29),(R (R (R Z5558 u63 63) u102 102) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2473,Z6690,Z2473,Z2473⟩⟩,⟨⟨(R u84 Z184 84),Z3861,(R Z7774 u104 104),(R u84 Z184 84)⟩,⟨(R u84 Z1029 84),Z4980,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1826,(R (R (R Z5724 u63 63) u102 102) u127 127),Z1826,Z1826⟩,⟨(R u113 Z2614 113),(R Z6877 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4252 u63 63) u127 127),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 (R Z1227 u20 20) 24),(R Z5141 u106 106),(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨Z2045,(R Z6070 u104 104),Z2045,Z2045⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z542,(R (R Z4588 u63 63) u127 127),Z542,Z542⟩,⟨Z1412,(R (R (R Z5297 u63 63) u106 106) u127 127),Z1412,Z1412⟩,⟨(R u60 Z2258 60),(R (R Z6343 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3333,(R (R Z7406 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,(R Z7607 u104 104),(R u65 Z69 65)⟩,⟨(R Z772 u80 80),(R (R Z4837 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1655 u80 80),Z5603,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2510 113),Z6766,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z256,(R Z4014 u102 102),(R Z7808 u104 104),Z256⟩,⟨(R u93 Z1083 93),(R (R Z5022 u102 102) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1846,(R (R Z5778 u63 63) u127 127),Z1846,Z1846⟩,⟨(R u49 Z2682 49),Z6949,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4367 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,Z5179,Z1330,Z1330⟩,⟨Z2151,Z6142,Z2151,Z2151⟩,⟨(R u60 Z3009 60),(R Z7265 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z561,(R (R Z4691 u63 63) u127 127),Z561,Z561⟩,⟨(R u84 Z1444 84),Z5439,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2300 45),Z6414,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3427,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3712,(R Z7709 u104 104),(R u65 Z116 65)⟩,⟨(R u84 Z920 84),(R (R Z4867 u63 63) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1734,(R (R Z5642 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u49 Z2528 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z296 u102 102),Z4082,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1144 u88 88),Z5063,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1871,(R (R (R Z5846 u63 63) u106 106) u127 127),Z1871,Z1871⟩,⟨Z2773,(R (R Z7069 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z476,(R (R Z4420 u63 63) u127 127),Z476,Z476⟩,⟨Z1357,Z5229,Z1357,Z1357⟩,⟨Z2214,Z6218,Z2214,Z2214⟩,⟨(R u60 Z3066 60),(R (R Z7302 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z587 u16 16),Z4747,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1483 29),(R Z5475 u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),Z6534,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3463,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R (R Z7472 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z618,(R Z4777 u106 106),Z618,Z618⟩,⟨(R u93 Z1528 93),Z5527,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6606 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z172,Z3799,Z7748,Z172⟩,⟨(R u84 Z971 84),Z4932,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u103 Z1808 103),(R (R Z5697 u63 63) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2579 49),(R Z6856 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4174,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1205 24),Z5110,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u103 Z2022 103),Z6018,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2846,(R Z7148 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z515,Z4534,Z515,Z515⟩,⟨Z1395,(R (R Z5267 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u60 Z2245 60),(R (R Z6310 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u126 Z3305 126),(R Z7374 u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z7522,(R u1 Z41 1)⟩,⟨(R Z719 u80 80),Z4816,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1580 93),(R (R (R Z5571 u63 63) u106 106) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6716 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z189,Z3875,Z7782,Z189⟩,⟨(R (R u84 Z1036 84) u88 88),Z4991,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1830,(R (R (R Z5737 u63 63) u106 106) u127 127),Z1830,Z1830⟩,⟨Z2628,(R (R Z6932 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u24 Z363 24),Z4326,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1286 93),(R Z5148 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2049,Z6086,Z2049,Z2049⟩,⟨(R u113 Z2921 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z546,(R Z4604 u102 102),Z546,Z546⟩,⟨(R u60 Z1417 60),(R (R Z5306 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2262 60),Z6350,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3353,(R (R Z7412 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3656,Z7690,Z88⟩,⟨(R u49 (R u1 Z840 1) 49),Z4844,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5613,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z6772,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z265,Z4034,Z7824,Z265⟩,⟨(R u24 Z1106 24),(R Z5036 u106 106),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1853,(R (R Z5797 u102 102) u106 106),Z1853,Z1853⟩,⟨(R u113 Z2719 113),Z6996,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4378,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1337,(R (R Z5189 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2159,Z6158,Z2159,Z2159⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7270 u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z565,(R (R Z4717 u63 63) u127 127),Z565,Z565⟩,⟨Z1451,Z5449,Z1451,Z1451⟩,⟨(R u45 Z2305 45),Z6430,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3433,(R (R Z7440 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R Z7717 u64 64),(R u65 Z126 65)⟩,⟨(R u84 Z924 84),(R (R (R Z4875 u63 63) u102 102) u127 127),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1754,(R Z5654 u102 102),Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z6829,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z4106,Z300,Z300⟩,⟨Z1148,Z5068,Z1148,Z1148⟩,⟨Z1925,(R (R Z5859 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2787,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z483,Z4450,Z483,Z483⟩,⟨Z1368,Z5237,Z1368,Z1368⟩,⟨Z2221,Z6238,Z2221,Z2221⟩,⟨(R (R u60 Z3074 60) u64 64),Z7309,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4754,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5488 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z6550,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3491,(R (R Z7456 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,(R (R Z7476 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4799,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z5537,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2446,(R Z6622 u104 104),Z2446,Z2446⟩⟩,⟨⟨Z176,Z3816,Z7754,Z176⟩,⟨Z982,(R Z4957 u102 102),Z982,Z982⟩,⟨Z1818,(R Z5708 u102 102),Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R Z6860 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4198,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1215 24),(R Z5118 u102 102),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6038,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u24 Z2853 24),Z7177,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z520,(R (R Z4550 u63 63) u127 127),Z520,Z520⟩,⟨Z1404,(R (R Z5278 u102 102) u106 106),Z1404,Z1404⟩,⟨(R u60 Z2250 60),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3317,(R Z7397 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,Z7532,(R u1 Z45 1)⟩,⟨Z724,Z4821,Z724,Z724⟩,⟨(R u93 Z1591 93),(R (R Z5583 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2491 49),Z6748,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3991,(R Z7799 u104 104),(R u65 Z221 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5006,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1834,(R (R Z5746 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2660,(R (R Z6937 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u24 Z372 24),(R Z4336 u102 102),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1299 93),(R Z5159 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2055 u39 39),Z6106,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u113 Z2939 113),Z7241,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z551,(R (R (R Z4619 u63 63) u102 102) u127 127),Z551,Z551⟩,⟨Z1425,Z5426,Z1425,Z1425⟩,⟨Z2286,Z6374,Z2286,Z2286⟩,⟨Z3375,(R (R Z7416 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3674,Z7694,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4852 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5620 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z276,(R (R Z4047 u63 63) u127 127),Z276,Z276⟩,⟨Z1114,Z5042,Z1114,Z1114⟩,⟨Z1860,(R Z5803 u102 102),Z1860,Z1860⟩,⟨Z2750,(R Z7010 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z460,(R Z4386 u102 102),Z460,Z460⟩,⟨Z1345,(R Z5213 u102 102),Z1345,Z1345⟩,⟨Z2197,Z6178,Z2197,Z2197⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7282 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z573,Z4733,Z573,Z573⟩,⟨(R u29 Z1468 29),Z5460,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),(R Z6446 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3451,(R (R Z7444 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,Z7734,(R u65 Z130 65)⟩,⟨Z928,(R (R (R Z4888 u63 63) u106 106) u127 127),Z928,Z928⟩,⟨(R Z1762 u106 106),Z5666,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2552 113),Z6839,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z321,(R (R Z4120 u63 63) u127 127),Z321,Z321⟩,⟨Z1186,Z5089,Z1186,Z1186⟩,⟨Z1937,Z5962,Z1937,Z1937⟩,⟨(R u103 Z2816 103),(R (R Z7079 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z496,(R (R Z4468 u63 63) u127 127),Z496,Z496⟩,⟨Z1380,Z5247,Z1380,Z1380⟩,⟨Z2225,Z6258,Z2225,Z2225⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7343,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z599,(R Z4759 u102 102),Z599,Z599⟩,⟨(R u93 Z1493 93),Z5495,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),(R Z6566 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3498,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3528,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u1 Z11 1)⟩,⟨Z611,Z4769,Z611,Z611⟩,⟨(R u29 Z1501 29),Z5510,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z6586,Z2382,Z2382⟩⟩,⟨⟨Z159,Z3760,(R Z7741 u104 104),Z159⟩,⟨(R Z959 u20 20),Z4907,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1788 u39 39),(R Z5674 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2557 113),Z6845,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z328,Z4138,Z328,Z328⟩,⟨(R Z1196 u88 88),(R Z5095 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1948,Z5990,Z1948,Z1948⟩,⟨(R u103 Z2829 103),Z7128,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4509 u63 63) u127 127),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1388,(R (R Z5257 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2238,Z6282,Z2238,Z2238⟩,⟨(R u126 Z3199 126),Z7353,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨(R Z693 u16 16),(R Z4804 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1553,(R (R Z5552 u102 102) u106 106),Z1553,Z1553⟩,⟨(R (R Z2460 u16 16) u64 64),Z6654,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u84 Z181 84),Z3854,(R Z7771 u104 104),(R u84 Z181 84)⟩,⟨(R u84 Z1023 84),Z4973,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1823,(R (R Z5718 u102 102) u106 106),Z1823,Z1823⟩,⟨(R u113 Z2605 113),(R Z6868 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z347,(R (R Z4249 u63 63) u127 127),Z347,Z347⟩,⟨(R u24 (R Z1223 u20 20) 24),Z5133,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2042,Z6058,Z2042,Z2042⟩,⟨Z2871,(R (R Z7191 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z536,(R Z4562 u106 106),Z536,Z536⟩,⟨Z1409,(R Z5292 u106 106),Z1409,Z1409⟩,⟨Z2255,(R (R Z6334 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3323,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,Z7590,(R u65 Z66 65)⟩,⟨Z750,(R Z4829 u102 102),Z750,Z750⟩,⟨Z1639,(R (R Z5597 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u113 Z2507 113),(R Z6756 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z244,Z4010,(R Z7804 u104 104),Z244⟩,⟨(R u93 Z1076 93),Z5016,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1839,(R Z5769 u106 106),Z1839,Z1839⟩,⟨(R u84 Z2670 84),(R (R Z6943 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4356,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1327,(R Z5173 u106 106),Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z6130,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u126 Z2990 126),Z7251,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z558,(R (R (R Z4671 u63 63) u106 106) u127 127),Z558,Z558⟩,⟨Z1440,(R Z5434 u102 102),Z1440,Z1440⟩,⟨(R (R Z2294 u106 106) u124 124),Z6394,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3417,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,(R Z7705 u104 104),(R u1 Z103 1)⟩,⟨(R Z906 u20 20),(R Z4861 u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1723,(R Z5634 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2524 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z290,Z4070,Z290,Z290⟩,⟨Z1140,(R (R Z5053 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1868,(R Z5839 u106 106),Z1868,Z1868⟩,⟨Z2764,(R Z7036 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z472,(R (R Z4417 u63 63) u127 127),Z472,Z472⟩,⟨Z1354,Z5225,Z1354,Z1354⟩,⟨Z2210,(R Z6202 u104 104),Z2210,Z2210⟩,⟨(R u60 Z3060 60),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z581,Z4739,Z581,Z581⟩,⟨(R u29 Z1474 29),Z5469,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z6518,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3458,(R (R Z7449 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R (R Z7469 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z615,Z4773,Z615,Z615⟩,⟨(R u29 Z1506 29),Z5522,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),(R Z6601 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3764,(R Z7745 u104 104),(R Z165 u20 20)⟩,⟨(R u84 Z968 84),Z4917,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u103 Z1797 103),(R Z5689 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2576 49),Z6850,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z332,(R Z4156 u102 102),Z332,Z332⟩,⟨Z1200,Z5105,Z1200,Z1200⟩,⟨(R u103 Z2019 103),Z6006,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2841,Z7139,Z2841,Z2841⟩⟩,⟨⟨(R Z511 u106 106),Z4514,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1392,Z5262,Z1392,Z1392⟩,⟨Z2242,(R (R Z6298 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u126 (R Z3208 u125 125) 126),Z7364,(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨Z714,(R (R Z4812 u63 63) u127 127),Z714,Z714⟩,⟨(R u29 Z1564 29),(R Z5566 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2482 u104 104),Z6694,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z185,Z3864,(R (R Z7775 u64 64) u104 104),Z185⟩,⟨(R u84 Z1030 84),Z4981,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1827,(R Z5732 u106 106),Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z357,Z4314,Z357,Z357⟩,⟨Z1254,Z5143,Z1254,Z1254⟩,⟨Z2046,Z6074,Z2046,Z2046⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7195 u16 16) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z543,(R (R Z4594 u102 102) u106 106),Z543,Z543⟩,⟨Z1413,Z5299,Z1413,Z1413⟩,⟨(R u60 Z2259 60),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3339,(R (R Z7408 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R Z7608 u104 104),(R u65 Z70 65)⟩,⟨(R Z773 u80 80),Z4838,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5607 u63 63) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z6768,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z261,(R Z4016 u102 102),(R Z7809 u104 104),Z261⟩,⟨(R u93 Z1088 93),(R Z5023 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1847,(R (R Z5782 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u113 Z2708 113),(R Z6963 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4368 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1333,(R (R Z5182 u63 63) u127 127),Z1333,Z1333⟩,⟨Z2156,Z6146,Z2156,Z2156⟩,⟨(R Z3025 u63 63),(R Z7266 u104 104),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z562,(R (R Z4692 u63 63) u127 127),Z562,Z562⟩,⟨Z1445,(R (R Z5442 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u45 Z2302 45),(R Z6418 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3428,(R (R Z7437 u16 16) u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3713,Z7712,(R u65 Z117 65)⟩,⟨(R u84 Z921 84),(R (R Z4869 u102 102) u106 106),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1735,(R (R Z5646 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z6796,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4086 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1145 u88 88),(R Z5064 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1880 45),(R (R (R Z5849 u63 63) u106 106) u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u126 Z2775 126),(R (R Z7071 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z477,Z4422,Z477,Z477⟩,⟨Z1358,Z5230,Z1358,Z1358⟩,⟨Z2217,(R Z6230 u64 64),Z2217,Z2217⟩,⟨(R u60 Z3067 60),(R (R Z7304 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4750 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5476 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),(R Z6538 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3467,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4779,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2421 109),(R Z6610 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3800,Z7749,(R u84 Z173 84)⟩,⟨(R u84 Z972 84),(R (R Z4936 u63 63) u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u103 Z1809 103),Z5698,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2587 49),(R Z6857 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4186 u63 63) u127 127),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1209 24),Z5111,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 Z2023 103),(R Z6026 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u24 Z2847 24),(R (R Z7151 u64 64) u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z517,Z4536,Z517,Z517⟩,⟨Z1400,(R Z5268 u102 102),Z1400,Z1400⟩,⟨Z2246,(R (R Z6311 u16 16) u80 80),Z2246,Z2246⟩,⟨(R u126 Z3306 126),(R (R Z7376 u64 64) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,Z7524,(R u1 Z42 1)⟩,⟨(R Z720 u80 80),(R Z4817 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6720,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z194,Z3881,Z7784,Z194⟩,⟨(R (R u84 Z1037 84) u88 88),Z4997,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1831,Z5739,Z1831,Z1831⟩,⟨(R u60 Z2633 60),(R (R Z6933 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u24 Z365 24),Z4330,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1287 93),(R Z5150 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2050,Z6090,Z2050,Z2050⟩,⟨(R u113 Z2927 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z547,(R Z4606 u102 102),Z547,Z547⟩,⟨Z1419,(R (R Z5309 u63 63) u127 127),Z1419,Z1419⟩,⟨Z2273,Z6358,Z2273,Z2273⟩,⟨Z3357,(R (R Z7413 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3658,Z7691,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4848 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5616 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,Z4036,Z7833,Z267⟩,⟨(R u24 Z1107 24),(R Z5037 u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1854,(R (R Z5798 u102 102) u106 106),Z1854,Z1854⟩,⟨(R u113 Z2720 113),(R Z7000 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4382,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1342,Z5208,Z1342,Z1342⟩,⟨Z2160,Z6162,Z2160,Z2160⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7271 u64 64) u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z567,(R (R Z4718 u63 63) u127 127),Z567,Z567⟩,⟨(R u84 Z1453 84),(R (R Z5453 u63 63) u127 127),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2306 45),Z6434,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3434,(R (R Z7441 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,Z7724,(R u65 Z127 65)⟩,⟨(R u84 Z925 84),(R Z4883 u106 106),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5656 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2549 113),(R Z6831 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z308,Z4108,Z308,Z308⟩,⟨(R u24 Z1154 24),Z5069,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1930,(R (R Z5865 u63 63) u127 127),Z1930,Z1930⟩,⟨(R Z2810 u39 39),(R (R Z7075 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z486,Z4454,Z486,Z486⟩,⟨Z1369,Z5242,Z1369,Z1369⟩,⟨Z2222,Z6242,Z2222,Z2222⟩,⟨(R (R u60 Z3075 60) u64 64),Z7321,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z593,Z4755,Z593,Z593⟩,⟨(R u93 Z1489 93),(R Z5489 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z6554,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3493,(R (R Z7457 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,(R (R Z7477 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4800,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5538,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2456 u64 64),(R (R Z6626 u64 64) u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u84 Z177 84),Z3818,Z7756,(R u84 Z177 84)⟩,⟨Z988,Z4962,Z988,Z988⟩,⟨Z1819,(R Z5710 u106 106),Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R Z6861 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z343,Z4202,Z343,Z343⟩,⟨(R u24 Z1216 24),Z5122,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6042 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u24 Z2856 24),(R Z7180 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z522,(R (R Z4551 u63 63) u127 127),Z522,Z522⟩,⟨Z1405,(R Z5279 u102 102),Z1405,Z1405⟩,⟨Z2251,(R (R Z6322 u16 16) u80 80),Z2251,Z2251⟩,⟨Z3318,(R (R Z7398 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,Z7533,(R u65 Z62 65)⟩,⟨(R Z745 u16 16),Z4822,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1593 93),Z5587,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2493 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3992,(R Z7800 u104 104),(R u65 Z226 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5007,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1835,(R (R Z5749 u63 63) u127 127),Z1835,Z1835⟩,⟨(R u84 Z2661 84),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z380,(R Z4341 u106 106),Z380,Z380⟩,⟨Z1304,(R Z5160 u102 102),Z1304,Z1304⟩,⟨Z2083,(R (R Z6110 u16 16) u80 80),Z2083,Z2083⟩,⟨(R Z2942 u125 125),Z7243,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z554,(R (R (R Z4620 u63 63) u102 102) u127 127),Z554,Z554⟩,⟨(R u60 Z1426 60),Z5427,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6378,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3382,(R (R Z7417 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3675,(R Z7696 u64 64),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4854,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5621 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z281,(R (R Z4048 u63 63) u127 127),Z281,Z281⟩,⟨Z1120,Z5043,Z1120,Z1120⟩,⟨Z1864,(R (R (R Z5806 u63 63) u102 102) u127 127),Z1864,Z1864⟩,⟨Z2757,(R Z7011 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z465,(R Z4388 u102 102),Z465,Z465⟩,⟨Z1347,Z5217,Z1347,Z1347⟩,⟨Z2198,Z6182,Z2198,Z2198⟩,⟨(R Z3051 u127 127),(R (R Z7293 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z574,Z4734,Z574,Z574⟩,⟨(R u29 Z1469 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z6494,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3452,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3737,Z7735,Z141⟩,⟨Z934,Z4890,Z934,Z934⟩,⟨(R (R Z1763 u102 102) u106 106),Z5667,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2553 113),(R Z6840 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4122,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1190,Z5090,Z1190,Z1190⟩,⟨Z1940,(R (R Z5970 u16 16) u80 80),Z1940,Z1940⟩,⟨Z2817,(R (R Z7080 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z497,Z4470,Z497,Z497⟩,⟨Z1381,Z5248,Z1381,Z1381⟩,⟨Z2229,(R Z6262 u104 104),Z2229,Z2229⟩,⟨(R u126 Z3195 126),Z7344,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z600,(R Z4761 u106 106),Z600,Z600⟩,⟨(R u93 Z1494 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),(R Z6570 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3500,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41320 ok41320)
