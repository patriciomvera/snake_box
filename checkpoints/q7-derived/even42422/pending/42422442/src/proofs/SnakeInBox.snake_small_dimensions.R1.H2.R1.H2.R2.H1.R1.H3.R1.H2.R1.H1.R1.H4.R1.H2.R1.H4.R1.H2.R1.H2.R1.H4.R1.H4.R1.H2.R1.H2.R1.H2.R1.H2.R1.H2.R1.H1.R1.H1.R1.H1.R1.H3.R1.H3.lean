import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s16862 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109964048269376) (lf 57349) (lf 57349)) (node (lf 12282388627) (lf 9076626837863919976486) (lf 12282388627) (lf 12282388627)) (lf 2056395) (lf 3318163)) (node (node (lf 94568470126724) (lf 138004279705704) (lf 94568470126724) (lf 94568470126724)) (lf 1548467) (lf 15906676933) (lf 1080963977066709046)) (node (node (lf 1253401) (lf 1130522267014070342) (lf 1253401) (lf 1253401)) (lf 13490495621) (lf 1080995317913796782) (lf 86871887822876)) (node (node (lf 10847144907794593103878) (lf 101165002326036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14430134419) (lf 141304157438144) (lf 8265006130714777223212))) (node (node (node (lf 7158066364012550996100) (lf 131954818023496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 9002857885867424759956) (lf 6376054815) (lf 3539321)) (node (node (lf 29139004497941) (lf 1130533258909286422) (lf 29139004497941) (lf 29139004497941)) (lf 4094009373) (lf 16577798375) (lf 1135030264486920288)) (node (node (lf 972878684850667656) (lf 140754334695542) (lf 972878684850667656) (lf 972878684850667656)) (lf 4899528773) (lf 16577896691) (lf 7896071240443822080028)) (node (node (lf 15637880997) (lf 135250937036836) (lf 15637880997) (lf 15637880997)) (lf 65426915254343) (lf 3408153) (lf 98967723868206))) (node (node (node (lf 9597689991) (lf 138553498501216) (lf 9597689991) (lf 9597689991)) (lf 9076653869361651925158) (lf 140752589652184) (lf 774708756574732316)) (node (node (lf 10537312389) (lf 16846274670) (lf 10537312389) (lf 10537312389)) (lf 4362592287) (lf 7449976939) (lf 711652309108768792)) (node (node (lf 8117414155484147122316) (lf 140749837500472) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 128106595131529) (lf 135805928259798) (lf 7084324430306089467934)) (node (node (lf 7315234853) (lf 108864805060676) (lf 7315234853) (lf 7315234853)) (lf 9076770979996205891734) (lf 3326245) (lf 8855446057362144362542))) (node (node (node (lf 13490135177) (lf 138005219180662) (lf 13490135177) (lf 13490135177)) (lf 106115288719541) (lf 1876069) (lf 783720904101576748)) (node (node (lf 118208171548823) (lf 1130537658029604902) (lf 118208171548823) (lf 118208171548823)) (lf 1153027620231151800) (lf 139104396091565) (lf 105563317338136)) (node (node (lf 1400995) (lf 16375709812) (lf 1400995) (lf 1400995)) (lf 130855441318030) (lf 2056435) (lf 900806791993557022)) (node (node (lf 1071961176664260750) (lf 134154915053656) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 15101272265) (lf 3506497) (lf 12080218164)))) (node (node (node (node (lf 1138821) (lf 117660629778496) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 1153049060304551992) (lf 1482805) (lf 1482805)) (lf 6510321693) (lf 3490145)) (node (node (lf 96217938911367) (lf 1130494775867523092) (lf 96217938911367) (lf 96217938911367)) (lf 1564843) (lf 15369543845) (lf 1008913531800387648)) (node (node (lf 48932092846101) (lf 1130537660177088582) (lf 48932092846101) (lf 48932092846101)) (lf 1630279) (lf 7584194665) (lf 94568469331996)) (node (node (lf 15503581351) (lf 135249863294996) (lf 15503581351) (lf 15503581351)) (lf 16443400341) (lf 3162371) (lf 8855337969871575646252))) (node (node (node (lf 4630814725) (lf 14362001484) (lf 4630814725) (lf 4630814725)) (lf 1499191) (lf 1827031) (lf 3391869)) (node (node (lf 86321931657363) (lf 11007123492) (lf 86321931657363) (lf 86321931657363)) (lf 12953559213) (lf 16040911047) (lf 1135039058432458864)) (node (node (lf 1286299) (lf 140747421581332) (lf 1286299) (lf 1286299)) (lf 7047028807) (lf 2007157) (lf 900805692481929244)) (node (node (lf 127555698213028) (lf 118758396592166) (lf 127555698213028) (lf 127555698213028)) (lf 103366625961301253300994070) (lf 3391773) (lf 100067235512366))) (node (node (node (lf 10134610055) (lf 1269896) (lf 10134610055) (lf 10134610055)) (lf 9076653868811560468630) (lf 1876163) (lf 107212853313564)) (node (node (lf 1237015) (lf 2097403) (lf 1237015) (lf 1237015)) (lf 12953575607) (lf 1941613) (lf 94568200896536)) (node (node (lf 10551960982613777399830) (lf 1163404) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 8560262138234951729288) (lf 1112522164304265398) (lf 95668115193886)) (node (node (lf 846771849111306380) (lf 130855037943876) (lf 846771849111306380) (lf 846771849111306380)) (lf 6510288983) (lf 3309863) (lf 138550143057966))) (node (node (node (lf 11476770955) (lf 2056332) (lf 11476770955) (lf 11476770955)) (lf 106115288719513) (lf 7047258149) (lf 1080958479508570156)) (node (node (lf 100615985488019) (lf 1130522266074546232) (lf 100615985488019) (lf 100615985488019)) (lf 565315) (lf 1080994218402152620) (lf 10201169944)) (node (node (lf 10773348923200854310916) (lf 9933275156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 630857) (lf 14020088513050675216444) (lf 10603823134)) (node (node (lf 385069) (lf 135255500439656) (lf 385069) (lf 385069)) (lf 778333) (lf 3195205) (lf 8265006136212335362102)))) (node (node (node (node (lf 1138823) (lf 131954281152576) (lf 1138823) (lf 1138823)) (lf 93089501971846011145191444) (lf 1843421) (lf 3211625)) (node (node (lf 783713206178758790) (lf 10403102742) (lf 783713206178758790) (lf 783713206178758790)) (lf 2056363) (lf 7047274567) (lf 1135017070347386952)) (node (node (lf 84122774184073) (lf 1130538760896692312) (lf 84122774184073) (lf 84122774184073)) (lf 12027736550504384708614) (lf 132507192107241) (lf 95667980976156)) (node (node (lf 8486322024707295297670) (lf 108861718052886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16443285653) (lf 3449251) (lf 11543347244))) (node (node (node (lf 13221568645) (lf 16107044940) (lf 13221568645) (lf 13221568645)) (lf 65424633159703) (lf 6510321753) (lf 3539325)) (node (node (lf 12147925139) (lf 13154607172) (lf 12147925139) (lf 12147925139)) (lf 12685058205) (lf 15503777959) (lf 5829873772398985314328)) (node (node (lf 1286173) (lf 12349145144) (lf 1286173) (lf 1286173)) (lf 57730333745221) (lf 16980549861) (lf 10469605404)) (node (node (lf 3154485291) (lf 107764488110136) (lf 3154485291) (lf 3154485291)) (lf 135804250415303) (lf 3359007) (lf 900815588086579246))) (node (node (node (lf 13355901063) (lf 138001058431032) (lf 13355901063) (lf 13355901063)) (lf 3825655861) (lf 1892547) (lf 10940022812)) (node (node (lf 47832447049751) (lf 1130537657895387172) (lf 47832447049751) (lf 47832447049751)) (lf 12819292319) (lf 68726792233005) (lf 6715425574329711493144)) (node (node (lf 999886538786652302) (lf 891795198987255830) (lf 999886538786652302) (lf 999886538786652302)) (lf 1663115) (lf 7852597337) (lf 98966650126366)) (node (node (lf 8707709974640019669132) (lf 118760544075846) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510288969) (lf 3359031) (lf 100067638165556))) (node (node (node (lf 7453250302387237781643) (lf 138004682342510) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416622745) (lf 7852564549) (lf 864786796906020910)) (node (node (lf 118208171532423) (lf 1130538758749208632) (lf 118208171532423) (lf 118208171532423)) (lf 1663171) (lf 13503521126143666995246) (lf 123155503644696)) (node (node (lf 15369347237) (lf 13288718406) (lf 15369347237) (lf 15369347237)) (lf 794697) (lf 9445872513899808129212) (lf 138549069316126)) (node (node (lf 925743) (lf 17181802604) (lf 925743) (lf 925743)) (lf 1810635) (lf 3211591) (lf 963870381587398710)))) (node (node (node (node (lf 1204363) (lf 8265105225299742343240) (lf 1204363) (lf 1204363)) (lf 134702591025317) (lf 1810589) (lf 3342703)) (node (node (lf 12013723795) (lf 1130511268676403222) (lf 12013723795) (lf 12013723795)) (lf 4362575901) (lf 7986798663) (lf 1335372)) (node (node (lf 119307280490633) (lf 1130537662727225452) (lf 119307280490633) (lf 119307280490633)) (lf 14430036103) (lf 1153054011731837160) (lf 7084369465202851627036)) (node (node (lf 12416508041) (lf 101166076067876) (lf 12416508041) (lf 12416508041)) (lf 1098997070428668052) (lf 3277077) (lf 9298167914032467279916))) (node (node (node (lf 13221798021) (lf 131955757547606) (lf 13221798021) (lf 13221798021)) (lf 135802102669479) (lf 123709958095064) (lf 810737553325326360)) (node (node (lf 99516071190661) (lf 16846094424) (lf 99516071190661) (lf 99516071190661)) (lf 16980091037) (lf 16175145191) (lf 8855139800492854706200)) (node (node (lf 846763051944411276) (lf 15570370664) (lf 846763051944411276) (lf 846763051944411276)) (lf 128107668906183) (lf 2023543) (lf 123155772080156)) (node (node (lf 11745452171) (lf 130854232637496) (lf 11745452171) (lf 11745452171)) (lf 135804116066455) (lf 3195173) (lf 1080959575597350958))) (node (node (node (lf 13490004103) (lf 138004279656552) (lf 13490004103) (lf 13490004103)) (lf 35737953542169) (lf 1925283) (lf 89620801486878)) (node (node (lf 100615582834835) (lf 1130512369261789222) (lf 100615582834835) (lf 100615582834835)) (lf 141300197744825) (lf 132507057873069) (lf 100065759117336)) (node (node (lf 303139) (lf 13154484292) (lf 303139) (lf 303139)) (lf 14966907023) (lf 1693418338862825560) (lf 100066161770526)) (node (node (lf 131403384938639) (lf 134153707094086) (lf 131403384938639) (lf 131403384938639)) (lf 15101272279) (lf 3350935) (lf 900818886621462580))) (node (node (node (lf 85771370446980) (lf 2056334) (lf 85771370446980) (lf 85771370446980)) (lf 499763) (lf 16443580645) (lf 11678277678)) (node (node (lf 7895918115861830975622) (lf 1130534361507938372) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11953832472922519257092) (lf 132507192058031) (lf 6641539521041959993372)) (node (node (lf 125905692565637) (lf 16375726196) (lf 125905692565637) (lf 125905692565637)) (lf 1761491) (lf 141304224555201) (lf 8855220876281263800364)) (node (node (lf 3691421747) (lf 17181868148) (lf 3691421747) (lf 3691421747)) (lf 2056415) (lf 3424599) (lf 117659958689846))))) (node (node (node (node (node (lf 155653) (lf 1008911876090331200) (lf 155653) (lf 155653)) (node (lf 16308953267) (lf 9076770953051996094502) (lf 16308953267) (lf 16308953267)) (lf 9224371956932425629850) (lf 3375457)) (node (node (lf 96217938911371) (lf 138004548141164) (lf 96217938911371) (lf 96217938911371)) (lf 1548459) (lf 15906676901) (lf 12215148598)) (node (node (lf 31337759301653) (lf 1130531063107223622) (lf 31337759301653) (lf 31337759301653)) (lf 125907571875973) (lf 1974385) (lf 6715389547731715719196)) (node (node (lf 10847144912192639614982) (lf 118757188632596) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 14564352197) (lf 1157563658807279808) (lf 105564659515436))) (node (node (node (lf 1089541) (lf 138551887888456) (lf 1089541) (lf 1089541)) (lf 9002839869819446395028) (lf 15101321431) (lf 3187075)) (node (node (lf 10182836931263069331474) (lf 1130534358420930582) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 8389107757) (lf 15638257863) (lf 15033720928)) (node (node (lf 972878684850651272) (lf 1147016) (lf 972878684850651272) (lf 972878684850651272)) (lf 48933166964805) (lf 16443662515) (lf 8265006121918684200988)) (node (node (lf 15637717129) (lf 17181212708) (lf 15637717129) (lf 15637717129)) (lf 48934106488855) (lf 3424537) (lf 7379517380278345973806))) (node (node (node (lf 10134560903) (lf 138554572243056) (lf 10134560903) (lf 10134560903)) (lf 9076653869361651925142) (lf 1892581) (lf 783715955829489692)) (node (node (lf 12147990677) (lf 16846323828) (lf 12147990677) (lf 12147990677)) (lf 4228309039) (lf 16040960235) (lf 9297870665461944008728)) (node (node (lf 1302559) (lf 972886380290703430) (lf 1302559) (lf 1302559)) (lf 1044953874296258756) (lf 135805928259766) (lf 8264916051025648255006)) (node (node (lf 130303739125925) (lf 118760409858116) (lf 130303739125925) (lf 130303739125925)) (lf 9076798002144061472918) (lf 3162407) (lf 9298167915131978907694))) (node (node (node (lf 900803497552822404) (lf 17181925512) (lf 900803497552822404) (lf 900803497552822404)) (lf 12416639157) (lf 7315726437) (lf 810742501865848876)) (node (node (lf 100615582834823) (lf 1130538757541249062) (lf 100615582834823) (lf 100615582834823)) (lf 140750441922748) (lf 139104127590573) (lf 109961363914776)) (node (node (lf 1466531) (lf 16509927542) (lf 1466531) (lf 1466531)) (lf 130856783528078) (lf 2056427) (lf 109961766567966)) (node (node (lf 1071961176664227982) (lf 135254426697816) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15101272217) (lf 3522881) (lf 117659824472116)))) (node (node (node (node (lf 1204357) (lf 8855446067257749012544) (lf 1204357) (lf 1204357)) (node (lf 31339638464533) (lf 1153055657374416952) (lf 31339638464533) (lf 31339638464533)) (lf 8389369933) (lf 3514795)) (node (node (lf 10671480967) (lf 1130511268542185492) (lf 10671480967) (lf 10671480967)) (lf 2056383) (lf 1892455) (lf 1080969474624847936)) (node (node (lf 10330573028832560988180) (lf 1130538759688732742) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12027736550504451858498) (lf 7584194665) (lf 783712102170083356)) (node (node (lf 12282290311) (lf 17181081620) (lf 12282290311) (lf 12282290311)) (lf 16443449541) (lf 3195139) (lf 9298059827641410191404))) (node (node (node (lf 9463472261) (lf 1080987063388209228) (lf 9463472261) (lf 9463472261)) (lf 31339772698647) (lf 14967038111) (lf 3416479)) (node (node (lf 99516071190675) (lf 16845668388) (lf 99516071190675) (lf 99516071190675)) (lf 12953559197) (lf 16040911015) (lf 16107462768)) (node (node (lf 1302683) (lf 747680010642702358) (lf 1302683) (lf 1302683)) (lf 57730333745223) (lf 8389566517) (lf 109961632350236)) (node (node (lf 127554490237064) (lf 127554489745446) (lf 127554490237064) (lf 127554490237064)) (lf 103367511432038939215151126) (lf 3440925) (lf 864786791067549742))) (node (node (node (lf 11208351879) (lf 2056328) (lf 11208351879) (lf 11208351879)) (lf 1515577) (lf 1876131) (lf 1080953531236483100)) (node (node (lf 30238650343447) (lf 1130494776941264932) (lf 30238650343447) (lf 30238650343447)) (lf 12953575599) (lf 68727060930637) (lf 6715398552731947221016)) (node (node (lf 1288081174635470874) (lf 9933258772) (lf 1288081174635470874) (lf 1288081174635470874)) (lf 1044953874296258696) (lf 7986913385) (lf 810734799445983262)) (node (node (lf 1062952877763674276) (lf 134153572876356) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 53332287348761) (lf 3326247) (lf 7084369478396991160372))) (node (node (node (lf 13624254603) (lf 137999716286500) (lf 13624254603) (lf 13624254603)) (lf 12416639129) (lf 7852630117) (lf 1135001675037114412)) (node (node (lf 118208171532435) (lf 1130531062167699512) (lf 118208171532435) (lf 118208171532435)) (lf 581699) (lf 1135039063399415980) (lf 8855401009271242670104)) (node (node (lf 10773348927598900822020) (lf 10067492886) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 7584096333) (lf 14020088513050138345532) (lf 117658348077086)) (node (node (lf 7583686701) (lf 17181769832) (lf 7583686701) (lf 7583686701)) (lf 761939) (lf 3293509) (lf 9298023804341949300790)))) (node (node (node (node (lf 1204359) (lf 138551351017536) (lf 1204359) (lf 1204359)) (lf 93091568025198314593337364) (lf 16980386013) (lf 3309929)) (node (node (lf 1543675923) (lf 16845553686) (lf 1543675923) (lf 1543675923)) (lf 2056347) (lf 7047274535) (lf 13422362691)) (node (node (lf 101715094462601) (lf 1130533264412213352) (lf 101715094462601) (lf 101715094462601)) (lf 14430052551) (lf 141303419363565) (lf 8264952078723155656732)) (node (node (lf 12416508069) (lf 118757322850326) (lf 12416508069) (lf 12416508069)) (lf 1098999269854691524) (lf 3514795) (lf 8855401020266358947884))) (node (node (node (lf 10000375941) (lf 16912449612) (lf 10000375941) (lf 10000375941)) (lf 93696104730989123407855638) (lf 1585320401457348696) (lf 3383707)) (node (node (lf 86321931657349) (lf 16845930564) (lf 86321931657349) (lf 86321931657349)) (lf 16980091061) (lf 1908841) (lf 702645109854011416)) (node (node (lf 1279055281468424212) (lf 13154451524) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 7047159881) (lf 16980549813) (lf 8855401011470265925660)) (node (node (lf 11745468587) (lf 108863999754296) (lf 11745468587) (lf 11745468587)) (lf 119311441649815) (lf 3408159) (lf 8265042160611307880494))) (node (node (node (lf 13356032135) (lf 138001863737412) (lf 13356032135) (lf 13356032135)) (lf 35737953558553) (lf 1892515) (lf 13087506460)) (node (node (lf 84023517438318590189256710) (lf 1130538757407031332) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819226783) (lf 110016824881924623630630956) (lf 7084360455804573614104)) (node (node (lf 999903581552459926) (lf 11007000612) (lf 999903581552459926) (lf 999903581552459926)) (lf 7315497029) (lf 7852597305) (lf 819741998700740638)) (node (node (lf 1062952877763625100) (lf 127556637229126) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6510288921) (lf 3424567) (lf 7379562419573154644020))) (node (node (node (lf 95118293049483) (lf 138005219213430) (lf 95118293049483) (lf 95118293049483)) (lf 12953526425) (lf 7852564517) (lf 95668450983982)) (node (node (lf 118209782210711) (lf 140754334187576) (lf 118209782210711) (lf 118209782210711)) (lf 1728707) (lf 16175194347) (lf 9298239960631389061144)) (node (node (lf 12148056197) (lf 14496677976) (lf 12148056197) (lf 12148056197)) (lf 925769) (lf 9335178535360133824700) (lf 783720898263105580)) (node (node (lf 532525) (lf 135255903092846) (lf 532525) (lf 532525)) (lf 2056413) (lf 3293511) (lf 1008906378532192310)))) (node (node (node (node (lf 1335435) (lf 117661166649416) (lf 1335435) (lf 1335435)) (lf 134702322458773) (lf 16980353181) (lf 3252619)) (node (node (lf 14161207443) (lf 1130512368188047382) (lf 14161207443) (lf 14161207443)) (lf 8389140541) (lf 7986798631) (lf 622659)) (node (node (lf 119309428007049) (lf 1130537662861443182) (lf 119309428007049) (lf 119309428007049)) (lf 15503777927) (lf 132507124990184) (lf 8264961085922410414108)) (node (node (lf 15637880999) (lf 107763145932836) (lf 15637880999) (lf 15637880999)) (lf 1098999269451923604) (lf 3162391) (lf 123156845821996))) (node (node (node (lf 2617434119) (lf 138552827412566) (lf 2617434119) (lf 2617434119)) (lf 135802102669463) (lf 1153045214564942040) (lf 1080953530968047640)) (node (node (lf 10268876933) (lf 16846225512) (lf 10268876933) (lf 10268876933)) (lf 1564735) (lf 16175145189) (lf 9297861658262689251352)) (node (node (lf 990878240020267148) (lf 16509894774) (lf 990878240020267148) (lf 990878240020267148)) (lf 119310502125705) (lf 7986667575) (lf 131951865233436)) (node (node (lf 15772016811) (lf 134152767569976) (lf 15772016811) (lf 15772016811)) (lf 9076798002144061571270) (lf 3227941) (lf 11677564974))) (node (node (node (lf 10268778629) (lf 138004548092012) (lf 10268778629) (lf 10268778629)) (lf 4362543157) (lf 1990851) (lf 1080953531370700830)) (node (node (lf 118207768879251) (lf 1130522264866586662) (lf 118207768879251) (lf 118207768879251)) (lf 141300197728441) (lf 139104127639725) (lf 864774696439644184)) (node (node (lf 319523) (lf 14496661592) (lf 319523) (lf 319523)) (lf 16040648847) (lf 1693418338862694456) (lf 864777994974527518)) (node (node (lf 855780147877691534) (lf 135253218738246) (lf 855780147877691534) (lf 855780147877691534)) (lf 14564384969) (lf 3375425) (lf 8265042163909842763828))) (node (node (node (lf 94567463469188) (lf 138001058480184) (lf 94567463469188) (lf 94567463469188)) (lf 516147) (lf 15638241477) (lf 1080962877555081268)) (node (node (lf 7896026205551489900690) (lf 1130537660042870852) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 97926681079912863791333380) (lf 16175194287) (lf 7084261378811794538524)) (node (node (lf 8412526040113556504708) (lf 16509943926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1990867) (lf 141303419248833) (lf 95669054717996)) (node (node (lf 12282405043) (lf 17181884534) (lf 12282405043) (lf 12282405043)) (lf 1826971) (lf 3539287) (lf 123157516910646))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12885524544) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308920467) (lf 1153029269094957112) (lf 16308920467) (lf 16308920467)) (lf 6510321741) (lf 3408225)) (node (node (lf 10671480971) (lf 138005085012084) (lf 10671480971) (lf 10671480971)) (lf 2056381) (lf 16443547845) (lf 13087719478)) (node (node (lf 48929945346069) (lf 1130533262130511942) (lf 48929945346069) (lf 48929945346069)) (lf 15369543813) (lf 7584211049) (lf 774704902915325980)) (node (node (lf 12282355879) (lf 127553281785876) (lf 12282355879) (lf 12282355879)) (lf 16443449555) (lf 141303352131776) (lf 900814488574951468))) (node (node (node (lf 2483200005) (lf 1008923970718318668) (lf 2483200005) (lf 2483200005)) (lf 9002857884217955877012) (lf 1843423) (lf 3219847)) (node (node (lf 10182836929063844724740) (lf 1130537656955863062) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 8389107741) (lf 15638257831) (lf 15033172035)) (node (node (lf 237595) (lf 1163400) (lf 237595) (lf 237595)) (lf 57729259987013) (lf 16577880275) (lf 9298023790048298139676)) (node (node (lf 15637880969) (lf 101166210285606) (lf 15637880969) (lf 15637880969)) (lf 65426915254295) (lf 3522841) (lf 7896026214343152943150))) (node (node (node (lf 11208302727) (lf 137998642511892) (lf 11208302727) (lf 11208302727)) (lf 9076626847213796245654) (lf 1925349) (lf 864780749122306076)) (node (node (lf 12147925125) (lf 16846340214) (lf 12147925125) (lf 12147925125)) (lf 4228309023) (lf 15906726059) (lf 86871619387416)) (node (node (lf 1288063580369010710) (lf 1044943974328762438) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 972888033719779464) (lf 135805928128694) (lf 94568603549726)) (node (node (lf 130304812884133) (lf 127556503011396) (lf 130304812884133) (lf 130304812884133)) (lf 9076798001593970114710) (lf 3211559) (lf 123156980039726))) (node (node (node (lf 1138699) (lf 1269900) (lf 1138699) (lf 1138699)) (lf 101717107974297) (lf 7852597349) (lf 819749701120606252)) (node (node (lf 118207768879239) (lf 1130511270958104632) (lf 118207768879239) (lf 118207768879239)) (lf 140750441922744) (lf 1135039063399416036) (lf 963853888912982040)) (node (node (lf 1351717) (lf 2097292) (lf 1351717) (lf 1351717)) (lf 130856783495310) (lf 2072701) (lf 963857187447865374)) (node (node (lf 8781505959233624260750) (lf 17181638744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14564270233) (lf 3547567) (lf 123157382692916)))) (node (node (node (node (lf 1335429) (lf 9298167925027583557696) (lf 1335429) (lf 1335429)) (node (lf 64325255864357) (lf 1153056756886061112) (lf 64325255864357) (lf 64325255864357)) (lf 6241755165) (lf 3539297)) (node (node (lf 11745222791) (lf 1130512368053829652) (lf 11745222791) (lf 11745222791)) (lf 1466539) (lf 7449944167) (lf 1135012670153392192)) (node (node (lf 1261056277933662230) (lf 1130531064315183192) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 12027736542807803314182) (lf 925805) (lf 8264925057125391384604)) (node (node (lf 100617059360903) (lf 1153055654958497812) (lf 100617059360903) (lf 100617059360903)) (lf 14564237461) (lf 3219847) (lf 109962706092076))) (node (node (node (lf 10000343173) (lf 1135030259721961548) (lf 10000343173) (lf 10000343173)) (lf 65424767508519) (lf 1826975) (lf 3441021)) (node (node (lf 10268876947) (lf 16845684774) (lf 10268876947) (lf 10268876947)) (lf 16980123837) (lf 16577781959) (lf 16912769148)) (node (node (lf 1269907) (lf 891795198718820374) (lf 1269907) (lf 1269907)) (lf 5973286981) (lf 16980549875) (lf 1008892084881031196)) (node (node (lf 127555698213000) (lf 135251071254566) (lf 127555698213000) (lf 127555698213000)) (lf 119311441748167) (lf 3490077) (lf 8265006131814288850990))) (node (node (node (lf 13355835527) (lf 137999716253732) (lf 13355835527) (lf 13355835527)) (lf 35737953558581) (lf 1925351) (lf 1080971123422527516)) (node (node (lf 47830836387863) (lf 1130531060825522212) (lf 47830836387863) (lf 47830836387863)) (lf 12953575583) (lf 68727060930605) (lf 8264925054926368129048)) (node (node (lf 105014031999119) (lf 10067476502) (lf 105014031999119) (lf 105014031999119)) (lf 1044953874296242312) (lf 7986815065) (lf 8264952079822667284510)) (node (node (lf 1062944631225090188) (lf 135253084520516) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 48934106505241) (lf 3391797) (lf 7379517383576880857140))) (node (node (node (lf 11476787339) (lf 138001058463800) (lf 11476787339) (lf 11476787339)) (lf 12953526453) (lf 7315693637) (lf 11544059948)) (node (node (lf 118209782145171) (lf 1130534360702631992) (lf 118209782145171) (lf 118209782145171)) (lf 1614019) (lf 1135037413930598572) (lf 9298122867041077215256)) (node (node (lf 12148121765) (lf 11141234726) (lf 12148121765) (lf 12148121765)) (lf 794701) (lf 141304224719085) (lf 123155906297886)) (node (node (lf 532527) (lf 134156257230956) (lf 532527) (lf 532527)) (lf 1827037) (lf 3342661) (lf 105565330604086)))) (node (node (node (node (lf 1335431) (lf 1080973869248512072) (lf 1335431) (lf 1335431)) (lf 134702322573477) (lf 15101304989) (lf 3244397)) (node (node (lf 10134659219) (lf 1130494776001740822) (lf 10134659219) (lf 10134659219)) (lf 9224227824150015983770) (lf 7449927751) (lf 13423370312)) (node (node (lf 119307280507017) (lf 1130534363923857512) (lf 119307280507017) (lf 119307280507017)) (lf 127008023060679) (lf 141303419363561) (lf 9297969746852769595420)) (node (node (lf 11208532105) (lf 127553416003606) (lf 11208532105) (lf 11208532105)) (lf 990910679371776148) (lf 3547567) (lf 117659287601196))) (node (node (node (lf 11074117765) (lf 8855446079352376918102) (lf 11074117765) (lf 11074117765)) (lf 101717107957927) (lf 141302345490649) (lf 734173610880778264)) (node (node (lf 99516339658901) (lf 13288824902) (lf 99516339658901) (lf 99516339658901)) (lf 12684992669) (lf 13282160193960349040712) (lf 7895909108658213191704)) (node (node (lf 10478164998020038606868) (lf 13288669254) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 119310502125765) (lf 16443547829) (lf 117658213859356)) (node (node (lf 11611234443) (lf 118759604551736) (lf 11611234443) (lf 11611234443)) (lf 135804250415255) (lf 3440927) (lf 109962840309806))) (node (node (node (lf 10268778631) (lf 138001997955142) (lf 10268778631) (lf 10268778631)) (lf 4362543159) (lf 1990891) (lf 774708756708950046)) (node (node (lf 84023517546404981246148614) (lf 1130504672680280102) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1581121) (lf 110016382146554406048989228) (lf 98966247473176)) (node (node (lf 999903581552459918) (lf 11141218342) (lf 999903581552459918) (lf 999903581552459918)) (lf 13624729743) (lf 7852466233) (lf 8264961087021922041886)) (node (node (lf 1433647) (lf 129755660517446) (lf 1433647) (lf 1433647)) (lf 5973286937) (lf 3522871) (lf 8265006135112823734324))) (node (node (node (lf 95118293049477) (lf 137998776778774) (lf 95118293049477) (lf 95118293049477)) (lf 864792845495992472) (lf 6778560549) (lf 1080959579020197934)) (node (node (lf 118209782145159) (lf 1130512371275055172) (lf 118209782145159) (lf 118209782145159)) (lf 1613893) (lf 132507192090799) (lf 131951596797976)) (node (node (lf 15369412773) (lf 15570419816) (lf 15369412773) (lf 15369412773)) (lf 925793) (lf 141304224686305) (lf 7895990184446622285868)) (node (node (lf 925741) (lf 17181818990) (lf 925741) (lf 925741)) (lf 1827027) (lf 3342663) (lf 1135007169977614390)))) (node (node (node (node (lf 1335443) (lf 9298167929425630068808) (lf 1335443) (lf 1335443)) (lf 6936804533563976614036) (lf 6510338135) (lf 3424633)) (node (node (lf 7748434236364146507923) (lf 1130522263792844822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094074909) (lf 6912794663) (lf 1597516)) (node (node (lf 972861642219094152) (lf 1130538762373087342) (lf 972861642219094152) (lf 972861642219094152)) (lf 8486466154191170060422) (lf 140753663541480) (lf 100066027552796)) (node (node (lf 15637733513) (lf 108862657576996) (lf 15637733513) (lf 15637733513)) (lf 1098999269854576788) (lf 3277079) (lf 138550008840236))) (node (node (node (lf 4764917767) (lf 9298240000213807661152) (lf 4764917767) (lf 4764917767)) (lf 135801968320663) (lf 140752589668572) (lf 1134996726496591896)) (node (node (lf 12147957909) (lf 16846258284) (lf 12147957909) (lf 12147957909)) (lf 4362592311) (lf 16175145161) (lf 85772107743256)) (node (node (lf 990895282651873428) (lf 2097288) (lf 990895282651873428) (lf 990895282651873428)) (lf 128106595147913) (lf 135805995245751) (lf 138548935098396)) (node (node (lf 8633859947400709554314) (lf 135252279214136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8191327264458147414166) (lf 3260709) (lf 8855401021365870575662))) (node (node (node (lf 110511187370117) (lf 138004682309742) (lf 110511187370117) (lf 110511187370117)) (lf 3825639449) (lf 1990819) (lf 1134996726899245086)) (node (node (lf 87421443301511) (lf 1130531060959739942) (lf 87421443301511) (lf 87421443301511)) (lf 106115624304824) (lf 139104396091621) (lf 8265006119719660945432)) (node (node (lf 1351843) (lf 15570403432) (lf 1351843) (lf 1351843)) (lf 130856783528134) (lf 1024123) (lf 8265006123018195828766)) (node (node (lf 1071961176664260774) (lf 17181491270) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 14564384921) (lf 3408193) (lf 109963242962996))) (node (node (node (lf 94568470126730) (lf 138001863786564) (lf 94568470126730) (lf 94568470126730)) (lf 94905178124558540946620442) (lf 15638241445) (lf 1135006073083625524)) (node (node (lf 7896026202252887867526) (lf 1130538759554515012) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11953940559313576148996) (lf 16040943791) (lf 8264852999531353325596)) (node (node (lf 1368103) (lf 2097294) (lf 1368103) (lf 1368103)) (lf 1728659) (lf 141304157569248) (lf 100067101294636)) (node (node (lf 12148170899) (lf 1153055656032239652) (lf 12148170899) (lf 12148170899)) (lf 1728715) (lf 3178841) (lf 138550679928886))))) (node (node (node (node (node (lf 1106053) (lf 8265105220901695832128) (lf 1106053) (lf 1106053)) (node (lf 8929043885775664726162) (lf 1153030368606601272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 8389402717) (lf 3440993)) (node (node (lf 11745222795) (lf 138005219229814) (lf 11745222795) (lf 11745222795)) (lf 1564851) (lf 16443547813) (lf 1008911880586788928)) (node (node (lf 48932092846103) (lf 1130534361642156102) (lf 48932092846103) (lf 48932092846103)) (lf 1026930679425286276) (lf 925807) (lf 7895981168451274506268)) (node (node (lf 11745419399) (lf 134150351650836) (lf 11745419399) (lf 11745419399)) (lf 14564352149) (lf 1157563658807279808) (lf 8265042159511796252716))) (node (node (node (lf 4630683653) (lf 1080981565829988428) (lf 4630683653) (lf 4630683653)) (lf 9002857885867424645268) (lf 15101321375) (lf 3375485)) (node (node (lf 10182836931263069331460) (lf 1130538756467507222) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 12953559221) (lf 16577847527) (lf 15033983072)) (node (node (lf 253979) (lf 9933226004) (lf 253979) (lf 253979)) (lf 5973286983) (lf 16577880243) (lf 105563585773596)) (node (node (lf 101166211170440) (lf 107763280150566) (lf 101166211170440) (lf 101166211170440)) (lf 65426780905495) (lf 3375389) (lf 8264961095818015064110))) (node (node (node (lf 13355786375) (lf 137998776729622) (lf 13355786375) (lf 13355786375)) (lf 9076653869361651826838) (lf 1990885) (lf 900827138327379996)) (node (node (lf 6641530511650192507012) (lf 2097307) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228243487) (lf 9224444023324234301610) (lf 7895981166252251250712)) (node (node (lf 1288081172555055126) (lf 1044953869933412440) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 1044945627757707400) (lf 135805122822326) (lf 8264925058224903012382)) (node (node (lf 130303739076749) (lf 129755526299716) (lf 130303739076749) (lf 130303739076749)) (lf 1777753) (lf 3260711) (lf 131953073193006))) (node (node (node (lf 9597722763) (lf 1147003) (lf 9597722763) (lf 9597722763)) (lf 12953526455) (lf 7047258181) (lf 864785697394393132)) (node (node (lf 118209782161559) (lf 1130512370469748792) (lf 118209782161559) (lf 118209782161559)) (lf 140750441906360) (lf 9298240007368016167084) (lf 1134990677303197720)) (node (node (lf 10773348927599370608674) (lf 1098968478428069924) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 7583932489) (lf 14020088513050675347548) (lf 1008893184392658974)) (node (node (lf 4362461229) (lf 134155988795496) (lf 4362461229) (lf 4362461229)) (lf 1008925627905540248) (lf 3178821) (lf 7379562420672666271798)))) (node (node (node (node (lf 1597573) (lf 123158187999296) (lf 1597573) (lf 1597573)) (lf 64324987297813) (lf 8389369885) (lf 3178857)) (node (node (lf 11745353871) (lf 1130531059751780372) (lf 11745353871) (lf 11745353871)) (lf 2056371) (lf 7986815079) (lf 12886237248)) (node (node (lf 1261056277933662228) (lf 1130534362850115672) (lf 1261056277933662228) (lf 1261056277933662228)) (lf 98531217821732469624815622) (lf 925801) (lf 8855220867485170778140)) (node (node (lf 127005875364007) (lf 101165136543766) (lf 127005875364007) (lf 127005875364007)) (lf 16443449493) (lf 3350935) (lf 1008900880974053420))) (node (node (node (lf 11074084997) (lf 15033172044) (lf 11074084997) (lf 11074084997)) (lf 65424767508503) (lf 1843297) (lf 3506557)) (node (node (lf 10537312403) (lf 16845832248) (lf 10537312403) (lf 10537312403)) (lf 12685058221) (lf 16577781927) (lf 16913031292)) (node (node (lf 1269899) (lf 140747555799062) (lf 1269899) (lf 1269899)) (lf 7047028805) (lf 16443662517) (lf 1134992876326453276)) (node (node (lf 127555698196616) (lf 17181229094) (lf 127555698196616) (lf 127555698196616)) (lf 122610110881991) (lf 3522845) (lf 105564793733166))) (node (node (node (lf 11208417415) (lf 137999850471462) (lf 11208417415) (lf 11208417415)) (lf 31339772813337) (lf 1990887) (lf 1134996726765027356)) (node (node (lf 47832447000599) (lf 1130533259848810532) (lf 47832447000599) (lf 47832447000599)) (lf 12819292335) (lf 62129722466349) (lf 95667712540696)) (node (node (lf 855771350710796430) (lf 882787999732498454) (lf 855771350710796430) (lf 855771350710796430)) (lf 1925323) (lf 7986815033) (lf 9297969747952281223198)) (node (node (lf 1062952877763674252) (lf 17181474884) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 5973401625) (lf 3424565) (lf 8264961099116549947444))) (node (node (node (lf 13624270987) (lf 138004548124780) (lf 13624270987) (lf 13624270987)) (lf 106115288703129) (lf 7315693605) (lf 810743601377476654)) (node (node (lf 100615985488007) (lf 1130537659237564472) (lf 100615985488007) (lf 100615985488007)) (lf 1630403) (lf 1135039063399366828) (lf 117657945423896)) (node (node (lf 11611185285) (lf 12349194296) (lf 11611185285) (lf 11611185285)) (lf 925773) (lf 9445872513900345000124) (lf 131951999451166)) (node (node (lf 7583834159) (lf 135255768875116) (lf 7583834159) (lf 7583834159)) (lf 1810643) (lf 3162439) (lf 109963377180726)))) (node (node (node (node (lf 1597575) (lf 13422395464) (lf 1597575) (lf 1597575)) (lf 134702322573461) (lf 2072797) (lf 3285391)) (node (node (lf 12013707411) (lf 1130504671606538262) (lf 12013707411) (lf 12013707411)) (lf 4362575925) (lf 7449927719) (lf 131954482479180)) (node (node (lf 101715094446217) (lf 1130538761970434152) (lf 101715094446217) (lf 101715094446217)) (lf 15503909063) (lf 141303419347177) (lf 98966515908636)) (node (node (lf 15637733541) (lf 135249997512726) (lf 15637733541) (lf 15637733541)) (lf 1098999269854691476) (lf 3195157) (lf 8855446056262632734764))) (node (node (node (lf 13221601413) (lf 123159664394326) (lf 13221601413) (lf 13221601413)) (lf 105015777091751) (lf 141302345474265) (lf 774708756306296856)) (node (node (lf 10537345173) (lf 16845946950) (lf 10537345173) (lf 10537345173)) (lf 16980091053) (lf 132506789404873) (lf 8264843990133075312664)) (node (node (lf 1279072875734867994) (lf 14496628824) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 110514274869385) (lf 1135041812513980596) (lf 8855446047466539712540)) (node (node (lf 15772000427) (lf 127555697705016) (lf 15772000427) (lf 15772000427)) (lf 135804116164807) (lf 3178789) (lf 1008901980485681198))) (node (node (node (lf 110511187370119) (lf 138003205914712) (lf 110511187370119) (lf 110511187370119)) (lf 3825655833) (lf 1925315) (lf 819744752982736926)) (node (node (lf 87421443301523) (lf 1130511269750145062) (lf 87421443301523) (lf 87421443301523)) (lf 1441187619047702584) (lf 139104396091627) (lf 7084369463003828371480)) (node (node (lf 8191210140077751713934) (lf 12349177912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 16040681615) (lf 7047159865) (lf 8855256897381701435422)) (node (node (lf 7449468967) (lf 130855172161606) (lf 7449468967) (lf 7449468967)) (lf 12691792317210438467608) (lf 3359035) (lf 105565196386356))) (node (node (node (lf 774704907278172292) (lf 1269902) (lf 774704907278172292) (lf 774704907278172292)) (lf 516157) (lf 15906709733) (lf 1135002774548742190)) (node (node (lf 6715326495144419672198) (lf 1130533261996294212) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11953940561512800755778) (lf 16175194343) (lf 138548666662936)) (node (node (lf 99517413499013) (lf 15973073006) (lf 99517413499013) (lf 99517413499013)) (lf 1728595) (lf 141304224686273) (lf 8264925065921484406828)) (node (node (lf 925761) (lf 135256305746036) (lf 925761) (lf 925761)) (lf 1827019) (lf 3359063) (lf 12214435894)))) (node (node (node (node (lf 1597587) (lf 123158724870216) (lf 1597587) (lf 1597587)) (lf 9002857885867424759972) (lf 6510338079) (lf 3449251)) (node (node (lf 1220629) (lf 1130531059885998102) (lf 1220629) (lf 1220629)) (lf 8389107765) (lf 16040927463) (lf 14362894422)) (node (node (lf 972878684850667668) (lf 1130538762775740532) (lf 972878684850667668) (lf 972878684850667668)) (lf 1646665) (lf 140753663525096) (lf 864776895462899740)) (node (node (lf 12416491657) (lf 134151425392676) (lf 12416491657) (lf 12416491657)) (lf 1761367) (lf 3375385) (lf 8264952088618760306734))) (node (node (node (lf 4765048839) (lf 131956428636256) (lf 4765048839) (lf 4765048839)) (lf 7010591510958326464662) (lf 140752589668568) (lf 10939990040)) (node (node (lf 99516339626117) (lf 15973179502) (lf 99516339626117) (lf 99516339626117)) (lf 4362592303) (lf 1080992019110461640) (lf 6346391613663047041048)) (node (node (lf 990895282651873420) (lf 891803994811842598) (lf 990895282651873420) (lf 990895282651873420)) (lf 119310502109321) (lf 135805189939383) (lf 6641602572536254922782)) (node (node (lf 1417261) (lf 17181376568) (lf 1417261) (lf 1417261)) (lf 9076798002144061571222) (lf 3309861) (lf 117659421818926))) (node (node (node (lf 13490004101) (lf 138005084962932) (lf 13490004101) (lf 13490004101)) (lf 4362543129) (lf 8929278100447367282850) (lf 10940039198)) (node (node (lf 100615985504407) (lf 1130533259983028262) (lf 100615985504407) (lf 100615985504407)) (lf 1153027620231151800) (lf 132507057823917) (lf 8855301930079440338968)) (node (node (lf 1368227) (lf 15838838892) (lf 1368227) (lf 1368227)) (lf 122059348295822) (lf 2072827) (lf 105563719991326)) (node (node (lf 1071952929991475342) (lf 127557845188696) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 119311441666201) (lf 3440961) (lf 1135006070465986612))) (node (node (node (lf 774704907278172292) (lf 138003205963864) (lf 774704907278172292) (lf 774704907278172292)) (lf 1564861) (lf 16443613413) (lf 12080930868)) (node (node (lf 7896026205551489900678) (lf 140754334285892) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 15369576645) (lf 16040911023) (lf 9297870667660967264284)) (node (node (lf 10847144912193109418018) (lf 90169885884436) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 16309215443) (lf 141304157569216) (lf 864785691555921964)) (node (node (lf 16308936883) (lf 7969822193439333613606) (lf 16308936883) (lf 16308936883)) (lf 2056403) (lf 3211609) (lf 8265042170506912530496))))))
set_option maxRecDepth 524288 in
private def p16862 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbda17cc2e905f105260938148828f049c0a342eb85d60c3a0c0c15b030105fe0ad817e8be7157452a45698aba15a2188c2eb062115ae2ae856a8bcb0cc457a45d58bca17522d7c5e50b5d16962f285a48ba318042f945cf8c3e173a2c4c6330ba100163118589000904ee094813a959b0f645664ad980a22b62572c03f15c9091e177824682f705740bd4a93807e2a4a522c2cb148916b609485ac813b04b404e41bd82c206f209cc129027105060948140898f158c263456f8abe15ba18ec2ef0639081e0b1820682a304ac0a841578256055a0a7c12b029d15ce2af8572944f0a94513430785da0c1a1fbc4ad07ed29a60298a688bd70bb42f541d381ae00820e6c1cd0506074a57fc4fb0a352bd60138af495fb0cec17783b1048d0fc61f683f106bd28c62408ae08bb30b3c51845cb8bb2172a57dc23505292a360ad81d70a0a2a32545ca8b09692bde1758af685fb0ba417e418382b6060a574c15b09262ba20c8c04f02be08f40c84af9810e008257bc3a3061d11c60ad847095eb0ba423382fc8c3301ac201461788ce123428284b48baf142c25a40d58126041406a433980a20ce21acc35908050fde177805107720c721b2c03b0c2d0d861b083f706c913c627885cb0bb2186213ec6330bae09f2579c5210a812bc61158ae495df0464571c02d00c50e7601f8ae315c90e661cc83ef0739126601f849895c72b8c2e54aed87fa0fdc1dd4aeb859208fc14082dc8b37188c2cd4ae98456060a570c2ed006e0c1a24cc4991532126e0ad849a89ab130426a4ad78a4e150a0a9c15315690ce625182ef06722b5a54ccae10be5126e24d8a9895cf056c24d823103052b960ad849d03052b8e2ec85f515251266175849907420c3a570c6010b9111c60eb818087870ba423882fc87830f041fa83c295bf08c45684247895a011c18e4245848a0a1c1234add80562ac253ec15914f92b460ad8ad095b703f4005806295b3116c2278ad787660c7256ac00b000e03da569c00701f12b46249803b0305185e0ad8093020608ac0c1859d81aa171c113c6170b3903160b980c50447089c1408222959f10a418983ba959b10442118438959702dc20c839681ff109421e40fb81fe004c07d4ac993f2268c107898a89df025406344eb88220f8421c444589de1114275406f86ca0d74037809082f712240bd413b883204ea563c06700ed2b162908536958714842428536958302140104abf882210e255ec2cf047d2aee04a80f8827f04a420c813e957314845244ab78186088255ac06701212ace21484029563019c03d45478abe16022a2c545089e151a553c0af154d2abe0af8191895e0642535c2cb14d52ab61f683f106b911062088a7e82a710b40a9443f88820fb421f45d38c3e174a555c53b0db12aa620c839114252a9e20c8a12954b072c0e981b500f105561698154954704a409f4aa180ce01e254fc12f025201e254ec161036a008254dca1b04e6031a54cc22d03052a5e16582dc952b005422f4a93893a0c36175830c952307ec14a4a8f82be12ac22f4a8d896a0604545c5c30c1d2a261948854950f06cc0ed462d80820d7a292c45f0ac21494201461d88fe144c2b684e48b230a6416b455b8c5a156c2c8861c85f70ba417d430b85d60c2a2f7c6230bdd05a60ac8168950b010c0314a838082011c1af45678aba159a540c2e908ce0cbc17d4a7f884a10e253ec20b08d200940b54a7b836601b404840818a6615ba03ec07d001202022f1c2d10bc5182e09382c501960522304c5310a5a117a2fcc2a309a215aa2f0c6090c1617822c6c12b02a50b9e1d585f90b690b96173827f05c9162e002858d0b15168e30f85a2940711a40b44a0184060a524ffc9ff0a9a2802312c5570a9e280a2cbc6250b2d17ae2448039060d170630085ea8b7318942dc458f8b1e1702038c12f00e129be0b780208b6329bc2d84a79890613a253bc15f0321026604c80f694eb025407b45ad882a16b2539c08f03c129c615a813c94df18cc3014a6d818202bc01040bb815a02ec0104a6b8366078209ec41902790556216812b011e0552534c15f09620642533c2ab05c529961bc839a8c370ab417145998c2e166230ac61b0c2915c62af85708bd318942f445f78c6617da531c5a90c09298631486048bf316442fc4a578252295a52fc5eb0c0216fa52ec5e90c4a17fa52dc5cf0c3e16aa52bc41b14ad29662f486250c21295e15c813e94ab14ac14f856894a706cc0ee4a51894212fa527c4430a85293652685510aa626d2526c9b70aaa277a4f0c9bb13c2155c4f34a4b8b2618ba524c4a70a85291e3148a3a948b0aa416e4a3b853a28ea521c27305b929061378a18947f05840b18294947b06cc0e74a278aba289a51dc55d081e14ac2b44a3994560b5a315c5dd0b5318ac2d44a3782da0abc0e44a358bba173631585cc94670bc41798402946307ec517c1b3055e0a52516c125081e04d2515c6290bb928a615880b51425289e20785688bc704ac06f81528b87188c2e145958b2a178a090c26b00aa038c0904a25812a0082511c12b02a928861bc83968c5318ac3144a1f8bb6287631985b0943709b450cc2a705b9285e15781ca8b5b0ad409f45938b2616b250ac2b9083604f609480b70279284e094813c9423049420482990269283e093841f05820522091c0610245) (ReplayFast.packedGroup 6 0x32c09344d989b21f92351c2d105291366420880f05361a9c3518c09181620fc60385dd180a07b40f9820f0f8a1e6c25e84d909be2fe451786f10576097c16b4c078992203c14d8c06980b092c16b82bd1809302e0fb880e980f18a42b5840f180d30265fe880e980f1ce45a5c2b11695301613187fa98072f844174c0181a210840a44b8389962e0a5ffc40f17412ff60f681f30f8a1e6c0b681b3142d2fee27984f708bd2fe60308bf782da06ba5fac1b3039513d627a84f908bd2cde2488b3697470de45d14b4d853a2d325b1c2af16c52fce1508be097ab0a945ea4473894e11ca5a5c41916952f7e16685f4875b10b45ef4217842e0eb25cdc41b173529561a08a548c3f014c30f417b807205ea5f8c2cd175d2fbe0c48a5297db0b5c315813697d7102414e83d30866298c5df4be995462ef403d4be794262a8c0338a6c97cb03040a04b5b854a103c2d48629026a2d6c5134be3856602f42998220957b061455e4be1881a04da5efc2d3011e055a1dbc4ad076e0c722d6c2b50b5928be5ef845f0ac207fc5174bdf831213e45294bdd883a10242194b0b81e62c2a173c2e702912f6e158813c97b3108406681488c3715dc30d493f859e24fa06fc0df05a208fa5ebc16d03952f562078136875b025c1d64bd3867a29525e8c043012a044407e481987aa0f4c1e78818979b04b40978bcc979f0ec42a24a8d80522a32545ca8b03012a7e13981a685f711d417d48918196224254ac063023606a2107c849041e297e54f88648b9700fc2e542fb80520bea00bc01715290bee17d8a5f02d1172e24e85ca979b057401a80208987119c2878493096911ce26185130a01047e073811e841f00ac43240a588e6083c0524bcb881e0a942b54bc9943e0b5a59ec2ef06b92c5e58b8b3c978f076c2804adb88ce2b6a5e2c50f1499113622684ec9787107c5d244f189e206025e0c2c105ad020620b82b301012c3e189808f161d2efe2048b4c977b295c0198b92977703ac078802097730de41ed8394976f06e40f04bb589ba135c22f4bb385a210ac079858c976310ac0708150975f10ac070858c975b10245d04bab88122ea65d08a6308652e9e25b831506852e960a585b18b6210ca5d1c3dd172d2e861508136973f107c3af4b9d859a16125cdc2b90add2dde20d8b769727106c5c94b95809a0f120f1c41b1729077e0f1828903bd2e6605b813a970f0ac45c347cd84b609543e64b97816e0e525cac0b517270ae45094b7588262dd25c8c4070be52e3e1c0809c971b0b2c52142e1855a15e41704571855a15c25c5c2ab02792e2620980fe80e30d440384b87816a04e25adc09f16b52e161658a409707102c2b54b81882a03fa5bfc18503b92df6253850096f715dc1724b79882e15ba5bbc2b90ae10516205814496eb15d407f4b73831a2af25b8c4df09b2117a592c2c916492dbe13382dc96cf0adc5b34b6d82da08722d6c4150b5a284c0198073015200822e9c5d30b692d9e2098b6696d713ec0ee4b69840216f25b3c57516a92d960b68b630ada072a5b1c16d043d2d861548b4896bf0de41de4b5d862e117a5adc52904412d6605e822096af0f8c53f4b53882a2d4a5aac4e10ae12d4e2bd80fe96a3109c2f14b4f855a2d225a6c0a102692d2e0618a1296930b2c1714b47882a2c325a2c0cf046509f60fc827c968709cc1724b418592098450c493f830a076a496c41515450b86164826905c124ae496803f007a24aa496c93f007624b2580c33d160128960248a24967f025c10344ab809612aa59ec49308d2143c25a4a99873e08a454c42fd863e0bf2595c47516550ebe2158a22875b148c103416b875e0eb420140a5814a05aa59dc47502d206fc558435986aa0d62238c49708e12ce604a858c966f143c19484b4950b04545424b35808204540314b07807608ac0c14ab3817a28822f6c0db0139163e1bc8ab2841700a423a82fd041617b42c7816a8bcf00fc24e847083d700a42348b0705fa179c2f485c30c2206040f584b4960f0cc459a45bd86fa02722ccc49f160d02962de859901492cd623a816914be0bf2599c2a905ba0a240e74b31885a163256dcadb14992cbe0148469096a18442dc8169165b06fc56e4b2b80520bf2594c42f0b092c9e24e803f03ae172a255c1d9095629da57bc03d15ed2c9613482dc96470b2416f4b2183f6087258fc1bb08bd0fd61fa83fd06c52c7616682e28dd70f4c1e486ea95030d4c5404b1b8b522842574c03b15d12c6621284ea962f183c58ac5ef152502c6058809c962729641744a9983062a641754b1188860c1a587c4fb06c12c361558a12804f009c1e14b0b85a2053a584c06b00f12c1e28a84be960b12845794b03933a0c844cd4b01808e187252ac03114a92bd6216815085f317a417c4af1949a119c0138adb8c222a362f482fc94ab11ec1834a4d88ce12d2501c4a90639172e2e58a9293ff120418349e187ea0ff41af45f5884e288a2e5c5f50b960602319c02705f9189620880fe8c4703e407e82d1085a288a30fc4b106391876251831c8c03012456d45d789262a32231c4630bad17e6261861c8abb18944ff430f949a278217bc03f15e105660ac8a02828b15742fc40818abe020209ac1250269049e09381448297049c0a5416782b2059a0b5c15902d504de09281368267049409942e985d2)) (q (ReplayFast.packedGroup 6 0x1bc40fc852b0142084a631c5af0c6217ca628cc51147531862ee8c5f857a0b5a5c1c87714962e0a600c2c5180131763cd8c5b8a5625aa62cc4430a6d174e2d481348467034421082330ba6052223cc4790a6d314e16582de98a318bc2c98b4c9897006c0068078987b1fec619c53b106d30c6165861a941b0044003807a90f31514506405580aa09b443c805580aa1e6c613c1f3101d2a5e2c089be90f321e4415c2a7152d1346268882a8d9b10a4366480b811e202a611c1b900e130360b0815f03b92dce57c8b7298130d3c2c74bff8312077a5dbc4fd09fe117a077c0ef01d200825b9c1df176e06340104b65897a14725a2c53b168905ce1bc839b072e0f6c51840bf856202fc0b94b63885a28cc6294b5d8a662ada2dac5b51663168c0854ac786c60d841a78b5c946f0d4403d46a383f61a8a3bbc777146d2abe04f8b9294ef012407b4a378f5a07a43c048798f8a07a443c4a19956a001c56349e1859a288a4dcc2cd143125d625685428bc710b42f14971895e150a4b5cc2717fd21e602a879a8dbb0b34520451988fe11e428c40558dba015443c84e1188918ae31582d685cf10841734937956a001c550487980aa0abc2998c5081bb037457a40e381c62dca10ac28d042a072a36ec2af00aa09b416e826d055e0a1c1448b6505c91ade2bb808080ab1adc02a86dd0596203a43bc2a517c1202e27d81de8dbb1adc36e880e900f2b0457a47ff854a28b236ec26d0dba0154164880714d20b3414482af02da072c17285170a2606bc3ff8360900f015414482af0dba05b40e581a90a2e0b92263cb71098e117a3ffc04118191b762be82e480ab30c41368a4500a90f561ea810c80ab01546184225854a0892344c07903911a1e2c680491445144615780bf00ea04e202ac26d00a91366560814e894b010c07b418b8972117a06bca7b156a073a04ac31308520d7202ac6b700aa02540c584a501ae303449240d783f62d8c0b682af043a1adc16e86891766035c403838f0dba0f3c49b44a58d6e05b4157809503f6087402a818b05ba1a2410487ff094a303443b8879052a2a7405584d900c512960b682af03f608745b186b705ba1a245d9880701ae1b741c783cf0b02279206bc12b03f602ac2f183f9184502560b68055012a06bc2528a770096249204ac2af05ba1fa40b680550d0e1a2402280d70dba14443ae8c0d019625ac04a80f68a232cc43ff816d055e025407e842b0a22288a3ffc16d055e00b401589e08a232eec54e8c0881af01540228aaf033a29a415782dd0fd2016c03087ff01ae30344b8897b12ea25bc117832b12d604544b94055855e0b74343868902da069c0d480550fd207ec120823f16c6087425080950086148423c802d0042117c0978c3280ab0abc16e87ad02da06a40d380550dba095c4d281f103ae202c4b789b90a2212f40208c4b045700ac0314055855e0b743d6816d0352069c344805b00aa035c606896d12de07c40eb822b101625dc4b58511012a28da06bc6870d12035a60ac429182930ee2508542986f002404840d7885a163406b8a2281fb010c07e4c318d6e203a611c2af052a30c405c8a9c9843063c0ee4aaf808a2aba539c1b305a629ca603c07503912ff60658232946f2a740e549e1946e0a3410e473787aa043a061c41901851b364f083bc8d6f2d2c0fb86b7180e20f439b84c9053630f235bc6b70d9a1cb616781b3055e05b413181850396294c28881a88d9b07ec0f682af0f861c340b682630536087c10e8529013e309c51646b7908230dc36686b717fa0a6c264872d0ad618bc31885930b2a308c129c2bd04a60b5a35bc29b03660abc35b840f02da072c2648c3a8d9b07b461b8c0b0d9a1f0c3d3825305360b5c2ee85a9184108965168a27013e089204ac1fd012a087262bc29b0ad131562a388c894e713ec5394c539582288a628c4170ae5313e2c289be989b0a1c5f14c4b82da073206bc0d7158120961b78824988706ec2634c15982a0ef261bcc43016a30dc5c9884098930c4c1a24c4784ca07ec5f14c458b0a02020b9c1730439028e20b82b30145310e6218265188630dc0fd8be31081310e3fd82bd0e720a6412a8c4185ae17742d48c02814f0a645f040a38a6615ca001c0a70006028a61fc1f7107d30f62078c3b8ad630e65258bd4986f2d2c14d8739081e2ff4264856b105e18bc2c98be0986b16a45ea4c338ac606dc14a41d381ba074a618c2af052a08740bb8a9c985f035c2de4ac181162b02565c3dd06f22b2a616c2c7029530ae314856a95f3023457c4c29881e0a94613813481070224041422382ee02e41114bf9858e2fe2613ca4b144d309605e821c98471c6c5f087f298431c345f087b6983f0b0412f8bc917b12ade1588ab6983b02f41114c1b977616323e0c1ed03ee1f0260cc0cf0215020e04180208f1f13343c7472d8816103c39644c7869e131a60bc1fd004108962948224982b0ff41ae434d806e0d32608ca1318222a8a58fca3f163e0a52609c2c1057a1d523bbc1ed03e61dda605c2bf18153046019807a981f2a8c5098033156106ae0b681aa981b29ec55a8a3698170af43d34c0980ce28da59ec6150b7506f61788b3c80db01b40de4c07855e07b40fb87c102da2fd2061c0c302812f9e20c8be694730af451c4c058b2a0b5a5cbc3e5172d2fe6210814a945f) (ReplayFast.packedGroup 6 0x1534474460186760ecc08a86008d97183c0cf81950346118c45d45058ac615840ae82ed0912117a235c46b06a60ba2261c487072512a61ad8880862b23741168291051612a40ee891503ae1e8c18a806106761e94365890d074a042444f8bd1111d11ce17788dd11d6158c14884010ac20a4c1fc828b07e60a3c0ae8489066e149422f8917048212a411681dd122a075c3d144638ac6100414983f907e6057423982ef08c6122429288ee88c7118c46a84c311c9118e17785630802158414983f907e60574231852508be12a4282854f11f9141630b854f1239118e241848708c6124c2a988e088c7118c2a9891888e7141448f88f708e6075447f88d91966235a47fc5cb178a23d2239c8f708e6239c65988e491ef124424988d888e7158c2318cb5094e14042818a4d11ee11cc47f4cb58a9e23f4659890a923f158c2b0815d05da122422f84a711dd246e2a788e291df23bc47cc5570a9a23c2477c8f911d223c41c5854b11dd23e62a988f9121f153c48848f98716153c48f45058a0a239c48386170aa6155c47a890907162402282c50511da154c48d8cb311f20e2c2ab890e9967119c59b45058922141430b84b508ca32cc59388d699672c9c46a88e10aae0e2c46d4ca5855a3292545c03f151528860e0816886231214510403d807a0e9c1884a8b89262a2a62fc25518bd32c621382cd0b1932be0208062995b09fc14083f70c3e08fa655c411072532a6155813e902b0dc41b6881497fb0b345fe4ca781960b146444ca58af215ba510c41107b22882651c2ad0af20b8a5acc1fb04ca2d6264ec2a91649322e25c851a98d30a5c6344c43883a0f242194b9788322e5a60cc26b183130be0568c2e977f0a745df4c23810e308a27ec4fd188507ae24981ea967700a459d4bed85322fb2615c3b3193915a61518568982f0a6c61545b1815616c25fbc41f083a1daa5ecca4b02892f5e1608bd88b230b042c8406d991601b45fb806d055e322c60b82dd0512145c5eb436387f210041b14ca18a2a0d8264fc42907793276028831c993712c422f4c99883e169c263ca1d02950e5e1cb83950a6a2b82036c06d169601f44a441b788be06dc2634c9583d21e0a3bdc1f30ef52cce1a8835e9373057464a4937883615ca394c3e5069501b6645842f1932088c2c08a451932322c036851717ed01b664c806d191610bc1118581169624dc59942b387f210041ae406d991626e4036414d86da0dc4394406d811e10b40958c8b085e16042a382b3014614cc20b822309ae28cc0368741018a0532061c2b101850df64af835312b102c61be80b0982f10bc5a585810446305a645c42f1932088c6454c999696305e03e8922829b022c042812b1582305c1be814d01611a8e09586a2844713840514215855e05dc11182150439325e14c8136992b05840e54c9383da1dca648c37106da205a647c41b14ae019c5f44c8b84da160210ac2af0429048e13880bd024516c61be85b08e83057464546fb83e607b433045ed8e822fcc37d40b183fa02c2276c44b08b213b22d8c1fd0bd91136221844c828f107c2d881468e5f101c20484050e5d323600480070121322e0af81a69913107c2d8814887bf03841ef83bc990f101c62b4c17947e305c14a4ba5883e0b045d24c85882e18242b74c79879e03342da8bd8846b0a5411a81da98eb121c29b4ba388322e8a61bc041186e018a53bcc5d14ed301e0b78c06827301d4059813898d709d44df4c678226163262ec01900260242620c35b068530fe0d481a700c212fa119c2c50465306e04681de983303646334bfd8856306a5f2c0cb18d52c7620c82b500ea2f92027c04f0131081e61f8206945b0a5c10949f181e60eb241ec29b0ad520b620c858e8f2f283411540dd958203740104525895a1492268c27316f511160fc824f17f9081e222880f145a2ddc5cd82b90abe159402a879709b60b7c268847f02520b2c0d98a3f040e0a54291845f03122edc529479798f21e6a3c7c24f04251a8615c8b1c888b203c2228b6109a320fc0f887c4899f0aac16f4445888a27c4268882d0f32133c41e44d189a2132c3c744d189a21e5a091c3e50245081e350820718070adc14a40df830a09ac06f4a47853a291a0c5c4bb03150b0e00d8015012109f6161827c97070f3c60c42a5854a2e0a5a7c033018d28b651680550fca300c62e880f0e720a740aa876d05823102516cc03169e0aa45168b490aee20fc1b7882e945b01543f282a90e722e343788c750ff6093c5164c83849a317a640c185059e294a103c45b003e081a63fc019001601e263ac2a918e90846127821098071f1463f87c5169e300c0f8883f18db13842bb8c6c96df0b245b74c038e72210420780550fca0a746318c0298ff07b44074c7d8abe105c1bc83dd06b20ef2632c15d02be06a2628c02b00f1290e1668a42984f0aa41714a2d8de202845164a5b881e3142516c29d1082319452d8a2c969f1e6c5a78c2698f70af43fd4c5d84b6203a5a7cc5d169e15dc63cc1f5107d31d61658b6e8a4314842a14b4f98ea2d3c62e4c6f98de084a63bca5b026531d63cd81e90f890b7e164826705bd31ce251845e98e30b3430d4c6f8a522de2636c4170ae131ae1628a1d024d2cc659885aa98bb210439c805518ba1f92523ca470bba31a612d82d698cf080455e4c658ff6))) (q (q (ReplayFast.packedGroup 6 0x1352239c4730ffd116e0fd82af16d90e565ec8bf2803f007c34a4345886e10d4519401f803e0d141f086a6868b007c1e3840f186a18141ed849b0865007e24c82ed05de0d1409885650892007c007845b00c20e5402a8537018e0e6224dc41d0d3d12661b6869c89170d4c235447394962f2a1cac2ed05e610442398395090714a404f8c2888e70bb41798caa88d730e45e5434d80560d3211bc23715f5118e23484b485470a8c26684070ad50fde1558be6874b11fc2b68ac487470fdc4ef832913a10e861d08991074a276a1d0c3a30742265a1fbc333064e274a1e1c2e505ba0ab42be43b588d22cda1c9c41319490d8e19b85ea85eb21cc2a7886c85d710041fc862c847f1454159423b950229642488509149908e62b084af0472150a0cbc32110a500f62af857c804f009c01e8193032e057410d84871176230c2a988ae804f009c45b421b8ac615841778c9a804f009c11f8853047600f40cb88590922064c42885610abe154c42f886318ea086c17b88450a062bc211fc03d0612158c200856107f20bb42448a8f06b908ee01e8197004e21641848a88845f0ed42b084af0a8108662b082ea8343152c470403d915a08bc30785c3004e00f40d0821910be152c2a8886110ae08fc114823b15a2211a11fc561179e292442a85e710b908be013803d0342124c2b1840105260fe41f9815d045e214c17684890a1e086442f84650a9612d44308525151108be013803d0342124c117885f0aa2215c2b0854b10c2218c11f832510aa0bae25683b10a8108fe2b0855f149a185c281885d0afe099c524422f807a08662b0855f043231d20d0c03d034222ea116c7cd0fce09443e9403d847e22bc01e802702ba216423e822f0a0a08b4429422f909e0a44145828f0942127c120886103ba08bc42e422d85ea0c5442a884f0ac208b4430836305d60ed42a04363893a00fc2b085411532150a116c855109e08b41ce832110a90c562b1856105de31ca11fc027096606b20c1c5630a0207542e5403d851e0a2c11f802707f20ffc0d6818306c6122c25c849f09460f1401e82f7124100f6495828b051e08fc18a803d05220a2c0ee88d9120e08be1168364807b0a4414581dd007a225411783a70ff100f624d822d0b92174401e88a306cb075c3d4431585220a2c0ee828f047e235444b88e711da08c41d3831486c70574147828b047e009c0d6847d0306158c2b0845f051e0a2c11f884f10c21a141168231112d0bde142828b0abe0b742bf42eb90ae214c19188548307158461d40278ac20a2c1478195033e009c0c182eb047e0bdc4ba8363051e0a2c11f83f907fe0ef42a2436395fa0d941c5832906c6239a1b2c8f7051e0a2c11f8393064a226446b88e50aa6151447d839f06ca0e3c445439391ee0a3c145823f11ce236444d8545073e0d944468553071e24221b1c55312110c560eb87a485ef060c0cf88af0a9e2312175c027063e067c0ca828b051e010c17b83f704820bac1d9860114060d8a175c19f004e0c7c17b83f703060bac17b8027063e067c1fb88f903050bde013818305ee0ca419788f485ef0c7c0178489060d0bae48788e88307068c45d4027833e06540d1828b051e1b2c2e1802711d623740c1889f05ee240c1758afd0676245c120831518550bde01381a30d96065458a88dc85d7009c0d18881034606540cf802708e60bbc36585c311d623742b1840105260fe41f9815d06b6245424b81d702fe0bac1168525122d0bae1f983ff0985060e01d82f708e2240c2548914804f1b2c2f785c3033e0654145828f08c618442f48027047e060c24982eb072600ec583847110f623b44748af706b6239a1c9c56107f20ffc44b88750726229c1e1889b077a00fc2a48471094e228a1e1c56308020a4c1fc83f302ba0bbc25685250a0a120c2438899114211ac4524393913a08b424c83c285d7124c175889710ea0e4c453822d15ca0f0e0bf889b03ae0d6c451439395fa2a4c44d42eb89262c1c56f88f115fa2a4c4734183832a22b2013c195033e118c30885e90306122c249802711ed060e0cf86cb0b8615841e18393030608a42ae82eb095a0ee42a442eb8bde170c238818304521e8c2b082eb0a92129c549890685d70e7c1da82eb0aae24023d1c56111da129c2a4839f07720bac473455d8d96170c238819f0aba21ec476835b162a239a2aec6cb0b8611c42f7849b110e24741ad8a9312150e4e1e181950d9617bc1c9830d11b10e4e0ca819f11aa118c30885e90aba246a013c28f051606540cf855d04820bbc2b1856107e60ffc0ae850508be235c24388e1004e22245e883b307251576177856308020a4c1fc83f302ba12b429285050906121c46b88df08d623821e1c1a3032a067c36584630c2217a42e185630802158414983f907e60574000855d0f460bbc2568afd07720fdc29285050a92121c114887d11ae0f0c470487d82fe075c447887d07862212447cc4111811e8e0ca888e8abb06540cf855d0f46246c01f854f1215223e45b803f11591e8e473803f11a915760ca819f111e23bc145828f048218042ae860111fa1e8c47848fd8c0208b42ab891091df223c0ca819f115a221c116887a911f067c44788870a9e21ea447c1950d96170c447817f1159223e0ca888f11c6075c1ad891c911f0a3c1458195033e090430087a38a9e) (ReplayFast.packedGroup 6 0xb042da81488387097c14d84a880bb070c0e2829480af017402b8020801f019c019800e8747288c13f8aa2801f003c5124365801e2ff20dbc00f036d0d760078c8481df003c07740dd801e03720e9c00f03a50ce60078806862b003c5b942f7801e2eda17ac00f158d0bae0078bfa8527003c26c4291801e2be2147c00f1581020e0078082847f003c58f4239801e2f9a117c00f0b5908b60078b708437003c27a4219801e2eea05dc00f017506be0078bb48343003c536419b801e2a720c5c00f0c11054e007845e8043003c010404580620cdc183401f808a062c259801f004e06a2029c00f07ed01160d788c9003e062c0cd821905160fe402281a11192007c0c5819b00a61004149835f02a621a210cc05308020fe4117835f05ea00ac59a41a1834206be0c584b3003e009c0d741a19192007c0cd818b004e0a14145828f008a068416e854715de08741f1804500c60614015822d10d906860298329116d014e0d08053096608e40af821b0432120401383f307fe06bc577839a8473057c10d847f0342086628d82f683430a3c30f83b1051612c4615824314d213ec17b419b8316007c45c8557115d062e45d801f1192158c2b0819b05ee003c3a0818a833722ec464801f05160a1416e857f0abe160411f8acd1601065e23b851709cd007e0cd884b006227fc42581990342065c0cd8339003e0a44145821903aa07740ed835b0f1a0704489890511be11a42878a8a8433065c0cd884b067208640d08031003e08e4175878d0382220a175c55f06b60c5428d82eb10de1e243c284cb0f1508e60d082190336212c018801f08020fe41af831505d61e3210cc23910950686425840107f22a0c0cb819b109600c40138199152a0e8c19c801f05220a2c0cc81a1122623740e0850d11020d6c28d891503ba17aa0d0c19906ba0ccc46d821907160684471435d833200c400f835d066621fc10c838b110e152c442435d85220a2c1ad851b03ba0c54287835c862b0fe4145831486bb0bac3bc81d710e10bae013886b038221ba00fc02705220a140e48a31003d066e0cb819b117508e602382ea833708e4459819b0673009c455419b91920cbc2878821065e119c28988c10336185a18ac06318ce2ad211cc23911650926501851a8473065c124802705220a140e58339062a123c249832f06a61e140e088d30472232a19cc02705220a140e5819706ba233218ac32f0a1611b41a98b130969092601388cf1226143c23a832f0492123c24989ef0472237a124ca4d03372a343084197833623242b182910516065c12484a306b614545e342498492009c148828507f20a2c1f9855f034a10e40ee81cb10ba009c283884f109a216c0eb81c10ef2198418a424985220a2c10c81dd051e0a2c19c8249115a127c1b288c4893f0ce44494365918208c41b2431589760c521aec1c106a61e420cbc8c9047e069445b856308020fe41ae8599093e11ec280819703aa172c45644398a2e10e42be45eb83ae1de2221c4430a81179e16082990812326409b45e184b212a22e4c00f039e072c0338a6e8aff157c2bf455d801e2f34432454f80162b4a2a4c3a713a1149614c8c5e8a132c6c3024505852e096416b44f1864224d226ac2cb14a512fe1548b8c89330f245d5444187a610ca0c1c2ab164901fe03f8922807f0aac607401f852212fa007c00f0932060c353400f89321a9c220803f001e007a177c42705a21632007c4990d4e003c21282ee807f126401f86a687c315ec312401f87c21a42007c4990d4e003c00f857509322e2435344c384d229121d7c2a7075d0bee0e082fa895f2e6c1c78b92801f003c25781830d5d12fe01381ca801f003c21284ae801f157c0078a33082612ba00fc6af003e194a25cc02705220a140e544af8d4e0dd41b68696895b0aac16e44a997ae287c5e044a786ea205224ecb9b17260e3c4f2449b8bc20b5a085c0a10215115e20d82b908ae2dda245c2b716a9115e2708be888a315dc224c4e10ae110fe2708bf487f728ac5e043df857205021d7c26116450bb615382ec868b1614103423383f2094429d823285e709bc17242f188560f7a177c55f0252106c51942ed83f6098411042538536094a007c00f14bd0ace1d0899284770b341d741d985962a1a0dec46f1441060e00f81bd03061054324836f0c99060e00f803f07f606f411d818307c229fa0c1c03f0c8e10540c182ef116e0d1453f4183807e115c22882ef05e20bcc212840305660d7c28081d9030622b211dc03f07f60bc417988c9087e0f843238415089106f620880ff0916007c01f83fb04760d1417782ed068614540de448b807e1a520dec425037908ee01f82ef05e20bb41fc80271166232445b88ab06ba00a428a8513117608ec45e4449884a100a1fdc1290c8e0fec275403f85de1124245803f064222d2245c2ef064222da01fc49d08920bc4179803f086a10dc201403f85de00fa224c2ef05da22cc4e789c111620c9c1a289c2807f0cb419089d0803f007c253849d05de0bb422485030a2a145c01f848b0642275449a89d708da068c58180290382126c510403f894e0bbc17689c11392271c24a84c1126606744d3803f03ae13c2253c2ef05da129c4e083291389129e190832f13a51126224801e893b0bbc17689cf06422772224c31f08a2112425f449b967a)) (q (ReplayFast.packedGroup 6 0x59c4c4820d072227da19ec5bf0b822caa105cb2713b624ec0238507092e25ec4b1802b08a6273459789e9067a018c0d289bd0416265c58385c50b722cea105c11104162622229c04702ca05f45e9833713d2018c23485d70352044c01d8996838f071c56e897a8897155c4de4445880e14ac2ad85f2887f0ae449b4315977e298c1ff42f5836624fa16dc25b0029041614c85db0bba28742d48a0f020a04d20eec2cf03b90176013805c85870f7427342bb852e178211ac2cf0469094e0958b62842b10a463e41dd981a0c520e8c42905e906de05c821482c70bac0db416184ae2d120afc2571705037e1628444803b0b2430d401b86f20f6c1f94015893610ca006c66d003600340e882a91372116422584e50cf2057c00e82cd058625f4289862c801b006c336816102ba00344dc8a17056e0ad433f80df0d1a005432240df8cfe07b43288677002b103c6318bd4801b006c336868f01be09fc15d825302ba13240af800d002a13840f686770ce60a6c205856b0c62165416b824b034e319425e825b00c615fc33740df8992094c0f6816302c2083c11f867301be077414a82b50c85094e0f686170ce908fe2af8c0283bb11ac33b40df803e17ac0f686770536102c25e856b18ca18c41258c04803b083c51f815f115a23240eb85130b59006e00d868f0cda057c26a85cb0972157c15486090c6d006e33680df0036097c31f401b82ba08fc098801b056e10fc16d401b847e04c4006816102ba006c00e827f0d11007611f815f02c2077427d863d003a1324235401d82c204c416a8541001a00740ae8a17018e19fc5ea85af0c62289c2948583159108fe22c84530896057c0b0845d02c607443288129056a26e4272825303ba08fc304c5131191094e0e88651056a26e426482cf05a6094c31c829b0d59094e31a865d0cb2195c129840b099b305c2ee40df8cda058c53884cd05b6194414c863d186a1774320824b0c1207dc31d80df0d011906229844b02be057461f463d83ee1aa2266c15d02c2312c0e4827f099918e65e085dd0d321ab4314840b107918de22c844b0c7111262c28b7683a30744224868e849b09340fc8a2c83a307dc35581f303a20ae433684e11371074616d844902ba0744280866d03e61a3a280c2b7087d074662581d1089214040f486fb0ce1140633081ed0ccd07460b0815d056e13840e8444980361404224863d032d11262bb82ad0836112460845018a02157c0cb85cb85961922280c5cb0cf2116422985010586057c316c96d03ae25da30bc1f703e219c22f7c29d17c117ae15f867885b7003400d807902c205742f582db056e07222f5c16102ba0ab40e481968b9704ac2af8640881b0a6420681348a832b342a045ad82c2058c45f88c10529120e1f18abe843b087c241821c8a8319442a085ac8aff058c0ae8c248a83117422985410d5a172c0af816302ba092c12f825b048218fc2bf867e8b9730d414c815f02c617745e082d70cbe0aec5a882410c7e296c131867e8b5b194435686830b5a103c15e8bec8b5b0954341457f84fe30921fdc29b04b60fec2f9450d94c2310a27ac95f0382254a276c407086507161e781c4899b057c0b08b6a87bf106c1ef42db8c5a1a2c0fa8666832f065c165866d03d219e20cbc1970abe1ab40cb8a1b089611742af85370cda0b6c295867e85b7157c0ae88d1038213b448c4197832e17bc006801b02c2058c156864d0529065e225845d032e14342f585ad0c6e0a9c15582db0ca614dc32d84cd034a132428f84f5131a172c05086170c95133632d84c90afe193c2668647034a147a329c2730bd518de2d6819702c2058c14a815d038222a22d6c5eb02c2005400e81630b5a09bc5a082a70c6e199414a812b0caa03dc44845ad8bd614340b081630b5a194c14a45ad8896117415585370b5a196c13986688cb7003400e8117018d17ae33685eb05b9193e0ae867d0cb6193a2f5c197054e0aac22e8c6508f219fc006815d003601dc2f581c112cd14360cb86630cd60b9415582a70a19196e050867a8a1b112c006801d08ba057432d8a9b0a6e14342d681c1134514360ae89fd0a1a263233dc1c112fd19ae33182e28a1b07042864663832e05840b18663052a198c16e815d0252112c006801d08ba22a40e08a1b0cb62a6c2d685370cd314344c3466385b61d020cbc20f147e065c155800d003601fa32dc15f02ba2a7a0cbc2ab001a006c03b819718ca0b6c4b241978556003400d807708b20694172819712bd194e006801b0252193603b88648c9305840b182a9041e0a52323c67b0a561aa2320c2cd055a28fa31ec2a9001a05840ae801b0d1118ee5e081f70cb518e627289b88c5b07cc0fb86688c2f193c26686408c1330d463042138a52084a0e2c421019a07122f7c1290abe0ae451f45eb92a608344ab45cb8cfa133433d45b5880e310a2d6c6630a5619aa2bfc6390a5618f2286c6630c6e028432044f58c76133431e44e78a662aca008c011000e01e226ccb310ffd12ee1668ca289472f240a4449f881a2fb2247c9bd136a15344db447784e6314a23ac0cd07963222236c0631261117e1e5843287f30aac20a892d07f2284a21cc42d14461a1c11c43ff87962f7207ec0fd00162a121fcccb1001e2f7a1fbc41f18590fce1898c9e80e306cc039808700e10ec650e8a0e838b) (q (ReplayFast.packedGroup 6 0x75a152c0b108360cdc152845118621e540f487be854b02c419b83ef07f20a921f7c579054b0a942388834872310b459c8238866f02c42378b75091902ce1c88b9280eb01d401040a9972602cc0548a56838f138c26d8152816320ec058846f038e10541f780b108de071c20a84af059609cc2568337094512be1f784c089370b3c5bf41c78162071c1548b8d08de02c40e3849b07df15ec5a141c787de12340e3880909ca1cd425784fb190220a43fc8255093d13960aa83ee838f0fbc237848d038e02c2260c4c10f7a07d43ba44c183e207a43c944a389461cca20ac415101112362468808838f13ec0e34137853a04da213c07d12c90e2e1548a42838f059c0e34353884e120a09cc2b502710cde520879518b61f8a152c375104902c641d86ef0162105415242798ac22802058c2a507160cdc257848d016209e439a40b18162102c41440b189f601c412f8c8102ce03ec3fc8b1d06a6008429580b10fc512be160876a84f309e4414438b82aa0cda002c38b000912061c5858a866f1204152c6ef066e2024152846f0e6a20a42bd88770b4e287426083950ed61e5425784d385520b7a260c57b059a309c03e857b12c912be3fc82c5145d0a9639a8839054a20a2251c1f50e0d0cde237833710122d4c237849b0ed62c642378b47013e0b2c40d84ad0496119439b87f917ca167a24dc83903e21efa19bc46f066e202224bc40f169912360fb8838890307b43df4479986600a2238c37506da209a237c83708d70db4414441583e61e521f7c7bf03da20220cac1a1142503be61a860481bb10544968a1300660b4407780670be9003e5c9800f14ad02d610c8362813b14445148b87016a0fbc03981d3032a0a1c04e80dc815301cc05444658592099c256445d8836114210ec2af02da07ec10e445984be005222ac5db0c06189c16b84ed0aaa321a1d1c42f18890dee1cc837b08f10e2e1c5836d0d350e06130882a82af10ac105815685170c6464f40f1883203c410581a10701052e20f82c1029505462158379083204a40a88a230746082c145861887bf0f6c567417387be106c0b9843e88a7101c28685f287170e2c352444b834204ea21dc583040d10e6168800c88270aac166800c87f312bc21284130af210ea1c5c38b0d350fb620a8b56876b007c201438b96320da434940a9815203721c0c301177109e612f849e82c309e40b043658a8a0702181c313193e3054366837f07021454620828f060608b21b1c1b3050208040e58a3d006a00821aec297014218ac099435b84aa095c12886d286a70a6c51c8c568683104c2b940ef884e03bc2c6433d8572323a09fc021018e01cc09f4339856a2a8a006c00d0871003e006800e80af003402b4337801a0fe217dc00d0b91014e006805285ef00341b24163801a058a175c00d06b903be00680ee81bb003406e41d3801a074a149c00d06710a4600682f683a300340e8428f801a0baa129c00d052508e60068252845f0034148422d801a0a3a041c00d0105086e006823884330034116420d801a086a105c00d043102ee00680ba835f00340d741a1801a06820e3c00d045d062e006818a82a700340a94021801a00820cbc03b15cd06561f6858c801b06540068196832b065434741c18a7600a2006c1bf001906560f9800c82fb0324251417182e22fd20b3c187183505764198be10e7905660d6802f035100a60be89e902b22734197893b02ba27bc01489ad02ce071c4d0415d82fa27a401489ad092605644e684670a1612d4308860f12f617a458a89db150200042eb820a805305644e6802913de0d4c17d8194805305f44f4815d005212444ed833b13c612344f9817d13d215440e0402982fa27a42878159139a05f44f48adb02b227340148195832a26820aec93b066e05744d6817d13d206544d08199137a154c4fb820d071e262219bc9e302ba26b40cc89bd02fa155c4f4432d84022e3a0aec167134205744f781c7838e258a0aec167134200bc0ae817d13d2124c0ac89cd08ce0cb425a86110c1e17a42e18963033e26f4574897b132e003c54289890bca278a196c17d0a1627a2106c17d13d205644e6833d14f9075e22a84e881fb045407e417d841a24ea0acc93b02b227a40be819d135905f60ac89e903ae24ea0acc159072227dc0be855113c505f61c68159866e276c0be89e90a1e0ca40be89e9065a0e2c4fb8465066e276c24884b50c1e24ec0ac89a1066e0d044ed432d82fa24ec0ac89a1033e0cb44f44341832a2c544d64337927605641b189a0838327ec2fc89f682b325ec0be8989004a24ec0b389ad13d211a40ac85bb0b721854308834113de142c0e08337076a276a19bc9ef009612c41ad8337063a27cc260851b09a615944fd8acd0af90d062348481166e01144ed415982b22cb44b1432d8896278a106c19d135a075e0b381a3134105f652a893a82cf075c4e6893b02ce276c4bd835b13e62f4c4f48031066e011c0b2817d152a114c19989e283af25ec49d896300562cec4bd816713b616dc2e181d704170d6c4f941d792f624ec0b389db092e075c105847102fe0cb401d822913c618044cb41679276059c10683211399083652a820c82cf059c49d420d9276059c19489e882cf059c58b89e882cf25ec4b1802b162a16dc59d89cd068228c44f781a508de06f40e089bd004a) (ReplayFast.packedGroup 6 0x169c08383b08213284414c810502122f02151c28f05450b661b687bb06da000c0f4879083231024398406f80de101c171406f83221da420f86e900de10cc164860505d60b641d78a670fc22fac39842eb8c522e445a087e085c70b6420488330322127439842d98aee20ca129cc350e2103b607980ed04a505ce2af809906a2105c094808d062e0c640c5817285871c745f9877c854712dc28e429f84ba042a0e8c8330ed2107c0e84289820614220c6c4f3031908ee12c835c820b1024082404b856a012a03cc29d00f105f614b817c846f0adc238423580060fba0f5c33103d5029601280a484070adc270857283a3101c14d83d308b1072615f87ba831b13dc0c641c78d7a2fcc36441ad881210143854173834205ca0d4c41b0572295c608806b01d50656175818d8316144c21f417983ce088c36441518f061c9c1ca880481ef20c41518832816b32543d7402f835206b40178062813304a4416404f8366013a043c08700c212f45348728810f018425e8086811b158c604402386f20f7a001c00300462d8400180231686023204ac1c907810236011800309a6000c011808d19220aa417182cd01ed0236011897c810f09cc0d6404f831a02d42ae82948047000c01184bf004605540018a45059606cc154842f041e3244043857d009e157c11f8279046a08dc100822f09aa13fc14881c702f1021e27d8095010e29aa027c42f0006008c1078c910626055416581b30afa08fc1bc8429009e023404c83c50a4e29240a884d4812b0c4c21482cb03660aa427d8aad012a29ac26a81d107fa023414a80b50132054429384c0809f10a453581d909fe013c56b83c4816b080c0c780b482a302644b883c481d7157c07540f794ee006a075c4170b1d01be3748769194e1fda033c447149d012e55380748047324400182a900460b74166828908520c4c07584bd00ce317402582fb0a2601ba033c003062610a41548949124a05441af806700b20d440ca40eb9922000c154802305ba0b2416680eb04763174491804100c203dc00d423b956a012400d40eb99220c4c1ed80ea841714ac61441c986fe150a0d3c043008e2d7a0cdc429193e0efc18b853d02c5054618983f081db03b419640eb88520d841af8aed069e2df206dc1ad034e11f42cc402381b6008a033c42906be0d44628402386f2000c0a882d904ce09cc6488067053e249402c802307e5019e154842b04761634075819b0476248c03382f7006e31220cdc05f033e066c1058067039109b62a689aa82a3000c154826d04e6106458e8aa702a2284c09f83790006099c139828b00921294492429f94ee0fca025c04b008206b212aca270ace1cc4265873a847b0044115422d880e101437341d18802025400f417d853e0a74392407983f202843c74003800612ba01ac4170585008e56a80f7003201e44a44003885e05f401a80230006088c2c081d109f62d941b68371029a179c3b041d182fa0bfc01ac023000605545d9803501b70f6c6484035885e088c2c0837913ca00d41f98acf01d6036c29a852f0a420a3c0e88ba7060208b206dc9f90aa212f44f54035885e16041a489e48007008c2178c45085e05f411e815518aa008c2c388c70bb210bc2c384a707b60c7c1bc8209073e0c4c1f989dd061617c42cb8255020202f44c580030bce1da401a80da84ab141c56a80f7003201e44b2423d83da07dc3e3419187a61ba206dc1f7093e09543ab4035857a1d62011c0db19220f6c1bc83f302fa008c01a8191095d00d62708417056e15cc298852d0069064606d8c91004610bc0be858105fe13ec5b2402399220f6c1bc842906260eec1f980db063e29cc17880f303220c0c13a835b134a08f41b689b31526008c18085f105f226c201ac163062e0a3c21481d1006a0124037434987a2142a01ac2b709c213ec2808a3d06c200d45504303976609d41ad89be85ff0bfc2f381ed0e910bfe0f68710847b0c4c2148303041604460428b3281b710a41cf8379165208f41ee84a7063e0c4c56783f301b6039c46488c713ca277418585f10bd2044417f89f90a422b14250841708060d4402b80e506020d2217fc555137e044c49e4111863e118417f89cf0c6624f4088898a873b00c44ff423d86f210bc27484a707b60c4c4ee831f04522b3c1f9823d073a26ba185ca93061626bc24a897d095627d2286c933126a0c9449c417982f2072a285c80103da1ed2283c04912f913a613a835b189d13961608c6889b70ad4509435b89b60d6c27240f581ea03b401044e782da285a272c25f04b61b4226dc35b0dae09743e5433980ea0ce210dc2b50435005e29f853d002d128e0d984a289830d641e244a3856a301a0a5c627143a052a20ac29719050396072841480eb01cc03a447189c228f20bec4a3095e29c45a5842f02fa1014374825f07a611c40fb81ed04ea20c43dd84fb190105f65d282c1083e0f1c1e883d30dc61b54189829704b610a40be8b5e895f0db440244ad840208fa251c151091b0db43b44471856a106450989bf136a16142c0838f09c210fa0cdc2890d0e066a041c42b05a6288c2c680eb010511be0c3822f03b1105606d802082a3054415a83f98116086a0a8cb1d02a10a4e5d7828701c230bc14943ef81620cdc6368470842f0cdc058857707dd075e6088069052a085c59f843f088e))))) (q (q (q (ReplayFast.packedGroup 6 0x343018605143a16a418581bb0dd2300416141bb802a0be40dd86b486171b043588bf30d7d0c0e20484050d650bfe2e9860485e30e7c2a28aab0051025604a83bc83df08240aa817982f22d040f74289880e102435d41ef801a00d4129809d16961b1435e840907920b1c64480d10db1072660080d1143a180c62183eb08620a220bcc253006a072400682f1013a1b140f781790ded07be20383c91749072601a841d073e094c1d1800d03922d2c0f786b90de61bac04341c98dbe0dac36d41c58812310a01ac235038a0bfc01a8303039202c2181c03505fe071435b830b05f2003418186c686170bfc5a5873486070e5437641c5806a0bfc217830304de0b942be826f03890c0e1b682f885ff0db400a825305fe00d40018b8b0e62107c61685b30b522eb43c8403586da00d441442f9801a1b9201ac01505f200d411a8301885e01f42c0896485ff02743b442f997b6005217bc40708121bfa171c1010019094e01c87a0810f03bc276403985c60bdc17c8039171608d42038c4304a6181201cc09d05c60bdc17c82ff00720db43b940398e920c0418183c7017a09bc153896b0a522d6460e8399091200e404383068607107c5d5430197160db438542ff85c60bdc17c8b8b05fe0dd43bc42ff85fe0e541ba87b885ff0dd438742f9813a1d2417f82f70536107c16082f885ff0db43d542f9898e115217bc2e30f9200d462381e2816b0344144409d816a027417687af17e20bce2f181e28383113c62c41b78a8a07043e840b5816a0db43f04103925e25040818928816b0bb404e86dd016a07c440840b5816a0bcc11a840918861814157813104e205b461a881309c206dc55242f38dba2f6c39342f1801a1b82176c00d05cf0db437441e38a8a00a43d4853b0f7d06ee5f986c6835b20a429d87f6813b07b43d081ed013a1dec11a82e303c606b462186050b521c4405387ba813b07b43bd823503761c4404e82e3801a1b3a0ddc3c9055e2f74302860d0b2a14943e487a902da06ea16ec00d0da90a8e1b68730851b160443c42778e7a2eb43ce411f87ba047a12ac05101f108fe01489830a9a2612112c007018d08862718531087d08062708417043e080c2988200843f105c29682028403058c1478c8a839315dc17940ad840202b42de41c5855a313416e41778a8a11e43fd40b984be0712055c0ab0172008204bc177004101d60d982cb047e295c5de8b93012e11bc03a419183221bc41f086f103220bc40e486e10dd229cc3628b6709f61bdc20583fb0daa0a6c0d98c8109ce1b6426484cd18bd07260e486ce83231bc437a86e9163206420e4c1ed0dc1058615b816083230d9c371416189c605c20a3c1b3059e12b209acb1d03422da401040f7849e033e1128b4c814714ec222406f819e03343a9405d880e20f2006c36d001a201403781f71061003600a836d001a1fdc1b28828801b0b2400a836d001a028c3b4805d05b21cc202ec36d002a01bc00680a30ed204ac156855f059220a420483ff0c0a16a45a6805d0fc1028e41480a308ca1cc2051c40907fe11d430282770b522d3409a82f90fc10036164801506da20a40378833080e088430285a90c5203dc3c882a901461da4006873104aa1ffc5a68529013e0bb43f040a3880e0f2c066814680bb09840fd86a3014614cc262821f00ba29e2037c36d032201bc2038833002a20a41e583eb07d207241518805051a1fdc067853b075617ec2ca85d502c10a361b6819100de101c41981c90546201417b82e283930db40c8806f080e20cc00a882907960fac3b480cd051207243fb4289858a14ec17341c9905202243f082bb05122012037c01506da20a40c882210c06183450e85890b2a0a344028bd70ed201bc3f081610fee07cc0f687910e5a1eea037c505039201bc02782e383e61e42146c28d032215dc1b680151052088420e82a305fe1da2151c5770d410a360c8836d002a20a4419845316961f820c8c36d032200541b6828d0e6220a411086050b52325a146c36d03220db414682a305c60a8c40287310442181c2d186050c5216a41e588330ffe289c04f852905da1fdc067825702190b8e35b88048547088430285a90e622d343f0428d802a11aa085c259021508960508b3083bb13ec0ee41898312202a0c5c2ad082e15c42b784dd09ae14b4151818a809f0b4415a812b0366013a110c41d08bd058615e816118bd06ee0fd86290b5208920dcc1b905c5065619e8185057224fc0ef82eb037606520edc28d05060882044c1fb04c62d72027c04f04f2137c10c820d1841013e0d982d1056a04a451e81cb097201cc027829503b602241b142f7856a10e216cc55f08362ef41c88b92851315dc24e41d186ca1d620d4c0cf019a1d62082c28716b500561b680150dd101be15e87f6802b0bdc0378003002a04a41b681a903a10056082836d002a000c0f98704802b0db408282d9002a05543b4410580de000c1b682d90efe1c7c2048ba10b5218140aa83010eb5005614c8409083e0b040828433002a0a246444301883e11020e8c8050ed20b040e8406f80de0db4418800306da07d43c842f9813e14cc176406f85b20be41b6806e85ff180c50e860b099e1fda17ccb0f19210bde0aa82d885e31b840f986c885d713e45ff42e3859e2a42084c1f30e11041e013804e820b0a6408481051782) (ReplayFast.packedGroup 6 0xd45ee86050b520a74036809701c6057201cc035012e1c7401c873c813b02d404e80d10175038e11a80ef17b9034606880d981b208d452d8c5b0d91034600a829d08121bdc18a80a10162048c4f8877081770274054c0970175027604e80b501c6041c06c8235016202a45d985e701a1036618a80d8820f02d4071803517ba18142d48035012e05f4229815c81c7025c39e8727025a042205ac2ed016a102401a8bdd0c0a16a409b40b5812e02d405dc2e30d7902d604b806d006a02ec301860d016a28742ca871d082a3004393838b0e0102ee01a841d012e02ec21940b5816a01b404b801503ee1cec061c1611902087c10640b5802a01b404b84c30e4d02a604b87270f062eac00a8155173d027600a84c300d9025e171812f05cd021e26484e6810b06cc1678279041a06cc167827914a6063c08382190395015e12e8736806b08d4036401585c6015c1cf8015006a0bcc3674057802a00d411a80b50d9d0056171808505ce02ec01a85e3006a01b411a8015013a151462180290c0a015c2d4829d17c206b2042c085006a027400a84530549021601a81ed085a021c16689e105b2163404286f703a604e4036408790261b84054806c806b00d40438748806b00d404380d0806b025c06180870e02021c03682350aca0f242298034812f01b404380970ee207b4636875e8187021c06180d185c61b12061c087171607b43af408785da021c0368235018601b411a808707ee2874301836d0b6a20ca061c25308a61f22043c097010e030c068823501c60512068c14518da01b406841458e22179c3d740e38aee109a061c0c300da0bb2061c087012e08d463683f7143a180c0f681c50e4d021e07182ed00da2e2c11a80c304a61eec3d78405010d038e1fb8a1d0bb60db404b82ed00da2e2c11187e109ca2012055c0990549025e04b87bb06d61f1a04bc36d03e220c2044c2af04ca022405581fb1642038c04b413d8fbe029c38a412f94e201b200ac015000601b2096c453046904760d8827c81db09e40d740e78a761fb206cc4530ded034617186e907921af408e86c8810f0a5c06c40358ea2021c20e8034810f021c3b840ab84ca02aa062c2d101d9030e16080d0817f0ab409740bd825a051a051c2530f3d00d6104803480db02fc05e841f018604f40368bad17560db42d38a1d079202c400d80c901ce052416287f680db01b406180c5014504f60368b8b054503162bb818a818702f420f802701860dc45d68bab0b5e0db4318813d104628ec062413d86e2030c05e806d094e2eb42d38a1d07ee0db4156857708ee1ec2061c06d1716053205ec13d018601b45c580b505ee02f40a285f30c5e164c5d64145827a02d43b840c380da2e2c05a8027018504f603684d1027902f605a80bd00d904f605a876f016a0dac3b44123883e0bfc219411d883e10145d4406d86da01b4402410588fe14da070c4c70bb5036620e83c905b5034616387ae815b036405640c587a21f62061c6f90e7e1d2c1ca874e817710242028730816b02d405d8b8b17e201f410b8964817702d419b80b787ba0de4070828b1762021405d811d00b60a4a05ac0b5142a2e6409e8281185e0a1413f80b70832009c11c803719220f945cb837b069902d605f82a3083a1262051c37506da20c201cc3c90071015e29d871c807309440514027816a03141048027013a030c02b82f7006a00e462186050b52079c06885ed0eb503461048027013a015c3808209001a09bc1538027006a0274061805705ee310c3028a41020a1dc2062c209004e027402b874481870824013809d00ae00346238035073e074202bc209004e00d41e48056816b2f6c0064057801a2f6c0618409080e1cf41048027006a015c1e480c280af08240068bdb016a311c0138039006a0e7c204805703ce072438140c38412009c01c82c7178502d6006842f0d6e09bc5f182870785009e01381f30169009e013800d02aa2e143af40bd97161c0205ac02702f1015e38c81c90e41009e062800d017a015c01380c3054a02d46218407080a0f2406887f4816b02d4160841f098e180a05ac05701860a9400680bd004e2e2c0628123028a0fac20387eb037202d20a2cc430549048e02b80c3054a003405e80271716180c50e8c010fd9030e02b80c3001a02f4013841902460f741bc8ba3159600dc558839705d61484567406d83e602fa02bc0c50e5e031402b80b1028a310a02bc0c50602003409182a704e2314c2d8805700d9051605f86050c5216a40628277028a2eb439840bf86da1e42013c2b104e202fc0138b208247003409184a6818b14cc00680bd04e203145f18c1d03b60a1c0ff81fd02ea0a4411781e0817f09c415881fb1832022407180bf0041015e02b8c9083730f24152405780ae01f4611417982aa1d12068c2c501a202d41f58c88825f15dc62940ab83f6038c0558089825e06e2006c20902f20224217800d0702315410785d8801b022411a800d05e10226044800d079200543774089802a07bc5fb800d0376022411684330c0a18a41618261169600341444089837602240e341bb83de2d2c0dd41c7802a07bc5fb800d060610cc30285a9038e1ba2144c289174a1b82130c22d04c207ec153841f0866181431486f70d9215a45ad8529156e1af2161c6c10d86051435f41bb801a0c0c00a8bf70866)) (q (ReplayFast.packedGroup 6 0x73c0e681b502de039410a8948800b03dc1cf827304e2285403e80bb09f6059c491811b0226045c02d8061034a067c0cc895b129a252c4ae8955000a035202bc057026e05145bd804512ae011450a80650106004455a896e8107140411b816f154225ba032c07d12ad015e09b803d00ca036402b81fd008a127c09c4065826e005402bc2ad1485008e09b8057004605140548091002a07b406f80650376020c0eb40df80aa06e40a6808381061402032c0df02ca01940e3814b010705bc04180f681bf0af4280823b0295019614e8064812302ec00a81f3012102a605480cb812e07cc00a40a98836080c29480a9036e06ec0fd8b9300aa027c0dc824d146a1412054c03b01ed015e0a280f3026e051435b814518da015c01180a908260362054c145186202a202bc023055a0494098807d00ae05d40dc81bb038a0a842f78b4910ce169c08e81e680af051406581d1039617bc2d585a30142037c20b85310a5a15c40d7828f00ae06245b2812281bf0ab45bc40cb812e01b415082ad03f2093c05081330b56173c63740a982ea07a40f34023828a008c09b8c3101be032c05440df81520b1409380550b6616a409c800d00da17bc06c845d03d2025a011c02300aa01140808c6a8047040c054804501ee005402a806d052e032c16282d70bb6177c02a85890b4601b406f83d50a72008c05e4103828a03ce2bb813681e3061413382cf05ca2dbc14182ad16d615f2075c0550bde05f2062c1a9155502de0c08191128501be0b4806f0fe102762238442811f0704579408b826e15ec4214067802a0afc006403b80f204ac01d80eb02e60d44033808b011e03040ab8b9d031a0d82047c079172600ea045c07900760ae41fc4067825600ec075835100f2115c0ff403b80f210641bc80b70006104c02a808f01e20d4401d831906aa068458580f304ea053c2c0810304fe08ac0a0403b80f2104c1bc8419013a023c07883510256023405b8055085603cc1e2858100762c2c29e853f01160d5c0a981a10a3203141828a648077160401d827500ce281c5628a0b02220ca41908941141229545024111825e14ac0a340f380f2104c02a80b701e609d401d8a9681e310ac09583b4811f10ac189801b022203c203ccbb301b202dc001816b037a023c24b85ab0b9e14ac03c41bd816e000c047816b14b6074a047c08f0271053605181ed02f904b60c581ed0299023e09681bd011e00340dfc1f1028906f6096842b13c20172096c055025a01b20b5c05500d904b60de80d9037e2ecc09b815502d5048e09181e9025905ae03e829d17c2169c0928c71039205240b58867023906fe0de801518da04da0dec0b7000605545d981ef01b2096424f419784c6116a0c8c1810652251a0c0c333064e25120b4c06f01961d920adc54501a600a20a1c4850681039e14c8c1e81a7039c404409182aa05d2032c0a118ee07e40508210807700ec0bc4045802a015412d806c8077097c00a40258b02147a002c337000a00944cd803b0aa2267a01dc485008a2d7c4ce8423065602f2012c331007500160498025014a001201dc5e514ba076a002c03b03d600140c889ca800b124c01d815b02d216dc2e1859b000a0604069806503aa050c0488ab90c5905a601d81eb08d2124c0ad8169037a06fc0cb85ff0bfa12042e1859b00ca0604069802100ee07544a4814318b9065e0ed832b032e271c1d289ce832f2b0c242804513aa15b44ee4191832216dc0de89ed146225820c8c4930076056c2e1859b000a0604069806503aa25e40a1809081ab00a40c8826d005200ec11881970b8e089c06a823e8323260c4d48093007608c42ce81968007000c0c841ff8006081a0fec00318f507ee0018c1283df000c60541e780061d1a0f0c0030f85076e00183d683af000c3d341d380061c6a0e8c0030f9d072e00187f28393000c3f441c780061bf20e2c0030ecd06ee00187548373000c3a641b780061d720d8c0031019062e001880282fb000c3ea417980061bc20bbc0030f3105d6001874282d7000c3c0416180061c8a0aec0030e25053600187b68297000c386414980061eb20a3c00310390516001883e8273000c417413780062102097c0030fb504b600187b28247000c3c3410980ce294204ac09509ee3052083c047063903de001817681df000c3b640e386aa05aa070c3a10a9200a206cc0030e71034616080e10b2102f6001881e8177000c3bb40b580061f02044c00301110276001843a807b0fb45c5809c807300f42be8039172502a600187fa813b005453881f3012f000c3cd40898916081a043c0030fd208cc3ae406d80061f9202ac00300a9017600183448073295c15c841b0252075a01ac1e90efd009e0018c3c802b000c407400d8f8a000e00a81550006003401a8039004e30d4302809d17b9009e01c8003001a005401381b3170a025c38087270296021c02e4039891a00e4001800d002a2e142f384ae8073000c0068035004e025c00a873d0e0200e40e4871c8073157c05e80888007000c01c82dc800700e4054803500da000c1548b25036d02a601c80a9016a0f4c36a40b5813a02a601c82dd015200e401a8bdd0c0a16a43eb80a70fc102a604b871700730bb401c809d879200d201cc0b5013a00e405480d90812005437b87fd01ee329c06483ad0ee102a605480398072) (ReplayFast.packedGroup 6 0x255a013c06100aa0054022817900f2260400984ef131e11b400d8039066d00560308055008a00342818015000a09d42b2803b004d003600681ff0b0a15f41568b6e801b07fc2c2857d001a015a01cc0cd01dd008612e825703a100360068075004100362bc857708260034155802100aa31745c98a71191a04fc01c846501ed00e6020804d001e2e4c2af839f08520de400d801701ce04240464021801a106c01f400d8af215dc209800d037e00e2006c04f09c615e42bb81450abe07c4094800d00e229ac07281d90042081414840218946061c010404f8af215dc02d403d85722a9c52b841b1822283403585650a0600142af803d0046026407c40238046295c20d82b902520cf460880bb00d2075427d82cf00ce02e40f2402394ae2e4c20d82b90abe013c1018aa90a620e3c29683890096005c0b1819b0636038458283430045013e20d8585011100560278097002a104c06c85e30006022c0a2801501e207c4006404f83d20054078800c802b032c00a809301520154036805d009e036452d80c3026d02a60328002811b02341c680b680f301e406c403581aa00d2053c113022e20c2051c04715c5028649981111271023e19a838d01520c72042c085138a03ac4e94085822203d44e04079814205aa039c10b0219019e033800d00e615942818195000901ce2248039801a019c01c82b916dd00e65bb82cb00aa00e2033c43f0572106c02a855f0aca04a453880670a0611440028a5700e6000c03c80a303ce052415d801680f31404243808480cf1124006843f057204a427e855f05960394291817105222fbc0a9406580c22e2c02b807900c20b245208065030600741348067010e036462d806c80f30184033809680cb0184033805b80b60512030c07900ca00f4030809f011e015c0a4803d02c206dc135811f066e2fe42d985a9014e062a047c0650125018603c806100ca02ec05a8055029a023c049c1ed0019023e281803d02c2082c0d88005056e1384090826b008a035c4b7406580ba00f402b8045007a0184056812104d62a5c03281b305ea0adc27082fa80c30f941ee8060810f05dc0f481e1017e04da030c3e300c2021c13480f6810f023c030803d07c6019c03c80f7164a0b241408241048604540c28086811f0f8c07b8061164a0a0c14082e5011e061455e849b022a036a047c06107c601e459282ad00aa023c656803d00ce021c08a8aeb033a024c4f380f513b1024e156805500da14ac09b406187c60182043c92314322492030c05d00f2015401e80930a060114498826b000a0f7419b8061081e021c0fd8bec810f021c0be40a581ea24e2049c3e307ba011408d8119130204544c7809307c6040419b80a500520e9c079861f048a03da052c247136603d44db81a31332029458289ba81e70f8c08d8045136501e61a9807881a715140f1802903da034a05ac0b5028a07c40a4407981e6019c538810300f20cda081c39f0bc603da079c155012e07a4006400185fa000408e40ed8922119c2f885d10bd2184c092836f0245008e01189d313be03b44e2402381e6040c01189c081e7274407989c2824b0c7c25a4123863e0ba208ec31f0619008e1988022822f0da4011411386e6008a088c32f0045042e1e6802282070cac01140f58652008a079c325004503b6191802281d70c8401140a7814e03aa03ac12900e9004e009822481cf01245ca40e181c20aca072c1b305520b2c14a40df835609d206ec0e3063903560f98c92817b00c405e40d1804613c449940bd93fe050c183408b8a060b240b58c270c36296c0454027804e0a3205bc34b016e008a05cc18f01d902361a3850d0045005e1108b1d083204a415280ab06f205cc046842906a203d41e280170269024663f8b4e81070f8c0014023817a2b34011408184c60872011c0d10dc602e439580231002097c040882314b61f7420781f30f1a05b41578083013e065c0488bec810711cc0f684c917ea1ed2040c81b01a21b8c05c872b0046200406a80dd01021f7406a80bd01ce1d8c1e785ab0b46042c0af80c905de1fba040c081010602f206ec40d102d035605e80a10fba0204041c57503ee2082011c0b90e56206c06886e3079e02f404187dd01420a7412e80230ec6033463c829f09b209ec2d088230b9a084c1c9402381a21b8c04187dd04ba02e439580a110360f3c05e84bb1962008c41140839682020a068c0d1017a02e4395808305c2208c64e878d072a205a068c0bd01a2208c06a8b75104103560fb880081a3200405e881b01721cac0418b510ec60b0452380d10fba092c10e80de8173020c05c8465100102e640d80b91046035405e81c30ec6037415a80df83e61e3205cc81b017a0ae406e8763007a02e437140d5807a1b8a05ccaaf0171034614d84a908421b8c01e80d10e5502a6188830681230af43f740838a8a00a440d853b0fdd01f62a388f280cf2e2c64e805680c305740e98233038d015e06c805500da01840028057147501861b7813880b707d404b40578c5e164c43b81388047032426c40118452140c0ea831f097a06144ae8955092605fc2e1860f08c629344a9817b12b100160118179026e008c0a28057142a03dc002805b002231fc03084e1056e13ec28081b303260bec0ef406184e62854125812d00ce00540f6849f0295016e27082b7041e))) (q (q (ReplayFast.packedGroup 5 0x144c00c8517001e004c04280050012187c31681df03c6249430f8107008e00bc1fa844f15de098c082839a800b007c0078013014e145c1078049010a038c05385170092003c042804d003e004c0108017041e010400c821706b20c741db8385089a00a453d8101000a01144e24005822224e44ca8c37000a0312020c0850b1a010416982d101a5010657a831700810126518839d124501162a589ca8083013406e400f8036003a01fc1cd06fa13d43c84011803a0042000c08f000100f60418000807702f4000403989760002019c625000100b65ba800080572e040004027957e0002012cacd0001008e2758000804310d4000401d884a000200dc411000100662ba8000802f15ec0004015887a0002009c437000100462418000801f29fc000400d81fe0002004c3d90001001627d849a80030194002817902d60364006800100120074045826714b6021a004c057000b00045c5800108ca001400080f71952283420c8b0d1952104c0298a75124a006c3cb400582f22d2c004802101ee01b41bc800d000203dc2148ca9163a012c18c8005012a069c0248924800b000420c8b0d013e003407b83190852140c00283c7071a0f6c08780850b4a12cc310800f0a7214ac2ac400f81ce0f1454289248013119400040078012001c00a4001801e0044009800100120056015844a8003004400a800d0002080401e4001801a01840088055000209d400780170026069401280190a2625f410d80ba80330034000800f034a160428e401783ba13ec55382830935004e009800f00c205e402c804110320f9c4b94013801e00441cf80130b02315404c8351002e01044be4017889600ac025807a8027018402a800104ea004400a800d0abe005c01e4001801e0044022807d00260164000839f01560d4454b81a117250006007801300b200040088061002a05e40228337019a263c55d8b93152d004e08b81388003000400a811703890006007806102f201140068503097a26dc0098337079e26d419d833f136626c424880ed08ce049452c80008027003425e801100aa01141ed830f091e006c1dc834301662b0a007c06100aa0114492893104ea003c2c0893c801f004400a800d001e008a008c011124a00440308055005a00340bc801500f2009c01980c7003209d462e84fb190201fa008c06100aa00b40068179002a01e40138033018e0064009827515c600e462e84fb190201dc008403980c205e403c8055005a00cc04889488067252c5508968805b01840bc8079005a00cc02f8926806701840bc802d000e01e4493822b129500b601680331245009e030817900f201144c080270066) (ReplayFast.packedGroup 4 0x307c005800f000a04c4000811700421da430e82d10d0d000600e801f0002004a010c0a1008e092200bc01d004600942a28029022e06b2006c01d002e0082003c03501aa1eaa002c011061201140018005054a0cdc10b80b1047a0ab401c803b05be03ec020811700dd001600d8007000a0032003c309005e01140038085002208f401e4007805e01140158011000e32bc01f402f8612011452a801100620c1c04e8029074e018c021802e808b0114052847b15c2248a022c0eb126500fe1848ca1010900f60d1803e806f0074011402f932203d44ca40218036005200cc01b025204ec26d8403006e28da009c3830036212449a8359129200dc1c1801b1612100a000c04700622c44000400b814e001628b800500920212002c011041e00140078013003e0ecc028801913fe0e0c00583590c4500660078013000a014400c8c2b089a00441d980450962145c00b8021042e00f4017404589b602bc19c402f81fa037c017403d985612c422683090992083c06483c7003e00f416880e9144608e41ac8377070e000c0ac8197049601cc2cf85a10bee18a41d483e9008a1c9c41e873c808b16a40678c35027a1f5a01ec3b3185612c4226805115b2153c12a8abb150a026c1cd81ab020900160078005007901064a780eb12a100160808049014e)) (q (ReplayFast.packedGroup 2 0x5400881290006001c06083870016021449a8515195e0d82005c01f00220d640518924800f004426d813b141a1e5c068861d0141000e00e8383071a0062000c01d00460094019800502620b5400880030016097c00089351366045c11e81a5033e2bfc0e680068003007400b8033053200b405880110006) (q (ReplayFast.packedGroup 1 0x1c9c006802d0002204c000800d000a296c3eb808102a1001600e80270012056a000c01d0046000c00081170e61000e00e8023004e0024002801f0036) (ReplayFast.packedGroup 0 0x6e029c0018001001a00443708001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16862 : (runProg 6 (evenMask 217) (s16862,get4 s16862 0) p16862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h40 h60 h63 h64 h80 h84 h88 h102 h103 h104 h106 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u7 := (R u40 (R u24 (R u8 Z363 8) 24) 40)
  have u6 := (R u40 (R u24 (R u8 Z369 8) 24) 40)
  have u4 := (R u40 (R u24 (R u8 Z372 8) 24) 40)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s16862 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5716 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1292 93),Z7586,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2325 109),Z3756⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z6148 u7 7),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,(R u93 Z1485 93),(R u113 Z2554 113),Z4498⟩,⟨⟨Z565,Z6576,Z565,Z565⟩,(R u106 Z1753 106),(R Z2835 u127 127),(R (R Z5072 u63 63) u127 127)⟩,⟨⟨(R Z959 u20 20),(R (R Z7191 u16 16) u80 80),(R Z959 u20 20),(R Z959 u20 20)⟩,(R u109 Z2122 109),(R (R Z3313 u124 124) u127 127),Z5459⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5785 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1356,(R u45 Z2395 45),Z3864⟩,⟨⟨Z471,Z6276,Z471,Z471⟩,(R u29 Z1508 29),(R u113 Z2603 113),Z4704⟩,⟨⟨(R Z616 u80 80),(R Z6712 u64 64),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u40 Z1819 40),(R u113 Z2921 113),Z5142⟩,⟨⟨(R u84 Z1030 84),(R (R Z7409 u16 16) u80 80),(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z2197,Z3433,(R (R Z5520 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5868 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1408,(R (R Z2487 u80 80) u104 104),Z4130⟩,⟨⟨(R u106 Z503 106),(R (R Z6336 u16 16) u80 80),(R u106 Z503 106),(R u106 Z503 106)⟩,(R u29 Z1556 29),(R u49 Z2682 49),(R Z4928 u102 102)⟩,⟨⟨Z722,(R (R Z6838 u4 4) u64 64),Z722,Z722⟩,Z1860,(R (R Z3046 u124 124) u127 127),Z5211⟩,⟨⟨(R u24 Z1108 24),(R (R Z7444 u16 16) u80 80),(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2239,Z3496,Z5577⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z6024 u4 4),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1440,Z2522,Z4314⟩,⟨⟨Z545,Z6440,Z545,Z545⟩,(R Z1655 u80 80),Z2775,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z6943 u6 6) u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R u103 Z2026 103) u104 104),(R u109 (R u93 Z3150 93) 109),(R Z5268 u102 102)⟩,⟨⟨(R Z1198 u88 88),(R (R Z7471 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u106 Z2279 106),Z3618,(R (R (R Z5624 u63 63) u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5742 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1307,(R Z7722 u64 64),Z1307,Z1307⟩,(R u45 Z2333 45),Z3762⟩,⟨⟨Z343,Z6184,Z343,Z343⟩,(R u93 Z1490 93),(R u113 Z2558 113),Z4536⟩,⟨⟨Z581,Z6592,Z581,Z581⟩,Z1765,(R u40 Z2852 40),(R (R Z5101 u63 63) u127 127)⟩,⟨⟨(R u84 Z969 84),(R (R Z7200 u16 16) u80 80),(R u84 Z969 84),(R u84 Z969 84)⟩,(R u106 Z2172 106),Z3317,Z5469⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5806 u63 63) u102 102) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1360,(R u109 (R u103 Z2419 103) 109),Z3874⟩,⟨⟨Z486,(R (R Z6294 u16 16) u80 80),Z486,Z486⟩,(R u93 Z1528 93),(R u113 Z2613 113),Z4714⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6763 u4 4) u64 64),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u40 Z1824 40),Z2946,(R Z5148 u102 102)⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z7416 u16 16) u80 80),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,Z2211,Z3452,(R (R Z5531 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5970 u4 4) u16 16) u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1412,(R u113 Z2509 113),(R Z4156 u102 102)⟩,⟨⟨Z512,(R (R (R Z6348 u16 16) u64 64) u80 80),Z512,Z512⟩,(R u93 Z1580 93),Z2734,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R Z747 u16 16),(R (R (R (R Z6886 u6 6) u7 7) u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1868,(R Z3051 u127 127),(R (R Z5234 u63 63) u127 127)⟩,⟨⟨(R Z1142 u88 88),(R (R Z7449 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u60 Z2248 60),Z3505,(R (R Z5586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z6044 u6 6) u16 16) u80 80),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1445,(R u49 Z2526 49),Z4354⟩,⟨⟨Z550,Z6508,Z550,Z550⟩,(R u49 (R u1 Z1669 1) 49),(R Z2783 u102 102),(R (R (R Z5028 u63 63) u102 102) u127 127)⟩,⟨⟨(R Z906 u20 20),(R (R (R Z7038 u7 7) u16 16) u80 80),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u40 (R u8 Z2043 8) 40),(R Z3181 u64 64),(R (R (R Z5284 u63 63) u102 102) u127 127)⟩,⟨⟨(R u24 (R u8 Z1204 8) 24),(R (R Z7477 u16 16) u80 80),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,(R u45 Z2297 45),Z3633,Z5658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5749 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1328,(R u109 (R u106 Z2356 106) 109),Z3794⟩,⟨⟨(R Z347 u72 72),(R (R Z6234 u16 16) u80 80),(R Z347 u72 72),(R Z347 u72 72)⟩,(R u93 Z1497 93),(R u49 Z2578 49),Z4584⟩,⟨⟨Z593,Z6648,Z593,Z593⟩,(R Z1791 u39 39),Z2867,(R (R Z5114 u63 63) u127 127)⟩,⟨⟨Z988,(R (R Z7298 u16 16) u80 80),Z988,Z988⟩,(R u106 Z2182 106),Z3333,(R (R (R Z5480 u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5813 u63 63) u102 102) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1380,(R u40 Z2446 40),Z3879⟩,⟨⟨(R u106 Z495 106),(R (R Z6310 u16 16) u80 80),(R u106 Z495 106),(R u106 Z495 106)⟩,(R u93 Z1532 93),(R u113 Z2617 113),Z4904⟩,⟨⟨Z671,(R (R (R Z6782 u4 4) u16 16) u80 80),Z671,Z671⟩,Z1832,(R u106 Z2989 106),(R (R (R Z5164 u63 63) u102 102) u127 127)⟩,⟨⟨(R u29 Z1044 29),(R (R Z7434 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2223,Z3460,(R Z5542 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5988 u4 4),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u60 Z1417 60),(R u113 Z2513 113),(R (R Z4186 u63 63) u127 127)⟩,⟨⟨Z531,Z6392,Z531,Z531⟩,(R u93 Z1591 93),Z2754,Z4979⟩,⟨⟨(R Z772 u80 80),(R Z6923 u6 6),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u109 (R u103 Z1912 103) 109),(R u60 Z3066 60),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨Z1146,(R (R Z7454 u16 16) u80 80),Z1146,Z1146⟩,(R u60 Z2259 60),Z3572,(R (R Z5597 u63 63) u127 127)⟩⟩,⟨⟨⟨Z244,(R Z6088 u6 6),Z244,Z244⟩,(R u84 Z1453 84),(R u49 Z2530 49),Z4378⟩,⟨⟨Z556,Z6528,Z556,Z556⟩,(R u113 (R u65 Z1704 65) 113),(R Z2810 u39 39),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u84 Z922 84),(R (R (R Z7073 u7 7) u16 16) u80 80),(R u84 Z922 84),(R u84 Z922 84)⟩,(R u40 (R u8 Z2048 8) 40),Z3208,(R (R Z5312 u63 63) u127 127)⟩,⟨⟨(R u24 (R u8 Z1211 8) 24),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,(R u109 Z2315 109),Z3644,(R Z5674 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5774,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1348,(R u109 (R u106 Z2362 106) 109),Z3825⟩,⟨⟨(R u65 Z446 65),Z6256,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u29 Z1503 29),(R u49 Z2589 49),(R (R (R Z4618 u63 63) u102 102) u127 127)⟩,⟨⟨Z606,Z6680,Z606,Z606⟩,(R u103 Z1809 103),(R Z2887 u104 104),Z5127⟩,⟨⟨(R u84 Z1023 84),(R (R Z7400 u16 16) u80 80),(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R u106 Z2186 106),Z3417,Z5501⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5859 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1395,(R (R Z2483 u80 80) u104 104),Z4070⟩,⟨⟨Z499,(R (R Z6324 u16 16) u80 80),Z499,Z499⟩,(R u93 Z1536 93),(R u84 Z2661 84),Z4917⟩,⟨⟨(R Z718 u80 80),(R (R (R Z6787 u4 4) u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1852,Z2999,(R (R Z5186 u63 63) u127 127)⟩,⟨⟨(R u93 Z1082 93),(R (R Z7440 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2235,Z3489,(R Z5555 u102 102)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z6008 u4 4),(R u84 Z177 84),(R u84 Z177 84)⟩,Z1425,(R u113 Z2517 113),(R Z4218 u102 102)⟩,⟨⟨Z541,Z6416,Z541,Z541⟩,Z1639,Z2764,(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z6936 u6 6) u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u103 Z2021 103),(R (R u60 Z3073 60) u64 64),(R (R Z5257 u63 63) u127 127)⟩,⟨⟨Z1193,(R (R Z7458 u16 16) u80 80),Z1193,Z1193⟩,(R u106 Z2269 106),Z3613,(R Z5608 u102 102)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z6112 u7 7) u16 16) u80 80),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,(R u29 Z1469 29),(R u113 Z2550 113),(R (R Z4418 u63 63) u127 127)⟩,⟨⟨Z560,Z6556,Z560,Z560⟩,(R Z1734 u42 42),Z2820,Z5060⟩,⟨⟨Z928,(R (R (R Z7079 u7 7) u16 16) u80 80),Z928,Z928⟩,(R u109 (R u106 Z2110 106) 109),Z3306,Z5427⟩,⟨⟨(R u29 Z1255 29),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2320 109),Z3719,(R (R Z5697 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5720 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1293 93),Z7616,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2328 109),Z3758⟩,⟨⟨Z340,(R Z6152 u7 7),Z340,Z340⟩,(R u93 Z1486 93),(R u113 Z2555 113),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z568,Z6580,Z568,Z568⟩,Z1754,Z2840,Z5090⟩,⟨⟨(R Z960 u20 20),(R (R Z7195 u16 16) u80 80),(R Z960 u20 20),(R Z960 u20 20)⟩,(R u106 Z2164 106),(R Z3314 u127 127),(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R Z5788 u63 63) u127 127),Z35,Z35⟩,Z1357,(R u109 Z2409 109),Z3866⟩,⟨⟨(R Z482 u42 42),Z6280,(R Z482 u42 42),(R Z482 u42 42)⟩,(R u29 Z1509 29),(R u113 Z2604 113),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R Z617 u80 80),(R (R (R (R Z6716 u4 4) u6 6) u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1820,(R u113 Z2928 113),Z5143⟩,⟨⟨(R u84 Z1031 84),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2198,Z3434,Z5522⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5871 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1409,(R u113 Z2506 113),Z4134⟩,⟨⟨(R u106 Z504 106),(R (R Z6340 u16 16) u80 80),(R u106 Z504 106),(R u106 Z504 106)⟩,(R u29 Z1564 29),(R u113 Z2708 113),Z4935⟩,⟨⟨Z724,(R Z6849 u4 4),Z724,Z724⟩,(R Z1865 u104 104),(R (R Z3047 u124 124) u127 127),Z5217⟩,⟨⟨Z1128,(R (R Z7446 u16 16) u80 80),Z1128,Z1128⟩,Z2240,Z3498,Z5579⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z6028 u4 4) u64 64),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u84 Z1441 84),(R u49 Z2523 49),Z4318⟩,⟨⟨Z546,Z6444,Z546,Z546⟩,(R (R Z1656 u80 80) u88 88),Z2778,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z6944 u6 6) u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R u103 Z2027 103) u104 104),(R u109 (R u93 Z3151 93) 109),(R (R Z5276 u63 63) u127 127)⟩,⟨⟨(R Z1199 u88 88),(R (R Z7472 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u106 Z2281 106),Z3619,(R (R Z5642 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5743,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1321,(R Z7731 u64 64),Z1321,Z1321⟩,(R u45 Z2337 45),Z3763⟩,⟨⟨(R u103 Z344 103),Z6196,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u93 Z1492 93),Z2575,Z4538⟩,⟨⟨(R Z588 u16 16),Z6596,(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1786 u39 39),(R u24 Z2853 24),(R Z5106 u102 102)⟩,⟨⟨(R u84 Z970 84),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u84 Z970 84),(R u84 Z970 84)⟩,(R u106 Z2176 106),Z3319,Z5471⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5807 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1368,(R u109 Z2421 109),Z3875⟩,⟨⟨Z488,(R (R Z6296 u16 16) u80 80),Z488,Z488⟩,(R u93 Z1529 93),(R u113 Z2614 113),(R (R Z4718 u63 63) u127 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6766 u4 4),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1826,(R u60 Z2959 60),(R (R Z5156 u63 63) u127 127)⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z7417 u16 16) u80 80),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,Z2212,Z3454,(R Z5533 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5972 u4 4) u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1413,(R u113 Z2510 113),Z4174⟩,⟨⟨Z518,Z6352,Z518,Z518⟩,(R u93 Z1581 93),Z2748,Z4967⟩,⟨⟨(R (R Z748 u7 7) u16 16),(R (R (R Z6902 u6 6) u16 16) u80 80),(R (R Z748 u7 7) u16 16),(R (R Z748 u7 7) u16 16)⟩,(R Z1869 u104 104),(R u60 Z3054 60),(R Z5238 u102 102)⟩,⟨⟨(R Z1143 u88 88),(R (R Z7450 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2249,Z3506,Z5587⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6048 u6 6),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u84 Z1447 84),(R u49 Z2527 49),Z4362⟩,⟨⟨Z551,Z6512,Z551,Z551⟩,(R u49 (R u1 Z1675 1) 49),(R Z2784 u102 102),Z5043⟩,⟨⟨(R Z907 u20 20),(R (R (R Z7053 u7 7) u16 16) u80 80),(R Z907 u20 20),(R Z907 u20 20)⟩,(R u40 Z2044 40),(R Z3182 u64 64),(R (R Z5302 u63 63) u127 127)⟩,⟨⟨(R u24 Z1205 24),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R u45 Z2298 45),Z3639,Z5661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5752 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1330,(R u109 Z2358 109),Z3799⟩,⟨⟨(R u1 Z408 1),(R (R Z6236 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1498 93),(R u49 Z2579 49),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨Z599,Z6656,Z599,Z599⟩,(R u103 Z1796 103),Z2868,Z5122⟩,⟨⟨(R u84 Z1017 84),(R (R Z7300 u16 16) u80 80),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u106 Z2183 106),Z3337,Z5495⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5816 u63 63) u102 102) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1383,(R (R Z2458 u16 16) u64 64),Z3881⟩,⟨⟨Z496,(R (R Z6312 u16 16) u80 80),Z496,Z496⟩,(R u93 Z1533 93),Z2628,(R Z4912 u102 102)⟩,⟨⟨(R (R Z692 u6 6) u16 16),(R (R (R Z6783 u4 4) u16 16) u80 80),(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,(R u40 Z1835 40),(R u106 Z2991 106),Z5179⟩,⟨⟨(R u93 Z1070 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2224,Z3462,Z5546⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5992 u4 4),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1419,(R u113 Z2514 113),(R (R Z4188 u63 63) u127 127)⟩,⟨⟨Z534,Z6396,Z534,Z534⟩,(R u93 Z1593 93),Z2756,Z4980⟩,⟨⟨(R Z773 u80 80),(R (R (R Z6932 u6 6) u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u40 Z1936 40),(R u60 Z3067 60),(R Z5249 u102 102)⟩,⟨⟨(R Z1147 u88 88),(R (R Z7455 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u60 Z2261 60),Z3575,Z5598⟩⟩,⟨⟨⟨Z281,(R Z6096 u6 6),Z281,Z281⟩,(R u84 Z1456 84),(R u49 Z2531 49),(R Z4386 u102 102)⟩,⟨⟨Z557,(R Z6532 u64 64),Z557,Z557⟩,(R u113 (R u65 Z1705 65) 113),(R u103 Z2816 103),Z5052⟩,⟨⟨(R u84 Z923 84),(R (R (R Z7075 u7 7) u16 16) u80 80),(R u84 Z923 84),(R u84 Z923 84)⟩,(R u40 (R u8 Z2049 8) 40),Z3209,(R Z5422 u102 102)⟩,⟨⟨(R u24 (R u8 Z1215 8) 24),(R (R Z7484 u16 16) u80 80),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,(R u109 Z2316 109),Z3649,(R Z5675 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5778 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1353,(R u109 Z2365 109),Z3854⟩,⟨⟨(R u65 Z447 65),Z6260,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1504 29),(R u49 Z2590 49),(R (R (R Z4619 u63 63) u102 102) u127 127)⟩,⟨⟨Z611,Z6692,Z611,Z611⟩,(R u103 Z1810 103),(R (R Z2889 u88 88) u104 104),Z5133⟩,⟨⟨(R u84 Z1024 84),(R (R Z7401 u16 16) u80 80),(R u84 Z1024 84),(R u84 Z1024 84)⟩,(R u106 Z2187 106),Z3422,(R (R Z5502 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5862 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1396,(R Z2484 u80 80),Z4106⟩,⟨⟨(R u106 Z500 106),(R (R Z6328 u16 16) u80 80),(R u106 Z500 106),(R u106 Z500 106)⟩,Z1553,(R u84 Z2667 84),Z4919⟩,⟨⟨(R Z719 u80 80),(R (R (R Z6791 u4 4) u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,Z1853,(R u60 Z3009 60),(R (R Z5189 u63 63) u127 127)⟩,⟨⟨(R u93 Z1083 93),(R (R Z7441 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2236,Z3491,(R (R (R Z5558 u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z6012 u4 4),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u60 Z1426 60),(R u113 Z2518 113),Z4238⟩,⟨⟨Z542,Z6424,Z542,Z542⟩,Z1645,Z2769,(R Z5003 u102 102)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z6939 u6 6) u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u103 Z2022 103),(R (R u60 Z3075 60) u64 64),(R Z5259 u102 102)⟩,⟨⟨(R Z1195 u88 88),(R (R Z7459 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u106 Z2270 106),Z3614,Z5612⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R Z6128 u7 7),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R u29 Z1473 29),(R u113 Z2551 113),Z4454⟩,⟨⟨Z561,Z6560,Z561,Z561⟩,Z1735,(R u103 Z2823 103),Z5062⟩,⟨⟨Z934,(R (R (R Z7080 u7 7) u16 16) u80 80),Z934,Z934⟩,(R u109 (R u106 Z2115 106) 109),Z3310,(R (R Z5430 u63 63) u127 127)⟩,⟨⟨(R u93 Z1281 93),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2321 109),Z3724,(R (R Z5701 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1299 93),(R Z7696 u64 64),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 Z2331 45),Z3759⟩,⟨⟨(R u103 Z341 103),(R Z6160 u7 7),(R u103 Z341 103),(R u103 Z341 103)⟩,(R u93 Z1488 93),(R u113 Z2556 113),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨Z569,Z6584,Z569,Z569⟩,(R u106 Z1758 106),(R u24 Z2847 24),(R Z5093 u102 102)⟩,⟨⟨(R u84 Z967 84),(R (R Z7196 u16 16) u80 80),(R u84 Z967 84),(R u84 Z967 84)⟩,(R u106 Z2165 106),(R (R Z3315 u124 124) u127 127),(R Z5464 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5802 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1358,(R u109 (R u103 Z2410 103) 109),Z3868⟩,⟨⟨(R Z483 u42 42),Z6284,(R Z483 u42 42),(R Z483 u42 42)⟩,(R u29 Z1510 29),(R u113 Z2605 113),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R (R Z6733 u4 4) u7 7) u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1821,(R u113 Z2933 113),Z5146⟩,⟨⟨(R u84 Z1035 84),(R (R Z7412 u16 16) u80 80),(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z2199,Z3439,Z5526⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5964 u4 4),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1410,(R u113 Z2507 113),Z4146⟩,⟨⟨(R u106 Z505 106),(R (R Z6344 u16 16) u80 80),(R u106 Z505 106),(R u106 Z505 106)⟩,(R u29 Z1565 29),(R u113 Z2714 113),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R (R Z745 u7 7) u16 16),(R Z6850 u4 4),(R (R Z745 u7 7) u16 16),(R (R Z745 u7 7) u16 16)⟩,(R Z1866 u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨Z1139,(R (R Z7447 u16 16) u80 80),Z1139,Z1139⟩,Z2241,Z3500,(R (R Z5580 u63 63) u127 127)⟩⟩,⟨⟨⟨Z194,(R (R (R Z6042 u6 6) u16 16) u80 80),Z194,Z194⟩,Z1442,(R u49 Z2524 49),Z4322⟩,⟨⟨Z547,Z6496,Z547,Z547⟩,(R (R Z1657 u80 80) u88 88),(R Z2781 u102 102),(R Z5023 u102 102)⟩,⟨⟨Z883,(R (R (R (R Z6945 u6 6) u16 16) u64 64) u80 80),Z883,Z883⟩,(R (R u103 Z2028 103) u104 104),Z3158,(R Z5279 u102 102)⟩,⟨⟨Z1200,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1200,Z1200⟩,(R u106 Z2283 106),Z3620,(R (R Z5646 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5745,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1322,(R Z7732 u64 64),Z1322,Z1322⟩,(R u45 Z2338 45),Z3764⟩,⟨⟨(R u103 Z345 103),Z6200,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u93 Z1493 93),(R u49 Z2576 49),Z4546⟩,⟨⟨(R (R Z590 u4 4) u16 16),Z6632,(R (R Z590 u4 4) u16 16),(R (R Z590 u4 4) u16 16)⟩,(R Z1788 u39 39),(R u40 (R u24 Z2856 24) 40),Z5110⟩,⟨⟨Z979,(R Z7291 u64 64),Z979,Z979⟩,(R u106 Z2177 106),Z3320,(R (R Z5472 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5809 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1369,(R u109 (R u103 Z2423 103) 109),Z3876⟩,⟨⟨(R u106 Z489 106),(R (R Z6300 u16 16) u80 80),(R u106 Z489 106),(R u106 Z489 106)⟩,(R u93 Z1530 93),(R u113 Z2615 113),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6770 u4 4),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u40 Z1829 40),(R u106 Z2978 106),(R Z5160 u102 102)⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R (R Z7421 u16 16) u80 80),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,Z2217,Z3456,Z5537⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5976 u4 4),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1414,(R u113 Z2511 113),Z4176⟩,⟨⟨Z519,Z6380,Z519,Z519⟩,(R u93 Z1582 93),Z2749,Z4974⟩,⟨⟨Z767,(R (R (R Z6917 u6 6) u16 16) u80 80),Z767,Z767⟩,(R Z1870 u104 104),(R u60 Z3060 60),Z5242⟩,⟨⟨(R Z1144 u88 88),(R (R Z7451 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2251,Z3564,Z5588⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6060 u6 6),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u84 Z1450 84),(R u49 Z2528 49),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z554,Z6520,Z554,Z554⟩,(R u113 (R u65 Z1695 65) 113),(R Z2785 u102 102),Z5045⟩,⟨⟨(R u84 Z920 84),(R (R (R Z7069 u7 7) u16 16) u80 80),(R u84 Z920 84),(R u84 Z920 84)⟩,(R u40 (R u8 Z2045 8) 40),Z3195,(R (R Z5306 u63 63) u127 127)⟩,⟨⟨(R u24 (R u8 Z1209 8) 24),(R (R Z7480 u16 16) u80 80),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,(R u109 Z2313 109),Z3641,(R (R Z5662 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5757 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1342,(R u109 Z2359 109),Z3813⟩,⟨⟨(R u65 Z434 65),Z6244,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1499 93),(R u49 Z2587 49),(R (R Z4588 u63 63) u127 127)⟩,⟨⟨Z600,Z6660,Z600,Z600⟩,Z1799,Z2871,Z5125⟩,⟨⟨(R u84 Z1018 84),(R (R Z7301 u16 16) u80 80),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u106 Z2184 106),Z3339,(R (R Z5498 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5853,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1388,Z2467,Z4054⟩,⟨⟨Z497,(R (R Z6314 u16 16) u80 80),Z497,Z497⟩,(R u93 Z1534 93),(R Z2651 u20 20),Z4915⟩,⟨⟨(R Z694 u16 16),(R (R (R Z6784 u4 4) u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1846,(R u106 Z2992 106),(R (R Z5182 u63 63) u127 127)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7437 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2225,Z3463,(R (R Z5550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z5996 u4 4),(R u84 Z175 84),(R u84 Z175 84)⟩,(R u60 Z1420 60),(R u113 Z2515 113),Z4194⟩,⟨⟨Z536,Z6408,Z536,Z536⟩,Z1606,Z2757,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R Z774 u80 80),(R (R (R Z6933 u6 6) u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u103 Z2016 103),(R u60 Z3068 60),Z5253⟩,⟨⟨Z1148,(R (R Z7456 u16 16) u80 80),Z1148,Z1148⟩,(R u60 Z2262 60),Z3579,Z5603⟩⟩,⟨⟨⟨Z290,(R Z6108 u7 7),Z290,Z290⟩,(R Z1462 u124 124),(R u49 Z2532 49),Z4406⟩,⟨⟨Z558,Z6536,Z558,Z558⟩,Z1712,Z2817,(R (R Z5053 u63 63) u127 127)⟩,⟨⟨(R u84 Z924 84),(R (R (R Z7076 u7 7) u16 16) u80 80),(R u84 Z924 84),(R u84 Z924 84)⟩,(R u40 (R u8 Z2050 8) 40),Z3304,Z5425⟩,⟨⟨(R u24 (R u8 Z1217 8) 24),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,(R u109 Z2318 109),Z3651,(R Z5678 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5781,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1354,(R u45 Z2383 45),Z3860⟩,⟨⟨Z455,Z6268,Z455,Z455⟩,(R u29 Z1506 29),(R u49 Z2591 49),(R (R (R Z4620 u63 63) u102 102) u127 127)⟩,⟨⟨(R Z613 u80 80),Z6696,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1815,(R (R Z2891 u88 88) u104 104),(R (R Z5137 u63 63) u127 127)⟩,⟨⟨(R u84 Z1025 84),(R (R Z7402 u16 16) u80 80),(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R u106 Z2188 106),Z3427,(R (R Z5508 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5864,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1406,(R (R Z2485 u80 80) u104 104),Z4114⟩,⟨⟨(R u106 Z501 106),(R (R Z6332 u16 16) u80 80),(R u106 Z501 106),(R u106 Z501 106)⟩,(R u29 Z1554 29),(R u84 Z2673 84),(R (R Z4920 u63 63) u127 127)⟩,⟨⟨(R Z720 u80 80),(R (R (R (R Z6792 u4 4) u16 16) u64 64) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1854,Z3041,(R (R Z5192 u63 63) u127 127)⟩,⟨⟨Z1091,(R (R Z7442 u16 16) u80 80),Z1091,Z1091⟩,Z2237,Z3493,Z5573⟩⟩,⟨⟨⟨Z182,(R Z6016 u4 4),Z182,Z182⟩,(R u60 Z1429 60),(R u113 Z2519 113),Z4246⟩,⟨⟨Z543,Z6428,Z543,Z543⟩,(R (R Z1653 u80 80) u88 88),Z2771,Z5007⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z6940 u6 6) u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R u103 Z2024 103) u104 104),(R u45 (R u29 Z3115 29) 45),Z5263⟩,⟨⟨(R Z1196 u88 88),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u106 Z2272 106),Z3615,(R (R Z5616 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),(R Z6132 u7 7),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,(R u29 Z1483 29),(R u113 Z2552 113),Z4462⟩,⟨⟨Z562,Z6564,Z562,Z562⟩,(R Z1736 u42 42),(R u103 Z2829 103),Z5068⟩,⟨⟨Z936,(R (R (R (R Z7081 u7 7) u16 16) u64 64) u80 80),Z936,Z936⟩,(R u109 (R u106 Z2116 106) 109),(R (R Z3311 u124 124) u127 127),(R (R Z5453 u63 63) u127 127)⟩,⟨⟨(R u93 Z1286 93),(R Z7565 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2322 109),Z3725,(R (R Z5707 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5738,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1304,(R Z7704 u64 64),Z1304,Z1304⟩,(R u45 Z2332 45),Z3760⟩,⟨⟨(R u103 Z342 103),(R Z6164 u7 7),(R u103 Z342 103),(R u103 Z342 103)⟩,(R u93 Z1489 93),(R u113 Z2557 113),Z4534⟩,⟨⟨Z575,Z6588,Z575,Z575⟩,(R Z1761 u102 102),(R u40 (R u24 Z2850 24) 40),Z5096⟩,⟨⟨(R u84 Z968 84),(R (R Z7199 u16 16) u80 80),(R u84 Z968 84),(R u84 Z968 84)⟩,(R u106 Z2166 106),(R Z3316 u124 124),Z5468⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5803 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1359,(R u109 Z2412 109),Z3873⟩,⟨⟨(R Z485 u42 42),Z6288,(R Z485 u42 42),(R Z485 u42 42)⟩,(R u93 Z1527 93),(R u113 Z2612 113),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z6749 u4 4) u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u40 Z1823 40),(R u113 Z2934 113),(R (R Z5147 u63 63) u127 127)⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z7413 u16 16) u80 80),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,Z2209,Z3451,Z5527⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5968 u4 4),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1411,(R u113 Z2508 113),Z4152⟩,⟨⟨Z506,(R (R (R Z6346 u16 16) u64 64) u80 80),Z506,Z506⟩,(R u29 Z1567 29),Z2731,Z4960⟩,⟨⟨(R (R Z746 u7 7) u16 16),(R Z6863 u4 4),(R (R Z746 u7 7) u16 16),(R (R Z746 u7 7) u16 16)⟩,(R Z1867 u104 104),(R (R Z3050 u124 124) u127 127),Z5230⟩,⟨⟨Z1140,(R (R Z7448 u16 16) u80 80),Z1140,Z1140⟩,Z2242,Z3503,(R (R Z5583 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z6043 u6 6) u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u84 Z1444 84),(R u49 Z2525 49),Z4326⟩,⟨⟨Z548,Z6500,Z548,Z548⟩,(R (R Z1658 u80 80) u88 88),Z2782,(R Z5027 u102 102)⟩,⟨⟨(R Z905 u20 20),(R Z6956 u6 6),(R Z905 u20 20),(R Z905 u20 20)⟩,(R u40 Z2042 40),(R Z3179 u64 64),(R Z5280 u102 102)⟩,⟨⟨(R u24 Z1203 24),(R (R Z7476 u16 16) u80 80),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R Z2293 u124 124),Z3632,Z5653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5746 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1327,(R u45 Z2339 45),Z3793⟩,⟨⟨(R u103 Z346 103),Z6212,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u93 Z1495 93),(R u49 Z2577 49),(R (R Z4550 u63 63) u127 127)⟩,⟨⟨(R (R Z591 u4 4) u16 16),Z6640,(R (R Z591 u4 4) u16 16),(R (R Z591 u4 4) u16 16)⟩,Z1789,(R u40 (R u24 Z2859 24) 40),Z5111⟩,⟨⟨Z980,(R (R Z7296 u16 16) u80 80),Z980,Z980⟩,(R u106 Z2178 106),Z3328,(R Z5476 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5810 u63 63) u102 102) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1370,Z2435,Z3878⟩,⟨⟨(R u106 Z492 106),(R (R Z6308 u16 16) u80 80),(R u106 Z492 106),(R u106 Z492 106)⟩,(R u93 Z1531 93),(R u113 Z2616 113),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6778 u4 4) u64 64),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u40 Z1830 40),(R u106 Z2982 106),(R Z5163 u102 102)⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,Z2220,Z3458,(R (R Z5541 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5980 u4 4),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1416,(R u113 Z2512 113),Z4182⟩,⟨⟨Z522,Z6384,Z522,Z522⟩,(R u93 Z1590 93),Z2750,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R Z771 u80 80),(R Z6922 u6 6),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u109 (R u103 Z1911 103) 109),(R u60 Z3061 60),Z5245⟩,⟨⟨(R Z1145 u88 88),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u60 Z2252 60),Z3566,Z5593⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6084 u6 6),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1451,(R u49 Z2529 49),Z4370⟩,⟨⟨Z555,Z6524,Z555,Z555⟩,(R u113 (R u65 Z1701 65) 113),(R Z2786 u102 102),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R u84 Z921 84),(R (R (R Z7071 u7 7) u16 16) u80 80),(R u84 Z921 84),(R u84 Z921 84)⟩,(R u40 (R u8 Z2046 8) 40),Z3207,(R (R Z5309 u63 63) u127 127)⟩,⟨⟨(R u24 Z1210 24),(R (R Z7481 u16 16) u80 80),(R u24 Z1210 24),(R u24 Z1210 24)⟩,(R u109 Z2314 109),Z3642,(R (R Z5671 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5760 u63 63) u102 102) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1343,(R u109 (R u106 Z2361 106) 109),Z3823⟩,⟨⟨(R u65 Z440 65),Z6252,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u29 Z1501 29),(R u49 Z2588 49),(R Z4608 u102 102)⟩,⟨⟨Z605,Z6668,Z605,Z605⟩,(R u103 Z1808 103),Z2877,(R (R Z5126 u63 63) u127 127)⟩,⟨⟨(R u84 Z1019 84),(R (R Z7305 u16 16) u80 80),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u106 Z2185 106),Z3413,Z5499⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5856 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1391,Z2473,Z4062⟩,⟨⟨(R u106 Z498 106),(R (R Z6316 u16 16) u80 80),(R u106 Z498 106),(R u106 Z498 106)⟩,(R u93 Z1535 93),Z2660,Z4916⟩,⟨⟨(R (R Z695 u6 6) u16 16),(R (R (R Z6786 u4 4) u16 16) u80 80),(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,Z1848,(R Z2994 u124 124),Z5183⟩,⟨⟨(R u93 Z1077 93),(R (R Z7438 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2229,Z3488,(R Z5554 u102 102)⟩⟩,⟨⟨⟨Z176,(R Z6004 u4 4),Z176,Z176⟩,(R u60 Z1423 60),(R u113 Z2516 113),Z4206⟩,⟨⟨Z539,Z6412,Z539,Z539⟩,(R (R Z1629 u16 16) u64 64),Z2762,Z4991⟩,⟨⟨Z776,(R (R (R Z6935 u6 6) u16 16) u80 80),Z776,Z776⟩,(R u103 Z2019 103),(R u60 Z3072 60),Z5254⟩,⟨⟨(R u24 Z1155 24),(R (R Z7457 u16 16) u80 80),(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R Z2264 u42 42),Z3589,(R (R Z5607 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R (R Z6110 u7 7) u16 16) u80 80),(R Z294 u72 72),(R Z294 u72 72)⟩,(R u29 Z1468 29),(R u113 Z2549 113),Z4414⟩,⟨⟨Z559,Z6552,Z559,Z559⟩,(R Z1733 u42 42),(R u103 Z2819 103),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z926,(R (R (R Z7078 u7 7) u16 16) u80 80),Z926,Z926⟩,Z2083,Z3305,Z5426⟩,⟨⟨(R u24 (R u8 Z1221 8) 24),(R (R Z7486 u16 16) u80 80),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,(R u109 Z2319 109),Z3716,(R (R (R Z5679 u63 63) u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5782 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1355,(R u45 Z2386 45),Z3861⟩,⟨⟨Z459,Z6272,Z459,Z459⟩,(R u29 Z1507 29),(R u113 Z2602 113),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R Z614 u80 80),Z6704,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1818,(R (R Z2892 u88 88) u104 104),(R Z5139 u102 102)⟩,⟨⟨(R u84 Z1029 84),(R (R Z7408 u16 16) u80 80),(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z2189,Z3432,Z5516⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5865 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1407,(R (R Z2486 u80 80) u104 104),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z502,(R (R Z6334 u16 16) u80 80),Z502,Z502⟩,(R u29 Z1555 29),(R Z2675 u124 124),Z4922⟩,⟨⟨(R Z721 u80 80),(R Z6809 u4 4),(R Z721 u80 80),(R Z721 u80 80)⟩,Z1859,Z3045,Z5209⟩,⟨⟨Z1095,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1095,Z1095⟩,Z2238,Z3495,(R (R Z5576 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z6020 u4 4),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u60 Z1432 60),(R u113 Z2521 113),(R (R Z4250 u63 63) u127 127)⟩,⟨⟨Z544,Z6432,Z544,Z544⟩,(R Z1654 u88 88),Z2773,Z5008⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z6941 u6 6) u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R u103 Z2025 103) u104 104),(R u109 (R u93 Z3141 93) 109),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R Z1197 u88 88),(R (R Z7468 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2277,Z3616,(R Z5623 u102 102)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z6144 u7 7),(R Z298 u102 102),(R Z298 u102 102)⟩,(R u93 Z1484 93),(R u113 Z2553 113),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z563,(R Z6568 u64 64),Z563,Z563⟩,(R u106 Z1752 106),(R u103 Z2832 103),Z5071⟩,⟨⟨(R Z958 u20 20),(R (R Z7188 u16 16) u80 80),(R Z958 u20 20),(R Z958 u20 20)⟩,(R u109 Z2121 109),(R (R Z3312 u124 124) u127 127),(R Z5455 u102 102)⟩,⟨⟨(R u93 Z1287 93),Z7581,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2323 109),Z3726,Z5712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16862 ok16862)
