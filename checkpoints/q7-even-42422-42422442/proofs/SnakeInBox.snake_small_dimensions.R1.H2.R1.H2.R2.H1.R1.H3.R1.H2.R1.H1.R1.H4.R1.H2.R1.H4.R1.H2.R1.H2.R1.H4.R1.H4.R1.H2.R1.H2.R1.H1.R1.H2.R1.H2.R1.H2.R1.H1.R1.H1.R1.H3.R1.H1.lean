import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s17083 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 1153040260990173192) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 103915728511117) (lf 112713566560397) (lf 16577880247)) (node (node (lf 42333143932939) (lf 101166210285606) (lf 42333143932939) (lf 42333143932939)) (lf 134702322573461) (lf 135804116164807) (lf 3375425)) (node (node (lf 47830836387863) (lf 1062977066549215270) (lf 47830836387863) (lf 47830836387863)) (lf 101717040857240) (lf 6510321741) (lf 100066027552796)) (node (lf 990895282651873420) (lf 869299194305118384) (lf 15638257831) (lf 116559775957036))) (node (node (node (lf 13221568645) (lf 17181032462) (lf 13221568645) (lf 13221568645)) (lf 131403519221927) (lf 1835212) (lf 17248936127)) (node (node (lf 1171471) (lf 15570763832) (lf 1171471) (lf 1171471)) (lf 65424633159703) (lf 6510288983) (lf 3457359)) (node (node (lf 118209782145171) (lf 1044942878038065208) (lf 118209782145171) (lf 118209782145171)) (lf 1564843) (lf 778271) (lf 1409068)) (node (lf 99517413499013) (lf 1026937276964864197) (lf 16040943787) (lf 2097307))) (node (node (node (lf 10134560903) (lf 9002839851673342902292) (lf 10134560903) (lf 10134560903)) (lf 3288719405) (lf 64327403610133) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 16376463476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 135802505322663) (lf 123709622509769) (lf 3539297)) (node (node (lf 48929945346057) (lf 1062977068562481220) (lf 48929945346057) (lf 48929945346057)) (lf 12685058205) (lf 17248821469) (lf 1736788)) (node (lf 1035927981531652230) (lf 126458200121478) (lf 909415) (lf 82472499068936))) (node (node (node (lf 83572078723204) (lf 1044926383081701398) (lf 83572078723204) (lf 83572078723204)) (lf 7717969971) (lf 9002984002601856041108) (lf 3457321)) (node (node (lf 117108525703317) (lf 1044943976207532068) (lf 117108525703317) (lf 117108525703317)) (lf 35737953542169) (lf 1007711) (lf 3219847)) (node (lf 7969822186296669536392) (lf 12819226783) (lf 16443580645) (lf 116558433779736)) (node (lf 11745452171) (lf 128106595131529) (lf 7852679253) (lf 1044926382142177288)))) (node (node (node (node (lf 1138823) (lf 140753058725896) (lf 1138823) (lf 1138823)) (lf 8707709976289488486540) (lf 15906480269) (lf 1112522164304265398)) (node (node (lf 95118293049483) (lf 17181229094) (lf 95118293049483) (lf 95118293049483)) (lf 101716973625493) (lf 122609976533143) (lf 3506497)) (node (node (lf 47832447049751) (lf 1044936280431329328) (lf 47832447049751) (lf 47832447049751)) (lf 499763) (lf 6241755165) (lf 94568603549726)) (node (lf 10551960982613777399830) (lf 1153027620096901296) (lf 16577781959) (lf 7822284278442500816950))) (node (node (node (lf 11074183301) (lf 6494001589552452780046) (lf 11074183301) (lf 11074183301)) (lf 131403384971431) (lf 5839167571) (lf 140753998954686)) (node (node (lf 783713206178758790) (lf 15570862148) (lf 783713206178758790) (lf 783713206178758790)) (lf 93696104703966975552176150) (lf 5973401625) (lf 3359063)) (node (node (lf 118209782145159) (lf 1044953873154506808) (lf 118209782145159) (lf 118209782145159)) (lf 855787295240175770) (lf 1827031) (lf 1425454)) (node (lf 125356406571173) (lf 1026937276964839556) (lf 7315742797) (lf 127555698122808))) (node (node (node (lf 11208351879) (lf 1062977065341255700) (lf 11208351879) (lf 11208351879)) (lf 4362477613) (lf 102762974726248130400518164) (lf 3326217)) (node (node (lf 46731190542357) (lf 135255768875116) (lf 46731190542357) (lf 46731190542357)) (lf 9076653869361651925142) (lf 123709622493337) (lf 3285391)) (node (node (lf 10330573028832560988180) (lf 1071984269159415896) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 4362592303) (lf 1892581) (lf 6715326495137909162008)) (node (lf 3825606695) (lf 48933166964745) (lf 131407344877742) (lf 96766150443016))) (node (node (node (lf 109961364447366) (lf 9076626829067826954262) (lf 109961364447366) (lf 109961364447366)) (lf 12282388627) (lf 65426915254343) (lf 3457327)) (node (node (lf 99516339626117) (lf 1062977066414997540) (lf 99516339626117) (lf 99516339626117)) (lf 3825639449) (lf 1810643) (lf 86871619387416)) (node (lf 253979) (lf 11806208975238779568176) (lf 15906676933) (lf 105563585773596)) (node (lf 1417261) (lf 128107668906121) (lf 134705544077493) (lf 9002803816279254106120)))) (node (node (node (node (lf 1409359877) (lf 129751768203276) (lf 1409359877) (lf 1409359877)) (lf 25841409253391) (lf 7449665551) (lf 7852466233)) (node (node (lf 112710479093893) (lf 15570698288) (lf 112710479093893) (lf 112710479093893)) (lf 134702322458773) (lf 9076798002144061571222) (lf 3260741)) (node (node (lf 87421443301511) (lf 1044953872617635888) (lf 87421443301511) (lf 87421443301511)) (lf 1007679) (lf 14832804045) (lf 109961766567966)) (node (lf 122606218043535) (lf 11953940565910847266820) (lf 15638249700) (lf 123159530176596))) (node (node (node (lf 1006706695) (lf 82473304375316) (lf 1006706695) (lf 1006706695)) (lf 8781505959783715651750) (lf 14295916691) (lf 17248813248)) (node (node (lf 95668115988614) (lf 118760544075846) (lf 95668115988614) (lf 95668115988614)) (lf 135802102669491) (lf 5973385241) (lf 3359067)) (node (node (lf 7896026202252887867526) (lf 1099005864776204344) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4362575901) (lf 1585320401457348696) (lf 1474612)) (node (lf 1368103) (lf 5839052807) (lf 7315497005) (lf 6051171642093026263048))) (node (node (node (lf 13356032135) (lf 96767089967126) (lf 13356032135) (lf 13356032135)) (lf 106114751783085) (lf 117112149942421) (lf 3440925)) (node (node (lf 86321931657363) (lf 1044926384021225508) (lf 86321931657363) (lf 86321931657363)) (lf 1515577) (lf 1008925627905638552) (lf 3178869)) (node (node (lf 119307280507017) (lf 9003074076237361938520) (lf 119307280507017) (lf 119307280507017)) (lf 4228243487) (lf 1990887) (lf 94568200896536)) (node (lf 3825508361) (lf 110514274869385) (lf 24696946736) (lf 135249057988616))) (node (node (node (lf 11476770955) (lf 96768029491236) (lf 11476770955) (lf 11476770955)) (lf 64324987297813) (lf 103367511432038939215151126) (lf 3424565)) (node (node (lf 6641530511650192507012) (lf 7969786164642314584102) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 466969) (lf 1827019) (lf 100065759117336)) (node (lf 1269899) (lf 1441187619047669808) (lf 15369543845) (lf 98966650126366)) (node (lf 59926403915789) (lf 13758980235) (lf 1103514964915290292) (lf 7969822176946659196936)))) (node (node (node (node (lf 4630814725) (lf 8707836057283482812428) (lf 4630814725) (lf 4630814725)) (lf 97318524510351) (lf 1504262754990080014) (lf 206715971371064)) (node (node (lf 918820095354028164) (lf 135251742343216) (lf 918820095354028164) (lf 918820095354028164)) (lf 9002839869819446395028) (lf 1777753) (lf 3391821)) (node (node (lf 118207768879239) (lf 1062977067220303920) (lf 118207768879239) (lf 118207768879239)) (lf 1548467) (lf 794719) (lf 98967589650476)) (node (lf 999903581552459918) (lf 117111478853765) (lf 7449976939) (lf 14496784472))) (node (node (node (lf 1543626759) (lf 134150351650836) (lf 1543626759) (lf 1543626759)) (lf 8781505959233624260750) (lf 1089988771796639890) (lf 3219847)) (node (node (lf 14161191059) (lf 15571026008) (lf 14161191059) (lf 14161191059)) (lf 135802102669479) (lf 103971162662587912732344344) (lf 3440993)) (node (node (lf 13745439023113) (lf 1153055657374416952) (lf 13745439023113) (lf 13745439023113)) (lf 12953559221) (lf 193520556802136) (lf 116561118134336)) (node (lf 100067236438150) (lf 126458200129735) (lf 130307833233580) (lf 81372987424776))) (node (node (node (lf 4899151881) (lf 15570485270) (lf 4899151881) (lf 4899151881)) (lf 12886352044) (lf 134704470204565) (lf 3473695)) (node (node (lf 117108525670547) (lf 8707655926492527198244) (lf 117108525670547) (lf 117108525670547)) (lf 4362543159) (lf 778333) (lf 3473785)) (node (node (lf 119309428007049) (lf 140753999036534) (lf 119309428007049) (lf 119309428007049)) (lf 1581247) (lf 7315693637) (lf 98966247473176)) (node (lf 3154485291) (lf 128106595147913) (lf 16577880243) (lf 1044925282630533128))) (node (node (node (lf 13624500363) (lf 129753378816036) (lf 13624500363) (lf 13624500363)) (lf 101716973740181) (lf 135804250415315) (lf 3522871)) (node (node (lf 7822230220957683957892) (lf 1044936279760240678) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115288703129) (lf 1663131) (lf 1245208)) (node (lf 121506572181645) (lf 141300197744817) (lf 6912794663) (lf 112160789856286)) (node (lf 97318390292621) (lf 12249124504285601153092) (lf 7986896951) (lf 8707745983091911983112))))) (node (node (node (node (node (lf 1106053) (lf 1062977064535949320) (lf 1106053) (lf 1106053)) (lf 6936768500368374268044) (lf 14832738501) (lf 16577781975)) (node (node (lf 24740957888517) (lf 118758396592166) (lf 24740957888517) (lf 24740957888517)) (lf 103916265447589) (lf 118211661586583) (lf 3408193)) (node (node (lf 47832447000599) (lf 1099005863568244774) (lf 47832447000599) (lf 47832447000599)) (lf 105565532897432) (lf 6510321693) (lf 105563585773596)) (node (lf 8117414155484147122316) (lf 1153027620231151800) (lf 16577847527) (lf 7084369478396991160372))) (node (node (node (lf 10000375941) (lf 6125057700878335901710) (lf 10000375941) (lf 10000375941)) (lf 131404458762415) (lf 1835208) (lf 16577847519)) (node (node (lf 3154370575) (lf 135252279214136) (lf 3154370575) (lf 3154370575)) (lf 93694038668630720082395158) (lf 53332287348761) (lf 3539279)) (node (node (lf 100615985488007) (lf 7969885253729721565240) (lf 100615985488007) (lf 100615985488007)) (lf 1564827) (lf 15101321431) (lf 98967723868206)) (node (lf 125906229502117) (lf 954875284611965060) (lf 15772246187) (lf 127554355945508))) (node (node (node (lf 11208302727) (lf 1153022669609173012) (lf 11208302727) (lf 11208302727)) (lf 4362477615) (lf 64327135043605) (lf 3547567)) (node (node (lf 1220629) (lf 16510681206) (lf 1220629) (lf 1220629)) (lf 135801968320663) (lf 123709622509721) (lf 3162467)) (node (node (lf 48932092846103) (lf 1044953874094030918) (lf 48932092846103) (lf 48932092846103)) (lf 12684992669) (lf 17248821465) (lf 1753174)) (node (lf 3288653861) (lf 1646665) (lf 909359) (lf 1044917586049024008))) (node (node (node (lf 900803497552822404) (lf 1153018271696814102) (lf 900803497552822404) (lf 900803497552822404)) (lf 12282405043) (lf 9003002017000365523092) (lf 3391789)) (node (node (lf 99516071190661) (lf 1044953871812329508) (lf 99516071190661) (lf 99516071190661)) (lf 4362543157) (lf 1007691) (lf 3416479)) (node (lf 972878684850667656) (lf 1564847) (lf 15638241477) (lf 86871887822876)) (node (lf 15772016811) (lf 15638143177) (lf 7852433461) (lf 9002758780282980319240)))) (node (node (node (node (lf 1204359) (lf 8707529812508821061644) (lf 1204359) (lf 1204359)) (lf 8707709974640019669132) (lf 130306960629957) (lf 7986913369)) (node (node (lf 112710479093899) (lf 101166881374256) (lf 112710479093899) (lf 112710479093899)) (lf 134702591025317) (lf 135804116066455) (lf 3522881)) (node (node (lf 87421443301523) (lf 1044942877501194288) (lf 87421443301523) (lf 87421443301523)) (lf 499755) (lf 15101305045) (lf 98966650126366)) (node (lf 10551960982613777399822) (lf 1613893) (lf 16577781927) (lf 116560447045686))) (node (node (node (lf 13221666949) (lf 1044926382544830478) (lf 13221666949) (lf 13221666949)) (lf 131403384971407) (lf 7718215763) (lf 140753462083774)) (node (node (lf 86871016292486) (lf 129755526299716) (lf 86871016292486) (lf 86871016292486)) (lf 93696104730989123407757334) (lf 6510288981) (lf 3424599)) (node (node (lf 6715326495144419672198) (lf 8707836081472738623544) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1548349) (lf 14967038111) (lf 100067638165556)) (node (lf 125355869642884) (lf 1630279) (lf 7315742765) (lf 127556637646918))) (node (node (node (lf 13355835527) (lf 1153055654958497812) (lf 13355835527) (lf 13355835527)) (lf 401453) (lf 119311307530437) (lf 3178773)) (node (node (lf 46732801155093) (lf 135256305746036) (lf 46732801155093) (lf 46732801155093)) (lf 9076626847213796245654) (lf 119311307448473) (lf 3457393)) (node (node (lf 84122774184073) (lf 1099005866923688024) (lf 84122774184073) (lf 84122774184073)) (lf 4362592287) (lf 1925349) (lf 7895918115857467949080)) (node (lf 3288653833) (lf 48933166948361) (lf 7449976881) (lf 101164197019656))) (node (node (node (lf 109961364447364) (lf 1153022669743390742) (lf 109961364447364) (lf 109961364447364)) (lf 16308953267) (lf 48934106488855) (lf 3506479)) (node (node (lf 117108525670533) (lf 1099005863434027044) (lf 117108525670533) (lf 117108525670533)) (lf 4362543129) (lf 1810635) (lf 94568200896536)) (node (lf 1286299) (lf 11806208975238779568176) (lf 15906676901) (lf 116558702215196)) (node (lf 26941055082509) (lf 8560262138234951729288) (lf 134706416615636) (lf 1153018270757289992)))) (node (node (node (node (lf 4630585349) (lf 7969732107153134878732) (lf 4630585349) (lf 4630585349)) (lf 61026049777679) (lf 1504262754990112838) (lf 206716105818168)) (node (node (lf 112711552835717) (lf 129754184122416) (lf 112711552835717) (lf 112711552835717)) (lf 6936804533563976614036) (lf 9076770979996205891734) (lf 3342661)) (node (node (lf 100615985504407) (lf 8707836077074692112432) (lf 100615985504407) (lf 100615985504407)) (lf 417835) (lf 14832803997) (lf 116558836432926)) (node (lf 855771350710796430) (lf 117111747322053) (lf 128108541542600) (lf 127553751810056))) (node (node (node (lf 1543577607) (lf 96766955749396) (lf 1543577607) (lf 1543577607)) (lf 8781442908838841073806) (lf 16309215443) (lf 3162371)) (node (node (lf 1543675923) (lf 15570878534) (lf 1543675923) (lf 1543675923)) (lf 105015777091751) (lf 6510288969) (lf 3318163)) (node (node (lf 7896026205551489900678) (lf 1108013064030961720) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4094074925) (lf 1585320401457348696) (lf 105565330604086)) (node (lf 3691372583) (lf 12027736550504451858438) (lf 130307900154029) (lf 6124958618387998687240))) (node (node (node (lf 7305658333200028598407) (lf 101165136543766) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879694508) (lf 121510599237781) (lf 3473693)) (node (node (lf 99516071190675) (lf 9002758795676143108132) (lf 99516071190675) (lf 99516071190675)) (lf 35737953558581) (lf 977398781112287384) (lf 3375481)) (node (node (lf 119309428007063) (lf 1071986469256413292) (lf 119309428007063) (lf 119309428007063)) (lf 12953575607) (lf 1990891) (lf 7895990173451506008088)) (node (lf 3825606665) (lf 15638012103) (lf 111830139851395719213236274) (lf 17180983304))) (node (node (node (lf 13624254603) (lf 101166076067876) (lf 13624254603) (lf 13624254603)) (lf 93091568025198314593337364) (lf 103367511405016791359471638) (lf 3522869)) (node (node (lf 7822122132367603810436) (lf 1044931881713664038) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115288719541) (lf 1826971) (lf 105563317338136)) (node (lf 10478164998020038606868) (lf 1441187618913452080) (lf 9003074085041038983332) (lf 7084369466302363254814)) (node (lf 90671650296583557193433100) (lf 15772246155) (lf 134705476960436) (lf 1044936277746974728)))) (node (node (node (node (lf 9463472261) (lf 1062977064804384780) (lf 9463472261) (lf 9463472261)) (lf 131403519221931) (lf 15101173961) (lf 1007731)) (node (node (lf 918828891447050372) (lf 17181311024) (lf 918828891447050372) (lf 918828891447050372)) (lf 9002857884217955877012) (lf 53332287348821) (lf 3359055)) (node (node (lf 118209782161559) (lf 1099005864239333424) (lf 118209782161559) (lf 118209782161559)) (lf 1548459) (lf 6510338079) (lf 100067101294636)) (node (lf 8191210140077751713934) (lf 125908377247941) (lf 16040960235) (lf 1900699))) (node (node (node (lf 2617368583) (lf 135249863294996) (lf 2617368583) (lf 2617368583)) (lf 1450033) (lf 1744981) (lf 3293443)) (node (node (lf 12013723795) (lf 129756868477016) (lf 12013723795) (lf 12013723795)) (lf 135802102669463) (lf 123709622509781) (lf 3473761)) (node (node (lf 31337759301653) (lf 1044943978355015748) (lf 31337759301653) (lf 31337759301653)) (lf 12953559213) (lf 15101321433) (lf 1572928)) (node (lf 126456052433063) (lf 117661167575174) (lf 130307833036972) (lf 6789068426640514777096))) (node (node (node (lf 9740205143286557491204) (lf 135249997512726) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1466419) (lf 9003002018649834406084) (lf 3490079)) (node (node (lf 117110136283283) (lf 9002803831672416895012) (lf 117110136283283) (lf 117110136283283)) (lf 466999) (lf 761939) (lf 3506553)) (node (lf 828746454143238280) (lf 12819292335) (lf 7852564549) (lf 7084369463003828371480)) (node (lf 11745468587) (lf 14564270277) (lf 16309182643) (lf 9002749773083725561864))) (node (node (node (lf 7453250302387237781643) (lf 135250937036836) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 134702591025331) (lf 135804250415303) (lf 3359035)) (node (node (lf 7822230220957885309060) (lf 1044943976341749798) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 864792845495992472) (lf 999920077649821850) (lf 86871887822876)) (node (lf 846763051944411276) (lf 106115557171377) (lf 16040927463) (lf 116558836432926)) (node (lf 103915728511141) (lf 13758980293) (lf 7986798679) (lf 1044943974328483848))))) (node (node (node (node (node (lf 1138821) (lf 1099005861554978824) (lf 1138821) (lf 1138821)) (lf 8707709976289488486564) (lf 15906480325) (lf 16577781943)) (node (node (lf 42333143932933) (lf 15570616358) (lf 42333143932933) (lf 42333143932933)) (lf 103916265447573) (lf 135804116164759) (lf 3440961)) (node (node (lf 30238650327059) (lf 1108013062823002150) (lf 30238650327059) (lf 30238650327059)) (lf 105565532881048) (lf 6241820749) (lf 116558702215196)) (node (lf 1302559) (lf 1153027620231151792) (lf 16040911047) (lf 116560312827956))) (node (node (node (lf 11074117765) (lf 6493992582353198022670) (lf 11074117765) (lf 11074117765)) (lf 131403519221903) (lf 15034056904) (lf 140753999085790)) (node (node (lf 96217938911371) (lf 17181376568) (lf 96217938911371) (lf 96217938911371)) (lf 93696104730989123407855654) (lf 5973401673) (lf 3391829)) (node (node (lf 118208171532423) (lf 1044943977549709368) (lf 118208171532423) (lf 118208171532423)) (lf 1466539) (lf 1843423) (lf 105564793733166)) (node (lf 125906229436549) (lf 1026932878649892996) (lf 1071986469458493610) (lf 127554490163238))) (node (node (node (lf 13355786375) (lf 1044943975133790228) (lf 13355786375) (lf 13355786375)) (lf 401455) (lf 102762974726248130400632852) (lf 3178761)) (node (node (lf 46731190509587) (lf 2097384) (lf 46731190509587) (lf 46731190509587)) (lf 7010591510958326464662) (lf 119311441666201) (lf 3309923)) (node (node (lf 31337759285257) (lf 9002983994349209714758) (lf 31337759285257) (lf 31337759285257)) (lf 864795044384964764) (lf 1153045214564942040) (lf 1835104)) (node (lf 3825524773) (lf 48933166964805) (lf 16040943791) (lf 90169080578056))) (node (node (node (lf 109960357789828) (lf 7305739397988488773654) (lf 109960357789828) (lf 109960357789828)) (lf 12148170899) (lf 9003002018649834291348) (lf 3457325)) (node (node (lf 117108257235077) (lf 8707836070477622345764) (lf 117108257235077) (lf 117108257235077)) (lf 3825639449) (lf 104576584825608356753915930) (lf 3383707)) (node (lf 972878684850651272) (lf 1564831) (lf 15638241445) (lf 94568469331996)) (node (lf 15771984011) (lf 14564270217) (lf 13724904574675183108148) (lf 7969786148149640167432)))) (node (node (node (node (lf 1204363) (lf 90169349013516) (lf 1204363) (lf 1204363)) (lf 8707709976289488437388) (lf 121509793800333) (lf 7986913337)) (node (node (lf 112711552835723) (lf 108863462883376) (lf 112711552835723) (lf 112711552835723)) (lf 134702591025301) (lf 9076798002144061571270) (lf 3547567)) (node (node (lf 100615582834835) (lf 1044943977012838448) (lf 100615582834835) (lf 100615582834835)) (lf 516147) (lf 15101305037) (lf 100066161770526)) (node (lf 86441664369572064459407374) (lf 46734412161093) (lf 15503777959) (lf 116561118134336))) (node (node (node (lf 13221798021) (lf 1044931880103051278) (lf 13221798021) (lf 13221798021)) (lf 131403384938639) (lf 14430150867) (lf 135255903944894)) (node (node (lf 95667109314694) (lf 135253084520516) (lf 95667109314694) (lf 95667109314694)) (lf 101717107957927) (lf 53332287332377) (lf 3490135)) (node (node (lf 7895918115861830975622) (lf 9076770962947600744504) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362575925) (lf 1826975) (lf 105565196386356)) (node (lf 125356406513796) (lf 5839069255) (lf 7315693645) (lf 127557845606488))) (node (node (node (lf 11208417415) (lf 90170020102166) (lf 11208417415) (lf 11208417415)) (lf 4362477613) (lf 119311307530389) (lf 3424537)) (node (node (lf 46732801187861) (lf 17181884534) (lf 46732801187861) (lf 46732801187861)) (lf 9076653869361651826838) (lf 123709622395033) (lf 3482023)) (node (node (lf 101715094462613) (lf 1108013066178445400) (lf 101715094462613) (lf 101715094462613)) (lf 4228309039) (lf 1990885) (lf 86871619387416)) (node (lf 3825524745) (lf 13490512069) (lf 24696963180) (lf 118756383326216))) (node (node (node (lf 1006739467) (lf 1062977065475473430) (lf 1006739467) (lf 1006739467)) (lf 1089971177462849682) (lf 65426915254295) (lf 3522863)) (node (node (lf 117110136348821) (lf 1108013062688784420) (lf 117110136348821) (lf 117110136348821)) (lf 532537) (lf 1810587) (lf 95667712540696)) (node (lf 1302683) (lf 1441187619047702584) (lf 16443547845) (lf 7084324430306089467934)) (node (lf 59926672416805) (lf 630859) (lf 134706416615604) (lf 7231952413996934955016)))) (node (node (node (node (lf 1409392645) (lf 1044926382410612748) (lf 1409392645) (lf 1409392645)) (lf 91277957943850287122169870) (lf 1504253957554880526) (lf 1693418338862694456)) (node (node (lf 112711552966797) (lf 130853695766576) (lf 112711552966797) (lf 112711552966797)) (lf 9002857885867424759972) (lf 9076798002144061472918) (lf 3211591)) (node (node (lf 118208171548823) (lf 8781623053369664536624) (lf 118208171548823) (lf 118208171548823)) (lf 94905178124558540946620442) (lf 14832738461) (lf 1294366)) (node (lf 999886538786652302) (lf 125907840344261) (lf 15638249672) (lf 10403037198))) (node (node (node (lf 2617319431) (lf 101165002326036) (lf 2617319431) (lf 2617319431)) (lf 8781505959783715651726) (lf 14430134419) (lf 3187075)) (node (node (lf 10134659219) (lf 135253218738246) (lf 10134659219) (lf 10134659219)) (lf 135802505339063) (lf 6510288921) (lf 3375457)) (node (node (lf 7896026205551422750854) (lf 140753059119160) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4094074909) (lf 193520556818524) (lf 116560447045686)) (node (lf 10847144912193109417990) (lf 118210990497927) (lf 130307497500845) (lf 6493893499862860808200))) (node (node (node (lf 1122313) (lf 108861718052886) (lf 1122313) (lf 1122313)) (lf 105564995961004) (lf 134705007206597) (lf 3359007)) (node (node (lf 117108257235091) (lf 7969786163542802956324) (lf 117108257235091) (lf 117108257235091)) (lf 3825655861) (lf 1008925627905540248) (lf 3424633)) (node (node (lf 101715094446217) (lf 1108019664321953908) (lf 101715094446217) (lf 101715094446217)) (lf 12953575599) (lf 133056612319460) (lf 6715425574329711493144)) (node (lf 1333096279248781348) (lf 13490512009) (lf 16577896691) (lf 6789140484234552836104))) (node (node (node (lf 11476787339) (lf 118758262374436) (lf 11476787339) (lf 11476787339)) (lf 93091568025198314593222676) (lf 103367511432038939215052822) (lf 3359031)) (node (node (lf 7822230220957885309074) (lf 9002803832771928522790) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 101717107974297) (lf 1728715) (lf 116558433779736)) (node (lf 10478164998020038606860) (lf 106115691389105) (lf 1892455) (lf 100066161770526)) (node (lf 90673421238059478307651596) (lf 128656552321162) (lf 2023543) (lf 9076626821371245559816)))) (node (node (node (node (lf 10000343173) (lf 96766553096206) (lf 10000343173) (lf 10000343173)) (lf 105015240155303) (lf 15034056904) (lf 17249001711)) (node (node (lf 918828892453707914) (lf 108863999754296) (lf 918828892453707914) (lf 918828892453707914)) (lf 9002857885867424645268) (lf 5973401685) (lf 3408207)) (node (node (lf 100615985488019) (lf 140753059053616) (lf 100615985488019) (lf 100615985488019)) (lf 1548443) (lf 778327) (lf 105564659515436)) (node (lf 1351717) (lf 117111747289221) (lf 15906726091) (lf 15838961772))) (node (node (node (lf 4765048839) (lf 17181081620) (lf 4765048839) (lf 4765048839)) (lf 3288719405) (lf 64327403610181) (lf 3326211)) (node (node (lf 14161207443) (lf 135254426697816) (lf 14161207443) (lf 14161207443)) (lf 135801968418983) (lf 119311441764553) (lf 3490145)) (node (node (lf 48929945346069) (lf 1044953873959813188) (lf 48929945346069) (lf 48929945346069)) (lf 12953559197) (lf 17248821471) (lf 1638472)) (node (lf 126455515504774) (lf 126457260597382) (lf 130307430383788) (lf 7969660047360073564168))) (node (node (node (lf 110511187370119) (lf 17181098006) (lf 110511187370119) (lf 110511187370119)) (lf 3691421747) (lf 8117540287063797563540) (lf 3211559)) (node (node (lf 86321931657349) (lf 1153018272636338212) (lf 86321931657349) (lf 86321931657349)) (lf 3825655833) (lf 761931) (lf 3539321)) (node (lf 972861642219094152) (lf 12819292319) (lf 6778560549) (lf 105563317338136)) (node (lf 11611234443) (lf 15638012101) (lf 1108019665060905138) (lf 6789149491433807593480))) (node (node (node (lf 1155085) (lf 17181212708) (lf 1155085) (lf 1155085)) (lf 99517816152213) (lf 119311441649815) (lf 3473723)) (node (node (lf 1237015) (lf 1044953871946547238) (lf 1237015) (lf 1237015)) (lf 105565532897460) (lf 1810525) (lf 94568469331996)) (node (lf 990878240020267148) (lf 141300197728433) (lf 16577798375) (lf 98967589650476)) (node (lf 97318390243469) (lf 13758980237) (lf 7986667575) (lf 1044953869933281288))))) (node (node (node (node (node (lf 1204357) (lf 1108013060809736200) (lf 1204357) (lf 1204357)) (lf 8707655931444491223180) (lf 13758931085) (lf 16577650871)) (node (node (lf 42334217805837) (lf 135251071254566) (lf 42334217805837) (lf 42334217805837)) (lf 134702859493557) (lf 135804653068487) (lf 3473729)) (node (node (lf 30238650327047) (lf 140753058971686) (lf 30238650327047) (lf 30238650327047)) (lf 516157) (lf 6241820701) (lf 1277980)) (node (lf 10551816850382935736334) (lf 1153027620231119024) (lf 16040911015) (lf 123157382692916))) (node (node (node (lf 13221601413) (lf 1044925283033186318) (lf 13221601413) (lf 13221601413)) (lf 96218744414351) (lf 1728595) (lf 140753999085758)) (node (node (lf 96217938911367) (lf 118760409858116) (lf 96217938911367) (lf 96217938911367)) (lf 93696104730989123407855638) (lf 48934106505241) (lf 3490133)) (node (node (lf 118209782210711) (lf 9076689898154307928120) (lf 118209782210711) (lf 118209782210711)) (lf 1400987) (lf 15101321375) (lf 116559910174766)) (node (lf 98967590576260) (lf 1026937276696404100) (lf 1941613) (lf 127555161251888))) (node (node (node (lf 10134610055) (lf 1044953870738587668) (lf 10134610055) (lf 10134610055)) (lf 4362477615) (lf 102762974708232082422267924) (lf 3211529)) (node (node (lf 29139004497941) (lf 134156257230956) (lf 29139004497941) (lf 29139004497941)) (lf 9076653869361651925158) (lf 123709622493385) (lf 3342691)) (node (node (lf 48929945329673) (lf 1062977069904658520) (lf 48929945329673) (lf 48929945329673)) (lf 4362592311) (lf 1594336947366314084) (lf 85772107743256)) (node (lf 2617548809) (lf 40136939708425) (lf 16040911023) (lf 91268592222216))) (node (node (node (lf 900803497552822404) (lf 7969822184643240591382) (lf 900803497552822404) (lf 900803497552822404)) (lf 16308936883) (lf 1761367) (lf 3359023)) (node (node (lf 117110136316053) (lf 1153040262869221412) (lf 117110136316053) (lf 117110136316053)) (lf 466997) (lf 1827037) (lf 85772107743256)) (node (lf 237595) (lf 1581121) (lf 16443613413) (lf 100066027552796)) (node (lf 1053937981860438154) (lf 15638012041) (lf 134706483601589) (lf 1044931879700398088)))) (node (node (node (node (lf 80273610948740) (lf 96766418878476) (lf 80273610948740) (lf 80273610948740)) (lf 1433647) (lf 8707854107422429315212) (lf 7986683961)) (node (node (lf 95118293049477) (lf 118759067680816) (lf 95118293049477) (lf 95118293049477)) (lf 103915996881045) (lf 8191327264458147414166) (lf 3195205)) (node (node (lf 118207768879251) (lf 1153030368069730352) (lf 118207768879251) (lf 118207768879251)) (lf 516139) (lf 15101304989) (lf 105563719991326)) (node (lf 105014031999119) (lf 11953940561512800755716) (lf 128108541542600) (lf 116561923440716))) (node (node (node (lf 7231862348606289805445) (lf 1062977064938602510) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7010555477762724118670) (lf 16309199059) (lf 17248821441)) (node (node (lf 95668115988618) (lf 17181474884) (lf 95668115988618) (lf 95668115988618)) (lf 101717107957911) (lf 5973385289) (lf 3277145)) (node (node (lf 7896026205551489900690) (lf 1062977067757174840) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 4362575917) (lf 1843297) (lf 116560312827956)) (node (lf 1026919682631049348) (lf 6912925767) (lf 7315693613) (lf 1044912088490803208))) (node (node (node (lf 13355901063) (lf 91269531746326) (lf 13355901063) (lf 13355901063)) (lf 532529) (lf 134704470319301) (lf 3391773)) (node (node (lf 83418980840614172431630340) (lf 7969741127546529169444) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 9076653868811560468630) (lf 1008925627905638600) (lf 3391859)) (node (node (lf 101715094462601) (lf 140753059381336) (lf 101715094462601) (lf 101715094462601)) (lf 4228309023) (lf 1925351) (lf 7084324427007554584600)) (node (lf 3288637449) (lf 128106595147973) (lf 24696963120) (lf 15570370568))) (node (node (node (lf 9597722763) (lf 91270471270436) (lf 9597722763) (lf 9597722763)) (lf 1482805) (lf 65426780905495) (lf 3391797)) (node (node (lf 117110136283269) (lf 140753058955300) (lf 117110136283269) (lf 117110136283269)) (lf 4362543129) (lf 1827027) (lf 98966247473176)) (node (lf 1269907) (lf 1441187619047702576) (lf 16443547813) (lf 94568603549726)) (node (lf 59926672416781) (lf 15772262603) (lf 134706416484532) (lf 7305739390291907379208)))) (node (node (node (node (lf 4630683653) (lf 7969786150348663422988) (lf 4630683653) (lf 4630683653)) (lf 97318524510375) (lf 1504262754990112782) (lf 206716105588792)) (node (node (lf 774704907278172292) (lf 134152230699056) (lf 774704907278172292) (lf 774704907278172292)) (lf 9002857885867424759956) (lf 9076798001593970114710) (lf 3342663)) (node (node (lf 100615582834823) (lf 1153040263674527792) (lf 100615582834823) (lf 100615582834823)) (lf 1564861) (lf 6510338135) (lf 95669054717996)) (node (lf 999903581552459926) (lf 125908377215173) (lf 15638233288) (lf 13154607172))) (node (node (node (lf 4764803079) (lf 118757188632596) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715618958) (lf 16309182611) (lf 3195139)) (node (node (lf 12013707411) (lf 17181491270) (lf 12013707411) (lf 12013707411)) (lf 101717107859607) (lf 5973286937) (lf 3408225)) (node (node (lf 1253401) (lf 9003074058645175894072) (lf 1253401) (lf 1253401)) (lf 4094009373) (lf 193520556818520) (lf 1490998)) (node (lf 100617059360903) (lf 127008023044231) (lf 130307833233612) (lf 1044913188002447368))) (node (node (node (lf 4899020805) (lf 118757322850326) (lf 4899020805) (lf 4899020805)) (lf 12886352046) (lf 121510330671253) (lf 3440927)) (node (node (lf 99516339626131) (lf 1044931881579446308) (lf 99516339626131) (lf 99516339626131)) (lf 35737953558553) (lf 1008925627771322520) (lf 3449251)) (node (node (lf 119307280490633) (lf 140753864818804) (lf 119307280490633) (lf 119307280490633)) (lf 12953575583) (lf 1876069) (lf 7084360455804573614104)) (node (lf 1333096279248764936) (lf 128107668906183) (lf 16577880275) (lf 7969732104954111623176))) (node (node (node (lf 13624270987) (lf 15570599972) (lf 13624270987) (lf 13624270987)) (lf 101716973740197) (lf 119311441748167) (lf 3424567)) (node (node (lf 7822230218758660702340) (lf 1153018272770555942) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106115288719513) (lf 1728667) (lf 117657945423896)) (node (lf 103914386137229) (lf 141300197744825) (lf 7986798663) (lf 105563719991326)) (node (lf 97318390292645) (lf 1679437) (lf 7986896983) (lf 1044942874816839688)))) (node (node (node (node (lf 11074084997) (lf 135249460641806) (lf 11074084997) (lf 11074084997)) (lf 97318524477583) (lf 1671368) (lf 17249001695)) (node (node (lf 918828892453707908) (lf 118759604551736) (lf 918828892453707908) (lf 918828892453707908)) (lf 31339772698647) (lf 48934106603545) (lf 3440975)) (node (node (lf 118208171532435) (lf 9003074054247129382960) (lf 118208171532435) (lf 118208171532435)) (lf 1564851) (lf 6376054815) (lf 116559775957036)) (node (lf 3557138469) (lf 125907840311429) (lf 16040943819) (lf 16510050422))) (node (node (node (lf 9597689991) (lf 7969822183543728963604) (lf 9597689991) (lf 9597689991)) (lf 35737416622125) (lf 48933972254741) (lf 3449251)) (node (node (lf 14161436819) (lf 17181638744) (lf 14161436819) (lf 14161436819)) (lf 135801968418967) (lf 119311441764505) (lf 3514795)) (node (node (lf 31337759301641) (lf 9002983993249698086980) (lf 31337759301641) (lf 31337759301641)) (lf 12685058221) (lf 15101305049) (lf 1671244)) (node (lf 126456052375686) (lf 1035945575462789254) (lf 1957999) (lf 1044916486537379848))) (node (node (node (lf 110511187370117) (lf 1044925283570057238) (lf 110511187370117) (lf 110511187370117)) (lf 3691405331) (lf 9003002018649834406036) (lf 3326247)) (node (node (lf 99516339658901) (lf 1044936279626022948) (lf 99516339658901) (lf 99516339658901)) (lf 4362543157) (lf 778323) (lf 3187075)) (node (lf 972878684850667668) (lf 1564855) (lf 15906709733) (lf 7896161310237346398232)) (node (lf 15772000427) (lf 13490495625) (lf 2007157) (lf 7969741112153366380552))) (node (node (node (lf 24740957888523) (lf 96768163708966) (lf 24740957888523) (lf 24740957888523)) (lf 134702322573477) (lf 135804250415255) (lf 3350935)) (node (node (lf 30238650343447) (lf 1153040263003439142) (lf 30238650343447) (lf 30238650343447)) (lf 864792845495992472) (lf 6510321749) (lf 98966515908636)) (node (lf 990895282651873428) (lf 141300197695665) (lf 15638257863) (lf 112161729380396)) (node (lf 130304007577765) (lf 130305886871749) (lf 16577880279) (lf 9002983960264349253640))))))
set_option maxRecDepth 524288 in
private def p17083 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19f6371869889cb1b9427246758dca19d2000c6df0001174e36785d28a8f1b1c2a346338d8a151a272c6b109c90c5633e8314800318cc000463b8c76000231ec63d000129362b38a4c94cf05ac5334a8d8b0a0ee24fec16d13f927de29089f6933f0d544cf49df8092277a4b1c16b12c503060b780c082f705ac0bd417d82d605f20c1c16b030506560b68194833705b40cd419382da064a4e2c04d1389279602689e48903012424049fb86be27ea4d6c05113592a2e20383a495130c9419082c6950f10b4246420d8216003a103c20706360832542c58907792a0e0228a818b0a0ef24c0c35b1301197e33f865e94ff13a42464a7d855a0ca253dc061000a02b24e2c2c313890ae615c8a798b1606ea2dec5150b7928f62c48a3c8d4b1adc37186a4936301444d84457817213ea228c45708a129de2c18a5a94eb012c1e04a5d8b1629722cec59d09f5121e0aa8a6a879f121c1e7444d889a13ea539c045077929c61e185948cf71b9433d8314856315f41584a6f8b92154c3044a6d8aa617220abc15714d700740314a698afe0f641de44658296019a230c46109d21192533c51302f9298e2a585c8856b0c9411742b194c61822142c28504f20ca20fcc2b1056a07e2240c21f13c1103615783288803103420084fa879f120427d42c18a5218aa15ec2bd05820ca2099c57f079e04ca532c06f0159298e2a6859094c3157c2c84a5f86c60ca252ec2b9037d296e2cd85c893af05344eb4a598afa164252bc1e306511256009849494ab1584529c5810b2127962c089e48aef0d942968628876715dc23483b284030d94296819683f308040fc832894a31a3c34a4a4f8c12160c1c44a4d8b72154c2f544958ab610f41c84493892613bc24a49c780a2271a525c4bf149310b424842cd8baa15b42aa42cb85960c7c1664a478bd6099c2f74a45800e000c0954a43800604b214ec04b07790a6614e8319053126be02889ae948304542958490947f0384289845e947b11ec1dc458f87ba04ce2b1858e825f04cc005812e94771f3c43b81d1114125ee01281a68be70bc417687568bdf17cc2a685ee8b7b0034045897a8b7716f42a585ba94730f942a246658d9a19920d7c571035d114622884fa812f01bc04b4a378baa17b251ac5d50ada17b2519c2b505620ca2518c35b058928be05a812c945b15a44d34a2b816a03da514c06f0135289e2ec826c931705b44c584fa93df0d544f74a258a1614341d44a2386760d641c246778dae19da0c0c16b0301288621785dc943f01bc0554a1d83ba003a50dc3550701286601e83b2942f098c1944a158c1a182c4944a138b0e1552508c7310bc61d02225c44b09f5283e005800d015528360ed822e941700841d34a098aaa175c27d4a078a5e18c2502c57b0b211b561a4836c8c7f18fc36a4a03912222140e188768def1bdc37881090dd128062bd858e93ff17240ed832893fb0454295819a813f14b41b2862a813b0274002809e8d870d7436149f393e614ca4fdc5290c0e18a24fcc169069e03fc0c449f782d20d44051818a93eb14d44f9c36f13e31af435f8688832f05b40cb43898a4a0e224f7c1db04a208d21c4c62f01f70d6431540f581ea001c07d43878ade0a2c0d6406b87120c5c1c3406980d6000c034463980560e8a31bc0010c7218da4f6c59f07e927ae03983fd013527a602789e8933f09444cf464d8dae19324f4c48b1365279e1b1862c93cb0adc0df49e387a6165222ac44f08aa13ea4f0c5810379277e03a8227015127762b0859093b709ac19449d984c60b1a4ebc0b50261275621684fa93a715c401683a493a3175430449cf87a627362bf83bc939702dc194407b82e201ea364c21d042e0ca2357c6c90d5d272603b80aa937f16142c682308cab26fc32a46418c8219624e3c58d077927162c581be938702ec09549638a1e258a4e0c34302fd26fe37286b4937b03ac06c800e93770354072800e9373154c2f649b783b608d20bfc51302fd26d6288845c936716241e049b18b1a0f024d6c58d03811b860b589ac8d371b9434d46738baa17aa321c6430ce51a3e370868e935f16340df46a98dca1aa2350c64f0d6d190632086a08cc71b8c33146ad8d7e1ab2355c63f0d5526b619e818093570cec4cc49658a2a25924d4c19f11ad269e2cd85b8934b076c11849a38afa163a4d0c8a10c2222e22cbc8a11172183c46145958b2a15242cb46cb8c821b2a4cfc33b0701267617c896893370c9411c499983b608224cbc3f109f5265620d873c9327182c45c4991868e25e24c7c6830c9f1b8c327498d8bea16fc3164199814e06624c5c0bd032d19be371866e93130294007498784ba09ca4c2c49d085211124c1c0930342082a4c0c26312ff076c19f832892fb0d0406f837292f706040be834101ed25e612e82a692ef039c0b246c382da044c0cb40b18ada0e9a057c0af001202c2345c6430d1519b6321866c8c6b18d4361854692eb045c0b146698d9a19a2333c6e50ccd25ce05a800e92e305b40cc496f885a117a4b6c68112d71b9432a465b8d7e196a4b4c3390701259e19f820492cb05ac04a8963868606024b0c5190a6905fe0b580e102fd257e2a9854f02da065c08a81130c110dce0b5817e86e30dcc183837092bb059c281833102e514e612385c30b9d14de29c84d90a6d256e16b834706e1) (ReplayFast.packedGroup 6 0xcfc13b8abc977300340984bb7807e06525dac393099611825d9c205176309dc1944baf8a5a0d943164bad81da060a5d5c5c70aa92ea613b820a974f18042aa482d8a2620b2561c1df15852d3e2658b4e974b17145614ba38d160dba5d0c35d06512e7e0ef85a496030d045804b9d82122e6e28f818897330cfc076809503052e5e192820a972b081c10581db04ad2dbe06f834103052d9e1a08372967705ac5b345bd800a16f2582c35f167511e621684788c370cd458245d38c36174a563c33716dd006600c8ac6892b0f2c24a4443802e110a580c51316012e4e1ab86c6833305b40cc417f867a05fa22cc56d08b10efe02883be835f00b40d74b9186ae2d725c7c5010a692dbe2848b6e9653149c2648544961f140c19a84b50a661a845b2482d86e6060403789bc90530d0c59448258c62027a3dac5170a0614ca2aec34102fd102e28f810103110ffe118823500de2c3a155c3ff081613ea154c2ab061a0aa222cc02b08b10e4600c855d07211ece3db882d039620aa3d8c7b303861ec2377c8251052071c3da46e78dce1bbc5c6c0c90dfd1b9e06680cb0dcd29663ce8a590f352a66027848c94b3157c52c84f306462a623d4c7a90f252a6654c862c9717157c54c8b8994b218b23d1c7a30f251ea65c487a88f4b2afc3cd47a38f4a071c3d14b89839a1e925c3c11b02bd2e162c185c897070c9c18e816b02e2026404e802504092e0611280ae87af15941eb4b7f92da0db22c6c0510b191e9e3d281cb0f4d2dd62b4802107be2dd25bec3e70b292dee0b781710042003a5bcc57d0c5926e64dc85b896ef166c2b585b89427166c5094b75880a0e925a9c51b16a52dce1a5836c96e305bc0b8800e96df021c0ba4b6d8ad2159c22d4b6b8cee1a125b4c59f09f52d9e289807709f52d962818b04824b047c092800e96c7124c24b842d09ad2d8621684bd08b92d7e1ae852b024e065a2f8c5510a9217c25aec52b022a065a0c9c35d0246064a5adc6a10a692d6632a853696af02440c14b5589ea13c42484b538316127e32a853288f312fc5a7444588f213ea214c429093e111211bc5290c5108ce11b832104652d460708a669677181c59d4b4f81c211725a6c11902c52d2e1b1862a96930cbc126836a968f17d44f34b458a1e25f25a1c3590c5e2cfa5a0c19f05ce26a41bf88de967f0ce417c8382967b076405182149677046c1644b398a4a1512321c6430c310cce29480fa84eb0ccc0cf82e704e919b610a866d082d26a612589a8817302e459bc5d708712cd62ec80b68cb7196c10a466b8ad606a232dc65b0cd52bde2858af6966713fc2558530966310a424e8470965f149431646438c861b72518c1b714612a861a98aa0965b057c00d8b2b8082019258ec2df16390fe61f683f89653143c4b1837300460224068800e964f15b41d24b258b0e06ea591c50f06e5030621880c09643071c4794b1f8d161b7258ec24f06d5063629080a303192c6e1018b198ad606b257ec33b04a22bf258bc42d091d2c560d982a49627148c261854496230fb420b4b0f8092003a586c33b1605190632084169617149c3614b09894214da583c58907712c16063817296070d64317838494db293c2c18a6c960303b41b94aff86b20e0a57ec35507092bee28789a095ef148c57b4af98a16151257bc4bb0a8919b633686a295eb16245394af38ade06a2578c63f0c312bbe1018aed83be16da4b4c35305e625a20d3c029034d2bae2b281a895d3143c3704ae78a1e0602572c04f07752b8e1a982f707051bb637680a30dd12b8600f81aa8d670f643594179804603e40b5817909f525ce0238972816f02dc13641c18092070218ac2150cd20c5256fc5250c51156e0258a808887110c2ad44538092114a21fc55114d9004600883cb087d2b762b8802d03552b6e1e98ac895a315c45684acd80522b3256cc52b12e12b5e01383a295ab15c401683a895a701cc4f645a18b42079a55cc37b06510a46014829115712b4601683a6959f0fec27d4a8b879a009c5454acd8aca2b2e14481ac9593013c4e64ac78aba0e3a2c9c57f0b252b162b2859095870fbc2d24ac184c60b2255fc3e30b29164e1e9829c87af15fc1eb85928b1b16340de4abd83ee0ca255dc01f00c92ae62b781ac956f139c2484ab58a9206aa559c33f13312ac608780c0955f15940d5443f887e0e42556c04100c12aae2b881ac95530c841044aa780420f7c0324aa5803e069a534c04514d12a8e01f80608d7b037c1a0851506e50dde31883770c59070611685870381114e11686bc886f10dc2ec80c0889b114c2264aa185ee0e0254fc26305252a762c581bc9537078c2aa445988b20ea254cc55f14092a5e1af8328952b16141e04a938a161172548c365151f14b44b8455b8ab60e42500c317059d268619e83729323158c50046e580860192371c51502f9065629681948dbf010c35f46d78a4e0652367c04507751ace02286b28d9b0fc403d46c78a4e25c2362c50f02f91afe11086bd8b0e06f21dfc58d077d1ace2bf83be8d63268446046a7803601820b9c16702e5061e0b48186831705a40c5417582ce05d2346c2d3132106360b4818c831305a40c4419986c2066233cc68d0cf11a6635f86bc8cff1afc353463d8cfe18f2324c67f0c9118ee359863a8cc31b3433046718dae19c22e9c6e30ba5)) (q (ReplayFast.packedGroup 6 0xc5c14a4bbf8a6e27c41b84a1b8672286a523c07506512886281870684cb001c13280db185926b61a089ac91e7099c510465382da194a06bc0d706e507260e488f2927b24f41e389428e1f10d438747e5987a1f92478c5610aca0a5246ec563074d1e3627f878c91ab25b45d0467f8cfe1a22467c02d177d1fce19f88dc8fcb06ac52347df91aa23c40e387e4839330643f081c90fe51f5e46787df03861f5a467c1cf0396233a523cc2d148e0a62558cc9516e51c3e1328ab08e131c24124870e9443179c5104bbd867e2ef264fc4330bfe124264ec50309fe1daa64dc35f0c5932662b483a0992f0c7c18b829a8ee70bb43b94c9586620cbc3b2475f896a1d7a55dc0451575324e32a8188893f146c24f818897632e9c316475f894212ac3af4a97803e2faa47ec283176123e61318a9691bf237c47c81c503a21f8247cc8f9038e1fca46fc8df11a207343ec48e391c61ff40e388fc992311fc0cb45eb8ada17aa5dfc33f004e00ac5df4909864a0c6c14d48f391e61f9c0e68908980f25ac6034c8f8aa210e2121c115098a123a11ec243047927e64b589f897a72f4c194423d847a1c92646c5510a9217aa645c4ab0ef5205e40b81f111a9322628d834b0a6a19540c5477385b61dca643c34917421dba58ac34d16291e3e28084ff0f1d321642b87cd027220da641c2970baa2f8e2b78be28487090c124871699030b643784c7f865e1c825dcc2dd0e6519ee0048bb8847b08f438e46578016000c07c418786a205a40c342a3958e263c5d042118952040432b840a830f25ac33a867b030e084415142ad86520ab41174c7d92ca10823c8c5c70c111e1e3c8878688f3144c23c4c7b8a260602095c0bb06510036006812a98f3023c06e817a98ef0aec17f40bb857e02ea628c34718a1308e0028c2298eb053c0cb40ab800a000c0554c0f9756303a054c01f00c10036006800b015131ce1f58422969714a45a540bb8176289a636c51501ba31b25e7c343179d31c62ca88c498df14ac5244c6d812205f25ecc4f117b110a6065842898d7023c0c14c6985c60dc2628c2d318a131862888c61081d319e046820a98cb17f424e861498c7003400580ac98c30e4c21147918bc61e42525c6071495317e2ed843504d931761ea806298b70b84590861a98b3302444d4c5782020522604c09f044a2a42139c35f1811033606685e304e5196e1ae865a98ab089412a45a1845616824dcc567137100960ed8999040a0094629c56503592a2610b8a8898a31a345b583688a0f0cd428380cd02e5313e1a3836c973b0d3c5ce45ed8a9217b2626c0bb04d9312e0168aaa989315842f64bab800e002c0304a1f8b8a2eaa11ac2350462012450f4c478012000c04d4c4195220d846208384988b0e7407789b49887144420784f508c53106112809e987f30b400f8292948b29140314c3b80fa30ea61ec5650ac20a6261dc0c3030530e625e842d186f0e4c4da4c358ace16e233cc6790db930ce0d282989863162c3044c2f8a5218b2616c2930ade06aa091c42d097a14441c9845a823b048c08e800e985708d41178c298b0e06fa613c2530709302e12a8c0a93ab14444ea4c2586ca2fa2611c0030159168603a85a098432edc03140e98a2a0d040744ba1865e0dba32bc6570c9a05222b7c2930ade0a5a329c2631741192e0ec864a83cf079c19441f58ca607d2095c0470255307e1ab89708cb714ac093819a8c97170c32d40cf8c96033a609c4e708b92de660988a08af715ec5bc4c1d886a123a590c98f06d928c62838a3091af235c59087e68883184c22086169837141c1988a31819205ca47bc03f008608ba08bc11714612376192827f04091fae3f588f7038e237260cc1d3039623e25dbc041176d305e0cb804712e1305603086a7003a05ea5ccc04102552e265028b88955b006c031486f8a262e62313c591140a15f431347c7948a2ab23e2c7c503a2073443747c58f8e07143e24c13910a07343e74c1184fa0ca253dc03f14f5303e0208130953b010c54e4c0d846a08bc2c38bd1808606fa5d6c36317a126b62898bac837329e44d681b9009a124a605c63111353026303862c980f1a041b84b97867e2e5c1494c058b8e279a5e8c5c70b8a2f42601c3630b8e08c4600c58b175d2ffe190820a97fb009c22e415382a6065a5fdc1e106512fe608c8bf7876a124a5fac68706d12fce27484f5081d0306073826501812fc6176837097df13f44be4bed83be0ca2106c11104192fae01f8064979f02545e74bdd8a3e2f72060c10b01812cae0b28b2b02bd28fe25f842d147d2d5e0b7826512fd262605389888ccb18c42bb40e981d22d5a329c6650ca52fa64b8806f177506f602681bc97cf14b43614be592e201d45dd4be38bd60a5a06bc0d701d2003a5f0c52113f12f7e4c7836e97bb0dbc4b6818a97b7035c21c4bd987e22eea531c54914c5262e0cb898b02612f5e13385dc97ab00a40d54bd384ca003a5e8c97f04ce155232dc9f706a2196a5e7c51503052e9e3028ba6953708c45e5823483cf0fbc1f881e6854b2a6c19441b184b60c9415281b104712f360248a5c979701240df4bc983020dcc0118a28978f263c1b84bc5865209dc10149b786c626da5e1c26706512f062a685490c112efe5cb829a977b0ca40ef855497670cfc5d94bbb832e25c402380ac957b) (ReplayFast.packedGroup 6 0xdc4518011159a071c43d40118062221c6738cfb115a012446485591076004401a8013028e010a024cce7006e228c0188887006a33ec4568013038e072c43d8899159a06a441d828b028e232c22180438d26192402d40378062346a006c047031e0032018c04916fa1f4467d88ad008620ec00b80370902207c01881450c8e1a3c0c9414594e2016a01bc04916fa1f4467d88ad008620ec00b8899006e207c01881450d26192402d81cf078e0f2c43d88b507ae22f20a2cb7d03261f4201bc04916fa1f4467d88ad008620ec00b8593116a0f1c01b805b0c8e1a3c2218cf880932df43e880431076051409c88a313ca216a021c0490b02010c3e881d107c60f4c0dd88bc83a3339c02187d10092119c1df8581037721544f281d10379010e024846700860f9c35988bd08ca2152024c049159a21ec0dd87d107ce121a0ddccfb115a279442d81930d221abc55f8a55117a232c1e58141087a12e40e7852f113223341bf8630832733ec4568abf14aa22f424a88ca8093165402483d31169012668e87d1114616041d5879f009227840de81bb103e216c0c9813f07c6058c249875301461d2a3cfcd1d0fa20746451879f03a2074c43d889900522abc629821d04fa25fa68ec3e7003a1b9268dc1cd110d341e2b88aca99f733ec46143d180420f440228064831f02b40c78a469a030f3414e4cfb87ba165267cca551195339e55f88bc99a701cc1fe89ec993305ac294842d080211e2201c40307f6112a62dc007000604c2628c54307c61352350cb210d42341a617c33113e52e8e1718810949714a4525483f907e04e43f8496d865a25b23fbc3c90fed192e120864a9497046c5254ac3897633e2541c35319cd27c62858c2e80870fa4021498b8ac228da495c5b3158523d61ea8a82919f305c4c542ad86b60ab20d8c31f03611a8e64c88ce81af0d0406b44dd865a314226cc5291a1218a220bc43108b90c2e1a484d909ba105c33686a306162e8a408c9f10a65203e68086b48fbf14243ef480d8386241a3f4c5bf168d13b6292862a83e30cc4284817283db13b466941eb83d620440f8880d03da203a3f1c6890d3214d2256c4ad19f51f6e3ed87e311ea071c3f447e3839e070c3f148938f9e22140e3887690f30cd462d41eb83e221e40f5889283e307c40f788708c1b1834495860b126d1836306860f12a1346612e872092f3042416a85fd069e25e25bfcb7f0311345e073896e852f098c17a82969a2b0d843634d138202128c24f4d11816a0dca687c3611a053436251853297270cf42878ae717260dca416c971182e20b2685c51719f5342630185ff0aa9341e25187b4972732cc0118b929427076c11789991426080a682c5250c5e0d643144d038a4e1b1c4b981969a0325ac4fb4b398a1e2ce267fc05f00ba003a011c06f004625ca67ec04b0775166e2cd85850aa933ee27f853299f3148c5434cf791f2182267ac3bd0a9e0fd25fac3490cd22fd20abc5ef146a1172021c04302ad33ce2c08bd092db0b844b64c2f885a12ec22d4ab386b230ba149c32506360a4a555c02d15ba2acc5554a138ad6284a521c007148533c644887cf0396221216fc2df04920dc2458c46f116133be1988cb499db14943124ceb8a522c5a674c5290919337e1a98cde99cf0bcc4ec4cdb896a336a672c35504a22692671c6991751338619b8a3099bf0bcc5604caf995e21f2550c33d15411f860e781c30fc1337617b899e99b733545904cab869632aa5adcb5b158d28361288a0c92db28bc4b68b7293e327c41b64cd985e60e0a4c2c5e313092d7612288d6963f2c7c30c48db8b922eba469c36516b91f6e46d88d303961f6a121c52b0485335e13182f306a60b1266ac6a10a6d32be3e981c711111f163e28cae99a713cc2a24cbd86b232f24d5c251135533463178b38999f215442b4ccd8a46123a56cc35715b1332e17c8a1a941b0d545064cc98a1e15124a2c36116b924fe2738372903307ac40c493d928a0f1c49f493b927a0f241e5893a998f14a427d47f7878a1fda649c51b069e324a662c361032d29f617786d4870b0ce41c242b3856629f2243c043090d304e2168c13162d330e01080b090ab330c42a846d1169330e235846910b526461f0899097572eac07b4acb80522b2a23ec47d15c93306568841b15a9204e0f68812997f15b44b74cbd81e62cfc07c425d8b621cfa0ffc33d02f506a62b281ff0351061e1a5832d04ba0da40c3868099770d24123836f0616085265cc34b0a3627d2325c0a30c9532de1ad8bb0996b0b646274cb38a4e0d5c0cb4465808200742324cb183fa2b7250cc579143132be4398881038e1f2a656c51108b52ea625a853696db03fc1a7849e92df142c25d896e8b6f0cfc1928ba88b3b2db42ce85b6995709345d04ca986c214b4548819702162622653c6cb0d7532961b689f10a6d1b6e169836a8d5b1ab436d457f8afe0ee258ec32d1639328e28b84a10a652e9619a8172809301244f04b4f8a262d3a2dec16b0b792d960f18ba49653142c5944b21866a2d92193c32714b2169c18e82088fbf0cc459047d78fae1f7a650c33702e92c8659081748e1f034c3874a2f8696102a2eec04d145d099e13385e70bb9324e64985348b4b271424641e583ca1692467c8cf074530f649e87fc985b13d4275845e98330cdc0b94295863e))) (q (q (ReplayFast.packedGroup 6 0x10460a470598be0ca2380c3350ed1088e111873a85d714ac08a84ec8487203c4b04223940e0bac5a582eb140e090c3d08c3119ce2eb41fb81db067e068c2da82050df6082c046887d07861e84233822304422f4c44483b5116e286434a868f003222bc4628991195d1bee19f8982824304a409086f485d70bac6278a21140e12646448ce30aed1a8e0738c3885d70bac2978c310486281c45f8c2d01ce30e421142eb940e27ec18188a505d632022b6c3a10ada1a8a20cc61d08311ba62f48baa8d2310b4246804f149110664958d0884871cec20c8731065a090c34887390d6e1b04327868b164220ec63d82e316e6292c374469184861cc462786fb06962c7434486990e5d090e3488731083210b46278a2119ce258435a86b70d821a6c327868b12ba2c8441d8a9101862d7c0508c3904860eac39f851907da1052348c73119ce106425e8c4f0e5e1b04345883b0d221c0220ccc4f0a321c2c38284190e721adc360864f0d16141c3894739989e1cba20ccc4f19ce146438587050a5620d426281150e5e1ad435b86c10d36193c3458507195a2a4405084188e5f28844b047058e0a1ce439782e316662bc435c472f89561c12385cc4f0a32288437f872f0662340c385834b095633ea681cc4f0dfe1cbc67385190a5620d4262811516661ad4360869b0d1633bc3958a910142146420cc60704e610642494cd58a0e12ac66a44198b7e0eac20c4cfb85da20425afcb5f0de133e6281876899ef024c37a4a418922123408c8a808d67045429586b31481339e297842299c711fc100483581ea1b9c5af82ff072220d2665c0f50dce20f239cc5e30dfd1c4e39c872f18f21c4a633c10f02322bb450e8c66995b1ce43828cef0e6932ae198870697170084015815c8deb2e2c046800e8dcf1b9c38286f5018e1cba644c5190a661ad44b5871513ee1ca252fc1db14bd31ee399872b0e1a31e61a58b1c98df18c445f46f399021bca5dcc2ef177127fe2a4854d0a9609b44ff475b8b3e1d5603b83f487231d541c8875a8eab0e443aa4c69825204840074c5d8a5e18c44fd82ff1149313e4b28c318a5e10823aac2ef05c61d523c1c45317bd1d6e3ad82e90f05306e60d8478985b12ac3a04ab789d22ada404cb61146a202260dcb27147d2fe625584b50de92f7e13182ce8b6716d42d9855497172e2c0074b1989fe1d02465cb1911952f5e2da839517e52f1e1f283db005d13b61b084ec97570e6c6564b8b943a1b325a6c9c70ab62692576c11915d9151e0448546967b0464247804502b9110e1a184e9086a110c1b9808f01ed2c960228c5c92e30c8460b8a1c823f14ac1b08971032e047c4c44b15898a2fe257dc2db162929e65928a79156500965c5802495db043c0074acd85ce2bc2538c10f01a2057a533c4c514cd29be50e832894cf003c67f8b4c910f0ed4247463d8406081c2af8aec8bf3002c00180f68bc300745d5444785de2f1c60d42e185c212c406584468ba71d7c4434481866212022a3c08f001d10ae062863d0a8e178421585f90ba5175e2eb80bd08712956360868b18d129462d685d0857b0af42ec8c308027042c068801282eb0cd40ba49e1920e32a24cdc50d0a7a13ea4c3c041026925fe0108164927f13241ce8460926b0b6436a4907868631e247ccc6d195122f645e826c91d3094466548db8c7618ca466c2e70c31232e625840e91871f144618b7883f707dc0fd8328918715945c448bd8aa2154c46d48b581ba023c0ff48ad80d2237a357c50f0d5d229e1cc8460881b0d5419d81db081a267a22dc3dd08b5228e4578543114d22661c984d518591e7e5e18cf68c871d7c268888e84eb09d4173864281732bec574850f02d614941c48d050c5e2ce4669879f017213ea2eeccdf0bba2a0a443c4d1117d064e12381928b07160c537487f8b120f044f4804b032921ee1988c4e90d30cc4084851f16fd219e2198bd690472ebc216852d032a208c24848658b860d4459e485b818e0ba44c3407380e6003a40fc3570a56207c56c483b865a32d2416c08b0122003a404c513085a2022223c32d0bc6111c1b64823892e12f42ad481f8046065a404c4bd08bd1f464de8a668f630cf41ab882c855306cc154479f8a76143c4d08ae902d60e24669844c8cff169c03e89aa888f19fc22347579376003c1ce845c8ea70ee41dd854900060e923a5c3a513e11ace247858905391abe1a1896301120dcc0478d0e8d27143c1a1896301120dcc04783651a051a46093860718dd195611682ce8c93098c17a8b048c8f131c2a246258d1632aa2d2c0ed12dd136e303849288930ce450b4447888e136c22445598c3a08e2276c989033512e61278370892b24d440481cd120d121e32a8b0887672df43e6439185b20b7416a8756807b00f41e283b314a20e42240cbdf02e911a6236846910c9119600780f101ee022463d40298052314a221c343030110f60ed8238863f0c7c4cd43d790ca21a42348866877f00b41c3430b90fe071c3e441d18f62072c0e78822837717f400841a99202200c0e388e88327170c051830b1911063e6718688828b23fc47381c71001012619f88f880870d8c276403995ba00a42304037935e1692018cb2514f21892000c0b300720002008c0111185004e49f8196802300445be87d0802333ec45680110796339a008c031110e) (ReplayFast.packedGroup 6 0xad416744818a1221e219ac5090901033619a80cc90cf17c44ee485b8cea1a32419c68b10470b8c5a446d585c61b523e8c0d301c6003a3e4c4bf150d074616c81d08f8f18642368612834306840074199885a12ec285852703323454052811f137a2ff43e8474f848e09043a7445f8a16117a2b5c56b077110564f782350156203a1d8c3b108291e962fe84dc8b0b00444c988c08ad733f42c289c7046511164c781f0817318bc6828525071205ac2878ae9017233246698444853715ac192829a8e4f05ac1a18a5e8e1b151c4b143b1875e0ec446d46278c9a189a382c5171a191c0619786f5849a32e2329c33f0ca51bbe296836517c91b7e5dd81dd83ba012433d45d38206040438640eb8a5e174a06cc0c301d603640a480fd09d91afe0e788e68d4f26043d083110c61068e19f865303ba0d7c131816d17da068c0d08ba7023a2ebc3c181948c7b0a8c3bb45f383c217ca315c71301ed189e2518c5685470d4468941f58b62093419782a3061e07d22f9c35b142d16d6181877311490b9617285f289cb146c587431185e60c9a0facac7010e07d20c4c5e908c105a634d896b02d20fb420983ab091a124c21380fd09ca0c440c4459f8b3e0fd2077c5e901de30ca2d1c7c9106604e4428459f8b460ca22c6c519171d158664888be812b0d0c04a41d1869e21a20dcc1d10ddd048609081b88abf0cd442d428f851e304225cc0e5127d125e24d8d0a88930d4c224443385da12e2206c32d0e010fce012874287b300fc353432784a2286a180c99f03b60d54128832706762f120c3c2d3030d0b5e1a58b7e856f01ec00742ad8a060cc4408427385ae21ea135c1a312cd08fe25a82ef1949063e0c78a7c84470d2411f8ba083cb09fc105402f873200ba018c3f303c900961118031004a2bf2102c52904e6181c3e34025844600c40128cdd044600c401288e917220d5412881db067614a4618826b0156283c407808d046a2bb430e89ab0866125a0fbc705198d009601282230062094450d835503b60cec0fb8c3107b2296419385a7046a2d94102861d0b8e0a2c0d188670aa907de111803106aa00941288a1b05e60ada012c30103ee088c018835504a20cec29785290c0e30c4012879b13aa0ab420684bd16a9156e25e8a488887049c30388228603088c180803087d329642ad832683ef088c01881f717f230c41ec87a50f310f661aa825114360bcc0ed8bb30dbe16d45d68ab2856f0cec2978887084107de5fc852f0a3231f458c85330d6e193c3738a9b0e0d035648b88ff0386239a018c031044614a41ac862b046e152c31388c480c3053c4494031844600c45c880af0a5201846738c3101aa1afa030c22306b214a40188b91015e0cec67384c515de30c4030857b0b2215942af856103ee230c02e805f07b21bd46338c1c83ef0d641bf82f9056e21d2030c22300622e4467384c515de30c41ac80af067601841c08b79038a07dc0fe805d00be1b3437a8aed0e26057a030c37f05f201842f782b7942212ac44b82450e4d01861bf88b902b233c2018c03100c2088c29483590c5608dc2cf87a113aa30c2018c061044600c415b438386a63362018c52913f600c215bcce717f21e8461888bf12ca332c104833b06b2288c55e8382841332bc0dec3e9118904862c682b9056e124a030c0610b1a088c297852914f209cc3038587037a2d8c24989cb19be12f42f78443041102a6447888303961f32030c223067614a453d842d024229bc25e8ac1110a018405486a708ba280c288863c9583088c1ac85290a5e33c42bd85910ac2048c2104a7b84460d642948bf9024229bc2e488748243088c1ac85290a5e0dfc56088c314f60482560c59500d22de2537c59500d233c243ac883111e22e40e1857b158a21d2513ca2714dd082637380f504112a6e5d287308413284441c4095979e0254104429b8ace0a6a519c485198d284e1ac84d8941b0d4c4ed49ff829e05340178aec846f2e1411b49ab83b61874136849709ee0ca224bc497092213145a6426b941a27bc1aa8251067626ac17b81b7160a09ac1348cf7142526ae128835513de28342c381db135616cc2198c2b135e04644e549ab84a227bc50688e906aa076c19d89ab040a024c0468aed185626bc0d6800b139613dc4ff49cb8a52187424b43018602267a443c1db02da047c0498bc506011f1e11682ca8dbf0d5430e86031535156e2d38b82855b267c12881db067628cc20682ad05662d8c2ad8ce481ab13142168c3901ca03540a688870de91afe61c80e501aa299c00486f48b930f941f18cf0824310841bc837f15b21f1c294860704e6272c35f86df0b0e000c09485c902422b042a583e31641272e303852911860b2c0948b1a8f8f10841bc837f0a5229e44618af107aa0f9c3e389cb03fa07125a5c60715052c860d68a3a96370f9c05481c495e30f941f18b788767227c44188b9039a0eca577c58d0372136e08d84da9597320c66f49cb8926123c5eb841889cf13a4273848e932314a413941218b1a06e40908492930710b422e888500c51176010801d08b922160208045162d21de4e38af50595055e0ab845e906b101c103445982ca11641f541c5914221dc0e28884901f09440ed833b163626aa39cc4f70e091cbe5f9848c8e2705bc4e5456b95de081a104c203159608242b582028e17)) (q (ReplayFast.packedGroup 6 0x22fa06bcce711360c0c0de88a481ab2fe405480d704b20ce41bf80d50a2a2d9c0c080e90e8608a42ee83fd048108a629784d1025e09ec42b40e984b202a4137819301d22c6438a873716da1be2074c99104422d2a06bcbf9015214bc06a851501d22d9c06b863112d208a458c8715049617b2114c34104de064c1b18381051205ac14280a90a5e190c447887109ae0ed444682291546277c1854229868209bc0c98363070205ac142881d057608a42088894857714bc15d4333849e092c38e40d58a6e1adc32780d48577223c2e484d684f71c5408086f681af14542de80d6837b074c0de87d284f309e4477420b8802082a13cc80d123909b661e893b0fee1fea0c8c191122d099e2f4827b0549064635f880081530644054826f1812064a113c3370a0605ca08ec26306721b2466b40ef86c205b4113809e81530644054846704de064c133809f0aee171454880a504023164075826d174e047415d80ee84db0c0c60788a503a61f4a133c19104de064c1b08384844f15dc11585c70f3d08263278a21023e1c1a06ac0d50df1049e50f842f024d06460c88c30838324444a485cb128d06462978631040202a4233826f03260d840b6819115220294053821906722f4c2248c5a832309bc0c98a91014e064419c80a908ce0d84297838112d2275c60781c1045a09b42f48b8919e10706054846712d2316c1378193014e029419c836102da14bc268875f0c861f345e982270396220a093c61d04ce287a092c52d183d047e6508720815330c4054874281ab1c1c3908ce10e8102a608f833904de064c1b0816d0a5e0ecc05280a7084604940548333024e171411581c1044a284c5e981a50a5e108c5fc820901a9049625e8c390936121a054c26f03262fe429784230a560d84092838306fe065c05488b8824b0494100422d845a30045e5412587b60f8c052833906c205b4092847f175e08ac1128bc306520e0450f827904f609dc2b98409178d121e06d800e87672b6408f40a987ce279405443839436087c1d941d9809e076208fc38304de064c3a1852f1862047c3188487093212ac24d8760890f121c45f438384de064c3a1852f0c620e0a24dc42d1889121e21183e311890e0e29583610aee12d42b0419383261be2179c48717390b7619c83828327062c0c9872900ee128c16e835116b2102a16ec2dd05e60ce443a82f111410b76233812f0eea040c16e824505472174429837f10a109060b582630c02187c6418bdb09f5064e0c5872900ee09040c9875d05460d2428b82470942239c3a342a38eba2c041238761092e1b043458bf083270a8c62781930946145c1a4824711ce1d8a151cc4f19f218f2120c18b0e5201dc24d82410e9e1d741a48c9506de1a044b589f70e99090624d82410a0616ac67c8765048e0d4446a8a2e84830a8c120449b8c661d3c2ed83510eba126c58087608937145c27f849b0ea227ca319c5db16020d44205896b0d6a1a0415184970f1a088c3c045db8e9a090458085828483090438286c10d16321c3bb418b83161d0a18ac64f0e0e2b1c39041e787ee30c20c5c5db062a1ca403b8c310a52062c1ac8339004a14bc05780a30f2a27540f38423050330e41408122831700940c545ed8dd62db438d418b86a2146c051818b12d61ad4599864b0f01176e03b87148b5f12ac38f45ab8a061d8a2c1c4ff0ef5090612382410ed90c563a180250629138e06f816b05f20ce41a98263154207ec54f44338fa20592039c529085a1a8c387816b0a2626b45a78025188e13ec1cc807288571b043458432869b17442e785ab0b5e17042158632862b14bc47f407780ee1ca2154c5510bd909b629683650a2204c4467417b86762f9c100810b06ca14b460b8a9102da1bbc6118329144e22f2009c16d120e0d0c00986c3182e30944b88a2702f60ca45d7843f016d08de2ed826c80ef01dc39841d990fe2a545d7407780ee234c5f382010e8603f425081d90e6d07ae265842283bb14b41b2816d013e15dc11b8582826313d409841d98bfa0b6c15486790c2d059e16d861680ef0774296836502da01dc01286de8263144444c846280ef04c4296836502da2a4410086ef1776112403b867b186227543c18bf90df20ce41b2816d0dde0ca412d84490a5a2fa4390816706fe23f40f588db175e17d439a41678e42076454880a106720d941c0823b0e6e1c1c1a68167066e14642e1866d09c60c523c1c3650672309a39aca210e421c1c19b85190a661ad435b86750c9e28c457d873482630ce4296836502da2a443c18201182e1bbc631844902610776296836502da14bc1008bbb03ba23fe11e8c0a83bb00940ee481f955e1f123c1cc310cb714544d0881f030108de4ea83ef046d049e1b2865b1322181c093878291e312843a146df8dbe08023a8c32f0ea1239e2818c2e825705b41b2809f0aee2a440958200831b0d440c6481592f219e463247578a221d5a3d7c7af0396205246dca5b0a92269a418c83111d520de18c8a008b43001c00181348257168409548319206071c40241cd925e24040e688028f7320dc41881410f71225e01583a4910f013c09640f1800603c243dc04d02c519a621982ed163d19664fb80a30cb225ac33486810b8632ea43ac2f304c623c42c88a530afa2a0a215c2610855016e1e1805a90d30ca411482ce856b) (ReplayFast.packedGroup 6 0xbc1378017026e2884049843b01ce1c5428d85330d6e193c39d833905f230fc13187210e0e1cdc08f8227069e01fc041849f16a6041400080ce812728840398019002e1cec19c82f906aa025428d87070a661adc35d864f0d96047c3908741044e01fc04180c5018630fc19282630e6e0d3c24f8b53020e028431d8c0d04760d32039c0c1160200bc060809300e631fc2d78b190de901ce00b8c8b094212cc3a180730e21024e06080d316022c6404940d3802e030406f834106ce00640178709177e0b443b98263187d030604a8a21192a32e4124872081270bb40604019802e006417a82f905a200bc049849901a6037c4be8b0102ba13f407e8c8b01ae324c06a40d78a360b5c19785ae81a70254049801700320be4168873b0a36126464a8ab105ae1a0c07e864f02ba030c4ae8706812b00bc38a40938126005c00c82f90a5e025406b801700320be416880d281af005c00c82f905a200bc3848bbf0eed025625f8c6e8127005c00c82f905ea0b4401788f10e86145c04a8b010126035c67c85330d6a25ac5ce873281af145c64a834b05ae0ab4084876681271c242d5809281ab12ac3c440d396321cec060c51b069631fc40840a982120b5a04ac74309422c6428b80950a661ad44b58b9d0e6d02563848583012714cc360868b17e21dda046c027164d00e6131811700761f4200cc0170126059407180d312ee058c017808d067202541b180390a52006408c81bf118500e609a8039009a207a04ac875002e1924131811700761f4454f8add052e024c64683c107d6339a049c093005e005c04a80e7097e132c0ad859500710256046833906aa005c4ce8093005e02542948019098a230c0df8595042e046451d815b0f360a3a04ac0170a5e133c05483e314762de45ea827d04422f0404a40a982b600e42d087e48127005c131811706b6023419c899d10ea00ec3e8815b052e15bc04985e7143e2de44e280958d9213cc4f3409384c60ce42b7835b19062f8c4ec8a890aa6283411084f3196d0236297863104b21f4c45281d3113500ee0b885f2807328ec5bc804d026a06fc0038ab4805f2a44297803b0cca005c0178039176e14b41b08c75014a1f44049811501aa023400d802115ea1acc04a8c130ce6159c5f9841c812700ec0178bb7002e02943e8852f0cca14b41b08c7501262f04570829905261754079409397ce005a01cc151040100be01d80170a5e00bc1a088d3152218c4077402f9522005c08e852f0076199406b80e906c202940538bcd0fa202a4060898900720514049842d013a00bc35941458a5a2f040a2857b134627444534145828a1d0a01cc28b007102a608e852f007619945e680d706c205b4318882504b208ac47e80a90fd6092c2d741458942238a08ec01701ae0474548412d813a01ea08ec0a5014e10ca074c26302260bd408b819502ca02943e840d7802e2f9c297803b0cca005c54880a7014a1f44296836102a6035c14c82930baa03a4079c60904b2300a074c52f098a108a06bc52f00761994296836101ae2f045c4852f0076005c548822d0a5a0d840a986310929035e00b852f0076199406a85ff034a287c41240d58e1e0baa054c191043e051204ac0e302c2023454b82988127030425f849b05d50236262805f02c100ee00b8361133a14b46548a91043e001c002801705f214bc4618cff0845005e00b826f0326023401d8981140e1e8201dc03b002e02a4012812f01261bdc42e4093940e023600b83f3007609bc0c981db01520d54128831115fa0c0411a8b090c3a1ad4008896b01ae17f43a4403b802e09bc0c9852f0d4e14bc01d8631002e02a41f98025025e217408085b48077005c137819306c62d5c61881db015214bc193825115fa02541808093011a0ffc1f98025001e18742e384a3025e23dc01d88f3024e16cc135403b81e613446424017802e30c200cc5c70c062aca00bc26f0326005c1b18019007612642508743058210b42e286e909b100ee00c88bf157e231200cc26f03260d8c00b852f00321264478842d0a52126c374863103562e2401d837f01aa01a451d40d5867210b437483630502048c2f38a1f1566180c3cd82a4807714bc318801904de064c00b852f143612843a1803b08450066297863100321d0c00b80a904de064c19c80d506fe09940748875025a1e6c08e412d825a06dc0208b7881d308ec09780e9037a0bc415140d580321d0c0548969025e035442b81bd81d2040438a40eb978216e206ac0a9003225a4097826f0326286c3a180e90e2a040442880d5051221340e781c310b21f04679884e81ab02a400b8b0100321d0c4b480e90a5e1354137819314360d8c1f280d481d32c2435a896b0e9a035e5ce86f081ab1d0c09785a301aa035c557871502021f040e7884c81af1c54080885881ab14bc26a83930a22000c0558c2b03c631442978cf114ba06fc2c3854906ee16e42788537081e1adc03e8208803309bc0c98363002e10b429480190dd22e2445c403b82460a3461c4019897a339a00bc3f7015209bc0c9820f06c6035406b80eb19ce0b0429483c31702086c11085c50c52208444484d90076155c1ca88af01d2119c3d0847b08fe22dc42e8a190af21a5434b868f0cbe00641c781b510fa005c14f88fd051e210a06bc26f032603541b180eb13f60e1406b80e997f2)))) (q (q (q (ReplayFast.packedGroup 6 0x4c012840d0e2a0d2c11f40778226004a012c013002e336c3b4401382221be403b801313c2288403b8017004a14bc33285f50e86128400d82e319461ae431f8616802701dc1b2852d04de004c51080250e86006c19680f30e5101de00d80770a0228844b2873e80ef00943a1832d014e0d2c38a401b8e76005e04b8077003623a400b401b80361cc204bc01b00321cc200dc01b012e14b406b409780ee006c0b681110676297c1f9826f0df22f9c1008737017606ea00dc01b012e30c41f98715094604545e7853705d2030c31386b8812f006c08087430a520d6439084b517521aec35c86cb0c7e025a080c01b1862047428a833d09461c5429b81010d6a1adc35c896b0cc61934205830f060e1c84174824b033e052461d81f2823b045400d41138d421c1a00dcc3100362594088401b8df2006c1f984a1003601dc1f9851704de0d6451085330d6e1aec32786cb017e16fc510870702ea19fc2e640bf83b6094420a4077817e01dc296811301af30c408e874301ae336c383411d8d42041438387b10e8102fe08e8113026e02fc398411d823a044c61880250e861a8438a87290e0e0d445e782e90186084208ec7210e2a192c39441158e2a139438341138df2044c03b826f02f60442089c6f90222044c0bf89650f1e00943a185170e2a23c429982f30d721cdc31f84e30e62284446641138e521c5451082428223006c37c402f805e0c7a084c97b034e05f2083c5a11715041628b84ad09fe178c352842881e70d2405340ef822a0572075c61d09210336066875680730bd401c40e9867221d206ac32d01a9039619686d481af0cf432d40bf84de064a054c0bf046d01ce2898808805f0c9415e401b8e4200bc00d817f0152146c07280730a0614d435b83150e7d01ce039801b072602a407285030996146c017817f003214d435b864f0412089c03e80c301ae26e45da40e5805e006c0bf870680e70064398801b005e1654039852f035e19ac4bd81a715e6310c21240d399fe25d400740c18c1a2322039c19f168223ba00dc0730f0212ac00d80c10bc6146c5998acd0d71030603980d28037006c3b780738e8200642f780e519ce00bc3988c2d142201cc26280c10b7634644a840c1867a14541b980c304e901ce00c8c2d0e6202a428d802f01ca1d0c06f8737154208ec0608d1900e503063a1833d0a2a0dcc06180c081cb00643988cd50e0d030627f85170181038e071881703de204a071c8e51032244a017c02f0e75037e2f182d5102900be07180df005e1dfc280851b0fc631e406940e381be006c3b740df81c6037c071801b00321dc416f86890d321632071c02f0e7d037e2808700814f145c05340d5868e1b6a053c4a1174500be39d8721014e145400c80d501c200bc2948c99147e30e425f842d08f2060c51a8317148218b2017c0a9005e2c243a140d5815200bc61685368153006c38a40a78e76029c28180a8814f029c37e832f0696146c1268a2113e903360b880cc81a700643be40a988562582053c01b0ec5029616980a8812f092c17385cf131a185a04ac35f059d01be07c816f08ad006e618806f0402042c2968365182e2a445f38b91012a034c0b680190a5e076405380cd09ea006c654809718c2236c5d7895f01d5006e21780e5073a118462489b900362fca037c0950a5a0d9406980190a5e02940378a9081a72d4447c8be8814b029c0528743012a14bc3328255047a21fc31881dd121e245c089846b10c5029e04a852f03d5029600c80950a5e0294332887f068a0d9429680d2814b00643a18517012a14bc24c8a91014a029c33289bb0a6e035435a40d797e626d206ac6a9040217d428880fd022608342388bc1073a109c51b846281a708040b68111021602ec0668a57065213d40f089bb041a0e74230898b186a318400dc01b18e5033e318812a819b144427d83f10ead01be06684bf085a14ac08a848f0d66012c056812307e201bc4dc8c60819b12fc216852b022a123c1b089fd0d66012c05289bb186d031634080fd10b5025629780950842080408583650a5a305c469816d0a2a23e45ec882d09f61b8459b8664818314c43528984812b1d0406080c5019a335404a40cd818a033466a8076819b03140608a910662045406785070ca2193c338868305c60db418680cc819f13fc00c87190a3212ac29986c10d1632d4395824d019d03160608b910e0613fc06240cf86e20b4410240c580321bf437f824d14aa2582049c5e30125030600c8743092e1adc32787070a0e1cc204ac01917221cb2049c2d518c9020e071805f02c901fe2ea879080e701fc599401984de006403b80730e2901fe65385d080e709bc00c818b0942005c039855d144201fa039c26f003201dc00b807301061d8c35e81e70ef1020e1378017012600640c5808300fd024e5f78c9c8107119c478407f80321ca41a880a316a501ce137801900ee1c54281826f0032062c2338729002e0d44039826305ea1c8447887b5093e1adc36080fd0c9e1a2c60c822301861cec19c8aca80e70d44281846711e2127c0848736805f1894360401980322c040394019803200bc00b8a2100e6039c390807f0e861c5428d870709661cf461c8b5b0e7d01fe250801880e730b400cc073003201fc39d801701be1af40ff8c470b76006c68c806507ca22ea03fc0730032) (ReplayFast.packedGroup 6 0x1cf42ca826c822b057408a413f89ee13d41e78483059d04f641f813d02821eea09dc13b028604fc3de419f93a62b441fd89d4833b26c453a822e83330eb439e419797721bca02cc0590e790656136873c83270e3439e419188ea137c239418f8dc201c20c6c4b70e7900e65ab80388317255c4ac860b129d045608a86f8830f13c42a24183874a32fc1d1417f872e049a0bec363165d05ee0ce81d482f30a1c2f3826682ef130c0ae41758402011c548407980f20ca20adc0f5089a2be2033ca4300cd052617f814882a71d2c4f8802b12dd054653f8544829317bc07a86e7142221020a3c34318d5051619f82070536080a09cc9c508a618b2098c7b71056071c413412b91f6071c470412394c62812090c42d0b39047e181804906090476234892682330d7c5d84117862e2ffa08ac7b9022a04e40a38856822b1f3409e87c0822728f45468cec82230aa41de40a3814619040c64109885a148c1b281990d8e305c59d80ac820b068c484865281ef10b421a80f6820318bc4fd408b86822b9c0458a9100460802079c31306122fd410a40eb871229b468240e586962f72070c50b0c8d035607f80d5030e1a0427089f881bf148416b40dd97a221ec0df40d98b2a1e6a06bc7a70f25034646b87e111a2072c3ec40cf87c2282a062c8b908d622ca017c02f13cd030650886e7109502fe287897d00e102e63018c04814b17f424e8b310d5a059a04fc36315bd026e18b8aa88117143c5b3407396d60a9a008c85511620042038c03b0e86234c0398071012200ec3a1808b0a1e130c2168b5108ba326460d408b80761d0c04884c300e2022c03982fd0b2a17bc358408b932223d426d407380e2024401d87430986148c28785450026017c1f3841b07aa0f7c0398aa50b7617bc2b984db05fa29c4533808d00ef18740188d0880e300ec3a18091098601c403b8523011617bc0098a11013626540578363013e164c2bd858f014a12bc3a040a5927a1ffa04fca110bde1d04257894a813716ec68c88c680ef02440388013015600ec3a18523083628a4362850f098601cc2f785bb02d601dc0528119029a272466384851a32030203bc09100e2004c055803b0e86148c20d8a290d8a130c28780730bde05ac03b8119029a2724519808c80ef0244038801300761d0c20d850f17920c6426180af02c60bf41b189910c0e1952038c09100e2106c2ca803b0e860244261807118da031403b811902c60bf401d87430122130c0388c6d018a01dc08c81630836143c009835f0c0e124c12c809f138e0ad2038c41f00761d0c04d80a502360bf401d87430136029408d81190122130c291850f00e6004c0b280dd15da01c4573831706360964615823d019d01c60b5817713d601c40fb8363047a095406740a5812200ec3a183d30986058c249860705f9027e08481210171026e20f809100761d0c261852300e6026a046c08d014901ce070842d08f201cc1e6848c813717bc01d87430122130c04d811b05fa1ac204dc09100761d0c26180c502ba058c06e809b15ce0c6c17e8607013e2d5415b409b80761d0c04884c302c6057406e801302ee026c03880bf05f9033e2f785bb1422346448f40bf82d600ec3a180910986143c0b1801306be0acc0848259045e02e611e88d6814b252c498860f12a9023650a894d0c2224ca045c0e1147e2d4425f8479011a31b40ae86e301162bb203bc515105a003c03b81808033101c56b4013814a22d401d874317220d0c05c81db06aa006457e8739101e02245768013017e14a40754013814a00ec3a1817f0986004a05cc0a5116a259401d874317220244414841f00761d0c08c800b00122c541da805d14ce02bc05c40c581a2043c0ae4013898a004c2f787870b2a230205cc2b900a5029e05b8726814b024401d87431052002c004890712ca027c20f82fd14cd027e3038b15083d024e12387288077004c01d8b450e8900ee398801b013e1cec01d89c101261cdc38a87210bfa0d1c10080c51045024e1a587370e4225e45b588228077027c39d80a50e8200ec39b871501260d1c4f086dd10661c82052c32d0a3e029c052878a814f037c39b409f8122027c39d8721049a149401d835b0a1e096408489a9033e16542bd8a610836097446c409f8122149401d835b0a1e119c0b5834303b620a44b189651382241c52f837313b6002400581b7087205e41fa8ad30a9626944f3831f171206b40fc803f11bd00ee0488b4500761cc204bc6d7032e0c5c5e4403b8e52025c048803b1616080439b824701fa1e9204bc03b01222e4c39d409180261d1201dc72900761c5407286850c7e1a043338247012227044328720812309bc5088741093a233201dc73b0037004c05c87448033094455040138036004c00c83f308562c2201cc33f05ea00ec01c8263153e045c0d0401380261cc203bc31b0d99009629486070ab5005e1b1860710d22642009c02500260ba409b826f002e3172012c0130e8604143a08013012e009403b852f002e19943a1852d05d218c404f85c50b8e2c242fa8517096a30c428a816b026e14bc35a86b90d52193431f80d90c2a2f3c2ef813109f628242138431073611c423080fd09aa13b40488c4316ee2f1a03bc01b002601dc39440978036004c3a1896d0e2901de196818e804b005c297826f00ee0fcc1a280cf002e)) (q (ReplayFast.packedGroup 6 0x61e0c3809083db07b4048415182a202420c1c1830121054e0a9809082b7056c04842938b4a0242089c1130121042608480908203040404840e181c20242147cb13012103ae07580908117022c048428d93360242145c4b901210a264518090850f345c04842819a0a024213ecac3012109ee4f8809084f32c34048427592de0242136ccb3012109ae660809084d32ca40484267968a0242132cb4301210976573809084a32ba4048424b95ee0242124cb03012109165128090845f0e2404842158a4602420fec53b012106de25d8090832b13240484181898e02420bec4c3012105ae26080908283142c048412f899a024208ec62f012103de20d80908153151404840a78a860242044c5410121014e29f809080a314f4048404d8a1e024201fc50d012100f60be8090805f312422d40238122143c1a18373012200bc1a181db00460d6c389870c804700bc01181bf0aa2029a017c0910026014c00d8023036e0e4417d804d00a200bc1a186af02d61be4044874303020472017c0910686143c1b980910046004c01e800300a201342fc80f709763332011c09100261be404880130046006c17f8391007e00bc1a186af02d6149452f8141015204bc05d8a991385060659a8a5e807f024400986f90046006c357803f01130244097874305fe0e442a185d310d500fe04880130046006c17f83910a8612ec2f78a11127100f6048834303b6143c1b181810e26151a017c09100260d0c287802f00d2131c2f08372805f02440118013068600f40448c15007e011404880130036008c17d802e811f227c429846b113900be048801b0e86004c1a1816b1672149452f802f0722187408e40898122008c01e80130a46014c00e80f7164a123a029c09106862c8a01ec09100260d0c357850f1a222e62011c0910686143c1b980910046023c4b1402392ca024400986f900360c141a186af0a1e0604044819503fa014c38580b5145631a40118887027a00f415f8726827b0244263841e807b02440ed835b047210ec1a1850f0302022400d80130df204f4182816b13da085429e8451007a22040e38872807b1f543ee87ef0fea1fc401e87ec842b2b7c04840538122006c09e8013060a05ac1ad83430a1e0b2c1628269042a1194117831f00a601a430e86231471014e048814100a6131c51e422f81220d0c2878181003604f4009830507b2089402185430281010e0218090832b02441a1850f030202240b581db06b6004c118822f12e61d6c16582150c3a188c2268544831f092c3904071884627ec08d852309861504038805510ee2e1c58b8ccd003a192427a806f031e0064106407193f61504261811b02c60bd417b859500e2292c12284c302ba148c666819509ea2e2c03742458986046c0ae816305ea0bdc0388a4b0cae2a044c840ff94ee341412b40878e7e1c1c0438720814703fc0514013968a004a0ccc1991285068e3178afe80f301e40d142438d26024204bc50f0a4e025a120c24f03b908fe0c686ec846f0f3c58342278a8607da004c89708a215241138009077908d66038a2e845b1e643cb81d90f9d08ae42f87c3038e21820a1cae5028508a65468b070c5900de29189af006e333203cc07909f5089e2a5839b07e9031e3b580c704472e343c2421783a6185a0c8c19903aa064210ac1db06b62604315421183321d0a107c3fb08a108362ca81f68413015459641bd991a023201dc03b0e85027e0de87ce80ff027c03f8042840b07dc015897e837b22a40de88b2815b148c4ea4047815e02b40238cb283c3000c1d341ad8bf6185a08ec3d7023a248c237892c823b11ac08e41418f96227c0a0885282b3284437385ef1071016e287803b16261d0a01cc35b00710006000864500b505561f581f6829f0cec5714055812201540ff816f00ba017c17c82f7029e05640aa83590712341431782031852293c5e082b1086e176421f81ad19fe0784194837b04f1080e1c48cd111ea13a466641ff80aa02440ac841f0a1a33420f5cab71625015602a814f04021c520b7c17102de33fa0b9cb7d03d5015602a859502e507e6292809082e701540ac8173029e1b3c0f5c0c50e85078e19f8b9482e701542ca80910a46053c0ac815502e62c4c0f5802103c62dd45f58407154e1b940228885092633040fc81a5172a045c12b831b0ab107e612c8a0283d701540ac859503ee29cc4e38abb017207aa0fbc8b303e722e40dd88a883d7095c50141e38042060a0b9c4e9156e2bd4666405583c61d0c05f809100aa1c1c20d873b0e7e0cc41a582d10a12093c1b486810d061a1c342896b0c9e198431f8b9d173605cc39b82f50e62075c13887c683c7079c048815500ba078c20d852305a21cec39f834b0662093c1b486850c7e1a1c36586830c9e07c412785cf0e8216fc2e18441168e1ca20f3c0bf0e0d078e2858aa716c1061e2758186817f02fc04841dd848a1c92062c0c510b107661e5873c80af015c39e41d5894e1cf20e9c4a50e79070e1e4873c837b0f1c39e41bb878a1cf2066c4bf019906764df819c81471484051418f96de063a09ec13705c904ee09d813c82d312142eb40cf8ac6033a05cc5290171043e290816881e3002c07840cd885a1a44524810f019900460088cce834b330410341a38b3e13ea0a8c52302a1068624184890555019e02080668287) (ReplayFast.packedGroup 6 0xdc00782f9167e2b5422c8294806f07b401b8be704da04941ab82690216011c01d8c09184500ee00a802901ee0554002803b075203e42a68165189a2ae201bc187002a00a407b8155000a00ec01b82f7029e2b8c0b28163013a06bc18d802b021a034c03d80af043e237a01bc01500520554002828117820a6408382448053001401d8029079a00dc02d804905020be400289b303f2038432b405b86ea0dec17b82f903da001400a814d009e27a41e08551189a0ca40238125026a02f414d85f10315011e03a8219008d00de0148005136200540b28163016a013c4f483c1006e04d413480fe806f0d4c163831915c500a607b800506fe058c02783c10a9e15444f48165016a0df41bc89b100a20224014813502da04943aa84fb0872003c4dd80b7148d00a600a8a830552023200ac28100520052017c11312a100a617b81630586059407480290f8900561588005806e165401b817d000a0504007842d07a60f740178ce90baa09ea002c03702fa017c17c800518a6006c032837f06f60dd40f682a3002a032402d80bb17f6094a032c03707ce017c17c82f700ca0014629886714221f6a032c58113ca06fc32b8176800b00dc02f82f9000a0194575811d00b703dc0be805b054602741ee89fe80cb00dc08e80c880bf00dc0f980370b2215940be83e702c6046c06e87c4806f00dc03b805500be019203bc01d075605f410a8141001e10b43e48ceb0296055a02fc03700ee08bc02f8225025901de058803782fa01dc17c82f70106312c065837f051e092c27485ef142200dc41840cb80ee0be40418c4b05ee05f4065842d006e0342065c5ef142223ac48d81cf1009020e041817700ee0bdc0be8155135e0be4678889306fe0dd40d381ed03d62cd40fd408382fa020a03bc17d02c601dc041c15509160a0203bc17d02c6059405a807702820a6203bc02b023a006c65e401582a22b6c0f5400f84ca003c00a4049822a01540af400f81ce050c07b8195028208541478287085a0aac3878b3d0bd20e641e6800f19d205c40908076802b050c07381950092032c00a897702be020c445805d154e048c0bf401581960124073814301ee1cfc0ca874304ce015417a815d01fa1cec1b886810d061a1c4b5869b0cea193c3658737068e2e7438387150a3a0fb452885fd0fbe07c41b28a8f0b9e17441538015010202842cc826104be0ec2065c04901ce050c0a0819503f202a411d818f0196057412781dd024e0d8c0ed89b7027208c2065c05507ce2282024c1950286039c168897702be020c02e816f154e0f9c091817f1122063c50e8049019505fe12b8259195200e44c3412782fe062409341438286065407381a900aa054a0d4c0e7032a05746388595083e050c1ce80510352084c06641a995ca0ab20c1c1f90151050e2ca80e7032a0aac0a186cf02820a6c27782270151050e0ca80e70556050c0ae4181836e07fa025c5950095038e10380e2825704ac3fd415382ca00845954111842a123c542849081df05f407740e381c61c82078c28d0405032e17682db0e65031e111826f0196031a025c1b701ee08b40aa82ab01b610b40a0821509f60ff4088804b01e21a4412881b701ee05544e3824b12ca097418b831b0c3a08e409ec255047a0762088c1b704f604440aa40db84f6179c21681b70282036c07386e90936085407b89830b2a0554097822d09f504be1f783f10aaa0edc00741238282036c20b4113893a1d02064cafd024608ba059c05709a5027e12c843d04ad01b63a080c90e0d015e02b81b700da06540c08069013e029c089406d830207f409e80d90805015e0c08594806b04bc2ca4009856a271c0a98009120200d40e580570352073448c8ad1077e341c65882751092206c1dc8ae519fa2a34583857510da20bc10288c9054202cc03681b48013054c004879d0afe273400188dd07f602b20a9c595128100263ce88ab0ea608540048183000a000c1de8cf50a920e8422a8152856b1fe40998802846f00fc1fd82368013002431c41e187760ee42a481e080a7014c0fe83fb056a13ec23b83bb0772002c64742b7860a2f7c18142b38566244215ac14103fa112a159c7e703862432156c7cf1172070c45940cf819e24920ecc90b122207643f3428d94e607da101c7cf1172076445441ff842a05044c141f38afa0a020ddc01d075605f401f80f7016210b422e8ceb042609f2096cb91015e017e0be80f700aa017c14c82030346006c2758aed06360cec09640cf925206ec49040b18b2a05f405881f3003902c60ff817d004202c406786b084270854576848505590836125842d083e0fec1464205920220bc109895280cb0474035401d803a0acc0be804500ba083200ec17d00aa019400e815f040a122c5348596840b017c2ca805500be05f4102406580ca0f541f388b2856708540be82b3110a2a9a159c0cf07a222ca0dac6370cba06d2018cb6900610ab601f8171132d048610a8120855710b414d42a5842a327a090c14102410a8e14783d309cd0a7e03882fc837b074c0cc40ff8b1206f2048c0ff0121068e0d180908027004c0484097812e02420bbc177012100de01b8090844f089c048407f80fe024202dc05b012107ae0f5809085372a4c04840ad815a0242101c20301210a666688090808f011c04841a5834a024214bc45f0121))) (q (q (ReplayFast.packedGroup 6 0x5400880f703c2004407b8043005e165415285eb008e001c001839f0222022400e404781ee0054008803706ce271c02a83a70a920a74568804700bd015602180f7002a2a34540804f00130a94004401581ee165407b8043055a004407b80550086330c00a86b080ab03dc03a401581ee010c2ca80130559004607b8595002a004400e405180aa0232025c7430086074c45c401d80861612008c04301ee0054025874303f2012c00e86cf00320fec22a8b7b0082004200ec1f9007e019c0fb801d00a1019e0fc803f0452080c1918051889e2b3a025c1f904fa033434881811502012c3168323041900560fc80150c0603dc2ca8043007e02a420c839b01e100560fc80f7002a1654021803f160e006451a80a9001e18741fd892b08aa014400e401581ee019c2ca801480cf03dc583827b002e0e6c20c401583f203dc021803f015218744958015055a01460fc8043006e0d9c0c0874300320e6c028811900ce065c009808e802b010c07b828b002a010c156408988322cda041c707049e111a03fc16b02522fda03dc1f90b2a074c1148198806f00dc39d402783f2009c200809880ef05040ab4075844e2312038c0db00d101be08e8c4080d700d40b04069836e0aaa026c04d028d019618680f280c303d40ac405f880a20d202ec3ed08250166137830480a30084610402b8b2a006200ec7ad0f26070c3d54019803207da009c05500d1002607b85950012004c0158043006e00740aa8405080e016402883fb00ba017c05687ab03861eb202fc1bd0e8501763c987fb015a084202cc25906660aca028c15504d62e5419f80f50dce1efc42381c3108900760218037005600242ca8155080a101c00e826b00a2095c12c81e30045014600e802b008600242ca8155080e101401b82b3034a0cca00ec02b008600242ca815507f6101c2028037007e01441ce89ad0566232c00e405184ae09644378022806f00dc021c0a7002f005c462403b83f2326a015c01301ee01a2009c0f7002600ac625800f15a100ae0048013006a16540aa801f002b015400a8b2a8027004c00bc0f70b29004e01a80090026005c2038154802f004c01a801501ee0822009c0f70012004c00a8055006a054c0fb4013800a00d407b8155080a00ac12c8b95067e0c7400b8035000a09640098257043a08840aa83fb007e010c028862d138a05745c5820f00dd00ae01a8005056600761038332802f00d407b8155080a0014471812b03861f643f082b304b22e5419f8017000a03dc46f829f0e85005e01a88e311be11ac030822a801303dc004803f00be0a62004c01d0b2a271c55d80170012029c24a40098012165400e8abb0405005e00e8abb0b2a002400b8b07151a006401e802c802f007455d85950012005c01a8202802f007455d85950012005c23e8202802f0074182828304ee0c0c55d8595001200ac1168017005900ae18282770606271c51e8094803b16544e383ab0056017401a8a3d08fa019400e88ad06060adc01d835d015e04c437680590fb21f8412b88d680cb017402fca3d050101762ca802b0756017400ec01d00d1017600480538b2a080a01dc07106b60ada016c25704820762015c9c70d9e2c1c572802d003300d405940098266002400c805d1502000c546821507a2271c015826b033e1ea41c38d0704e900ae2038a81009e2a3410a83d1138e00fc3d188df00a608dc032805f172a0cfc41b82fc803300241e889c700321e8c029802b160e2b94016c03b0e8500ae4e383d10f46014c47188df080e10141fd803f042a019408b805f013e2e5418c8d010a9202b427d83a7027e237c015802d015603bc17d406584b2017e1bf80a8805b1bec19f81db172a308c0028125047e04c200cc3fb001209ac2b8802d0356015c49585550b12006410a80ad0d222dc200cc05707a21d0c00c80050df201640ea87fc803300f412b400b83422b92004c405001600641e889c703922a2c004826b005a06ac1c38d071556015c04d829704ea13bc67e8ae50e861ecc0cd81c103aa0574376400980322a2c1fd83d1071600244e3803f0f46235c10387af03de017c2b58233042a275427d83a709063314055405f96ba1c5a00cc9c707a215242b883bd053a1e8c46b81b9009e08cc02982410fae0014136823e8017271c1e8800b073615c446b8019040e063a005ca810006002c5468215138e0f441d3812f01ae275202ec5690b35016e00d800501ea1d64063811d107901265be8890802b052c00a4035806a029c462403b91c608ac2368807120a071c476401580760f9c01d801500aa057c35882910b2e01740e2858b037e181c00a803b0e860f54062404784ae0d8c04f403b80760eac00e86ce8077005420f81bb02e500560538014805f00fc0c1401596fa2312002c005002a04740d1806b0676094a002c01505ee00140754015802a029c1aa8b3f005e00540ca85ef14222302017c035002b00ec00280150e86015408e822f05020a6413281a301d62f040a0803f067601fc4d38a11005d00ee0028743023a0a64132814f028200fc2f78a110b7600be68c802e8053074c48a4015800a00a400a8265003608bc14c8279145a050401f81af0e86027408980e2802b0474002801502aa00a403582f706b20924075831b033900a6014841f006f00fc14c4029823a005401480f702aa) (ReplayFast.packedGroup 6 0x1419c838500de068c006825314ca02442db40018e76001c02b80010df20bbc0058743001e08ec11a84a906ce096433485df0012000c00086f905de1cfc1b886830c9e1cdc38a82430e0e14240f8861b01860414398400f8006000437c800b0e8612a439f800f03d209342d885bb1225003e00086f900161d0c254888f00061c841f4800f00021be4005874309520bbc1b3892906060c144c08240801f003c53080010df2002c3a184a905de227c00180010df20bbc005874309521cfc45d8011035a1b4c34d851d075e170402e401180061cfc2d485ad00021be4177800b0e8612a421d83670022186430b85f70c6a1b4402c85e48023000c39f85b10e42000437c83670da61b644b586cb145e14e438a872902da076c08f400f8a92154400786050026000437c800b0e8612a41b382570482223a005c0010df2002c3cc818d001e181c03f827d139e1e6a005c00b001f002439b400b801610b40a08607004a0d7c221827d001e278c2cb400f83f203f400180010df20bbc15780790656037c38a400b8006107a004c009000f001c3a0400980121d0c001873f001e002c39081f502121c1a005c00f048600243a1800b068e000c00086f90e7e1c1c284887904e61cc434180150cfa01a41c583f8801f000437c8715049e256c340896b17c1002e005800f00061cfc2d88721000e00243a1834700021be43a0873109021c1c011810901261ca406a8714801f000c39f85b10e42001c2d380090e860d1c00086f905de0cfc00785f50e8200440db86030bfe0d8c00a827500d217a41668a1f173e13e452f817904b609fc0d882a7172e0f6409d4015800e1d0400180010df2005439f4011801e000c39f85b10e42001c2d380090e86000437c87410e52004400ac0c301da1c1c2228272802307e42ff8603085a050419f80030e7e09d403485e9059a077c1f685c301461c540b6824306ca00c45de802703c9003e001873f000e0d9c0048743068e000437c82ef0e8223cc007870704e61f7c341868700fa193c33081f1018609d42f4801301260042009ca1f00790046001873f0b620064390400f800e2c043a0400b80061cfc2d88721000e169c004874300021be417786770d0a09cc41d8cb506e208ec1238011001e002a008c6ff00461c8a007c7f30e0e1c9c394400b99561d0414987308013000437c81030bfa093c26e824f00021be42fe84a9068e0bbc004836b0d0a18fc0b34009800e1d046558b010e61001e000843b000d00060008347001500060008be700121cda005c01500010026000820111a603f43a185fd00121cc434686770d0a2c72004c00111a61d0c2fe8a910142080407e82d900120cc40078729001601cc49a400f801e0614009400b85b21ca404985c300c900261b381e680030d9c05f870700061cfc0fa872100220d9c38a8001067e005c3a186490e6e0b6467786830d0e1a1432786610d9618fc0f880c3049e00642e7800b0b7e266401e80090bea1d0430985df050d0066394800304ae05140d9817a802f0d2c001873f03ea1c8419881d10e6e098c17a835f0072024c1b786810d0625ac3278b9b03e203f406182c505922a7403540018e2a000432c872880031cc438a8c790d06193c283874100061cfc0f880c306960b8c3ef8081010a1a1431f86870d961984340896b066200d409b824f0b9e16fc01e85f500ee184c21682710e86075c0728b9b042e00cc000401383f233144a280fd0e86147400b80a50e81004603e80130032093c0084019868e005e38a801597ce1cda008c367017e000c008873e80270d9c05f80030e7e0d2c1278011866a1c1a005c5a70ba100260fc836704ae0bb422087e90b9d001e001873f0df20bbc25880070696093c1b886870d9600240c985d105c23464398856d0511002600186f9000e093c17783710d0225ac51787430e7e14140b58be10e6e181c4c885bf03f2000c37c896b145e1d0c087873e800f1c5437c8083000e090c390400780061be417783670e7e07a412685b1000e025c2dd808b152217bc508891f126e315463b803b05fd001e001873f03ea1c1a001c0f7006e0d9c0218003000e002c004827b0b2a01c415480f080130044004400b800e005c06c820d0e8600dc0018721049a0d9c021800b06c6188412a80290b861ca2005c04300f61d0a004c59503f2055409e83630451001e021800b000e0022005c0430e86002c1b1807a801700dc1b38003001608f412a804880231b3c015400b83f2000c021803706ce1654005822906c6078409e40078b2a010c0038ae5055a001c572801102d200ac0fc8041007e2dec56740118082001c57280430b2a0064661802100a2018a003c1f90006010c01b83670e4209340038011016201040318aad0042005439785950006010c0098a4d0119005601b804306ce165430381970026033a008c03706ce010c0018721049a001c005c0430b2a0ab2003c1f9007e27a40278ac909060ef454080b9132218b45d782550646001c27d83fb03b1000e0fc8043006e0d9c07b8011002a165402a800313d22b9402784830c5a00ec4f38baf062e0c841918007005a2b44005820a800f02c4522400383f2015407b8015002200dc1b380071322000c539804515ea02c4646862d00c629ac0cb801f009a325c0a440038006010c07b8052800f03dc2ca804a8007)) (q (ReplayFast.packedGroup 3 0xce40d18359023a0e1407d86f915fa086c68c85bb013a1e74142806d010e202a006c001003604740028cca8017000c00080090036047400282dd00c100260fc811d01c2107a003c1f900020a042fa801b023a001437c826d01fa002434f86ab000e181c16e8743199603840c8400780121a7c355869d0cde000400d811d000a1be4003800b0496284439b805b0abe1c1a005c1f904da03f408e80fb000604943ad82810bea0d640028743119e14740a08b310e8100260fc8001023a03ec00181250eb602840b685bf0036001439f8b110a3a1d0c080824b000e17bc0ad80c0800f07e40ba826d024a05b408e80fb06b2) (ReplayFast.packedGroup 1 0x3f2001c001873f07da000408e80fb0b7e001437c800900161cdc006871501461ca2006c1f900060004002801b001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17083 : (runProg 6 (evenMask 217) (s17083,get4 s17083 0) p17083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h60 h62 h64 h72 h80 h84 h103 h104 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u17 := (R (R (R (R Z4041 u8 8) u62 62) u72 72) u126 126)
  have u81 := (R (R (R (R Z4042 u8 8) u62 62) u72 72) u126 126)
  have u33 := (R (R (R (R Z4043 u8 8) u62 62) u72 72) u126 126)
  have u97 := (R (R (R (R Z4044 u8 8) u62 62) u72 72) u126 126)
  have u20 := (R (R (R (R (R Z4797 u8 8) u62 62) u72 72) u84 84) u126 126)
  have u39 := (R (R (R (R (R Z4881 u8 8) u62 62) u72 72) u103 103) u126 126)
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have good : Claims4 f s17083 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6868 u64 64),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1135,Z1957,(R u127 Z3038 127)⟩,⟨⟨Z256,(R (R Z7412 u16 16) u80 80),Z256,Z256⟩,Z1343,Z2229,Z3614⟩,⟨⟨Z519,(R Z7618 u52 52),Z519,Z519⟩,(R (R Z1463 u84 84) u124 124),(R u45 Z2331 45),(R (R Z4756 u8 8) u72 72)⟩,⟨(R Z721 u80 80),(R Z1653 u80 80),(R u113 Z2605 113),(R (R Z5492 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1181,(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),(R u127 Z3246 127)⟩,⟨⟨Z300,(R (R (R Z7438 u16 16) u52 52) u80 80),Z300,Z300⟩,Z1380,(R u60 Z2248 60),Z3684⟩,⟨⟨Z554,(R Z7691 u52 52),Z554,Z554⟩,(R u93 Z1490 93),(R u45 (R u39 Z2397 39) 45),(R (R (R (R Z4811 u8 8) u62 62) u72 72) u126 126)⟩,⟨Z926,(R Z1759 u97 97),(R u113 Z2720 113),(R (R (R Z6346 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7245,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u56 Z1205 56),Z2152,Z3335⟩,⟨⟨Z455,(R (R (R Z7476 u16 16) u52 52) u80 80),Z455,Z455⟩,Z1404,Z2273,Z3764⟩,⟨⟨Z574,(R Z7754 u52 52),Z574,Z574⟩,(R u93 Z1532 93),(R u104 Z2475 104),(R (R (R (R Z4887 u8 8) u62 62) u72 72) u126 126)⟩,⟨(R Z988 u81 81),(R (R Z1817 u97 97) u103 103),(R u56 (R u39 Z2793 39) 56),(R (R Z6764 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z7326 u52 52),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,(R u29 Z1267 29),Z2186,Z3512⟩,⟨⟨Z498,(R Z7533 u52 52),Z498,Z498⟩,Z1425,(R u45 Z2304 45),Z3868⟩,⟨Z615,(R u93 Z1593 93),(R u113 Z2550 113),(R (R Z5040 u62 62) u126 126)⟩,⟨(R u93 Z1082 93),Z1860,(R u60 Z2949 60),(R Z6812 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6873 u52 52) u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1145,(R u104 Z1966 104),(R Z3049 u124 124)⟩,⟨⟨Z281,(R (R (R Z7422 u16 16) u64 64) u80 80),Z281,Z281⟩,Z1347,Z2233,Z3618⟩,⟨⟨Z531,(R Z7637 u52 52),Z531,Z531⟩,(R u29 Z1469 29),(R u45 Z2338 45),(R (R Z4769 u8 8) u72 72)⟩,⟨(R Z747 u16 16),(R Z1658 u80 80),(R u113 Z2615 113),Z5656⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7095,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1187,(R u45 Z2084 45),(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R Z347 u72 72),(R (R (R Z7447 u16 16) u52 52) u80 80),(R Z347 u72 72),(R Z347 u72 72)⟩,Z1384,(R u60 Z2252 60),Z3716⟩,⟨⟨Z558,(R Z7712 u52 52),Z558,Z558⟩,(R (R u93 Z1499 93) u125 125),(R u127 (R u109 Z2420 109) 127),(R (R (R (R Z4824 u8 8) u62 62) u72 72) u126 126)⟩,⟨(R (R Z931 u81 81) u84 84),(R Z1763 u97 97),(R u56 Z2737 56),(R Z6510 u52 52)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7278 u52 52),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u20 Z1212 20),Z2162,Z3359⟩,⟨⟨Z472,(R (R Z7481 u16 16) u80 80),Z472,Z472⟩,Z1409,Z2281,Z3823⟩,⟨⟨(R Z588 u16 16),(R Z7819 u52 52),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u29 Z1555 29),(R u113 Z2506 113),Z4925⟩,⟨(R u20 Z994 20),Z1827,(R (R Z2836 u103 103) u120 120),(R (R Z6781 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z7351,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,(R u93 Z1292 93),Z2197,Z3540⟩,⟨⟨Z502,(R Z7552 u52 52),Z502,Z502⟩,(R u60 Z1429 60),(R u109 Z2314 109),(R (R Z4734 u8 8) u72 72)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z1627 u16 16),(R u113 Z2554 113),(R (R Z5146 u62 62) u126 126)⟩,⟨Z1095,Z1864,Z2992,Z6826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6941 u16 16) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1160,(R u39 Z1996 39),(R u60 Z3068 60)⟩,⟨⟨Z291,(R (R (R Z7428 u16 16) u52 52) u80 80),Z291,Z291⟩,Z1353,Z2238,Z3637⟩,⟨⟨Z543,(R Z7667 u52 52),Z543,Z543⟩,(R u29 Z1476 29),(R u109 Z2360 109),(R (R Z4774 u8 8) u72 72)⟩,⟨Z768,(R Z1736 u33 33),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z5845 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7173 u16 16) u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1196,(R u109 Z2116 109),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z7454 u16 16) u80 80),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,Z1390,(R u60 Z2258 60),Z3733⟩,⟨⟨Z562,(R Z7720 u52 52),Z562,Z562⟩,(R u29 Z1503 29),(R (R Z2456 u40 40) u64 64),(R (R (R (R Z4836 u8 8) u62 62) u72 72) u126 126)⟩,⟨Z936,(R u39 Z1783 39),(R u56 Z2750 56),Z6734⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7295 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1229,Z2171,Z3454⟩,⟨⟨Z486,(R Z7495 u52 52),Z486,Z486⟩,Z1413,(R Z2291 u124 124),Z3842⟩,⟨⟨Z600,Z7824,Z600,Z600⟩,(R u29 Z1567 29),(R u113 Z2512 113),(R (R Z4964 u62 62) u126 126)⟩,⟨(R u20 Z1003 20),Z1848,(R (R u56 (R (R Z2866 u40 40) u52 52) 56) u64 64),(R (R Z6791 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7399 u16 16) u80 80),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1327,Z2212,Z3566⟩,⟨⟨Z506,Z7571,Z506,Z506⟩,(R u60 (R u20 Z1433 20) 60),(R u109 Z2319 109),(R (R Z4739 u8 8) u72 72)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z1631 u16 16) u64 64),(R u113 Z2558 113),(R (R Z5245 u62 62) u126 126)⟩,⟨Z1114,(R u109 Z1906 109),(R Z2996 u124 124),Z6832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z7017,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1177,(R (R u39 Z2002 39) u40 40),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩,⟨⟨(R Z295 u72 72),(R (R Z7432 u16 16) u80 80),(R Z295 u72 72),(R Z295 u72 72)⟩,Z1357,Z2242,Z3672⟩,⟨⟨Z547,(R Z7673 u52 52),Z547,Z547⟩,(R u93 Z1485 93),(R u45 (R u39 Z2384 39) 45),(R (R Z4800 u8 8) u72 72)⟩,⟨(R Z774 u80 80),Z1753,(R u49 Z2682 49),(R (R Z6322 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7199 u16 16) u80 80),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1200,(R Z2133 u97 97),Z3320⟩,⟨⟨(R u65 Z441 65),(R (R (R Z7468 u16 16) u52 52) u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1395,Z2264,Z3760⟩,⟨⟨Z567,(R Z7731 u64 64),Z567,Z567⟩,(R u93 Z1527 93),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z4852 u8 8) u72 72)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z1812 u97 97) u103 103),(R (R Z2782 u120 120) u126 126),(R (R Z6749 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z7301 u16 16) u52 52) u80 80),(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R (R Z1253 u72 72) u84 84) u120 120),Z2182,Z3464⟩,⟨⟨Z492,Z7507,Z492,Z492⟩,(R u60 Z1420 60),(R u45 Z2297 45),Z3862⟩,⟨⟨Z611,(R (R Z7842 u52 52) u64 64),Z611,Z611⟩,(R u127 (R u93 Z1583 93) 127),(R u49 Z2528 49),(R (R Z4989 u62 62) u126 126)⟩,⟨(R u29 Z1044 29),Z1854,(R u113 Z2934 113),(R Z6800 u52 52)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7406 u16 16) u80 80),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1336,Z2218,Z3579⟩,⟨⟨Z510,(R Z7582 u52 52),Z510,Z510⟩,Z1451,(R u109 Z2326 109),(R (R (R (R Z4749 u8 8) u62 62) u72 72) u126 126)⟩,⟨Z715,Z1641,(R u49 Z2591 49),(R (R Z5283 u62 62) u126 126)⟩,⟨Z1124,(R Z1945 u40 40),(R u60 Z3003 60),Z6843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6869 u52 52),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1142,(R u104 Z1961 104),(R u127 Z3042 127)⟩,⟨⟨Z264,(R (R Z7416 u16 16) u80 80),Z264,Z264⟩,Z1344,Z2230,Z3615⟩,⟨⟨Z522,(R Z7620 u52 52),Z522,Z522⟩,(R (R Z1464 u84 84) u124 124),(R u45 Z2333 45),(R (R Z4757 u8 8) u72 72)⟩,⟨Z722,(R Z1655 u80 80),(R u113 Z2612 113),Z5587⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7082,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1183,(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R u127 Z3254 127)⟩,⟨⟨(R u39 Z320 39),(R (R Z7442 u16 16) u80 80),(R u39 Z320 39),(R u39 Z320 39)⟩,Z1381,Z2249,Z3688⟩,⟨⟨Z555,Z7698,Z555,Z555⟩,(R u93 Z1491 93),(R u109 Z2409 109),(R (R Z4813 u8 8) u72 72)⟩,⟨Z927,(R Z1760 u97 97),(R u113 Z2726 113),(R Z6378 u52 52)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7247 u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u20 Z1206 20),Z2156,Z3339⟩,⟨⟨Z459,(R (R (R Z7477 u16 16) u52 52) u80 80),Z459,Z459⟩,Z1406,Z2275,Z3765⟩,⟨⟨Z575,(R Z7776 u52 52),Z575,Z575⟩,(R u93 Z1534 93),(R u104 Z2478 104),(R (R (R (R Z4892 u8 8) u62 62) u72 72) u126 126)⟩,⟨(R u20 Z990 20),Z1818,(R u56 (R u39 Z2797 39) 56),(R Z6773 u52 52)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z7342 u64 64),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u93 Z1281 93),Z2187,Z3528⟩,⟨⟨Z499,(R Z7546 u52 52),Z499,Z499⟩,(R u60 Z1426 60),(R u45 Z2309 45),Z3875⟩,⟨(R Z616 u80 80),(R u127 (R u93 Z1594 93) 127),(R u113 Z2551 113),(R (R Z5071 u62 62) u126 126)⟩,⟨(R u93 Z1083 93),(R u104 Z1861 104),(R u60 Z2962 60),Z6815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6912,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1146,Z1967,(R u60 Z3055 60)⟩,⟨⟨Z282,(R (R Z7423 u16 16) u80 80),Z282,Z282⟩,Z1348,Z2235,Z3619⟩,⟨⟨Z539,(R Z7646 u52 52),Z539,Z539⟩,(R u29 Z1470 29),(R u109 Z2356 109),(R (R Z4771 u8 8) u72 72)⟩,⟨(R Z748 u16 16),Z1712,(R u113 Z2616 113),(R (R Z5691 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7101 u52 52),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1190,(R u45 Z2089 45),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z7448 u16 16) u80 80),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,Z1385,(R u60 Z2254 60),Z3719⟩,⟨⟨Z559,Z7713,Z559,Z559⟩,Z1500,(R u109 Z2421 109),(R (R Z4826 u8 8) u72 72)⟩,⟨(R (R Z932 u81 81) u84 84),Z1765,(R u56 Z2738 56),(R Z6578 u52 52)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7291 u64 64),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u56 (R u20 Z1214 20) 56),Z2164,Z3412⟩,⟨⟨Z475,(R (R Z7486 u16 16) u80 80),Z475,Z475⟩,Z1410,Z2283,Z3829⟩,⟨⟨Z593,(R Z7820 u52 52),Z593,Z593⟩,(R u29 Z1556 29),(R u113 Z2507 113),Z4931⟩,⟨(R u20 Z995 20),Z1833,(R u56 Z2844 56),(R (R Z6782 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R Z7352 u64 64),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,(R u93 Z1293 93),Z2198,Z3542⟩,⟨⟨Z503,(R Z7554 u52 52),Z503,Z503⟩,(R u20 Z1430 20),(R u109 Z2315 109),(R (R Z4736 u8 8) u72 72)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z1628 u64 64),(R u113 Z2555 113),(R (R Z5176 u62 62) u126 126)⟩,⟨Z1107,Z1868,(R (R Z2993 u124 124) u126 126),(R Z6828 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6952,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1167,(R (R u39 Z1998 39) u40 40),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩,⟨⟨Z292,(R (R Z7429 u16 16) u80 80),Z292,Z292⟩,Z1354,Z2239,Z3641⟩,⟨⟨Z544,Z7668,Z544,Z544⟩,(R u29 Z1477 29),(R u109 Z2362 109),(R (R Z4777 u8 8) u72 72)⟩,⟨(R Z771 u80 80),Z1749,(R (R Z2678 u84 84) u124 124),(R Z6006 u52 52)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z7190 u16 16) u80 80),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1197,(R u109 Z2121 109),Z3317⟩,⟨⟨(R u1 Z408 1),(R (R (R Z7455 u16 16) u52 52) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1391,(R u60 Z2259 60),Z3756⟩,⟨⟨Z563,(R Z7721 u52 52),Z563,Z563⟩,(R u29 Z1505 29),(R (R Z2458 u16 16) u64 64),(R (R Z4838 u8 8) u72 72)⟩,⟨(R u20 Z941 20),(R Z1789 u33 33),Z2770,Z6735⟩⟩,⟨⟨⟨Z139,(R (R Z7296 u16 16) u80 80),Z139,Z139⟩,(R (R (R Z1250 u72 72) u84 84) u120 120),Z2175,Z3455⟩,⟨⟨Z488,Z7498,Z488,Z488⟩,Z1414,(R Z2292 u124 124),Z3858⟩,⟨⟨Z601,(R Z7833 u52 52),Z601,Z601⟩,(R u93 Z1580 93),(R u113 Z2515 113),Z4973⟩,⟨(R u20 Z1006 20),(R u104 Z1850 104),Z2916,(R (R (R Z6792 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7400 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1330,Z2213,Z3570⟩,⟨⟨Z507,(R Z7572 u52 52),Z507,Z507⟩,Z1440,(R u109 Z2321 109),(R (R Z4740 u8 8) u72 72)⟩,⟨(R Z694 u16 16),(R (R Z1632 u16 16) u64 64),Z2574,Z5247⟩,⟨Z1116,(R u109 Z1917 109),(R (R Z2998 u124 124) u126 126),(R Z6833 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7022 u52 52),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1178,(R u104 Z2067 104),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z296 u72 72),(R (R (R Z7433 u16 16) u64 64) u80 80),(R Z296 u72 72),(R Z296 u72 72)⟩,Z1358,Z2243,Z3680⟩,⟨⟨Z548,(R Z7675 u52 52),Z548,Z548⟩,(R u93 Z1486 93),(R u45 Z2386 45),(R (R Z4801 u8 8) u72 72)⟩,⟨Z776,Z1755,(R u113 Z2708 113),(R (R (R Z6326 u16 16) u52 52) u80 80)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7200 u16 16) u80 80),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1201,Z2136,Z3325⟩,⟨⟨(R u65 Z446 65),(R (R Z7469 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1396,Z2269,Z3761⟩,⟨⟨Z568,(R Z7735 u52 52),Z568,Z568⟩,(R u93 Z1528 93),(R u104 Z2466 104),(R (R (R (R Z4857 u8 8) u62 62) u72 72) u126 126)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z1813 u97 97) u103 103),(R (R Z2784 u120 120) u126 126),Z6753⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z7305 u16 16) u80 80),(R Z163 u8 8),(R Z163 u8 8)⟩,Z1254,Z2183,Z3465⟩,⟨⟨Z495,Z7509,Z495,Z495⟩,(R u60 (R u20 Z1422 20) 60),(R u45 Z2298 45),Z3863⟩,⟨(R Z612 u80 80),(R u93 Z1590 93),(R u49 Z2530 49),Z4991⟩,⟨(R u93 Z1070 93),(R u104 Z1855 104),(R u113 Z2939 113),Z6803⟩⟩,⟨⟨⟨Z244,(R (R Z7409 u16 16) u80 80),Z244,Z244⟩,Z1337,Z2223,Z3589⟩,⟨⟨Z511,(R Z7599 u52 52),Z511,Z511⟩,(R Z1460 u84 84),(R (R u109 Z2328 109) u125 125),(R (R Z4751 u8 8) u72 72)⟩,⟨(R Z718 u80 80),Z1643,(R u113 Z2602 113),(R (R Z5296 u62 62) u126 126)⟩,⟨Z1132,(R u104 Z1951 104),(R u60 Z3007 60),(R Z6850 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6871 u52 52),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1143,(R u104 Z1962 104),(R u127 Z3043 127)⟩,⟨⟨Z265,(R (R (R Z7417 u16 16) u52 52) u80 80),Z265,Z265⟩,Z1345,Z2231,Z3616⟩,⟨⟨Z524,(R Z7621 u52 52),Z524,Z524⟩,(R (R Z1465 u84 84) u124 124),(R u45 Z2334 45),(R (R Z4761 u8 8) u72 72)⟩,⟨Z724,(R Z1656 u80 80),(R u113 Z2613 113),(R (R Z5636 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7083,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1184,(R (R u104 (R Z2082 u72 72) 104) u120 120),(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z340,(R (R (R Z7443 u16 16) u64 64) u80 80),Z340,Z340⟩,Z1382,(R u60 Z2250 60),Z3708⟩,⟨⟨Z556,(R Z7699 u52 52),Z556,Z556⟩,(R u93 Z1493 93),(R u127 (R u109 Z2411 109) 127),(R (R Z4815 u8 8) u72 72)⟩,⟨Z929,(R Z1761 u97 97),(R Z2731 u125 125),(R Z6426 u52 52)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7259 u52 52),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 (R u20 Z1208 20) 56),Z2159,Z3351⟩,⟨⟨Z466,(R (R (R (R Z7478 u16 16) u52 52) u64 64) u80 80),Z466,Z466⟩,Z1407,Z2277,Z3773⟩,⟨⟨Z579,Z7779,Z579,Z579⟩,(R Z1552 u126 126),(R Z2484 u80 80),(R (R (R (R Z4896 u8 8) u62 62) u72 72) u126 126)⟩,⟨(R u20 Z991 20),Z1820,(R u127 Z2828 127),(R (R Z6779 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z7344,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,(R u93 Z1286 93),Z2188,Z3531⟩,⟨⟨Z500,Z7547,Z500,Z500⟩,(R u20 Z1427 20),(R u45 Z2312 45),Z3881⟩,⟨(R Z617 u80 80),(R u127 (R u93 Z1595 93) 127),(R u113 Z2552 113),(R (R Z5100 u62 62) u126 126)⟩,⟨(R u93 Z1088 93),(R u104 Z1862 104),(R Z2971 u62 62),Z6822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6932 u16 16) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1147,Z1968,(R u60 Z3056 60)⟩,⟨⟨Z283,(R (R Z7425 u16 16) u80 80),Z283,Z283⟩,Z1349,Z2236,Z3620⟩,⟨⟨Z541,(R Z7654 u52 52),Z541,Z541⟩,(R u29 Z1473 29),(R u109 Z2357 109),(R (R Z4772 u8 8) u72 72)⟩,⟨Z750,Z1723,(R u113 Z2617 113),(R (R Z5736 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7112 u52 52),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1193,(R u109 Z2110 109),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z7451 u16 16) u80 80),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1388,Z2255,Z3722⟩,⟨⟨Z560,Z7716,Z560,Z560⟩,(R u29 Z1501 29),(R u127 (R u109 Z2424 109) 127),(R (R Z4827 u8 8) u72 72)⟩,⟨(R (R Z933 u81 81) u84 84),(R u39 Z1770 39),(R u56 Z2746 56),(R Z6630 u52 52)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7293 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u56 Z1216 56),Z2166,Z3434⟩,⟨⟨Z478,(R (R (R Z7488 u16 16) u64 64) u80 80),Z478,Z478⟩,Z1411,Z2286,Z3830⟩,⟨⟨Z594,(R Z7821 u52 52),Z594,Z594⟩,(R u29 Z1564 29),(R u113 Z2508 113),(R (R Z4935 u62 62) u126 126)⟩,⟨(R u20 Z997 20),(R u104 Z1845 104),(R (R u56 (R (R Z2861 u40 40) u52 52) 56) u64 64),(R (R Z6786 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7383 u52 52),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1304 u81 81),Z2199,Z3543⟩,⟨⟨Z504,(R Z7555 u52 52),Z504,Z504⟩,(R u60 (R u20 Z1431 20) 60),(R u109 Z2317 109),(R (R Z4737 u8 8) u72 72)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z1629 u16 16) u64 64),(R u113 Z2556 113),Z5211⟩,⟨Z1108,(R u45 (R u39 Z1873 39) 45),(R (R Z2994 u124 124) u126 126),Z6829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6965 u52 52),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1172,(R (R u39 Z1999 39) u40 40),(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z293,(R (R Z7430 u16 16) u80 80),Z293,Z293⟩,Z1355,Z2240,Z3644⟩,⟨⟨Z545,Z7669,Z545,Z545⟩,(R u29 Z1483 29),(R u109 Z2364 109),(R (R (R (R Z4782 u8 8) u62 62) u72 72) u126 126)⟩,⟨(R Z772 u80 80),Z1750,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z6110 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7191 u16 16) u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1198,(R u109 Z2122 109),Z3318⟩,⟨⟨(R u65 Z434 65),(R (R Z7459 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1393,(R u60 Z2261 60),Z3758⟩,⟨⟨Z564,(R (R Z7722 u52 52) u64 64),Z564,Z564⟩,(R u29 Z1506 29),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z4842 u8 8) u72 72)⟩,⟨(R Z962 u17 17),Z1800,Z2779,Z6736⟩⟩,⟨⟨⟨Z141,(R (R Z7298 u16 16) u80 80),Z141,Z141⟩,(R (R Z1251 u72 72) u120 120),Z2179,Z3460⟩,⟨⟨Z489,Z7505,Z489,Z489⟩,(R u60 Z1417 60),(R Z2293 u124 124),Z3860⟩,⟨⟨Z605,(R Z7840 u52 52),Z605,Z605⟩,(R u93 Z1581 93),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z4979⟩,⟨(R (R u20 Z1011 20) u52 52),(R u104 Z1851 104),(R u113 Z2921 113),Z6795⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7404 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1333,Z2214,Z3572⟩,⟨⟨Z508,Z7575,Z508,Z508⟩,Z1442,(R u109 Z2322 109),(R (R Z4744 u8 8) u72 72)⟩,⟨(R Z695 u16 16),Z1637,Z2575,(R (R Z5256 u62 62) u126 126)⟩,⟨Z1119,(R (R Z1920 u97 97) u103 103),Z2999,Z6837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z7070 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1179,(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u127 Z3242 127)⟩,⟨⟨(R Z297 u72 72),(R (R Z7435 u16 16) u80 80),(R Z297 u72 72),(R Z297 u72 72)⟩,Z1359,(R u60 Z2245 60),Z3682⟩,⟨⟨Z550,(R (R Z7677 u52 52) u64 64),Z550,Z550⟩,(R u93 Z1487 93),(R u45 (R u39 Z2393 39) 45),(R (R Z4802 u8 8) u72 72)⟩,⟨Z883,Z1756,(R u113 Z2713 113),(R (R Z6330 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u20 Z1202 20),Z2150,Z3327⟩,⟨⟨(R u65 Z447 65),(R (R Z7472 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1401,Z2270,Z3762⟩,⟨⟨Z569,(R Z7748 u52 52),Z569,Z569⟩,(R u93 Z1529 93),(R u104 Z2469 104),(R (R (R (R Z4866 u8 8) u62 62) u72 72) u126 126)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z1814 u97 97) u103 103),(R (R Z2786 u120 120) u126 126),Z6757⟩⟩,⟨⟨⟨Z176,(R (R (R Z7306 u16 16) u64 64) u80 80),Z176,Z176⟩,(R u29 Z1255 29),Z2184,Z3500⟩,⟨⟨Z496,(R Z7511 u64 64),Z496,Z496⟩,(R u60 Z1423 60),(R u45 Z2299 45),Z3864⟩,⟨(R Z613 u80 80),(R u93 Z1591 93),(R u49 Z2532 49),(R (R Z5010 u62 62) u126 126)⟩,⟨(R u93 Z1076 93),(R u104 Z1856 104),(R Z2942 u125 125),Z6807⟩⟩,⟨⟨⟨Z247,(R (R (R Z7410 u16 16) u64 64) u80 80),Z247,Z247⟩,Z1341,Z2224,Z3594⟩,⟨⟨Z512,(R Z7612 u52 52),Z512,Z512⟩,(R (R Z1461 u84 84) u124 124),Z2329,(R (R Z4753 u8 8) u72 72)⟩,⟨(R Z719 u80 80),Z1647,(R u113 Z2603 113),(R (R Z5441 u62 62) u126 126)⟩,⟨Z1133,(R u104 Z1954 104),(R u60 Z3009 60),(R Z6863 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6872 u52 52),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1144,(R u104 Z1963 104),(R u127 Z3044 127)⟩,⟨⟨Z267,(R (R Z7421 u16 16) u80 80),Z267,Z267⟩,Z1346,Z2232,Z3617⟩,⟨⟨Z529,(R (R Z7622 u52 52) u64 64),Z529,Z529⟩,(R u29 Z1468 29),(R u45 Z2336 45),(R (R (R (R Z4766 u8 8) u62 62) u72 72) u126 126)⟩,⟨(R Z745 u16 16),(R Z1657 u80 80),(R u113 Z2614 113),(R (R Z5645 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7089 u52 52),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1186,Z2083,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z343,(R (R Z7446 u16 16) u80 80),Z343,Z343⟩,Z1383,Z2251,Z3713⟩,⟨⟨Z557,Z7703,Z557,Z557⟩,(R u93 Z1496 93),(R u109 Z2412 109),(R (R Z4819 u8 8) u72 72)⟩,⟨(R (R Z930 u81 81) u84 84),(R Z1762 u97 97),Z2734,(R Z6470 u52 52)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7272 u52 52),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u56 Z1210 56),Z2160,Z3352⟩,⟨⟨Z471,(R (R Z7480 u16 16) u80 80),Z471,Z471⟩,Z1408,Z2279,Z3774⟩,⟨⟨Z580,(R Z7818 u52 52),Z580,Z580⟩,(R u29 Z1554 29),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4919 u62 62) u126 126)⟩,⟨(R u20 Z992 20),Z1822,(R u127 Z2831 127),(R (R Z6780 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z7346,(R Z191 u84 84),(R Z191 u84 84)⟩,(R u93 Z1287 93),Z2189,Z3536⟩,⟨⟨Z501,(R Z7551 u64 64),Z501,Z501⟩,(R u60 (R u20 Z1428 20) 60),(R u109 Z2313 109),(R (R Z4733 u8 8) u72 72)⟩,⟨(R u45 (R u29 Z628 29) 45),Z1606,(R u113 Z2553 113),(R (R Z5136 u62 62) u126 126)⟩,⟨(R Z1091 u81 81),(R u104 Z1863 104),Z2982,(R Z6823 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z6934 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1148,Z1975,(R u60 Z3062 60)⟩,⟨⟨Z290,(R (R Z7427 u16 16) u80 80),Z290,Z290⟩,Z1350,Z2237,Z3633⟩,⟨⟨Z542,(R Z7659 u64 64),Z542,Z542⟩,(R u29 Z1474 29),(R u109 Z2359 109),(R (R Z4773 u8 8) u72 72)⟩,⟨Z767,(R Z1735 u33 33),(R (R Z2675 u120 120) u124 124),(R (R Z5800 u62 62) u126 126)⟩⟩,⟨⟨⟨Z87,(R Z7158 u52 52),Z87,Z87⟩,Z1195,(R u109 Z2115 109),(R u127 Z3300 127)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,Z1389,(R u60 Z2256 60),Z3729⟩,⟨⟨Z561,(R Z7718 u52 52),Z561,Z561⟩,(R u29 Z1502 29),Z2435,(R (R Z4831 u8 8) u72 72)⟩,⟨(R Z934 u81 81),(R u39 Z1782 39),(R u56 Z2747 56),(R Z6725 u52 52)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7294 u16 16) u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u56 (R u20 Z1219 20) 56),Z2170,Z3452⟩,⟨⟨Z483,Z7494,Z483,Z483⟩,Z1412,(R Z2289 u124 124),Z3835⟩,⟨⟨Z599,(R (R Z7822 u52 52) u64 64),Z599,Z599⟩,(R u29 Z1565 29),(R u113 Z2511 113),Z4955⟩,⟨(R u20 Z1001 20),Z1847,(R (R u56 (R (R Z2865 u40 40) u52 52) 56) u64 64),(R (R (R Z6787 u16 16) u52 52) u80 80)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7398 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1307,Z2209,Z3564⟩,⟨⟨Z505,(R (R Z7556 u52 52) u64 64),Z505,Z505⟩,(R u60 Z1432 60),(R u109 Z2318 109),(R (R Z4738 u8 8) u72 72)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z1630 u16 16) u64 64),(R u113 Z2557 113),(R (R Z5220 u62 62) u126 126)⟩,⟨Z1111,(R u109 Z1905 109),(R (R Z2995 u124 124) u126 126),Z6830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6975,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1175,(R (R u39 Z2001 39) u40 40),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩,⟨⟨(R Z294 u72 72),(R (R Z7431 u16 16) u80 80),(R Z294 u72 72),(R Z294 u72 72)⟩,Z1356,Z2241,Z3651⟩,⟨⟨Z546,(R Z7672 u64 64),Z546,Z546⟩,(R u93 Z1484 93),(R u45 Z2383 45),(R (R Z4799 u8 8) u72 72)⟩,⟨(R Z773 u80 80),Z1752,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z6310 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7195 u16 16) u80 80),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1199,(R u109 Z2128 109),Z3319⟩,⟨⟨(R u65 Z440 65),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1394,(R u60 Z2262 60),Z3759⟩,⟨⟨Z565,Z7724,Z565,Z565⟩,(R u29 Z1508 29),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R (R Z4847 u8 8) u62 62) u72 72) u126 126)⟩,⟨Z979,Z1811,(R (R Z2781 u120 120) u126 126),(R Z6742 u52 52)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z7300 u16 16) u80 80),(R u20 Z157 20),(R u20 Z157 20)⟩,(R (R (R Z1252 u72 72) u84 84) u120 120),Z2180,Z3463⟩,⟨⟨Z491,(R Z7506 u52 52),Z491,Z491⟩,Z1419,(R Z2294 u124 124),Z3861⟩,⟨⟨Z606,(R (R Z7841 u52 52) u64 64),Z606,Z606⟩,(R u93 Z1582 93),Z2522,Z4980⟩,⟨(R (R u20 Z1015 20) u52 52),Z1852,(R u113 Z2933 113),Z6799⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z7405 u16 16) u52 52) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1335,Z2217,Z3575⟩,⟨⟨Z509,(R Z7577 u64 64),Z509,Z509⟩,Z1445,(R u109 Z2324 109),(R (R Z4745 u8 8) u72 72)⟩,⟨Z714,Z1639,(R u49 Z2589 49),(R (R Z5266 u62 62) u126 126)⟩,⟨Z1122,Z1924,(R u60 Z3002 60),(R Z6842 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z7080 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1180,(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),(R u127 Z3243 127)⟩,⟨⟨(R Z299 u72 72),(R (R Z7437 u16 16) u80 80),(R Z299 u72 72),(R Z299 u72 72)⟩,Z1368,Z2246,Z3683⟩,⟨⟨Z551,Z7679,Z551,Z551⟩,(R u93 Z1489 93),(R u45 Z2395 45),(R (R Z4806 u8 8) u72 72)⟩,⟨(R u20 Z894 20),Z1757,(R u113 Z2719 113),(R (R Z6342 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7241,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1203,Z2151,Z3333⟩,⟨⟨(R u65 Z452 65),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1402,Z2272,Z3763⟩,⟨⟨Z573,Z7751,Z573,Z573⟩,(R u93 Z1531 93),(R u104 Z2472 104),(R (R (R (R Z4874 u8 8) u62 62) u72 72) u126 126)⟩,⟨(R (R Z986 u81 81) u84 84),(R Z1815 u97 97),Z2787,(R Z6758 u52 52)⟩⟩,⟨⟨⟨Z182,(R Z7314 u52 52),Z182,Z182⟩,(R u29 Z1266 29),Z2185,Z3506⟩,⟨⟨Z497,(R Z7516 u52 52),Z497,Z497⟩,(R u20 Z1424 20),(R u45 Z2302 45),Z3866⟩,⟨(R Z614 u80 80),(R u127 (R u93 Z1592 93) 127),(R u113 Z2549 113),Z5036⟩,⟨(R u93 Z1077 93),(R u104 Z1857 104),Z2946,Z6811⟩⟩,⟨⟨⟨Z255,(R (R Z7411 u16 16) u80 80),Z255,Z255⟩,Z1342,Z2225,Z3613⟩,⟨⟨Z518,(R Z7617 u64 64),Z518,Z518⟩,(R Z1462 u124 124),(R u45 Z2330 45),(R (R Z4755 u8 8) u72 72)⟩,⟨(R Z720 u80 80),Z1650,(R u113 Z2604 113),(R (R Z5479 u62 62) u126 126)⟩,⟨Z1134,Z1956,(R u127 Z3037 127),Z6866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17083 ok17083)
