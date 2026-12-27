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
private def s35982 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 129753513033766) (lf 57349)) (node (lf 105014031999119) (lf 15033983072) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575607) (lf 109962706092076) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 13154345028) (lf 1925315) (lf 1925315))) (node (node (lf 9740205143286557491204) (lf 3441021) (lf 8707745998485074772004) (lf 9740205143286557491204)) (node (lf 15772000427) (lf 105562780565568) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 138550545711156) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 972878684984377400) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911371) (lf 900827138327379996) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638464533) (lf 9298122867041077215256) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564237461) (lf 698136016694919176) (lf 14564237461) (lf 14564237461)) (node (lf 16980549875) (lf 140754334679156) (lf 16980549875) (lf 16980549875))) (node (node (lf 100615985488007) (lf 864790095440904244) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719541) (lf 7895981169550786134046) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 1130504671069667342) (lf 1827037) (lf 1827037)) (node (lf 3260675) (lf 6789140487533087719438) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3178833) (lf 130855037943876) (lf 1335443)) (node (lf 10773348927599370608674) (lf 10201727000) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 140750441906360) (lf 98967723868206) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906709733) (lf 16510050422) (lf 15906709733) (lf 15906709733))) (node (node (lf 13490004101) (lf 105564056191040) (lf 7969876236634862157862) (lf 13490004101)) (node (lf 103915460010125) (lf 16912613500) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044953874296258756) (lf 117659958689846) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104396091621) (lf 1130522266879852612) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10134659219) (lf 900809546275553310) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 7379472334386467536924) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 972862740790706184) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1112522164304265398) (lf 129751499767816) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48932092846103) (lf 100066497495094) (lf 48932092846103) (lf 48932092846103)) (node (lf 516123) (lf 864777994974527518) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 1130485979774369812) (lf 6510321741) (lf 6510321741)) (node (lf 3178773) (lf 127553281785876) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 17181638744) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 86871082893342) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495621) (lf 1008901980485681198) (lf 13490495621) (lf 13490495621)) (node (lf 7449927751) (lf 1044925283906158628) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957888523) (lf 734172511369134104) (lf 7969885260326791331908) (lf 24740957888523)) (node (lf 7449468943) (lf 7084324427007554584600) (lf 7449468943) (lf 7449468943)) (node (lf 16040681671) (lf 8855401031261475225664) (lf 16040681671) (lf 16040681671)) (node (lf 132507192058031) (lf 1062958374113345606) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12147925139) (lf 900814494413422636) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855638) (lf 8264961085922410414108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1130484879725854732) (lf 1777753) (lf 1777753)) (node (lf 1693417238545760312) (lf 8707908112678497615880) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 119307280490633) (lf 1080969471201902627) (lf 119307280490633) (lf 119307280490633)) (node (lf 1400987) (lf 117658348077086) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 1130534358286712852) (lf 15101321431) (lf 15101321431)) (node (lf 3440927) (lf 130851950936086) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 7231871364596804927524) (lf 2617434119)) (node (lf 15637880999) (lf 900815592649981998) (lf 15637880999) (lf 15637880999)) (node (lf 8486466154191170060422) (lf 864790089602433076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161895) (lf 972868789379727398) (lf 7584161895) (lf 7584161895))) (node (node (lf 774704907479523460) (lf 963853888912908312) (lf 1153056759033544792) (lf 774704907479523460)) (node (lf 167133284139054) (lf 98966247473176) (lf 167133284139054) (lf 167133284139054)) (node (lf 184725470281800) (lf 14362001484) (lf 184725470281800) (lf 184725470281800)) (node (lf 141303419363561) (lf 1130538760896692312) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 47830836371475) (lf 864786790262095907) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 1134992876326453276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 1062934733606715404) (lf 15101272265) (lf 15101272265)) (node (lf 9445872513899808129212) (lf 9002749775282748817420) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10478020865789331144716) (lf 123151745384515) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 8855247897879028072492) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668568) (lf 1130522263792844822) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244337) (lf 1153056754604359702) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 107764488110136) (lf 1106053)) (node (lf 999903581552459918) (lf 16912769148) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 1135001672419475500) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 16845946950) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1188989885655097348) (lf 3383707) (lf 7969885242734605287460) (lf 1188989885655097348)) (node (lf 1417261) (lf 12886081600) (lf 1417261) (lf 1417261)) (node (lf 7047028745) (lf 8265006136212335362102) (lf 7047028745) (lf 7047028745)) (node (lf 1941613) (lf 1130533261190987832) (lf 1941613) (lf 1941613))) (node (node (lf 10671480967) (lf 1080953531236483100) (lf 10671480967) (lf 10671480967)) (node (lf 93089501971846011145191444) (lf 9298239960631389061144) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990910679371776148) (lf 10402988040) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 139104664461493) (lf 8707502788712033533960) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6715326495144419672198) (lf 963869282075697204) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719513) (lf 783713201681711134) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 972862741193359374) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 8560027918612425900046) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3359063) (lf 118760544075846) (lf 872488965)) (node (lf 12148121765) (lf 819740903752515612) (lf 12148121765) (lf 12148121765)) (node (lf 680003) (lf 7896026214343152943150) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 2097275) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490135177) (lf 13087408204) (lf 8707908129171172032550) (lf 13490135177)) (node (lf 846771849111306380) (lf 702645109854011416) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044953874296258696) (lf 131953610063926) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1135039063399416036) (lf 1071964473856475204) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161207443) (lf 1134996726899245086) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 9297933718055750565916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 1062934733338279944) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986913369) (lf 17180983304) (lf 7986913369) (lf 7986913369))) (node (node (lf 48932092846089) (lf 1135007172595253302) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564861) (lf 9298023791147809767454) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 747682760227078164) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 135249863294996) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 135255500439656) (lf 13221601413)) (node (lf 11745419399) (lf 783720902826508332) (lf 11745419399) (lf 11745419399)) (node (lf 12027736550504451858498) (lf 8855446057362144362542) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 1071946881670430756) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 783715955561054232) (lf 8560262135479863541828) (lf 86321394720907)) (node (lf 131403384938639) (lf 8264916047727113371672) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040648847) (lf 123158187999296) (lf 16040648847) (lf 16040648847)) (node (lf 1080995317913796782) (lf 1098987171132375110) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10268876933) (lf 1008900885470511148) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957911) (lf 7896071240443822080028) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106505241) (lf 738675560435449868) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056435) (lf 1153056753664835592) (lf 2056435) (lf 2056435))) (node (node (lf 972861642219094152) (lf 1135012667535679552) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548349) (lf 9298239963929923944478) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 10067337238) (lf 14967038111) (lf 14967038111)) (node (lf 3227941) (lf 6789140491931134230550) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 8781397866791225835556) (lf 10134560903)) (node (lf 15637717129) (lf 1135002773273673774) (lf 15637717129) (lf 15637717129)) (node (lf 57729259987013) (lf 900818886621462580) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404873) (lf 1062940781927301158) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961448981879698046982) (lf 10200834072) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 7717969971) (lf 864774696439644184) (lf 7717969971) (lf 7717969971)) (node (lf 1990867) (lf 16107044940) (lf 1990867) (lf 1990867)) (node (lf 140753663541484) (lf 1071984265065775208) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87421443301523) (lf 95662612267043) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 9298122869240100470812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905540248) (lf 1098963530625744908) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304224555201) (lf 82472901722126) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 85837127663780156267462668) (lf 138549404860492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 819749695282135084) (lf 12685058205) (lf 12685058205)) (node (lf 843843) (lf 1071941933532561430) (lf 843843) (lf 843843)) (node (lf 3424565) (lf 108862657576996) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 129754720993336) (lf 1597573)) (node (lf 352291) (lf 783709907710230552) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 117659287601196) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 16846094424) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268778631) (lf 89620802043934) (lf 8560262117887677497380) (lf 10268778631)) (node (lf 59926403964941) (lf 13422952520) (lf 59926403964941) (lf 59926403964941)) (node (lf 110514274869385) (lf 7896107283534492270646) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930605) (lf 1130537659237564472) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 79724190736521) (lf 10469531676) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740181) (lf 8264852999531353325596) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854576788) (lf 747682759421771784) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2023543) (lf 7305586267904576503816) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 12080930868) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416622745) (lf 95668115193886) (lf 12416622745) (lf 12416622745)) (node (lf 1826971) (lf 1130533258372415502) (lf 1826971) (lf 1826971)) (node (lf 3227913) (lf 9076626824669780443150) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3539287) (lf 134153707094086) (lf 1409392645)) (node (lf 15369412773) (lf 1080949682140479516) (lf 15369412773) (lf 15369412773)) (node (lf 1728707) (lf 864786791067549742) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 828752501791981604) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033287691) (lf 123158389719136) (lf 1153029269094957112) (lf 5033287691)) (node (lf 8707709974640019669132) (lf 85772107743256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1925323) (lf 8855337980866691924032) (lf 1925323) (lf 1925323)) (node (lf 1135037413930598572) (lf 1107993270875504708) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 29139004497941) (lf 13087522846) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 8264925057125391384604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 1098963530357309448) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986683961) (lf 9076626821371245559816) (lf 7986683961) (lf 7986683961))) (node (node (lf 10330573028832560988168) (lf 13087719478) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2056381) (lf 109961766567966) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 1130511268542185492) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 1153056754470141972) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3228009) (lf 17181802604) (lf 1105927)) (node (lf 100617059360903) (lf 900814493138354220) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 131953073193006) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 1107975678689460260) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 819744752580083736) (lf 9003056050843736145988) (lf 95117487743109)) (node (lf 1071961176664260750) (lf 6715398552731947221016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130855441318030) (lf 1080973869248512072) (lf 130855441318030) (lf 130855441318030)) (node (lf 7584211049) (lf 140750777180230) (lf 7584211049) (lf 7584211049))) (node (node (lf 12147990677) (lf 1080971124496269356) (lf 12147990677) (lf 12147990677)) (node (lf 135802505339063) (lf 105563585773596) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288921) (lf 1130504670935449612) (lf 6510288921) (lf 6510288921)) (node (lf 14020088513050675347516) (lf 118756651761676) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 972878684850651272) (lf 109964249628744) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8389140541) (lf 8264925065921484406828) (lf 8389140541) (lf 8389140541)) (node (lf 6510321753) (lf 1130494776001740822) (lf 6510321753) (lf 6510321753)) (node (lf 3211559) (lf 8560027923010472411158) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 7231952429390097743908) (lf 11208351879)) (node (lf 127554490237064) (lf 1080962876280012852) (lf 127554490237064) (lf 127554490237064)) (node (lf 4899528713) (lf 1135006070465986612) (lf 4899528713) (lf 4899528713)) (node (lf 16175145189) (lf 1130537658029604902) (lf 16175145189) (lf 16175145189))) (node (node (lf 96216999387275) (lf 711654507528044572) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282388627) (lf 7896107267041817853976) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 131955757547606) (lf 16309182611) (lf 16309182611)) (node (lf 16443662515) (lf 1071986464089030764) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985504407) (lf 1008901984982138926) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655861) (lf 123155772080156) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 140747891376140) (lf 778315) (lf 778315)) (node (lf 141304157438144) (lf 107761669537806) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 990895282651873420) (lf 622659) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980091037) (lf 7896071249239915102252) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 11007123492) (lf 1990885) (lf 1990885)) (node (lf 3506487) (lf 130852890460196) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 108864805060676) (lf 1597575)) (node (lf 1400995) (lf 83572548010008) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 9298239971626505338924) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 16846258284) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731907717) (lf 95668451541038) (lf 7231952430489609371686) (lf 9731907717)) (node (lf 7315234829) (lf 14362476630) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906181) (lf 1135007169977614390) (lf 128107668906181) (lf 128107668906181)) (node (lf 110016382146554406048989228) (lf 140754334187576) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731948684) (lf 783715955963707422) (lf 9731948684) (lf 9731948684)) (node (lf 103916265447589) (lf 6420241642551826022428) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254295) (lf 882790748243132424) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805189939383) (lf 107761266884616) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 31337759301653) (lf 864791188510081078) (lf 31337759301653) (lf 31337759301653)) (node (lf 499763) (lf 8264961087021922041886) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 1130537656418992142) (lf 2056395) (lf 2056395)) (node (lf 3195149) (lf 91269397528596) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 129756868477016) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 810734804009386014) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 9298023799943902789678) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 891802896575283236) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 138549405024380) (lf 1153051259327840312) (lf 11476787339)) (node (lf 3154468879) (lf 8855148807692109463576) (lf 3154468879) (lf 3154468879)) (node (lf 5167947789) (lf 1008911876090331200) (lf 5167947789) (lf 5167947789)) (node (lf 13503521126143666995246) (lf 972886381565771846) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516071190675) (lf 810742494416699427) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508503) (lf 8855247889082935050268) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 140747891343368) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7047159865) (lf 7969885227341442498568) (lf 7047159865) (lf 7047159865))) (node (node (lf 101715094462601) (lf 963875879145439267) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056383) (lf 1134993975838081054) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 1130522263658627092) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 108861718052886) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3195245) (lf 135256305746036) (lf 4764803079)) (node (lf 12416508069) (lf 11543904300) (lf 12416508069) (lf 12416508069)) (node (lf 127008023060679) (lf 8264961099116549947444) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 882796796832153638) (lf 16577781959) (lf 16577781959))) (node (node (lf 702640716170477700) (lf 900803493190197272) (lf 1153040265150922822) (lf 702640716170477700)) (node (lf 7583834159) (lf 7084360455804573614104) (lf 7583834159) (lf 7583834159)) (node (lf 6510190665) (lf 9298239987019668127816) (lf 6510190665) (lf 6510190665)) (node (lf 925805) (lf 1130533263338471512) (lf 925805) (lf 925805))) (node (node (lf 30238650343447) (lf 11543273516) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 9298059818845317169180) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384921) (lf 1130512367516958732) (lf 14564384921) (lf 14564384921)) (node (lf 141304224719085) (lf 135249326424076) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1302683) (lf 13423108168) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 7379508371979579588652) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942040) (lf 1130511268676403222) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326247) (lf 7231952421693516349462) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 9076626836764408348708) (lf 13356032135)) (node (lf 3154485291) (lf 100065222426678) (lf 3154485291) (lf 3154485291)) (node (lf 5973286981) (lf 9298167918430513791028) (lf 5973286981) (lf 5973286981)) (node (lf 7449976939) (lf 882806692436803640) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956871) (lf 810737553593761820) (lf 9731956871) (lf 9731956871)) (node (lf 1482805) (lf 1080947480969445400) (lf 1482805) (lf 1482805)) (node (lf 16443400341) (lf 138553498501216) (lf 16443400341) (lf 16443400341)) (node (lf 9224480056519836713138) (lf 1130537662861443182) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782161559) (lf 1135002774548742190) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953542169) (lf 6641602572536254922782) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007699) (lf 16845488142) (lf 1007699) (lf 1007699)) (node (lf 3162371) (lf 130851414065166) (lf 3162371) (lf 3162371))) (node (node (lf 10551960965571011592206) (lf 14362894422) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 105564659515436) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 12349038648) (lf 1990887) (lf 1990887)) (node (lf 3440955) (lf 107763280150566) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 130853024677926) (lf 90117)) (node (lf 855771350710796430) (lf 1135039058432458864) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 963864884029259820) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 16845930564) (lf 1925283) (lf 1925283))) (node (node (lf 1188989884648439812) (lf 3473789) (lf 9002893903664964468772) (lf 1188989884648439812)) (node (lf 11745452171) (lf 1008911879311720512) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 7379562420672666271798) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 972878682836893752) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671480971) (lf 89620667269148) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864357) (lf 117657945423896) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443449493) (lf 698139315229851656) (lf 16443449493) (lf 16443449493)) (node (lf 139104664576181) (lf 140754334695542) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171532423) (lf 878307492533633076) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639157) (lf 8855211861385427648542) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 882790748645785614) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 7231862345302922264590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3211601) (lf 134153572876356) (lf 1597587)) (node (lf 10773348923200854310916) (lf 774704907478728732) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 565315) (lf 7084369475098456277038) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 16846340214) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268844169) (lf 109964250185800) (lf 9076680881059448520742) (lf 10268844169)) (node (lf 130304812884133) (lf 5829873772398985314328) (lf 130304812884133) (lf 130304812884133)) (node (lf 972888033719779464) (lf 9298167919530025418806) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057823917) (lf 1044942876092203076) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013707411) (lf 89620801486878) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 774704902915325980) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511405016791359471638) (lf 1130522262853320712) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 135805122822326) (lf 130851011411976) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 31337759285257) (lf 963870381587324982) (lf 31337759285257) (lf 31337759285257)) (node (lf 1007679) (lf 7896071241543333707806) (lf 1007679) (lf 1007679)) (node (lf 8389402717) (lf 9932333076) (lf 8389402717) (lf 8389402717)) (node (lf 3195157) (lf 129752305074196) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 129757942218856) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 1080950781652107294) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907571875973) (lf 11677564974) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 1130531060825522212) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957888517) (lf 711652308504789016) (lf 8707755023276515573828) (lf 24740957888517)) (node (lf 25841409253391) (lf 7379472332187444281368) (lf 25841409253391) (lf 25841409253391)) (node (lf 13624729743) (lf 9298122889031309770816) (lf 13624729743) (lf 13624729743)) (node (lf 16175194287) (lf 1130533262130511942) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516339658901) (lf 900827139401121836) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104703966975552176150) (lf 9297978754052024352796) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288983) (lf 698140415009931276) (lf 6510288983) (lf 6510288983)) (node (lf 1024123) (lf 8781713103371979554824) (lf 1024123) (lf 1024123))) (node (node (lf 119309428007061) (lf 1080969474624847936) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056363) (lf 8855446048566051340318) (lf 2056363) (lf 2056363)) (node (lf 1843423) (lf 1130538756333289492) (lf 1843423) (lf 1843423)) (node (lf 3522847) (lf 135249997512726) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3342703) (lf 7305658340891777351716) (lf 4764917767)) (node (lf 15637733513) (lf 95667175915566) (lf 15637733513) (lf 15637733513)) (node (lf 1646665) (lf 7896071253637961613364) (lf 1646665) (lf 1646665)) (node (lf 7584161893) (lf 1130522264866586662) (lf 7584161893) (lf 7584161893))) (node (node (lf 1171471) (lf 963877532842246168) (lf 8781713156148537688168) (lf 1171471)) (node (lf 167133284139052) (lf 7084369463003828371480) (lf 167133284139052) (lf 167133284139052)) (node (lf 184725470445644) (lf 1080987063388209228) (lf 184725470445644) (lf 184725470445644)) (node (lf 141303419347177) (lf 140751985139800) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 30238650327047) (lf 864786796906020910) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076653869361651925142) (lf 10469605404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272217) (lf 1130533258238197772) (lf 15101272217) (lf 15101272217)) (node (lf 9335178535360133824700) (lf 7231952416195958210572) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478164980977407000588) (lf 123158389325900) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 9297969755648862617644) (lf 12953559197) (lf 12953559197)) (node (lf 140752589652184) (lf 1044920335768289302) (lf 140752589652184) (lf 140752589652184)) (node (lf 3309873) (lf 91270471270436) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 108863999754296) (lf 1138821)) (node (lf 8191210140077751713934) (lf 16912449603) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 11543347244) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 14496235547) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432583) (lf 89620399390744) (lf 8560181053094384680996) (lf 84122371432583)) (node (lf 3020251173) (lf 109960827076680) (lf 3020251173) (lf 3020251173)) (node (lf 57730333745161) (lf 8855301946572114755638) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722712141) (lf 1071957876786708536) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11745222791) (lf 1080971123422527516) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337380) (lf 131951596797976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269854691476) (lf 16845438984) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16980549813) (lf 81372987424776) (lf 16980549813) (lf 16980549813))) (node (node (lf 7895918115861830975622) (lf 1008905283517022260) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639129) (lf 7895990176750040891422) (lf 12416639129) (lf 12416639129)) (node (lf 1827027) (lf 1130522263255973902) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 8781388847497343172622) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 127556637229126) (lf 1409359877)) (node (lf 11611185285) (lf 864776900026302492) (lf 11611185285) (lf 11611185285)) (node (lf 1614019) (lf 8264961095818015064110) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 2097403) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379382255801213173892) (lf 117657408553027) (lf 8707746009480191049784) (lf 7379382255801213173892)) (node (lf 1062952877763674276) (lf 7895909108658213191704) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044953874296242312) (lf 138550679928886) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9298240007368016167084) (lf 1130534361507938372) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7748434236364146507923) (lf 1134993975838007326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 94568469331996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 1130533257969762312) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913337) (lf 8707601867903835865096) (lf 7986913337) (lf 7986913337))) (node (node (lf 10330428896601853558792) (lf 1135007169977540662) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548467) (lf 105563719991326) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 1130494775867523092) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 17181081620) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074183301) (lf 3342691) (lf 17181769832) (lf 11074183301)) (node (lf 15503581351) (lf 810742500590780460) (lf 15503581351) (lf 15503581351)) (node (lf 12027664485213765386246) (lf 9298167915131978907694) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 1130534359360454692) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 810737553325326360) (lf 8707836088069808390212) (lf 95117487743115)) (node (lf 855780147877691534) (lf 8855211858086892765208) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040845455) (lf 9298239982621621616704) (lf 16040845455) (lf 16040845455)) (node (lf 1974385) (lf 1130537660177088582) (lf 1974385) (lf 1974385))) (node (node (lf 12147957909) (lf 1008900880973979692) (lf 12147957909) (lf 12147957909)) (node (lf 135802102669491) (lf 8265006121918684200988) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401625) (lf 1130493675819008012) (lf 5973401625) (lf 5973401625)) (node (lf 2056427) (lf 90169349013516) (lf 2056427) (lf 2056427))) (node (node (lf 972878684850667668) (lf 12886237248) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575925) (lf 131951999451166) (lf 4362575925) (lf 4362575925)) (node (lf 1826975) (lf 16845553686) (lf 1826975) (lf 1826975)) (node (lf 3309861) (lf 7231862349700968775702) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3375481) (lf 9002758795676143108132) (lf 11208302727)) (node (lf 15637880969) (lf 11678122030) (lf 15637880969) (lf 15637880969)) (node (lf 40136939708425) (lf 109963242962996) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145191) (lf 1130533259983028262) (lf 16175145191) (lf 16175145191))) (node (node (lf 1215997189164187654) (lf 10939990040) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12282405043) (lf 8265006119719660945432) (lf 12282405043) (lf 12282405043)) (node (lf 1728659) (lf 16912449612) (lf 1728659) (lf 1728659)) (node (lf 140753663541480) (lf 1130534363923857512) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 100615582834835) (lf 95668450983982) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 117658213859356) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 1130537656284774412) (lf 778333) (lf 778333)) (node (lf 141303419248833) (lf 6051207674188580175886) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 846763051944411276) (lf 138546787221571) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091061) (lf 9297978762848117375020) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 1130534358420930582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 118758262374436) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 130854232637496) (lf 1138823)) (node (lf 417827) (lf 810731505474502680) (lf 417827) (lf 417827)) (node (lf 141300197744825) (lf 8855446056262632734764) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258149) (lf 15570526312) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187370119) (lf 107212988088350) (lf 8707908128071660404772) (lf 110511187370119)) (node (lf 4094009381) (lf 131951059927116) (lf 4094009381) (lf 4094009381)) (node (lf 128107668906183) (lf 109963377180726) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129722466349) (lf 1107986671658254392) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 79724123619464) (lf 13087506460) (lf 79724123619464) (lf 79724123619464)) (node (lf 99517816152213) (lf 8855148809891132719132) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1130494775062216712) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 90169080578056) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026205551422750854) (lf 12080144436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526425) (lf 98966650126366) (lf 12953526425) (lf 12953526425)) (node (lf 1728715) (lf 1071941932995690510) (lf 1728715) (lf 1728715)) (node (lf 3293449) (lf 8707908115977032499214) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 135253218738246) (lf 2483134469)) (node (lf 15369281669) (lf 1134992877669023772) (lf 15369281669) (lf 15369281669)) (node (lf 1613893) (lf 7896071250339426730030) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1130504672546062372) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 131951059927075) (lf 9076689898154307928120) (lf 9597722763)) (node (lf 1062952877763625100) (lf 6346391613663047041048) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663115) (lf 9298059838636526469184) (lf 1663115) (lf 1663115)) (node (lf 1135039063399366828) (lf 1130538759554515012) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 29139004465157) (lf 783720896249823267) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 8855220867485170778140) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 1130537656016338952) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852597337) (lf 7305793433487435923464) (lf 7852597337) (lf 7852597337))) (node (node (lf 10330573028832560971784) (lf 900825489529700416) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564851) (lf 963857187447865374) (lf 1564851) (lf 1564851)) (node (lf 2072797) (lf 891797948303196180) (lf 2072797) (lf 2072797)) (node (lf 3391773) (lf 90170020102166) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 134156391448686) (lf 1006706695)) (node (lf 127005875364007) (lf 94567664287788) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 138550143057966) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 1130538757407031332) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293082253) (lf 864780748853870616) (lf 9076843027138708570180) (lf 95118293082253)) (node (lf 1071961176664227982) (lf 8855220865286147522584) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130856783528078) (lf 13422395464) (lf 130856783528078) (lf 130856783528078)) (node (lf 925807) (lf 140754334302278) (lf 925807) (lf 925807))) (node (node (lf 12147925125) (lf 1135001672419213347) (lf 12147925125) (lf 12147925125)) (node (lf 101717107859607) (lf 900805692481929244) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973286937) (lf 882790748511567884) (lf 5973286937) (lf 5973286937)) (node (lf 14020088513050675216444) (lf 127552744914956) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 237595) (lf 963880277192015939) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 8855220876281263800364) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 828744803063103510) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227943) (lf 8781388851895389683734) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3506553) (lf 7305739405685070168100) (lf 13355835527)) (node (lf 127555698213000) (lf 1135006071808557108) (lf 127555698213000) (lf 127555698213000)) (node (lf 57730333745223) (lf 12080218164) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241481) (lf 1107976778201088038) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731956875) (lf 774708756574732316) (lf 9731956875) (lf 9731956875)) (node (lf 16308953267) (lf 8855337958876459368472) (lf 16308953267) (lf 16308953267)) (node (lf 14564352197) (lf 138552827412566) (lf 14564352197) (lf 14564352197)) (node (lf 16577880275) (lf 1130534364192292972) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171548823) (lf 1080959575597105187) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558553) (lf 9298239962830412316700) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007711) (lf 698140415144149006) (lf 1007711) (lf 1007711)) (node (lf 1157563658807279808) (lf 118756785979406) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 8117414155484147122316) (lf 1597516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 16845668388) (lf 1876163) (lf 1876163)) (node (lf 3522871) (lf 134151425392676) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 118760409858116) (lf 1204363)) (node (lf 1466531) (lf 963853892805378072) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 131952938975276) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 15973179502) (lf 7852564549) (lf 7852564549))) (node (node (lf 110510650499205) (lf 98966986424372) (lf 7969822193439333613606) (lf 110510650499205)) (node (lf 59926403915789) (lf 15033565280) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 12214435894) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091627) (lf 891820488761327684) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731948680) (lf 819744752982736926) (lf 9731948680) (lf 9731948680)) (node (lf 103916265447573) (lf 6641602571436743295004) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426781003847) (lf 1130511267736879112) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805928259798) (lf 108860778528776) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48929945346069) (lf 900819991971561526) (lf 48929945346069) (lf 48929945346069)) (node (lf 499739) (lf 8855256897381701435422) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 1107970730014720014) (lf 1663131) (lf 1663131)) (node (lf 3244301) (lf 101165002326036) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 130856380121176) (lf 4630814725)) (node (lf 1368103) (lf 819742003264143390) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 105564793733166) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986815079) (lf 1130512369127571492) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624270987) (lf 1335440) (lf 1153052358839484472) (lf 13624270987)) (node (lf 7449468971) (lf 9297870665461944008728) (lf 7449468971) (lf 7449468971)) (node (lf 7315496973) (lf 1080969471202000960) (lf 7315496973) (lf 7315496973)) (node (lf 16175194347) (lf 1130522267014070342) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268876947) (lf 810742501865848876) (lf 10268876947) (lf 10268876947)) (node (lf 65424633258023) (lf 98966515908636) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076770979996205891734) (lf 140754333794312) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693418338862825560) (lf 8707754990291166740488) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 119307280507017) (lf 963875884313002048) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466539) (lf 10603823134) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 1044920335634071572) (lf 6510338135) (lf 6510338135)) (node (lf 3522845) (lf 118757322850326) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543626759) (lf 3244397) (lf 17181868148) (lf 1543626759)) (node (lf 11208532105) (lf 810743600102408238) (lf 11208532105) (lf 11208532105)) (node (lf 118210990497927) (lf 9297978767246163886132) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 1130511269750145062) (lf 16577781927) (lf 16577781927))) (node (node (lf 774698310208405636) (lf 900827138058944536) (lf 9003056051943247773766) (lf 774698310208405636)) (node (lf 7583834157) (lf 7379508360984463310872) (lf 7583834157) (lf 7583834157)) (node (lf 7583932489) (lf 131954818023496) (lf 7583932489) (lf 7583932489)) (node (lf 925801) (lf 1071975468972752984) (lf 925801) (lf 925801))) (node (node (lf 47830836387863) (lf 13087637548) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968418967) (lf 109961632350236) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509769) (lf 972862741059141644) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224653533) (lf 17181016076) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269907) (lf 13422362691) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 810742496027377708) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095064) (lf 891797948437413910) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457325) (lf 9076626829067826954262) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305793448880598712356) (lf 7305658333200028598407)) (node (lf 3154468875) (lf 1135007171320184886) (lf 3154468875) (lf 3154468875)) (node (lf 7047028805) (lf 123157382692916) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133265261412394) (lf 1130511270958104632) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 96217938927759) (lf 819740898585133084) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638579221) (lf 1134990677303197720) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832836805) (lf 138554572243056) (lf 14832836805) (lf 14832836805)) (node (lf 2007157) (lf 1108016360619688046) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 11678277678) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543157) (lf 6715389548831227346974) (lf 4362543157) (lf 4362543157)) (node (lf 1007691) (lf 738675560569667598) (lf 1007691) (lf 1007691)) (node (lf 3187075) (lf 135249460641806) (lf 3187075) (lf 3187075))) (node (node (lf 10551960982613777399830) (lf 1135030262339436640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 900814488574951468) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 16845832248) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 108862791794726) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 135251071254566) (lf 90119)) (node (lf 999886538786652302) (lf 16107044931) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 1008900880974053420) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 13288824902) (lf 1990851) (lf 1990851))) (node (node (lf 9740205143286557491204) (lf 3506557) (lf 9076680879959936892964) (lf 9740205143286557491204)) (node (lf 15772016811) (lf 1080969473349779520) (lf 15772016811) (lf 15772016811)) (node (lf 7047159881) (lf 864791189114060854) (lf 7047159881) (lf 7047159881)) (node (lf 16040943787) (lf 1130522266074546232) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 107212853313564) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 9298167903037351002136) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443285653) (lf 1130484879457419272) (lf 16443285653) (lf 16443285653)) (node (lf 16443662517) (lf 6051162634893771505672) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782210711) (lf 900818892459933748) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107974297) (lf 9297933719155262193694) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 1130511268139532302) (lf 1810635) (lf 1810635)) (node (lf 3416479) (lf 7305649321597894688782) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 135253084520516) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 783712106733486108) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 581699) (lf 7379517380278345973806) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 2097179) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187435657) (lf 9664299043) (lf 9076770953051996094502) (lf 110511187435657)) (node (lf 130303739076749) (lf 6346382606463792283672) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 123157516910646) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091565) (lf 1062957274601717828) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161191059) (lf 86866519416862) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 7895981168451274506268) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215052822) (lf 1044920334828765192) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1112522164304265398) (lf 134149546344456) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48929945329673) (lf 1008906383028650038) (lf 48929945329673) (lf 48929945329673)) (node (lf 417835) (lf 8265006123018195828766) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 10403086356) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 130851816718356) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 130857453863016) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 1134993977180651550) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026930679425286276) (lf 8265105211006091182126) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798663) (lf 1062939682415673380) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217805837) (lf 774708756306296856) (lf 9002902928456405270596) (lf 42334217805837)) (node (lf 61026049777679) (lf 774702703892070424) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681615) (lf 117660629778496) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 1071965573368102982) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537345173) (lf 94568939356204) (lf 10537345173) (lf 10537345173)) (node (lf 93696104730989123407757334) (lf 100066027552796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348761) (lf 10403020812) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007723) (lf 9003074032256896827400) (lf 1007723) (lf 1007723))) (node (node (lf 119309428007049) (lf 1135012667535654947) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056347) (lf 9298167906335885885470) (lf 2056347) (lf 2056347)) (node (lf 15101321375) (lf 140747891441684) (lf 15101321375) (lf 15101321375)) (node (lf 3178789) (lf 17181098006) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 7969741127546529169444) (lf 4765048839)) (node (lf 12416491657) (lf 963865987433283630) (lf 12416491657) (lf 12416491657)) (node (lf 4899528773) (lf 8265006135112823734324) (lf 4899528773) (lf 4899528773)) (node (lf 7584161865) (lf 1044926383417786406) (lf 7584161865) (lf 7584161865))) (node (node (lf 25840603750411) (lf 1080953530968047640) (lf 9003074085033454960744) (lf 25840603750411)) (node (lf 1466419) (lf 8264961083723387158552) (lf 1466419) (lf 1466419)) (node (lf 184725470445640) (lf 1135030259721961548) (lf 184725470445640) (lf 184725470445640)) (node (lf 1153054011731837160) (lf 1062977065811017832) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 47832447049751) (lf 900815593925050414) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 8265105201110486532124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564270233) (lf 1071941932861472780) (lf 14564270233) (lf 14564270233)) (node (lf 141304224686305) (lf 8707691942095406694412) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10478164998020038606868) (lf 131952334995532) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980123837) (lf 98967589650476) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 1130531059885998102) (lf 843877) (lf 843877)) (node (lf 3375413) (lf 101166076067876) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 118759604551736) (lf 1204357)) (node (lf 303139) (lf 16913031292) (lf 303139) (lf 303139)) (node (lf 864796144030826654) (lf 8855401020266358947884) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7315726437) (lf 14496784472) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731907719) (lf 107212585435160) (lf 9002902910864219226148) (lf 9731907719)) (node (lf 3020251149) (lf 963880281084444744) (lf 3020251149) (lf 3020251149)) (node (lf 119310502125765) (lf 9298023804341949300790) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722662989) (lf 1130534360702631992) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11745353871) (lf 1134996726765027356) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337364) (lf 138548666662936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098997070428668052) (lf 738675560167014408) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16443547829) (lf 8707529810309797806088) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026205551489900690) (lf 1080962877555081268) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953526453) (lf 8264925058224903012382) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 1044920335231418382) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 9002749776382260445198) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 129755660517446) (lf 2483101701)) (node (lf 15369347237) (lf 900805697045331996) (lf 15369347237) (lf 15369347237)) (node (lf 1630403) (lf 100067235512366) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 747687708499165220) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 117660831580246) (lf 8781532985775163473976) (lf 1138699)) (node (lf 1062944631225090188) (lf 8855139800492854706200) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 900825483691229248) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152620) (lf 1098986071620747332) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1220629) (lf 10940039198) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 7084333436405832597532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 1071941932593037320) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986815065) (lf 7305658325498614562824) (lf 7986815065) (lf 7986815065))) (node (node (lf 10330573028832560988180) (lf 12215148598) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548459) (lf 7896107270340352737310) (lf 1548459) (lf 1548459)) (node (lf 1843421) (lf 828747553519894548) (lf 1843421) (lf 1843421)) (node (lf 3424537) (lf 8707908119275567382548) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 134156257230956) (lf 13221666949)) (node (lf 12282290311) (lf 819749699845537836) (lf 12282290311) (lf 12282290311)) (node (lf 12027736542807803314182) (lf 123156980039726) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 1098968479434702884) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049483) (lf 810731500307120152) (lf 8781623064364780814404) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 9297933715856727310360) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130856783528134) (lf 131954281152576) (lf 130856783528134) (lf 130856783528134)) (node (lf 7584211053) (lf 1107994370387132486) (lf 7584211053) (lf 7584211053))) (node (node (lf 99516339626117) (lf 1008913530458210348) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 8855301932278463594524) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 747682759690207244) (lf 6510288969) (lf 6510288969)) (node (lf 2072701) (lf 101164465455116) (lf 2072701) (lf 2072701))) (node (node (lf 7969822186296669536392) (lf 12885450816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575917) (lf 138549069316126) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 738675561106538518) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 7305649325995941199894) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3408249) (lf 9076545771971115532324) (lf 13355786375)) (node (lf 101166211170440) (lf 864790094165835828) (lf 101166211170440) (lf 101166211170440)) (node (lf 5973286983) (lf 1008905279020564532) (lf 5973286983) (lf 5973286983)) (node (lf 15638257865) (lf 1071947981182058534) (lf 15638257865) (lf 15638257865))) (node (node (lf 1215997190170861574) (lf 10201096216) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12148170899) (lf 8855301930079440338968) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 9298167937122211463254) (lf 16309215443) (lf 16309215443)) (node (lf 140753663525096) (lf 1099005862830047336) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118207768879251) (lf 107214061273134) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 8855446047466539712540) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 1107970729880502284) (lf 761939) (lf 761939)) (node (lf 141304157569248) (lf 90169483231246) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 990878240020267148) (lf 138551552344140) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12684992669) (lf 100067101294636) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 1130537656955863062) (lf 1892581) (lf 1892581)) (node (lf 3408183) (lf 127554355527716) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 135252279214136) (lf 1204359)) (node (lf 1351843) (lf 864774701003046936) (lf 1351843) (lf 1351843)) (node (lf 141300197728441) (lf 9298167914032467279916) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852630117) (lf 16846225512) (lf 7852630117) (lf 7852630117))) (node (node (lf 13490004103) (lf 94568939913260) (lf 8781695104366632828964) (lf 13490004103)) (node (lf 3020201997) (lf 138548129792076) (lf 3020201997) (lf 3020201997)) (node (lf 119310502125705) (lf 963870381587398710) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792233005) (lf 1130538758749208632) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79724123619464) (lf 774708756708950046) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322573477) (lf 9297870667660967264284) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254343) (lf 828747552714588168) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 91268592222216) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 864791188308672547) (lf 1253401) (lf 1253401)) (node (lf 864792845495992472) (lf 7379517371482252951582) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056403) (lf 1130534357884059662) (lf 2056403) (lf 2056403)) (node (lf 3326217) (lf 1153056754067488782) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 17181491270) (lf 4630618117)) (node (lf 99517413499013) (lf 10470162460) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940561512800755778) (lf 8265006131814288850990) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 9003074085041038983332) (lf 882795697320525860) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476770955) (lf 131952335257712) (lf 8781623057767711047736) (lf 11476770955)) (node (lf 1433647) (lf 7379409281792660979736) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 109964048269376) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 140750642962500) (lf 1957999) (lf 1957999))) (node (node (lf 10182836929063844724740) (lf 783720904101576748) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 95667980976156) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 1107970729612066824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852597305) (lf 7969876220142187741192) (lf 7852597305) (lf 7852597305))) (node (node (lf 84122774184073) (lf 105558217064483) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564843) (lf 1008893184392658974) (lf 1564843) (lf 1564843)) (node (lf 1810589) (lf 1130512368053829652) (lf 1810589) (lf 1810589)) (node (lf 3440925) (lf 91269531746326) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543577607) (lf 3342697) (lf 135255903092846) (lf 1543577607)) (node (lf 127005875298439) (lf 1008900884195442732) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503794375) (lf 7084369478396991160372) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 140748495478820) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 878307490654584856) (lf 9076870048736472842308) (lf 95118293049477)) (node (lf 4362461229) (lf 95667712540696) (lf 4362461229) (lf 4362461229)) (node (lf 130856783495310) (lf 117661166649416) (lf 130856783495310) (lf 130856783495310)) (node (lf 7584194665) (lf 1044953871208480856) (lf 7584194665) (lf 7584194665))) (node (node (lf 6641530511650192507012) (lf 1135001675037114412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669479) (lf 8265042150715703230492) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272279) (lf 1130511268005314572) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050138345532) (lf 129751768203276) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 253979) (lf 1135017070347386952) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 95669054717996) (lf 4094074909) (lf 4094074909)) (node (lf 141302345490649) (lf 1130504671606538262) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260711) (lf 6789149499130388987926) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208417415) (lf 3539321) (lf 7969822192339821985828) (lf 11208417415)) (node (lf 127555698196616) (lf 12080775220) (lf 127555698196616) (lf 127555698196616)) (node (lf 48933166964745) (lf 8265105214304626065460) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175145161) (lf 1130538757541249062) (lf 16175145161) (lf 16175145161))) (node (node (lf 87420906365063) (lf 783715955829489692) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308920467) (lf 109961363914776) (lf 16308920467) (lf 16308920467)) (node (lf 16443449555) (lf 9298240000213807661152) (lf 16443449555) (lf 16443449555)) (node (lf 16577880243) (lf 1130537662727225452) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834823) (lf 1080959579020197934) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543159) (lf 131951865233436) (lf 4362543159) (lf 4362543159)) (node (lf 778267) (lf 1130485979371716622) (lf 778267) (lf 778267)) (node (lf 141303352131776) (lf 127552879132686) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1302559) (lf 14362632278) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 8855301941074556616748) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 11141341222) (lf 1876131) (lf 1876131)) (node (lf 3359035) (lf 135250937036836) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3375437) (lf 127556503011396) (lf 1335435)) (node (lf 1351717) (lf 1080947483117223960) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 138550008840236) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 16846274670) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268778629) (lf 100065222246435) (lf 9076626837863919976486) (lf 10268778629)) (node (lf 90673421238057828838834188) (lf 1135039057157390448) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595131529) (lf 8265105215404137693238) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873069) (lf 1130512371275055172) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731932296) (lf 864780749256523806) (lf 9731932296) (lf 9731932296)) (node (lf 101716973625493) (lf 6715389547731715719196) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 891797947497889800) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928259766) (lf 118756383326216) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 31337759301641) (lf 900827140072210486) (lf 31337759301641) (lf 31337759301641)) (node (lf 1007677) (lf 100066161770526) (lf 1007677) (lf 1007677)) (node (lf 9224371956932425629850) (lf 1130538755930636302) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162383) (lf 107762072190996) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 134154915053656) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 864777999537930270) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953940561512599404548) (lf 900815588086579246) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 972867689868099620) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 1179715) (lf 1153055657374416952) (lf 7453250302387237781643)) (node (lf 3154436111) (lf 86871619387416) (lf 3154436111) (lf 3154436111)) (node (lf 59928551661581) (lf 1135012667535753280) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090799) (lf 1044943975603830854) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626131) (lf 819749701120606252) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 7084369465202851627036) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 698136016963354636) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693418338862694456) (lf 8707836055084459556872) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 119309428007063) (lf 963875879145463872) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466523) (lf 8265105202209998159902) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 1130531059751780372) (lf 6510338079) (lf 6510338079)) (node (lf 3359007) (lf 127553416003606) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3162479) (lf 17181884534) (lf 2617368583)) (node (lf 15637733541) (lf 819750799357165614) (lf 15637733541) (lf 15637733541)) (node (lf 15503909063) (lf 100067638165556) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 891803996086911014) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907479523466) (lf 89620398833688) (lf 1153056757825585222) (lf 774704907479523466)) (node (lf 1369155863667130412) (lf 8264952076524132401176) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 7584096333) (lf 138551887888456) (lf 7584096333) (lf 7584096333)) (node (lf 132507192107241) (lf 1130534362850115672) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832447000599) (lf 810743601377476654) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 1008892084881031196) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509721) (lf 1044920335097200652) (lf 123709622509721) (lf 123709622509721)) (node (lf 9445872513900345131196) (lf 7969732107153134878732) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269899) (lf 13423370312) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 7896017206044386557996) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564942040) (lf 1130512368188047382) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178801) (lf 8707745990788493377558) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3391869) (lf 7969876235535350530084) (lf 1122313)) (node (lf 11745468587) (lf 12214992950) (lf 11745468587) (lf 11745468587)) (node (lf 4899512329) (lf 9298239976024551850036) (lf 4899512329) (lf 4899512329)) (node (lf 16040960235) (lf 891813891691561016) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671497359) (lf 864780749122306076) (lf 10671497359) (lf 10671497359)) (node (lf 64325255864371) (lf 10201169944) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832836757) (lf 698134917183275016) (lf 14832836757) (lf 14832836757)) (node (lf 8389566517) (lf 1130538762373087342) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171532435) (lf 11677491246) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639449) (lf 7084324430306089467934) (lf 3825639449) (lf 3825639449)) (node (lf 614427) (lf 747682759824424974) (lf 614427) (lf 614427)) (node (lf 3195139) (lf 17181032462) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613777399822) (lf 1135030259721961539) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 8855337969871575646252) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 13153894427) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 118758396592166) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 17181229094) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 16107724912) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 1080958476085723180) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 13288562758) (lf 1990819) (lf 1990819))) (node (node (lf 1188989885655097350) (lf 3539325) (lf 1153029267752779812) (lf 1188989885655097350)) (node (lf 8633859947400709554314) (lf 1135012668878323776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5973286921) (lf 7896071254737473241142) (lf 5973286921) (lf 5973286921)) (node (lf 9224444023324234301610) (lf 1130531062167699512) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911367) (lf 1008895937198424092) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 123155503644696) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854691524) (lf 1130485978969063432) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16980549861) (lf 6789032397843495747592) (lf 16980549861) (lf 16980549861))) (node (node (lf 118209782145159) (lf 98966985867316) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526455) (lf 94568603549726) (lf 12953526455) (lf 12953526455)) (node (lf 2056413) (lf 891797947900542990) (lf 2056413) (lf 2056413)) (node (lf 3449251) (lf 7969732108252646506510) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3293521) (lf 17181474884) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 810733704497758236) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 819750794793762862) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 2097307) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490069641) (lf 10939924556) (lf 1153040263003439142) (lf 13490069641)) (node (lf 130304812884109) (lf 7379400274593406222360) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262138234951729288) (lf 9298239977124063477814) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127590573) (lf 1130533261996294212) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013723795) (lf 1008893184392585246) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 8855211860285916020764) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 1130531058946473992) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913385) (lf 135249057988616) (lf 7986913385) (lf 7986913385))) (node (node (lf 48932092846101) (lf 1080963977066709046) (lf 48932092846101) (lf 48932092846101)) (node (lf 94905178124558540946620442) (lf 8855301933377975222302) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 738675560972320788) (lf 8389369933) (lf 8389369933)) (node (lf 3162391) (lf 134150351650836) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 134155988795496) (lf 11074117765)) (node (lf 12282355879) (lf 10604380190) (lf 12282355879) (lf 12282355879)) (node (lf 1630279) (lf 117659421818926) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1130533259848810532) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797121270128132100) (lf 774702703288090648) (lf 1153030369411907652) (lf 9887797121270128132100)) (node (lf 131404458746023) (lf 7895981166252251250712) (lf 131404458746023) (lf 131404458746023)) (node (lf 14966907023) (lf 9298167925027583557696) (lf 14966907023) (lf 14966907023)) (node (lf 16040911023) (lf 1130534361642156102) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190661) (lf 107213927055404) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 864776895462899740) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401673) (lf 16845471756) (lf 5973401673) (lf 5973401673)) (node (lf 2072827) (lf 1153051256106614792) (lf 2072827) (lf 2072827))) (node (node (lf 828746454143238280) (lf 1135012670153392192) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150015983770) (lf 123155906297886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827031) (lf 10403102742) (lf 1827031) (lf 1827031)) (node (lf 3195173) (lf 6125057705276382412822) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 8560036937906308562980) (lf 9597689991)) (node (lf 15637880997) (lf 1080959577745129518) (lf 15637880997) (lf 15637880997)) (node (lf 48933166964805) (lf 105565196386356) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960349040712) (lf 1130531060959739942) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 25840603750407) (lf 1134996726496591896) (lf 1153056760107286632) (lf 25840603750407)) (node (lf 3691421747) (lf 100065759117336) (lf 3691421747) (lf 3691421747)) (node (lf 1761491) (lf 15033172044) (lf 1761491) (lf 1761491)) (node (lf 132507124990184) (lf 1130533264412213352) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 84023517546404981246148614) (lf 900827139535339566) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 8855401011470265925660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622395033) (lf 1130534357749841932) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304224686273) (lf 1153040261258608652) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10478164998020038606860) (lf 131954482479180) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 7084369473998944649260) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 1130533258909286422) (lf 876645) (lf 876645)) (node (lf 3391797) (lf 107763145932836) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 127555697705016) (lf 1335429)) (node (lf 319523) (lf 774702708455473176) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 9298122878036193493036) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 14496522328) (lf 7852597349) (lf 7852597349))) (node (node (lf 110510650499207) (lf 107212853870620) (lf 9076689887159191650340) (lf 110510650499207)) (node (lf 7315234859) (lf 1080973871396290632) (lf 7315234859) (lf 7315234859)) (node (lf 128106595147973) (lf 105565330604086) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930637) (lf 1098979474550980664) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6420178585566483398790) (lf 10940022812) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973740197) (lf 7084261378811794538524) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269451923604) (lf 1130493675550572552) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1135041812513980596) (lf 6124994647185017716744) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7896026202252887867526) (lf 1135006073083625524) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288703129) (lf 8855220868584682405918) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056415) (lf 1130531059349127182) (lf 2056415) (lf 2056415)) (node (lf 3211529) (lf 9076536752677232869390) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 130855172161606) (lf 4630585349)) (node (lf 12148056197) (lf 85771571265564) (lf 12148056197) (lf 12148056197)) (node (lf 1663171) (lf 7379562416274619760686) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1130494776941264932) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 123156242235488) (lf 9076680890955053170744) (lf 1006739467)) (node (lf 1062952877763674252) (lf 9297861658262689251352) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7181279307) (lf 7896107289032050409536) (lf 7181279307) (lf 7181279307)) (node (lf 1135039063399415980) (lf 1130537660042870852) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 29139004465171) (lf 10603749406) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 783712102170083356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 1130534357481406472) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986815033) (lf 8707610875103090622472) (lf 7986815033) (lf 7986815033))) (node (node (lf 84628054252196339615170568) (lf 12214362166) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1548443) (lf 8855337962174994251806) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 882790749048438804) (lf 16980386013) (lf 16980386013)) (node (lf 3490073) (lf 1153055654958497812) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 135255768875116) (lf 13221798021)) (node (lf 15503515783) (lf 864785696119324716) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821732469624815622) (lf 9298239972726016966702) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1130537657895387172) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321394720901) (lf 878300893584719896) (lf 1153040265016705092) (lf 86321394720901)) (node (lf 1071952929991475342) (lf 94568200896536) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122059348295822) (lf 138551351017536) (lf 122059348295822) (lf 122059348295822)) (node (lf 7584211049) (lf 1130538759688732742) (lf 7584211049) (lf 7584211049))) (node (node (lf 10537312389) (lf 1080958479508570156) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091735) (lf 9298023790048298139676) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287234073) (lf 828747552983023628) (lf 53332287234073) (lf 53332287234073)) (node (lf 14020088513050675347548) (lf 107761535320076) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 972878684850667656) (lf 13087801408) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575901) (lf 7084333445201925619756) (lf 4362575901) (lf 4362575901)) (node (lf 6510338137) (lf 747682760361295894) (lf 6510338137) (lf 6510338137)) (node (lf 3162407) (lf 7969732112650693017622) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3424633) (lf 1153012775078117412) (lf 10134610055)) (node (lf 127555698213028) (lf 98965710798900) (lf 127555698213028) (lf 127555698213028)) (node (lf 7047028807) (lf 1080962874132234292) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388489) (lf 1098969578946330662) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 87420906365067) (lf 13087473688) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308936883) (lf 105563317338136) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 123159664394326) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 1130538761970434152) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421443301511) (lf 963865988708352046) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813337) (lf 9298167905236374257692) (lf 31339772813337) (lf 31339772813337)) (node (lf 778323) (lf 1130538755796418572) (lf 778323) (lf 778323)) (node (lf 141304157569216) (lf 91268994875406) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 990895282651873428) (lf 1335372) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091053) (lf 864785691555921964) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 1130538756467507222) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 129753378816036) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 17181376568) (lf 1335431)) (node (lf 1368227) (lf 900803498022076440) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 123156845821996) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 15838961772) (lf 7315693637) (lf 7315693637))) (node (node (lf 84122371432581) (lf 107213927612460) (lf 1153055656032239652) (lf 84122371432581)) (node (lf 7315234853) (lf 1179724) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147913) (lf 1008906378532192310) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016824881924623630630956) (lf 140749837656120) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 79724123619464) (lf 774706001822973982) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322573461) (lf 86871887822876) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106488855) (lf 1130504670667014152) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805995245751) (lf 101164197019656) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 13745439023113) (lf 864791194952532022) (lf 13745439023113) (lf 13745439023113)) (node (lf 516157) (lf 819741998700740638) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 1098963530759962638) (lf 1728667) (lf 1728667)) (node (lf 3178765) (lf 90169885884436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 127557845188696) (lf 2483200005)) (node (lf 125906229502117) (lf 783713206245113886) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953832472922519257092) (lf 8855301942174068244526) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 1130511269615927332) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 131954482741360) (lf 9076843020541638803512) (lf 13624254603)) (node (lf 3154468903) (lf 711652309108768792) (lf 3154468903) (lf 3154468903)) (node (lf 7315497029) (lf 963875879145537600) (lf 7315497029) (lf 7315497029)) (node (lf 13503521126143666995246) (lf 140754334285892) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 86321931657363) (lf 878297596391964716) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508519) (lf 8264952078723155656732) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 1130538755527983112) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852466233) (lf 8707745983091911983112) (lf 7852466233) (lf 7852466233))) (node (node (lf 101715094462613) (lf 107215269232704) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564827) (lf 1080950779504328734) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 972862741596012564) (lf 16980353181) (lf 16980353181)) (node (lf 3473693) (lf 101165136543766) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3391851) (lf 17181818990) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 1080958478233501740) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512007) (lf 7379517383576880857140) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 1130504672680280102) (lf 16040911015) (lf 16040911015))) (node (node (lf 6346382602072256233604) (lf 900809545872900120) (lf 1153056757691367492) (lf 6346382602072256233604)) (node (lf 7583686701) (lf 6715425574329711493144) (lf 7583686701) (lf 7583686701)) (node (lf 1071978770662473870) (lf 123158724870216) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584194665) (lf 1130531064315183192) (lf 7584194665) (lf 7584194665))) (node (node (lf 1237015) (lf 11544059948) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 8855337961075482624028) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384969) (lf 891797947766325260) (lf 14564384969) (lf 14564384969)) (node (lf 114852565098911132447113276) (lf 134149814779916) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286299) (lf 13422362659) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 6715425585324827770924) (lf 8389107765) (lf 8389107765)) (node (lf 141302345474265) (lf 882790749182656534) (lf 141302345474265) (lf 141302345474265)) (node (lf 3309863) (lf 7305658333195195957270) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 8560118002699601379364) (lf 13355901063)) (node (lf 1400875) (lf 900819990696493110) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 117659824472116) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 140754334040102) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96216999387271) (lf 878297595318222876) (lf 96216999387271) (lf 96216999387271)) (node (lf 8929043885775664726162) (lf 963853888912982040) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564352149) (lf 131956428636256) (lf 14564352149) (lf 14564352149)) (node (lf 16309182643) (lf 1099009161364930670) (lf 16309182643) (lf 16309182643))) (node (node (lf 118207768879239) (lf 1080971124630487086) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655833) (lf 138548935098396) (lf 3825655833) (lf 3825655833)) (node (lf 680011) (lf 10403037198) (lf 680011) (lf 680011)) (node (lf 1157563658807279808) (lf 129751902421006) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10551816850382935736334) (lf 14362001475) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 9298023798844391161900) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 16845684774) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 17181212708) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 129755526299716) (lf 1597579)) (node (lf 10773132750418740527108) (lf 1134990678645768216) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140750441922744) (lf 8264952088618760306734) (lf 140750441922744) (lf 140750441922744)) (node (lf 6778560549) (lf 16846323828) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370117) (lf 100066498052150) (lf 1153022670817132582) (lf 110511187370117)) (node (lf 130303739125925) (lf 16107307120) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 8855401025763917086774) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639725) (lf 972885282054144068) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1543675923) (lf 864777994370547742) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 7084324429206577840156) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 1130512367248523272) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805928128694) (lf 127552476479496) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 48929945346057) (lf 100060658843683) (lf 48929945346057) (lf 48929945346057)) (node (lf 516147) (lf 7379562407478526738462) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 698140415546802196) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 108861583835156) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 135254426697816) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 900806796556959774) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15369576645) (lf 109962840309806) (lf 15369576645) (lf 15369576645)) (node (lf 7047274535) (lf 1130522264732368932) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 1597584) (lf 1153056756886061112) (lf 1155085)) (node (lf 7449468967) (lf 6641602569237720039448) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939107644646129676) (lf 12885524544) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194343) (lf 1130531063107223622) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537312403) (lf 864785697394393132) (lf 10537312403) (lf 10537312403)) (node (lf 93694038668630720082395158) (lf 819740899189112860) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 698139315498287116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693418338057388088) (lf 1153040260990173192) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 101715094446217) (lf 1008911880586788928) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056371) (lf 8855401012569777553438) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 1071941933398343700) (lf 6376054815) (lf 6376054815)) (node (lf 3408159) (lf 129752439291926) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3244399) (lf 6789149506826970382372) (lf 4764852231)) (node (lf 12416508041) (lf 864786795630952494) (lf 12416508041) (lf 12416508041)) (node (lf 14430036103) (lf 7379562419573154644020) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 1130512369261789222) (lf 1908841) (lf 1908841))) (node (node (lf 774704907278172292) (lf 83567984533528) (lf 8707908156658962727000) (lf 774704907278172292)) (node (lf 167133283991596) (lf 8855247886883911794712) (lf 167133283991596) (lf 167133283991596)) (node (lf 7584096329) (lf 1135024762163740748) (lf 7584096329) (lf 7584096329)) (node (lf 141303419363565) (lf 1130537661385048152) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 30238650327059) (lf 819750800632234030) (lf 30238650327059) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 1080949679992700956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441666201) (lf 1130531059214909452) (lf 119311441666201) (lf 119311441666201)) (node (lf 9445872513900345000124) (lf 8560027917512914272268) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286173) (lf 123156241842252) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 8264952087519248678956) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668572) (lf 972862741730230294) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211569) (lf 8707754997987748134934) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1188963496369373188) (lf 3416479) (lf 8560172045895129923620) (lf 1188963496369373188)) (node (lf 11611234443) (lf 900825488254632000) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 131953475846196) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 1130512370469748792) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745239183) (lf 900809546141335580) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412517) (lf 8855401009271242670104) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443449541) (lf 1130480481410842632) (lf 16443449541) (lf 16443449541)) (node (lf 13724936101522781798452) (lf 1130538762775740532) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 118209782145171) (lf 819754099167117364) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543129) (lf 774706002426953758) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608356753915930) (lf 828747553117241358) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3219847) (lf 6125057700878335901710) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572064459407374) (lf 15033172035) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 9298059827641410191404) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 13154607172) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 127554489745446) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p35982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x123c33b5279817e047293bc649238d49d6211926ca4e703fc08d52718f661efa937c285078d4746264811a90174744405526d805e10ea935c20f0c92090a934c2bd0481499e3ca92658ff6206c8f14515884a191428a844ea43f102490f526389ce14fa930d15d102914f629e87d8a4bf20ec3eb525d8ca644f492dc5ff0d9149668d9884ca4af0afc12052558846186c21d453d8ff6206c226453b8a76162c29e51978ab2465a929c6ef0c5e1822928c33d0fa9493e322851d089d493642980850f2720ec3c943678cb201b4230436586ca0ecc1b3524b807a044490551a7841a469a3eac20f0fa949260c7818d001a03f405552478fa61e7e434879ea48b18142fc92438a5a1182920c00d0012062291fc00903152186107824123ae02123eac63f00c2090a3d4c20f023e066419a824302ce1f5443087a8866308bc0a9832d86620eac196523d8b8e114c29a523b8b5a17042ed523982e6172429c5237828a16d428552358b86177a0c8c3d107960f345f1418d832200540c64f25a0b63fdc1838faa9e273c2c79283071e2548ce09081548d6716b42b085da8d5f1acc2f786aea4631d942ef47db90ca1f6a917c4d5099a02ec087522d8c6608e2915c35d06ae09ba914c5b503d9489e33e86c8a44b1bbc38752238dde18bc3874209875e0ea42e28208a443040c012521f865e0e521a8c35106960f1a90ec5ad0bb5486e35a84cc84af10242058256a433101c1af52178c0e009290ac1210315484e2f685ef0d9107c60eb81f090ab1fec42a477b8ef621320f8c5b503e148460a8832aa41f02cc087520d8b8e1672905c0b301b51c8e3a387708e3f1c7c2fc8722a41304fc8fd5207842e481632d8256a407100c8b552018b02161426645e38b5a46a2103c5cb040d17862f185810bc11fbe43887eea3ff1c5457351fd8b6a141487751fb8b6a43ba8b3c40b22cd47e60eb81f0a3ef02cc06c51f583ba075c06c51f3843209fc01251f18c8a47be02c844d2386021a8e3c059238d47b687b839302a947ae19b8242a3d3100c20b48138f1a1dee3bd88130899479e27486f8a3cb005c30451e38c921136212844ca3c3164426751df884a019422751dd85d60f1a8edc3af07820aa28ecc2170cae18228ebc8050f1947562e184cea3a7020c3e3c7c723a321e43c747e190d21f828e7c66704824736402884c904f20ec41351cb90ee1f728e4d1b31041471e212844d238b020c8e1c81310ee1e328e0c48908de347a8dfc27d059546f603384ce8de718243a486f30b3946ee31486df0eb21aa28dcc4990ced21f61069153044d1e1643e8785107e174a8dbc3cf082121be440873d0f0f1e1c43751b58b461d3a21cc423087111262128448a36721dc4094223841a088a3a8c7430ea146c603480aaa35f019c03684ce8e9f1d0c3a751ad8c9619da8d5c4230c2211ec21c479b8f361f228d4c5c30bb5469e1808613006e08928d2c27d0172043a070c70b0ebd037606e800b01c144262049108a34707541fe815903f5468638387010c11467e1ed86950ea9467642188451005466e0ec82068eff14843b0c82d0f8110863a3875f0ec21bbc3148608883f10841d4841e8efb001c3bf877c8f5b21c43d651998c26088a8cbc4e70a7146562958460a3270d748bf51918cb2463e37783570e41463617983c6a13b426c396909ca14b1ce439790a4a3170bac1b051898242063a8c3c42b042a013c01247a390f21e8a42ec87710b9364e6ca8d930b3946168c0884ea30718cc0278444901f20ec407518190f21f1a8bfc6ef0e4145f617c83948f9b048c1e347838f061f3205ec1dd017945be11580248f7b45bc3de517b8c5a1ab28bcc21704ad45de0938188a2eb04840c447b98b621ee28b9c10d05a145c61f681eea2df222441e516d829e04fc012414982760524012516b84fa0b420f7c5b503dd45a61c99138a2cf172c0ec810d0411459610b865d04ad458e1f1841c8f3721a43cd516187ca10728aac1d722a91e9643087a490b721a442d515f8e8e1d828aec879101520a64448828a2b71ecc41f5159a1fe20fa417c845105d20b63c3882ca2af20bc42287f0a29b075c8a6515587c607c28a9c80f10761f2a8a8c7e910e21ed28a6c5b72299453e4058879109d45361f881f0a2971bf41eb8752a29319f4355514784fa0b328a2c64d0ced450e311870f0bf219da8a0c789110944fe05f8689226144f6329871ca23f0f6488f513ba1fe44ba89cc3e1082d44be1ea912ea26f0e4c20b5135871e43d2899c21904360f1a898c27d055d44363a1910ca25f1d0c2d586fd0ea544b61fa910ea257445420851298ffe1ece43f87b2a24f08a41f382a88fcf21fc3f35125885e10c42ce5123861e446a890c12d0df6142a88fc5ab0d221d5288ec2eb22352d661e883cf16b1446e13e83e7078d44660e985ab03c9445e09681aca22b43fc3ff511387d2050c877511187ee0fd4612510f85ce0d02886c5ab0ea5442e0a581d0a21307640b88206a20f1f14402c8770f9d1e2e3c5880490931dec42485eaa20b0484012510383b20822880c4e70a1543fe43f887ca1fb1ff487dc8890f7943e605f82aea1ef0e3487ac3df082d43ce1f382aa8f730fb40f847898f121ee2878c3f10b6e07be0eb814503dd43be0eb81eea1db074c2d283cf03c943ae0ea85bd07f207ea874c0a903a1) (ReplayFast.packedGroup 6 0x478a833d07909ca208440291b32636422c8f19066a6374ad483192e925814ad602e92b4a33f18fc1205079a39e1b6c833864901da467c288485188c24c5c31b85ed0ad211142e6907909ca20944288fe71fda4c663088666a62f1954230531580d24bcc23085ed088a4c467f6847b1fcd4c3e41c930f26214c4e31e86db089a47268e484e4a62344b47f2825f26094c3e42c930d9fda3fac3968ff4a6173fb42428feaa48f3e1c2428f88a12b4194242906681db017415e8241248e03b283cc6db0da6425283ad07520f21cb483b5309a4be49aa97ec4b9235541fe237846520fd20e6034883925fa098c8529304a60f4ba47c392ab20c94c167b68fe91fc64c0e02f92aaa5334a648f152fd90724bbc0dd92fd25fd4c063158444a5ff3db47f68fe924a7017c31e86db24a54bf642c92fb9fda1cbc7fa52f58db61b6484952ef9fd61ce47f6483980d24bbc0dd88390242452a41cc06925ea4bbc0dd8838a5f3162c2c984cea5ef101c1b04839a14a134432591bb229604a441c52f580d20dac137911f25e73fb42378fe8a5df0dac03492ef214a4bc67f5846d1fd14bbe137911f22594bb60648024a5c71dac20f52e18b8a440a0f6c5b103d94b460759247048144b6896908908de4242955d1e30c920af494cc81b0fb20902929c44d102e2094927c4e50b9a15a2924c0390875473e36d908a95bf1b641828ade907319dc2b488390c4616b428751bb8dc215a48dcc5ad2469467e0fa8333031946663d28006a297062c0c784090b96440a896c48508da422a88fc65d08c142963278460a13b0194968488989224b8a43fc06f2491218602b886090f318fc8e748778c1a4aaa438c67d237521a6852909c90cb014c95a485780ae49a2425c42b24a52116032924e9087019494c420d841a466241dc743233d03863a380e0907318948dc41e583a607920fbc1d503ed07f60ea81fc8eaf1d0c3ab4221841a0882113c20d044d087e106821e844b083411241e783a6079a0f4c1d303d107860e981e083c7074c0f14435884610d221bc423086d10f6211843c906f0db489641ff83aa07fa0fdc1d503f507e60ea81f8848b083c122423d841e08f2227c425089d09061078240847f083c11f48358e86447a403c74322951d4e3a1875288a3109422847558e861d5223fc47f25c11fce40387f28f87201c3e147bb900e1eea3fcc8450ff11fee42288428f5f21143d747958ff61e5240cc83b1031207e432881e8fd321c43f4467b90fe19ea3fbc87f0fed1e0643f87809067222441947eb91121faa412c86910491e6643c87988ef321dc3bc467b90ae19ea2f5c84b0bd515fe41c857e906720cc2bf47f9906e15fa3fbc8350afd0e9e3fc83a68f031fdc1d340078f02001a3bcc779000d48a60eb9228a503017c940523b8aaa48ea922c077248949ae032926a86cf10b41b34257842e095a916c2152459479e3a491e6a3c701948f152eb880644e23dcc1d70f7104ae0ed812a8df31d2437c428784320a1a0f5c1d703d507b60eb81ec83e7075c0f94239842a08e2343c74b0d0d1d7e3a3875e8ebb1d1c3ae4461885a118217bc21b05ed08160ec820484170764105420383b2080a3b1c7470ec544361ee910c888b10ac22248598cb221628b2c07922c9460e2159182a5d3017c0328f7ea5cf0eec1da8360856705a401242ad855a0eb415952e58b0a134a971c043085a18bc22252e180724ada96fc0ff02314b7624a842d0a560d9a96dc67d0d51487e1d983a9243d4b6602184a0a5af16042c284cea5ab18ac18d511d880e44723ecc7fb0fb14b4e1a383c6a5a3083c31e8425057e09043ec87fb10364a1c22752cf8ca61c6a8e7c20f057e1b448e751cda39a199a29ec63d0a794b3631e877aa597496433352c98eb21c3a963c75924460be409a52b9884a4ae2962c65b06aa45fa961c20f058a090221dc423087549b6211861124d9090e1078242a517083c31f928a902718f4409520580ea085c1ae9204a58318f422652bf8bce199a95ec02b034a021295dc10500494ae628b844ea4af083c92b52b78846184421d52b58c7e49a2959c0b70b394ac630886390da2199a957c67f0b3921563ca88550ccd4ab642a8794a5571b5c33352a9a3ae01fa921c07724854a9e27b859c898f131c2ce4859885a01dc29984608f5301843d444d590f22162268c4d10b1a13523cec8770f39217e434885ea54b1f3c16f52a38c92019410782bf2545472e10791caa54719e412088638d721f643fd88628feb22243fa83a6a4f7193c93d5269841e49a2950c5c30bb14a7e377871aa53b188433e86dd0d594a6e2f2844c889710942255299866a49aa94bc1c1007e02aa94ac72124cb0ccc288c06524ca49aa286c50d0b061442949c305142514560328514a4cb49943ec5291889a4a3e075879f102d4a362c9858d0a69472e12082e10f9f472c3e747a790ee1e9a945c33504850c6e215804908890c4618d8311078d145628a925f0111499e93380848113083c04446998cf21a62944c6f50e394a1e289871e840f081c90752438c9e10b42499242a50b17ec2fe802486930d241e3524f884a0cf4927926b24bf497c40c5283885a1884024848f088949ee312927aa32b10b4326849323294a06320844ca4ff17948e3527d800603aa8f5c20f00ae022632391ea810f021c0008088a4f7)) (q (ReplayFast.packedGroup 6 0x4a9a830c0632571417e32d91929fd70e2420b4fd18aa213927e7c68101693f2e20084189f8f00d425c88209f67174c3fb883e90431384411882122ba46cc83a4f8f80be4a04160928e9f070bac193485f85e6479a28bc2850c11127e2c5859309a5091628b825f1f06111c28b82451fca3e3c24f8feb0e6e1cc442f4f8f9fca3fb439787351fea3e2c7f94f8d8b22166c26746b985821ae27c4c5f70d513e0e28b82451f123e347c1825f20e61cbc39a908f211a3e2e32d929e8d0b1a1405ac0b5050d3e267c48f8b1fd13e367c6908b093e42227c6c495092e42427c1cf8304893dfe5d684b91efd3e2e12284971fd93e2628b865f04be4c6a7c3c36726313e16202841c95ff15442a18afe9f0712547f54f81896e46aa7bfd32109c1217e42f84d09ed71ecc8764af1875a47e242fcff510be3fca50dc061251520e62e186b28a2f09142318517093e125c336826b1072417c83287370e6241ac7c4906c907320e47c08f871f0a1cdc3988f8d1f1e1bbc94a483980ba20e4955908890734c0c83987370e6242347c48fca8a2f3fb4122846315e2145c7bf80610c7e1b6c50d8f85108a3e3c7b58f8709363e0c98c884d100a20e43ea4f6b8e663e247c64a1b88c612542488f871f061cb439986111f1e3e3443c885f1f15145e122826f15e202a4053846300b63dac7d990630db618f422688172366209442684e52632418424d93070a2e154450d4fb3848a118c31f8fb3256a1b6c3eb8805103221348f193192112126c83d4fb388c61cb43998fcb256a1f5c40c91e3211a3e2642f84d09ed7118c24a84911ed64194396873320da41ac32c929e9ed718fc7d9863f0e5a1ccc36d92b5100a213498c8667210a420c843860b0c1a19648bf86ef21020e0c9644af184de09142318af11f123dac7bf8f850c7e1b6c9748fc71f0e126c7c1877b26313f1e39687331f1e3e341ab885f213a3e2a7c4c24504de2bc405480a708c64c8c7e390630db6017c31e844d1f1246cc426931920c2126c9838fcd8aa2150c50d4fc788c602a47e3805d0c7e3f3c1998fcc9f9f18fc23182430a2220148e79089109a126c98c907a9f8f18fc3968fc71f9b06340fa80ec9f970174955908e9f8f0ccc9158511211d2bc6231849509223f1c5788f6b1f0e1cb43998f8f23223e327e3cfc720ca1cb4399906d232241aa578c63f15e23ece7b6907c95e318fc396873315e23db630886db0cce213440292b495e33f2c84291912105296e22686cf259520e6199871e86cf2134162d1b323c509167b6824504c620e41b38a5b048a0b14035911f04be2bc47f44c91828204aa578caf125fe3f940d08fea95e32bc428b92ff1fd52eb601a92fc90bf1bbc96742c59fa201ac88f8fcd0c7a017c2268817104a097c7e786db249d09167b68fe3058a0d9c41c8a5b1f66478c40d87d90c92017c42f929b172a0ccc122485f95e2217c0b28245857a0912162c2c5262a3fa25cacb95175a05646484b9582ba056c5ca4fd3a29e10d27aec24324be113a162cf6d058a296c9824ab5a656199a42fd29b15690b1641c8a5b00da4c5c2308637058a217c7f1805b1fda3fc47f3861110f1217e41c836714b601b498b84610c6e0b1442f809915bf17b4222485f942e2a340ae815b26690b167e88fc71fa6017416286cf04821f4c402885f109a4afc35c4a5ba5e209ac7f288391eba4bc4135836714b64a4c08c8fb3264a13fc28092d509a246ec7f9832d1f2e3fbc0cc8adea5273ecc135932509fe14041968fe51f2e3fcc0cc9292a5e33d7497952d1857a4b427aec06d214a11842f693110086111252dd2f100da429498543679eda4c741b38a5b1eba20e499981c504c63fa49918fe525f63f8a99aca3f261a29da999c03d1fd2017c7f6863d0db611348d9884d2632199c9958fe6a6630f8c877532f880a080a996c03924a94cae30584449f9f3f3c7e487391fa14c761b38a5b1072028c98e53239f8e01749558fcca61b102410152fb866a14421b3c06d06ce429498681c525f63f9298fc2ed02554c3603690a52619296e52d9322a25b1b8433b4a5b9eda4c7c52d81c125e1296e995912d0c4a098c0e284ff065a4c7c268864b0cee028c3618f971fca3f8c7f98305057a296a995d31f25e54ca6178812aa25b4c7c7ae803d20ce44b298fc06d214a4c7c9854f5d9e963d749918fe70972046454553278bca10e2991d323264b3fa42328fe6a64701b48529310a4c349842275321904a203298fc1c509fe3fb47f287351fe54c765468fe91fd6145c7d9531b9fda1ce47f24f5d9eba028c548530d86ce4c3298ac06d21493d767ae930f8086419a7aecf5d00da4bca977ce391c76167294dc5cb04093d769798461223e18dc13781c51eb9494e8ae8436a48f12e421c5075a53610e241cc83900d241d48529246a0eb41d441cc069107200348a55075a0ea491e41c8043007e06ec96b92f90a1141d641c800d00d2452c42c81b903764bbc83a5095a29e4c6283fd07f211611ec83d5079a632184401c9077909e21468ae843a907301a442890a51072098c135905f1f0241cc02e92ab08ca41c4833c62508893d7e2a1855115e13d76923909500ba0af412087d30f3e03ac0578f5f090a3d72428c83900d24c3c0dd931510a2419c12f8f8120ee494c83950678ad217347c4d0671f123e147bf86db2392) (q (ReplayFast.packedGroup 6 0x85c012842b085a515c6b08ea51d8200d4a2c8e4504b609746948ee50906516e31e91c6a8b310ac7529453852a12e44a3494388563a9430f8035085a3b041318d2908d6514a44bc897085a3b042158ea508d208344a187cb014e1e4c69480590105515ea28842b052e251ca2ac4bb096e354aa29c059268d5146216842b28a20a6425d8946a8a3354c6ab8d490c2e096c12e8cfd1aba00bc24186d70c7a4202a27cd651ac218341d783c1055e076c1db81dd1a9a0b3415f8937052e352410a9187004a354c2168d5700ca11a443c493783b6077449b89350049513614b8d48a897056c0fc40e18b660fac0705449818a079aa23c247071609caa22c14b07220732119c67504e2085401282330c11510e218842d0a6d510631586290a0d50fe2d1912b0ea950f61fa833f082250ee3f788008d071d2c341859ca873086410b82caa86f16d405d80b30b3a0ec48fc54358b4a4ddaa19d14d008a4fdaa18c17d03060092a17c4e70aae1422a16c28305a150ae350869b0c1150a638187090c11509e20485c9030a466aa12c5bb1989508e2048171040550862e481730409507e2e481732335507620481810405506e8ad85d2a83307f43dec7bd0ba5505e2ac93fca82b16f45d553cb8bf617f49e55413848e0b3aa08c0f908be1342a07c0e302315036046811aa8170fc43af54098a0646a29e7c5b7279d4fde2db93f6a80f16042c293cca80b028c08e53f98b6e4fe2169c38b049a09b2167c2d3076a0b3aa01c14524514f961f493e4a80303fc36182d0a7ff091c1b24c5786f60dd462b53fd828a1422973d2e705994fee0bb81cea7f3050c9fbc3f121dd4f262d793c8a7eb100c16653f38b46201a9f8c4ef025544de201913688370f943b4841aa7df0f948af53ed87c607ba9f5c5af24694fa642c911f06c14f9e25980bca7cb050c0f55389825a4e2292dc403226917e62fc925aa7c7169c3aa432186421c3a9f0c28b06114f7e2d7876924694f761cc833ea7b71d0c66e53d98b6248d22e0c5ad0b814f5e1f191faa7ab091c16653d38ca61b229e8c767083d4f3e1f8915e9077169c41d53cd8d8603fc26953cba41200929e4c76524694ede25993b6a78f094490c469d8d461a743044feb88023faa9e2c27d278703fc16553c1870e105a9dfc22905da0c9a9d0c3ef27414ee606893b8a77b08a419353bb8ca219da9dcc0cb00494ede07980bca76b08a413653b385d60caa9d8c715106d4ebe0a5850aa75b055c0e4539b87ae4e6a0ffc3fd0b7e059438a81ff06824eae3f787c0a74316bc9d053a98c5e11129cec3ed27394e9e2d7937ea74b1b0c16653a385e2423243ac78b10e94e863b2937ca73f1d942f0539d8b624d729cdc30d0fd222043a9539987ba16ac3448754a72f050c195539584524e4c3ac82aaa72708a4194539187c24daa9c7c4e70a6d4e36069914ca717117430453898df60caa9c3c0d303d54e162ae91a8a707052c19553818b5a4dfe2b191a8a6fb1a948af537b8b8a44229bcc3e526d54d962059364a6ef04c40f25375a1fe201a9b9c32f26e30eec155536f82a243ba9b6c69516e54dae201841ca6d316c4998536782ba0d022eec2e70fe90bfe17f829c8b8317042ee536581f64b829b1c393083d17762aa85dca6c303ec168535f91021e1c3a0535d81a647e29adc2a926b30a0435453578a0e013498053558c521c3c2ff86a8a6a710041c090f49faf055c38883629e5b091c1654f118b6247e220dc4010712106a787cfd71e2201940318f0e9e233f5c79680611e213f5e02a805700b23f5a8e1c05708ea192404291c3089d4d4630f922aa69f06d490a5315892e4c529a6c05300fd00e60d1803926971f1c043510580de44129a4c64904814d1e8e9922aa68b01c48355343805a474c99953418c7e184c99fc6db0ccd3d7628983331eb91df60af877ca66f00ac99b421f8602087a8abd1570a414cf630e830700fe4cee3e38224a0eb187c83a53398b92440a99bc48108754cd63089292a667184c915532b8c224a4c0415323880244d2990c63d08ee00b43098528a63b00bc042531b8c2618e4368919324554c46014930b80a6020a42ac52d091a447a367c0290c721b3c294c8550105149e29485270b39296e31c8a5aa60f187c111828924154c1630e922aa5ff189494744c78986131a92bc64324ad4bf627092f1904a1e42965c30325954ba63118676a597187411252478c3e491a964c6410052471a95fc2eb06c54ae6090919aa54f020c94fd1d704814a56042929390a21e3a947c48f08894a2e36d846f0ccd1e5e3bc8797018d46c60dd91b0a49f019c08881bb015548ae0198295044500e601c920d860208928e7c061066a090a8ddc14b220146ae0b6812aa32746044278666a323139c906512d8076187c21d830110221e0c112509d8076187c4284a8d852a2a3284ac0650c92495a848c2c50f89423e3658676a11b13ac095508b8c9644b2844c04105592a3630f822322a610ea51fca8d142e056c51f508787c2105c842c3b5055d420e2e5919aa10341dc98c507d8076184c333884f2302088c83dc289249541d601d843a9edb18fc7b6506586a641948b247ed8fda0d02839c5cd0ee941b63248065057e4a6221bc039086d2ad631e846f089a46cc4268ab4a0d70b2432b9178a0cb091c086818ca0c742545d644fd89fa) (ReplayFast.packedGroup 6 0x3a6c9368e34a8e700a432f81db03ba461c252947328b63a6aa39c21503b6075c0ee8bad0972418c40889d116a618f43ca8025045e021c0258c69026236ca963cd0904660c8494881db0b12165c0ee842d258e4d2c71e8215230e00940258508a6974d0c98d80531db613246c452c784660c8468492911bd24b1c6f840c181821de2963c65f046634241909291258e1bac3658de9085a076c0ee8215230e00940258f7f1d5236bc31c934b0cce183c75687590c5a08bc115870f0bff17fc358534b8052213c429915d0f26021c76081952643518499052c79bd2076c0ee86df258e1e3c8ae8e55230e2eb475a532183b607746e69187175a375a963c029010e4c44041819500aa51849634de9a6664d0c98d87cb00a601543c98087032a51846f492c7899235ca948c6cb1ab6367e94892c71a92184c01693210f1e1e4c8ae88532696199c6a986390c7612346b28d9f0a564c5a9a5cd49005a184c21d5321810e020c0ca805526414b1e948842d03b6077410a862d230e00946a98027009634fc96380871d820654990d4611a854b1e3c7879322ba214c92a92b1263235a46b2863b0c7e19f46b68d4d0dde4762948c1db03ba355c948863d00b2461c6a9802f12ce4c62962c02928b54a466a48d5724db016499050818c2242028c7c59b0b2213327e8c06510f13e3e0578f8e9d1f132408b4d3580be4a424bbc52b25890c8611983c103b60ebc0ee8d35064233f468c862b230e0aa4686931b1a5a19f43998d311a721d6436f86aa8f470134919419f8052076c0ec8087010606540d4819f00ae38c46e689771c590c862a082330782076c1d781dd0e721ccc3968321230e0aa46cf87a31ad23a3c72693432636015c0298ef71cde365c1aa906a9b3f35b47289343263601640298efb1d9a13246cd47a383ba076c8c385050f463a5c6b88e551b3e4d2c99947a38a0a1bbc0ee81db230e18ac1d783bd0eb21c3c19386af0d961b7c7e887a3010e367e0ed81d9032a067c0d28d9f06ae06223d1c6390b3616442c485970f1e1e4c3d188530cce184c6a48da700524b240d292c725de047c32c8dcd0a66463a7e8cd651c9236fc99981a526950c862c485971cf23ab475a83211d6134d62a0823308661ce4399872d1fa216242cb8d151a6234e469a83218c521bbc3ac83210a113f46936915d109e3f4499ac6db26313f4699a926d101a20943308fd1010d4cd60179334a8e30164227546f8352021aa35c67d23b1519e215842d094d51860ed81d90a5a062a90bc1db03ba181490b545780b251560d48084a50b076c0ee9284a8a717dc35854518106494e929878ea89f1884a26c6dd0ced4aae25c8a52846708cc70b4ec180aa065c03f4ac5808600fc2844233875e0f0415782331d82342456280431bfe0a6425e809914a52b1601383af077a33f40218041007e354c9558d49289a3574a2a809d04d62b146a7832706fa2f6aa26c20d0f96203c7c04ec19d823512778c0590dae183423b863d0a513b9624484c91d793b0614c807d075e0f0415784bb023a294a752d1810fbd39a6734804f00863432734cd19008238d2722c3532481358623e8ea89a53076c0ec81950346065c7188dcd12ef0d4c0c44967a55a020a4a1c5bd283123de02b9256912f0b0416f486390c60902119c3af07820abc0ed83b703ba08cc44b8215043a461c012842d128623dc14c94511aca354c6ab8d4d289e0b3436682bf1aba25dc134867519fa11ac4b348f7885a0f040eb83b71ac23bc47528ec11a520b3473482bf12da031447b4d298c8200d412d825d1a523b94235805901061b4495693189287385c1d783c1055e07740ed889728ba0854012821d04660edca2882cd28ce513244bc233075e0f0415781db076e0774955945d112e0b3410b8025085651542158d6109723a9244bd2ab28ba076c0ee8937289a519c7788e45057e00cc7348217004a225c4a18ee4a89b24dc0ed81dd1ac2359415f8d4d042e00942159454a5574aaca268d60a5570a5414c8e449b27364c16082bd1cd9364e2cd85910b12165c6be82bf1b2508ce1d783c1055e076c1db81dd28ae514c11982cb28c208548c38025085a51ac6a68d3d1aa6355c02e92ab08d211ac6ae826919f951ae14c946f126d51861db83af07820abca2b82330596514c0ed81dd28d60a64a308937004a10aca37d45d097a51b672c82bd1b0551ae6a68d3d1a920af414b8936a8c3514c14c83af07820abca29823328ae17d42cd8591099e5174a309454a8d310b42674233a8a60ebc1e082af28ae08cc14c946789765172119c1db03ba076436c94671a920a5ca2e94550856009430385f50bfa180c4a784450d8608cc053810ea8cf13246ab81db03ba076410a9187004a354ca2a846513ce27443618675021e029c2525465814e19d4252546387f21042a2ec1db03ba25144a38024a8a70ebc1e082af28ae076c0ee8e6928a6009410a85f528ba3a94a308ec10c92358410a8e45052a00cc2fa844508c622548e380a71a515186222945f8922123c138545d875e0f0415782151c8a358414a84b91289514e1d783c1055e515c6b0842b1d4a5174a298e44a8bb39a42168ec10c9210ac752803528ba3b941348d2908d6471aa2ece69085a3b04032864908563a94234861128ba2064226545d8c92214c9455459a2ba4952a2bc1db03ba)))) (q (q (ReplayFast.packedGroup 6 0x164490d419f8642054c040819f1aae01640ed81dd151a35248c393211aa6020c3c7915d24fe10e2546c05904660f041d7821d005a0aa40418791104a2afc94e8d64833f0c840a9808104660f041d78029154e08740cf82a9151a3a6c94e92c91d512a365468aa7075e0f0410e82a928ba11045fd4aa78642054c04082330b360f041d785910b12165c56182a925de4b245534ac380520c840a9808103b607748c38ac31d36097472e805728a12b0e0148059238a01640ee81db230e00a419081530102020c3c7915d04ba478c22693271cb12afe36984e0951b08cc1908153151a0202553d29d1c912a36144859b0b221cc694e84cc8103076c0ee8d5d1a4a3af4014847100b22a3404082951c82461ca288ea2810335746928ebd151a0164238802903b6075c0ee87311c8208548c384a51d462d4c5fd89d1004a012c11a8dbb18d204c4040473180b211c40148730951b0164238802903b6077425c8ea3230e3904398d27f268d0206929808082a70c840a98e12833f11f454641539b3e08cc1e083af0c42054c33e86dd04ba51ea0a9cd9f04c208cc3108d9f0cba054c2319481033e054c69c847d1d6910de243847d1d3d054e0cf81dd03b610b46cf8217004a08cc3988493154e054c3718d711d2e3b8c0d480870f1e4b148ae8eb51caa12e402584371b89054e55387310926067c6cf81531ae23a5c55f80870352383255fc78f23023ad49a8825d1ca9054e5538731092616240cf81dd03b610b46cf8217004a009c1198597157e353c6a98d5b28de1e3c8ae92551ad21d649aa81530a112afe55387310926067c0ee81db085a367c10b8025004e08cc55f8e791586021c3c7918104ba0f041d782a91c6a1abc96587591d592afe1e083af09722afc76d86d304ba0aa471e8295180d2afe25c8027157e1b4c745946f0f1e457492384371c92012c6df4abf84660f041d7825d0552301c35782950eb238c439b8e4c954f1cc424982331b3e0f041d78d151a4251fc69c87371a6209743ac82a90d5d1cc60cf82330e6233f46968d190da612e4a3f8cd08e63367c12e819f07820ebc1548731248635145538abf28e62b0e73c81a91d3d2afe71881a91c792a9e043878f230237fc9a88df08e6330046a282951c9238c46e68e350da6067425c92fd010d067e11981dd03b610b46cf8217004a166c1e083af03ae16441de9187091e013415484d31a062afc8478261064e1cc442c81cd15b62b0c14a8e3d033e39246d387910da634a44128aa7018a1382398c3af077a0c9c88f85910b2e14e4734916502f22b6c56182951c7a38c43988e509587075c5908bd9158604c46db81a91b592b6e1d783bd064e352469f8d4f03460c0456d508f891e0984740c65d211e45e4734c0ff15212afe1198d9f075e0f040ee81db230e0aa4681848f223e144c2168217004a01340138abf1a7e121c6ad9195248635b46a18055023e065c760878d0f4e059c13083391a9d2afe2c8859b09a6123c88f81dd03b610b410b8025009a461c1d783bd090e39a48b28261064e423c71e8db71d020a540d18301157e05e40e6508f876e0ef48ca924306c539a624781dd03b610b410b8025009a461c310865d01fe520c7248295211e39a2a41c48f03ba076c2168217004a01348c386210cba1b4c73482951caa520637186769cd3295c37183af076e0ef41308247064e10645268a4b149e0db474b4d0383ba076c2168217004a01348c3843319fa34b473486d3052a340c1d783bd04c23454193830117c251fe3718d38a8f70aa43564f7f8106475c92b4d9f885a3dfc2cd83c10b220edc0ee81d928f60b346cf84d2a8fb11f472c52a980ae4aa492b547b846618841e081db075e077433e86dd0d5a0aa410a916ea8f3021c76081a51b9e490c7304f7f8642076c0ee8d5d1a4a39947bf8ea3230e09c27bfd4791dd2015c01484b908fa020c3c7878d22ba201421c85e510ae3dfaa3cc0570052076c0ee86d3057e495c3e987d70fc21e4c16f8083052a11f472091871d4551ce0148a8ca697076c0eb804b063a070c0aa4f8f9a9a39b472e8f8f1af94c86014802f1aa5299e5339321149e0b5c542532185aa0b6452b4a679492299c16d8a5ea58f19048e352c58f1e46049a88eb48f371e6c0635291805a00a46a44f7f899236326f4c2cb0d91225e231889708d646b475e489788c646b475143218466225c33e832108c60f040ed83af077a165c0ee8d01085618ac8c382a91bd233f4686829508de121468e8d210caa132498b81170a56225430486b10e021be26f4c4890641225e19081db03ba225c8c38d01891211ec68c4897864207740ec848919fa34b468686d1052a4ccc3e487e1112e0b7c68082b51b3f04740874af99db64ac474f43219a120c841198af91ab61b6c6cf4af99a1237a457c86db28e52be60ee81db1bd2461c94883210cbe1b6c57c8e9f095612e46684af99a1237a436d81dd03b6085421680250096461c10e92910466075c7bf8daf258a1e3c8ae92c715f218b411586ad0bee15942ac846095f32be4556822b018a2b2a963c195032e4c82962c029010e3b040ca906ba8c2375a6f4cd0906424b148358df11bd24d2a948cd09064208cc365929100524b1ca39945b20d7197c2cd85910b12165c97793432636015c02980551d8a39746c38ddb20d651de1a98274a8eb) (ReplayFast.packedGroup 6 0x30475e8d5d1cca00a493b40c18bd2363468c808100de014406087d70f2620640419321005200ac6ab8d431a7e140431e90611ab503062f48d8d1c8234640608e170cfa02040378071002e00641d785890f2218f48e39321005218ac6b686531c62108435447918bd236347208d190182385c040806f00e239746ed92511d9a194c7188ed081830204037807100a20ad407b80c11d7a39746a2919e8183020402884250182357473280290c924a9a060c08100a201f40eb8d45233e35346e793430db600a471688b314622a3c041827309521e343c8934b0fc236a416f811f0181351604080510fae1e4c6a280829adb35746a18d4d1ada11dc4224e419c8235160148d449c8302042f48d8d00e2385c36f8ed11c8211c493b8e649c8318f423b91c69c6319f436f86c89bc711c42448ebc9b7735ec9408e489b1b3e342f4c08100fa01e42f482709a93399473692b11cb117a603e808100f209cc039807700a235242f484891b1917a62448d5d1bc639945908029015e121c2f48ed50f1a4d2c7608dba9a9301cc03b807900a238c46ae8de31b1a39945908d489c6301cc2cd859109a6005c70b867d0c5a006432a860900e601dc03c80510db638c46be8d731a7a18fc01480830f1a1e4c402885324a2199c6cd860f0dde365a718c0791c621e3440292b51be938c69888d449bbf1c1437c4dcd8a0a1ccc7264dc582f2072a6dbc111010136b6004803d0101367e3ac850e8467076c0ee82329ae3166c2c891af0101354e40592bc9a9300a498880af0bd21e3269cc2bd033a0cd49a691d7047934c61e083af03ae077406c80dd008e0aaa696c1db03ba085c03c80249a53011406f4d258c3e00ec690d1d30445054e0ed81dd02a517a6107879d100a090411e80e90bd2057c3bc4d1d857a298a68cc4711dc9345630686669a2316ac1ee87549a1b43f420845498a92056c6ef4d0388de4c4a67ec59b0b22134a5a9d33314473a9416f4a0fa55a21da4e8c4712591208e15f92a524ad1cc68cc81348c3700ec30f873126a108ce2f985f50049067e02e92d0810302040cf821715b60f040ed83af03ae0ef40ee8d4504c6097c12d82a90c3610b4012803f0132028404e83271586208c23d82331b5e288c50781311495208e7518e41052a4aaa30dc61b1d46390475e84b9006a0a5430f822308ca1cc68a984388c37166c2c885890b2e1b6c30d8731175a418c408863d0f064ccc97747319d3638d431e93330c26464a30dc46f08f63a6a270d46900490c8621684cc84671cc46a94005897200120cfc08107820ebc1db84e1055233f40cf82cd046627446a2423396a624da0cfc19f0466020427083af07820aa419088230c3533f60cf8321075e0f0427082a9010208cc67e882318d133f630d8c699bea0afc70d461b8b3616442c485970992355c9778ebd052a4ccc36d87cb101e2eb474d8ed115b61b7c4a7419f875e0f0427082a9010208cc30d819f1b264a74553829516424ccc3e5880f18d22eb4a364c698c56010c56d8895014e1112590cd8d057a3992553ce2d057a35ea0cfc61b076e0f0416583af09c20aa40eb819f126a23d4062896a833f186c1db83c105960c841d784e10552020411981db03ba2b6c553819f004a2c845a982951c6a11ec7204b5381322922590c59b0b22225a56dc1db03ba10ac0218024954f186c1e08321075e1384154808103b6075c0ee819f15b6009244bd29d09a5186e1e08321075e138415480810466166c0ed859103ba355c6a68d3d085a134c44b80250086354c30d929d1eda357244bc3b707820b2c6a68d3d057a046444c461b9aa64a7423d8d5c86430c8422383af0782138415480810466186c8c78823112e2a9c23784651d452a9e0eb8aa715b7028404c8ac3951628b40628a50954f076c0ee8aa70049225e0ed81dd0086009444b8aa7954e37c414a80a711292a9e4a089d1852a37c244bc3af077a11bc2368e411daa13fc28082951dda36ec19783071275208e11983af07821384154929c8c37186c6a6479986ce4d0230dc1db03ba186c6a9862b0086111401284630c0641b43568d650dbe35c230dc64908ca41b46b2929d1aba1b6c7c34321875e0f0427082a9046610ac2f986010d5a1b2c1908d531a9a1194324906d1aca4a747c38d5c8643186c30083af0782138415482330be61ab404083b7274a0c82398c2951c690c8630085f30d5a10ac223859b0b2207740ec810f099a1b7c75a84b908ca0c8230dc59b088e4782270c1dd03b608540408041004a067c6a281dd03b608540208025230e37fc25c846511520c8605389d0833f10b47024153842a010401240c7888e463a040c2330642054c04086210b360f040ed83af0b220774063819f09c2133436e929d0552461c44b825d0c3612e474d92771cb1186e6ab92771a9913860ed81dd2522461c990419f818e0c840a980810466166c1e081db075e16440ee8cfd097234648c382a90e61031e119832102a6020431081db03ba067c67e8d1d154e34348c38d19006a11948c7867d0dba1aa469c87591a62186c21c88092366478c12e8d10800b119401a84e11f8e208c0028799018d2afe1c8826c954f054c2cd8591099a0ebc1e0821d055208cc1908153253a0202546c621154d067e119832102a60204310819f08c611c45468ec5154f1b748d64a8d8b36)) (q (ReplayFast.packedGroup 6 0x38d415e802d12ca020c229878d100a4b3c93486471d6120460b3842d1a5a030470b82150bd200bc041878d100a193c31081d703ba037c14486771a4a114c5538241047a191c19987211ca117a60eb81dd102238b2028c4370182385c941842d02ce34b40eb81dd00a222942f4877c914b193c31086dd08ae19da3bec77d112f075c0ee8e491d5220464598d248efb075c0ee86d31166208c7168d251cb110de70b80c10b361644040843700e61df48ed8896886f031c04080511c2e03046ab802901061e344028f8d00e2397492b84371d891df60b3808100a2006470b80c10c4201f41e083b71a5a01dc039928f0596045c99080830f1e099c3be8d4d1a8634f469c8d4e8efb0ef41db835f03b2204472c8dcf1afa108c25c80af114a29043be8a78902331a44088dd715f235ca634ce791afe2be625c8d1c90230edc1de836b066a34e41af8d83097229e2063c0c11022031c014802b1a7e4c842808d5b2522099c6a785050e6e35a2408c0c7005a37c470b816703ae07742f440c7818e059c4088e1701821b7432591f51c2e19f4223859b0b221b2407f84ce92ef00648f24811888e385c0608081102210de33e86dd0c9610da408c05901061e348d98805018220444bb91c70bca19046b2934704ba36ea4bbc4471f1e364c9a4481180b2020c3c68805010201c470d92571be910de2cd8591086e1b223d3c43922a6088a21bc10b099d0b8626482ca82cf059c8c780c105c219440b38e170b3616443d382c9099d0b8617081670012020402380491c2e03041e081d7076e39647168e5d00b211ac8c7864b0f4e0b2c07f8d2505120372170c05702ce009c70b80c105c2463c32587a7056a10dc4068ecd0c8e4a9a406c649253110de70b816701820b848c7864b001e1884008867d0c1200240408049004e1bbc02b808324ee1e3c74d94591d910b860048081009211f42388e9a82cf002404080490182385c1e083b70c9e059c11d82e1232a490c249944f059a10dc23e8dfe886f0ef41db823b06d231a47108dc7067a3092170c0570c9e011c0228049004e003c00480111c2e188421b82e1101a369c0418d250f1a0a244029257253a36fa406c049086e015c02380271c2e020c3c7878d22ba201492b880d266e38f476d8d2505124a72406c0471c2e179430f82411c920ad43d3c67d0f231b7436442e1886e015c70b8daf1c6a3a7c17092bd25524cf43c68ea91d5a201433e86090dde3ac432388570992360a0b3ce170182059c3c887a7101900e630f8038901b165c2c480090102012402285088f4f193c004859b0b22124ca2782611d02134a3c8c167018200240408047008a01240138e591b5238b430f929328f1059e23e8009010201140248daf1cb2059c170c1a50f223a7a0b3c009010201240228daf0182118c0138437214a144c8ca92431d62375c02a8ec1023e1e343d3816704c20ce473c40c180fa385c06082e108c64b546808e128f2306540cb906a8f070854023802485c3384c68c80c11a8a1e440048049008a011c6a486db1af613246c3861120ee4ac498c8e491b7e18ec01c8efb1d160d5490382b512ee203440887e10f2a1e0c1708087044a103c0ca917c92ef4ac492a847f1dee25dc57c4d8783b238d46d786131d5218e4333884f10a646043c991a7010e3b0473c81951c8a375a6bdc6db0092011c022842d1c2e361c71a8daf1b06184c02980830f1e1e4c8c08853044a199c183863b0c723ab47588d7b1d51361e36d8047085a01f470b81d71b1a046c06e82891b361e3c3c9918110a6083495893190c7649546c34d9b8106014c6bb4d8d83b220448ae8795109e020c043931900a601540ca863b1ae6366c1ae92409b0f39247288e4d1af719f4377862923b135260608791008a00246a28d191a92020c043805700aa06546d48dcf28c206947304d4981821e440238049001e351468c879310a635ec6c3879310a61e3c8ae842d1c2e39646a486db0cfa195492a93191cde18ec3148e730dde18226c3c79310a64d026bdce351c5a35b63088d5d8db618fc33347919a3210b46968d450182075c0ee80df05121e4410687cb0f26020c432c0571be91e4670b81dd03ae037c1528289085a34b471686db00ae208c0418e490f1a201443287909a8b346421680c100fa385c0eb81dd004e00bc016802b1a5a351496a80df091a0a9471e8dcd1b4d1e4626487909a8b38d46d7862d054a08e418e82729a33030403e8e17231e3464013802f005a00ac0eb81dd01be0a9471a8da725aa14042544d199a3235143c7808300b238126a2ce170b36075c2c885890b2e07748c080df05120a94106945b25dd346670b867d1a32011c004828901a235148c0820d1be135166a28815258238126a2c1dd03b2016402b80531cba361c164810e9a33011c022804903b234643c78083010e016402b8055032a3a6c6d98e391cba376c30880391c8a39f268cce17230234646d794751c6a1b2c30982250d5a0c1c3148eac9a33457495b48b38512037a3c8c1d703ba35ec2f4c2a501bd030604085e91b1a01c40608de30f22353472e92c91cd91e460408d8d00e203042f48de30f2222cc99080290056355c6b28d3f1fa2183c2828d689167020402880830f1a20148cf82bf0c7e471c7624791810201446ae8e651dd200a47bf40c18102363403885e91a32) (q (ReplayFast.packedGroup 6 0x1b0c8b95221a0c6440a0f0c0bf03c1486e3ba9016a42f0ecc67e521184520ab26e2c3851b89481e3b19429050a1a1a8faceb10a6d479622984a2a3c30e141758cfca3b71dd407051d3845e0c9a8e6c22f065946b610e8328a33316cc1f59198a33f051c19351998e161d8a8cac0490a11464e033806f0391463e22984d0a2fb05dc22d853aa2c31efc0fb515384363ad2891c253228d447e8a0880ca0ef43fc3d983e70b5634044068755077602fc83b508f8e960a041e342b382de0aca83bc689055d41ae0b4908ca0c70424910505f8ab2139c91b4fd18b561d527e3d0ff0ea93e3e08592ba9f0f076c176911a9ebf16ac1ee8f5f03c93dfe2a081ce8203041c0804f6d846a051c1964f5fa2824432796c14b064d3a5e11a91f68cdf19bc11b8e969df704f40a680249c2719d47094ae586fe0dd45724ef78df61cf2776c17116413ba61fc837f1a1a2482732c6751cc93b961f492109dc70fdc1fc8b8c9db7052c1964ed582ba06b2768c3bb075a0f0428b4ecd87760eb4194410182020092764c13900493b1617786f8929b25244a686089d8306b43d7c7af10053af63488c049d73169c2d58b5c8d0f12c43434eb585da0092758c59309993ab602484aa9d5343bc75491f88a2f44cc28b83c697330fe41fa8b989d3f0fdc74f4ea9808a036a752d1f921de01149054ea3845209c274fc3f518553a6e17783c69d2f10fc38686349d17216c3e44321885e0c82736c3e71cd93a068c082209cfb1a3c8284e7984fa0f9c0289123055102e605c82869ce7389c88e4e6d85560c3e18783c69cd305440f94d1d8b6a3472732c247015209ca730c3f5225539763c584109cb304b437d850c9cab15949fe4e518b7e07f2726c15903ed392620483c69c8b055c0e54d6987d235a2720c1650b7e07ea71ec3e704524dca71cc68f27c538d611886089c631aec35f86089c5b0fa48774e138152383611482749beb171c2694de387ce08dc6edc27d0555375e35e86c10c11373e01b933c8d9f1224367434588d20d1269cc0571a71345631f8d149b9b075ca1b4dbf87a250fa6ddc05728a936de23a945694b711bc52d4db38c7a4a2a6d7c47b20c536b623d8f6c844b187411242d381220b4a6d4c4e7282d369e07b940c9b3716fca254d9380563b026c6c3e9272d36261ea93769b0f0f9c9c9421f806e087a6c1c033248d35fe2a68f5e8e8b0174934467b8e8a19ea6a2c3d91a8920361ee880c9afb194c7184d7b80ca4d226bbc07728c135ce034934e9ae30fb49ae4d698b6a4dba6b2c52f20bd215603b88549ac310149704b218b962c823c1c62d0f05356e2db940a9aaf12749874d4f80f2447a6a6c04f24593526202941e9a8b16a4a244d438b52104489494489a7f16941ea85510ba6456ca1a4d3da3064b541544d2da3f250cc06d4d1da1de47e4059916c849b093403382709a33053c0f94d0187ba16ac3d990ff03ca4e248864cfd87d6052c385832a98d3091c90c4b218816043410545318cb214c42304af981a64f92553c24b0d82451a546c3e703ae034c88e858703e529e60ac90ea94c316ec2d285d294830614986477f8efe07ea51fc3b507520aaa4cdc3e903dd1cc605780310e6124862df815b03f5235e3b391609167172c452c0fd2205225e2038f2c90cb0eec1d5885184520aaa408c3e726e20ca2406c5ab03cd1e0e02382a5047110ee314946a868b00bc30892950c7a00bc308854b24c210ea1a1c345073e0d0a35bc6790d6d095e12b919a8b37015c8cf4549892e4c3a270c069024206d40c744d783b607743c144378a561c7a112c30704490ef601d8850812b4734120405180a202546844153872609b204ac09502a60ede0338db682a7385c0a983bd076e01b47c643b788c636b42cd81db0b2216240ee808125aa176c21b842d1a5a00942698dff076e0f04165847b08f23b546c48e610dba0af44b884df12e910de6ff8e0d08ce38121dec0951b5a166c0ed859103ba023405384e11aee0edc10b943912ca0af46fa40959b5a0254060d1f50101025604a8153077a02041db806b0782019c1658437018201b42c8859700d214dc0ec8b2109ae15240488a3e8a93373c15e8d7289af11bc2428eb8886f01b42c8859700d214dc0ec8a6114ca28dc0488549142103061de80811c2e2a3403680c0877b36b48fa41678c3e135a0a9c43702ce36b4036808123ea059c21b806d092a10b46d68d2d03ba076c01281530102385c96a928508c214b496e83bd076e0da4406859b0b2204442698a8d1c2520366d6865f0efa37fc0ec80a308f624844cd88d70f4f05646e3477d81560714137443782ce36b46b8843723e917a6032880c89af00ec3d344378b36164408884ce82cf014468440c78076187c11140c18b36164403384d680a3385c060805108c62a348c780c11c2e166c2c880c7010201cc45284d2818f01442318e1725aa10b40b38d2d0782076c1db81dd018e01cc264947d1ac2009416682bf12f5031e02884631c2e03043278621289a33f2028c051018e3812028c43702ce030470b842d1a5a4a0c028877d10ca37fc2168d2d03ba076c01282150bd200bc041878d100a495c26488968bd317a472c477d885a059c696877d00ae014c6be477d876e10b40b38d2d07820b2c0ee81db00a2009410a9217086e030470b92830efa1b744088d831cb2) (ReplayFast.packedGroup 6 0x5062a8dc5510e7d491e1149246aa3303f4a10551781fa508aa88c3ff03aa5442a8ac4d30b3a13a436255138146046aa79c409116553861fc8bc6a95b16cc8d0875ea233094c36382ce9fa30f743d990ff101a3f4405f94e099c7152c0ad9451124107de0fb8c7a8fcb04b48fd41f7883e0dac1c38393153622945e38ca505ce07dc5b881d707c610741dc87e50b6e356c9e7938d29e633bca4193aa8fcb338c19fc5b51ae107de65282e729f20754583815907aa44641f287e521f61fac8d181f7067e15cc3fa82770586313420194ac914b172c20288a48fcb1ec43f283d502623624186859f0df61d7aa88d0fb0fd61fd40fb82c3067d543e12393c2868f0f1c1a382ca8f830ff43e051498c424522a86c377036145fe318870e8ddf1bbc38785ed22fd36a62da8da8aa0b02143e3822292ef53944bb8608a54f019c95380aaa7fb00549fe528b84564a2aa5dc35b2a092b76a5d8adcaa1706e48cd401580360054087497792ee007c087550989921282a83c26f04da02a433b5505824e0bdaa81c391045e027413642f78dea0bda9d5c3fd27552c460e981d51621529e0b594a6a507172c9414d198b6a0fb406a8d18aa0301d48bb54f38c5253caa7ac69129e953fe0ab8836a9fb061459054fb87a21d52942c4b719a11fbe2da91908de7196437947c18f821fbc94253d187264f42a7cc3fd194953de13c83d30f0153d637e8750a50b0b9c1b79284a82f17b43169416a9e7464425886aca9e30dbc18654ef87e23e1275ec3e3296d338e35790511827304c6728c150d2633d2609cc130d1e3af2609cce3182550eea4a943b068553b62b290e8a9d70fbc1e3513b87aa44eaa74c6712591539e154867d0c5a1aa2a72c01d002e043aa71c36f0681538634482aca9bf197c03e82709dab152c76a46f18de21c3aa6ed1511b1152461ea81312922362237bc6f709de0bdaa4cc157293152061b6949495d72d2c575948102623edca6e8f9aa967537ca598c64a9bf0dec1b88c88a9bb490491954db85e60d82185c2e706154b962c092e4a9b3091c2039146a9af13c437c543d85ce50f2a6ac5ab298950f61b6943ca9a71d2417a83c6a9a3006c00680d8a99f08ac13854cd8eda4e42a65c27d021a225aa57c6a50ece52ba9e0c4012781532633a855f08a612a2a63c3d71c7153161bc91291b11530e115809d04e9530610a821704dd52fe01e80d8a94710141f0841ca2332c1c0989118a91716aca45511987aa33e4a519151223152f61fa8ca4a9770dec1be8aeaa9731bbc38e54b788020e1c20c54b58c9e182256ecc6506fe2b72a59c37518b152c620288d6a95f16cc9f754aba956225aa56c3fd0fd643ec19f81f70476038c16554ab877631a2a09c6c328255136a2687b4a27744ec3ff94a986f61042a53c2f118d152960718896a947329458382e70dfa04c4186435986b20b2aa50c2f1078d527e3dd8887100d527631382aca93705e4a4cc5c7232d522ea45912ea92f1ffca4ac3f5082144fe1ee85ab0f6643fc89f4e4187fa390289fc80d227e1d52a49c7b303c952463da87e906114eae0b285bf06824eac0fd548f8c461c3aa46c4030831522e44287891b111d5e2d583dd0eae2032a44c01d001e0362a43c047008a0c9aa42cca529071c546775481974a2bac0ac8c88a8ff100c46b547d87d60044a14832b00960ca28cfc22f233d4a4e334845509492b96a3e8ae5252551f65728c88a3d30f7c8f4547b8ee61abc82854799d361822671c69519c51cc61ee91190e622032a3ac45324c3171c9305327821a4c9aa39c28327cd51be2589190a8db18b4355546984960b3a937c74b24dd1b1636286c70c1145863c09160a8c306040bd80249d371d2474d545d808a011c196545b89663aa2a2cc6750dd54d9e38a9366a8af139c287850b0aae4b528e9c3e9029a474a910c5cb224a4882a2ac70b1dc951463e0944d8f5a06b29c5c4d309a212c49c549e393be278c012544b864e18c4195544980ee063a724c2eb1c9150fe0d69439825a4fdaa1bd0fb1b3538d60a88ee5065a0bbc71a429185221e02a0bc26f04ea01ac8bc540b8c5a45228e6c14723994ff60378188a7c71724105539787f61fd29c9d11522194e262029102a1eb101487a53778cb21c729b8c3fb194944262e59108a6df196c38e535d880a44d23abc7bb0ead4d561ff8bc6a25344a4208477f8b7e1dfa9a8d20f001247da9a7c6690dcd4d2e0ba93c6862b0eec18a82aaa6930f9c19282a503e539b63a383e71cda0aac2c4831f0ec54a461f3823525214d1e32b86c8a6870f9c38486a70eb94cf63b380e0a64f1b0c1675321a0c64a6a989c3dd22311a1e34e86870c114c3e3b6841ea5fb0bac1af4757910e1d5a977d19b00de440a968c3e7029a03540f552cfa0c6080a965c7bf03f54b263358608a58b469490782aea57b114c2e384cca57708a493fc3e7007e00f493f52b7807a02aa8fac5c723e94aae326871ca54f002c087431386260f1a94cc7eb0f614a56034818ea0ef0f7483b529386ee2baa948c03d05514a3e11b8810a2e709f48b9511b8816446a6f1c6a31bc545ce2059172a5170354154528582b20d02941c157233549fe89383bb064d39a62da8e68a4d3169c25d8754a4c34be429b525387ea0dcc20841e1825a0782923c2ed02420c9a91bc3d10ea548b63918e2aa2e7))))) (q (q (q (ReplayFast.packedGroup 6 0x115c2e695470ece4d4cab18a5da86e291c2e9883d21f628848d18a7c852317341488a5d27f21dc252ed3ed0523179c2ac80b90dbe46642e6877101721b0c36f85e70a82115c1ef8767071e4d4ca1b93af146a2a840e985a50e860f7452385d3107a20fc87d87b321f2340452e880d14b20b941ff8290a86f16f452353afaa7a4ebaa0dd14110754ebe51a8aa107ba1d5444287fb14c22a629c4c3f9124143e63d9880d017e0f9c15783bb1a012146680880d077643e205cc8510bce150422b85cd27120e3405c4ddf85de377a05cc8510bce150422b85cd01724e263b886e70d4a35a4a338a47271216f4a0d51b787f246da9c4ca59146a4c466a28a968173214413980b907be105caae84d0a077297451b4f739a9e13427a8c48d0ad121462f380b91586124cab745e79ee6179c70685e707ce3dcc7a88417076a1b8c4284ffd8dce1a943b84fcd8b1e16642694f73871a3d462f38f1d8b9a55e2561c6e109a129962e385368bcf299488585e68d9f01dc23046b98cba18222f3ca650b9a179c36f86e123321dc41ef84170d72464c3678f1c8d7312a4aae82728bcf02e45328d690bce464c78e86b90d9f40dc2448a908d7302e426886cb0dc6193c561840f23d24d4c8b28ffc8bcf13442298fcd08c61b2c78e8f732076014c33a90370c7203747a893110d9e1e342f3885d0d71481e28585090e1a0c6a81ec5510a9a2bd26facdf508c12b0e268842d25ca17343b883eb1ee6403481d82c129da481c508837f14bd29961c68457017217343b891990e1616cc37186df1ad22994abf8ac30b16171c9d78d7e94cb35a406e946709a2114c1c883831f9a50dc81b903b1e3a40f47a880532a651a1e30482810d0d115e05c85cd08ae1b7c8cc85cb2b01115e05c85cb271202e42e5958308ae17343b891990e1616cc37184d309a2164c532957102965536aa6850eaae3172c2b4852d040929962e584d30b2613442d98a6522ce55c413855838172172c22b957f0b9a56069c48770aaff466438585b30dbe134c2c99357a6ae55fa22bc0b90b9a115aabfc5930b0a142a22bc5cb2712172c3b891990e1616cc36f84d309a2164c22984572afe142c246850eaaff052c0a0914b253555f61ec81e4aaf712cc2675571a2ca29046a755478dbe551aab6c2152ae13a5e1f382ab1d2e0aba100c5b70ec502e605c86e10dbe08048cc935126a64d1413953518b9a1dc222ac565095108061c680b90dbe1734aa340b98402173422a95770ee24bac22a820101721b8c70640b988aa02e410085cd2aee1dc46b49351210d556e2c78599099911566b480dd2ada042c05c820101c61734040946723d21dc4391955b233215043718454aadb55ec100957d0ece4d4c13980712ad955f66b480b92afa519c34480512af6080407185cd0ee21c8caad854108a955f6373957b8cea55baab1c5a30b4a28caa1bd437148d43d62e3832082130f745fb40b9840243d408685cb03b208042e687710e460fac8cc870b0b6655dc34d9125017254ec198810888ab1c2cabb91991ad2442c22a957b158539a61f48e68aa8f46643b84201871a08027a7cf55096e3d3a8c9c54d2ac532462758c90840317341008d6901c648b43b891990e1616cc37194672ab61504abd95470296464c28581c909ce13ac0c9557b8a821a24028854d08aa558e2a88a16a8cf16942d08a2e88ab519c22a42018b9a0804abb9560a3cf0bbc8f34201871a0434aaf41098212040c0ec90631d6a13ac1008c909c9307647244d4387b2350a22ac5b30952131c22a845309d250ac7e682172ac555e63b895778d4a4662451c8a909b2228aabac4310c0a17ec38e85349edb3bec877431587ce08d47b68315064d55ce1e781e6aae30864155556f952e1364548556d84e61b9ca299178aad71a24028556982f24bf2758ceb10a7d559e2db914d016634b2a97d52f15013ff678e903b1ffa015cab2c2bf0c86472aab1cf1d20763ff481e903700ae12243078878aac30e343b8555f94b229ac16a8a88aabb10042019164862b0f9c18a555b948e50645445559801e0044aabc3eb28521d8a2ffc5f10bfd55561f4915306560ca410a8efaa86f16f44a185d307fa20f4650943715cd554ea9a9462aaa3481429a4a65863a2992aa7c3ff063153b6450837f11154b261c8814b29d947361c8953b045e473413a870d0e0a4b228d5c4eb2355095e32d920504ad54ee10a953aaa9b460c1964ac381ba3c747a8903709122b0aaa5c89905aa2252aa4d48701bd32be2a68cae961f2df46a28b0e94cb460c5324c9185da3242aa3c385221555162fa86030d6146ae17691aaa8a717b4a2947bd8b7a1ef40fc4a65863e143a52eca5d1c822992aa1d48701b155063868328aa7f168c2d285a116c1479e38291e6aa7b168c2d08a94a3e3002c004810e9f77029c08d4ec9808a3b225cacd7f031a40a480d90371f7640fc78e8469172a47c2a9dc21704d954e63d98d44a6e70f9c9b9553786d61042a9ac3cf079a0f4459443198b7a1ef40fd430f86320c3aa99c60f0d9d54c60b9855f0a6d54be53182d514a554b62d19236aa57168c2d08cbc9d6b44cc75a83c6aa530b0415e9002aa4f16f44194abf84522afaa92c5bd03f9548e68681fcaa430ffc4a1551f86ea2dea85ac7fd0ae615d43fa509ba1360afc85a551d81a60472a0cc5bd07f2) (ReplayFast.packedGroup 6 0x495c6c08e8d1d0a41842648e7e886b1d242c785951baa35d428a8def086a377429b80650e4a495c3298dea886b1d2c2cc83c50b1e161c10a842d0cb21bcc30a862d0c6237646f384351bd914566f083370a2a36f26c2d2b50c7e36146ea8d751b5637bc19b926b1b7b08fc6ee82bf099237aa6d5d2dd23c637726c2c63f239e494474a92dd23c639fa434c25b1bed113e12d826510ee213c8ae844f0c6e18fc6d5959c889f099461288050e9221a46c292b504860ccc6de844f0cb214ce2998724889f46cc402925704860ccc7708749089e1c9432991e31d8d113e289852f089e1ce475d4ee18e923a3432987250a2614cc2278e7e9b7b3094402925704ca36f46c08e8d09920b1473f4dbd984a201492b91b30112367477e84c923c63b3a6c2c86904b630948d98d85089a397a6c2c25b04ca395c43b884f22ba3614acb4dab877e0ee412d82651b0a0d84216874b0e92161c2ca82150c2a182472d86311ce24cb46d584e10a5a141a6c2c42d0e9616641e2858f0b0e085432c86f30c2a18b43188e5b1cd610d4738486984d2096c1328c2510ee213c8ae88050e9616643a483c50b1e161c10a800110d236f4216865925ba14cc42c86f30c2a1c9431883331b0a396c92a8e709b0b4ad411f82bf1dc2361492a8d989dc3542470e4dbd84b63b82434c25b04ca21a46de959700ca1cbc7674ee19c1201946fb4dbd9cfe019472b486984b609946de958b07720efc1b0887f10d221fc7708d7d1d293b8643f83370e723b82ac5cdbd04b6099461288051bee4ad46ce83371b0136f612d8265184a20146de9599256a36743978d809b7b096c61288051b7a08fc6fb4dbd84b636f473a82bf09923bf26dec3bf0772096c132836110fe35f6397872d1d0921fe24a852d037621fa612c84d04ca096c13488771c2918563a58749042a10ac3198608886b185425b843495a318c42834519857a13246c744599cce0cdc1e183b90caa0b3477582bf184a1164054849518522b4476b8519034e37942708dbc9adb10b47338e870e960f0c2cc8749078a163c1dc8587077e085431984910de6182477783610caa0cdc1668eeb057e309243bc74b0b320f142c78587042a35f421688770c661bccac9487790ee395c6b68e7a90ef10b43a585990e920f142c78587042a21dc37986090caa562c3978eb2ab174ac43978efc90ef18b431888770c7e1cd4738487790ee1cd477a4d7dab16566cace8d7d056a567c72f958d1cb5567e2f493351d3935f6ace8d7d1cfe563473d559d8c7a18fc72f4d7d8e9621dcace86530d921b2c98c8ea71afa3adaacec72f1d665634767559b8e961d2410a842b0c6618243299592ab33395cacbc72f1ce9564eac995958e721cb474a5593ab263a1474a84ff0e4e3a42ac9c7352b1f563cac8c72f1dc1563e27f872f1dfd562eac58e7f1d8e4ac439a87391d3a3b2c27f8ebaab17562c74687351df2563475584ff0e723b72ac6c6111b65562e31e86d12562199c307958b20da396aac5d06d1cae39c439c84ff1cc55626308860f1d5d51061f29440812b019404a5587852e088aac2c05d057a0252880c62f2201560e325865704e11146031851d08a1025631f809486b30eec1ac558186ea5252a82c5c5080a466a926c15923460dbca28443d8c3e10f2867c2972a09431e017863d249a4c623e7d0cf218e11e486c42dd80ca0afc92b87cf05b9433e2368465219d55fe03380aaaae300a40415563805a020aaacc0570105477e32491deaa8f00ec1134a8f8b5a141a0f8c3e303e121f654784d9152510f643e843caa67137c54554d782b20ff418c54418ed21d7a880c5ad0aaa4402957d4410d521d2c95754d39b1249c449054a787ca1da420e5473871e4c3a9c1c2eb070a4e0aa1ac86f246d4fa61f08fea90e720bc4395395879652a2983c5bb0a86174a6facdf509a139562da8e549ccb0e2c732434580b20d12681c05f1a0536de0168db682130f3c08452938716529a835c13b20d53ae62d18eb8844b00dc112524187aa50d287cc10528e50bd617a94d69f9f0f040288689075e0aba5cac03b260d20861f393948d0b1194410445780ee4fa205ccd6929a63c7405c91ab08ad18d61e790f888af18d41c185cd29a61dc422b85898dc6466222bd4d30172173408d80ff081a1dc4079811d08ae1b9c35f86bb0d0a162406f4457a9a618d422b80b90b9a046c07f840d0ee20fac39180f3023a1a2434d86a11f9e014406f8e9b22660c3c00880492482182413892930cba196c5ca85c724c52e562e685691729534e1c68634a8bb076ca6951ab81fa046a31ac6352aee17343b880b90c6a46ac07f80f928ba19ac9da935322f1521e215842d094551767068634a51f188c94746cf8a5a1b3a9a8c3f707ea30b231ac0b9023a046c07986351ad246643ac945d01bd18d69a880b9235603cc1ef8635082e0ecca4354ed87b61d4aa43cd692a9151e625980dea75f0f640f351cd87e60f1a31ac11d017116261f58011001e0124aac80472852162431a947882130f6408451ab823602e27e3c3d11f8d44a6009800901bd43e689481e69d6304e48d545e78c9a3ac222bc0b90236047405985cd08ae1dc49fc91992aee1a6c06f80112399115e6b480b9023a046c05983df071e105c1d9948701be052c9de42918b7a16ec5e040b99ad20a4405c85e70a82)) (q (ReplayFast.packedGroup 6 0x1d243a3917e88330d5c75784190352068c3928ea0883311dc31e91ee86af022412c83570e6a39ea1abc08904b211dc31e80590ef60d5a19bc749066d0d5e31e93190e6a1b2c28a43378cb61c6a18fc74908a1090e3938e70811337dc20c884d100a08f40448243066e0c7c69987270e6634dc691843706660d5c3ea8d06886f1d2421b913d1a3e42546974419847a022412183370c7e1d2c2cc83c50b1e161c10a84191a3610ac31986db063e34cc30787270cce34dc37991c0883308f40448243066e18fc20c8d330e66348c3a487271a6e34ec22784691a3e114632c852b0e35113e3a4874726324ac43658d2f0ede0e1c89e4419863e0222121c3370486106423b80570a7910661218805109a0cdc31f80890e921d1c228844f083218cc215874b0b320f142c78587042a14643078ecb1dbe1bcc3968efe889f0c7c227431d8c220c72228c243100a21343eb8793066e18fc044831f08a2146402b860d0c1e3b2c77a84892ae2123496a8d6a8a33122499f445181120c7c1218805109a0cdc227d5890912357218ec48324e9090e19b848901121d243a384191c3e0cdc18e805708a2213c8ae958924ae18fc12183330e4e49d42274451ab123572227c7491d6644f4755431f8e921d1c20c431d80ae0cdc31f808924ae113c36d8451063e0c7477c8dc10c1e00ac233c667255a5562228c05724ae4ad46ca8633085618fc12183330e9616641e2858f0b0e08542288efd0de63b1c28c9571010e359c3c18ef31a2a21348d991df02ba37ac03784668a331e348d9928723bd114602b92570e921d1c393845088cf015c3c180b31de6461c68a812110a637043c9802b0105113e19b92b50c2a18fc02b824301121d243a3865308ce204cab885190f52113c393884510c21e0c8bf8d6a90c31d243a3917f1de92116319874b0e8e0c7c11486b11de91ea619b808900ae4b34233451980ae55c41998d9d1ade1b6c0418087005606546e1831d0f06413c68a884d2366477c289815d1bde01bc8c444678c2a194c32a87490e8e3b3c39384191d9511468bf8ef8889f1b5c68a4419863e45fa19cc6cd10450cde04482671c2902263d48e15067237ec1dc83bf011219ac326866d0c960d8419b83b10772120420c8c9306ea32d2219cc5719060dc462f4337877e0ee41b082150c4e210c23884511d9d022610a862710860ce46fd8089047a1d2c3a486150c120cdc74e802f08fa1d24219871b0e3a14bc0bc8ebb035223ba219ce5f00ae3b3c8f587d70f26020a19bc3b9077e0cdc017846b08660d8422783bf07720d8428c84670cea2772233c4811ced113e73a8649089e19d425e906d1df9113e33b899d06ee218478182bf0dc23bf2219c33708d61d241d883b90e8e1c6c38e85130a5e05e419984331cc606a446d867508ce39da219d30923bd0cde3a48e5b0c920cdc759871b0e3a144c2978333089e49ac92f9470866f396c1dc83bf0e220cdc1b089b086731ea46fd8089047a08546938627067218542198d1a8673344c1e183b9077e193432583611a6e0b3419c8d2e886710cc4218d1f1a261d244228d3710d2113c297871a90d3192403287490e363d7438e48459a3e344c19b851108ca347a421c74b0e9210b4a5a47a9847a197c13947458e4e35f427f8e908a2b120474c44bd8e961b2415a85e888b312f421c443589064c72044c3bf07720d7c11e858f0b2a09cc21a84590c6e19ac325864f0a7e02242408f0281133c3c1dc83bf06be1454044845187860ee41668e5f1d8e0ce619b853281130f0c1dc82cd0112374419c851d1941022604483370fae20642288deb0a670afc616451587860ee416683bf06be395c6ea8e7f1d1a0cf428e851488b308541df83b906be08f41398627086a1d2c3a486150c1209cc21683bf07720d7c22c89dd0a661d1469b8ecf08d63aca3a2c9b1066e0cf46ea45339a26397c2358e5a88b310b41df83b906be118c33a8459090239dc7818519866e26c2240c3b107721d1c233c4170edd116672b8dd51cfe211474a444f889e348c75d846b1d41113e2278d1b08ea3a72227c4670902347a21ac749255508f63a483b9077e096c132823d086a113c1af845926ee14641df83b906be163c2ca85370e3d146696e853309fe11bc28c8e7e8a6756741df83b906be14cc2348dd91cb639ec39a871f1d5e144c3d487258a0636c2299d59d077e0ee41af8e7f1cbe377438f85130f5236d439a85031d95146639a8eca8a2b0afc6144459886a09946fd872f1c45113e11e846304ca096c1dc83bf00d2116442c8361089e14b443f93171f99113e132823d08c6116442c8435089e116411e846304ca2164aca843488b308f421a845908de11ec74e445988c601043198444889f5644742443584d2385211ec26504b609a41dc83bf184a201421a8e871cce113c6f285151d7e08f496e84951dde0d8422c86ce8a2b10d41348c2504b60b14733423d886a09a4612880504ca3a1c12d8e67089e37943a485151b1e0af402e8745047a022431b83330a663bba28ac26904b6099421a8d6d085a30944028e871cce1d2c2cc83c50b1e161c10a84c91dd6190c15f823f0a2a0cdc3798eee8a2b161c2ca8ad0889f0184421833524ae3afc11e85191dd510d661291b3100a099412d83b9077e21dc427915d089e0d7c434863f256a361421a8061239e) (q (ReplayFast.packedGroup 6 0xf6414c81e68a1328342848912920320fc87f8901141937ae04483c307620aaa6f3c42d085e172c08684ce9bcb178c5008a07116f13744f948a9915222da6f0c3e3082d3776216842b094922a626e88a89bb30f4471c496da71243f4a31488f8b4616f43c286010be61d3435485a307a21d5471c82d9111e25b46d5c3ed1b5521f643e84dd2a6537566ad93f71ba3140c8204dc3a33a10426e0d539107d26de2d089b69b7b4dd441f49ed8b4616844f64db987fe534a6dac131035924162d285a1120934b63b38d5b279e1a942db83f1003e4fdc696850308da36c661489dc9aeb4e346ba4dab81a644c23aec3ef0d4a1d726d0c3ef26f9367e1bd86fd07a2201c9cd8887073e39726cac7670d4a4fba6c2c6a51bb5360688a94629afb0e3420f4d758d5a4f3a6b7c3f103e535b61c08fca9acb034c734495187be25426aec3eb065511ae2358f1e9a6f0b9c1b88715275534ce3ad8d9e9a430e3c20f4d1f8b9254c24f3c0a503a1256e3a381d70b6e4492432c8651b0d254617583810655251e175838108020d7a485c0e303f1030600c8011018124064f9883b12b522b60448e471dce3bcc98d8d62911f223c4f3869512a1223e3478691128d1a6620293388b23100c8df446d8b2211b42158699085a40623e7c6192b0d16462c8842d0856240445682631a3e428448587cf0d9622b437086e3111e4a8c8654d1f88ca2402612c297018d242e4858d21206d242e48084690856406a480c42d205122b623784652191223e23290cc8b23347c2c8443d807610f2192c32505591646216842b0b223cd42328f388b2310b4215847108fa430225ed2fb202910de2059102886314243a686010be610b421588630b2210dc6128431097a175c2d886a9120a128c485868f203e12e47aa888f02224b5a25ec50910c6164421b8c25086215848d4443190c624042d88431085a382445691a88863218c30085fb085a10bc21885c30b3a556c26786c9059212f46fb4c2590c6164421784311c5617842b089010b62309221bc5ad246a34cc28488630b2210dc456842d0856128437083209a67218c4ee43218b860c8221bc863085a10bc215858f0112380c7158e091be6133401d86e10dbe385421b8e18984b170c2ce459183ae24042c886b290c710b44318d33184a11947024d33885a11947044c259a66218c21784310d3217542eb859c8d3310b434c4863885a10ac7019027203237fc23688ad20351a6623c8465205114262848d3b1a6610b42158d370d961b84371886308fa3094232902d1e3640bc30b8269264a00ec14b86992b0d218e69d842d08564064810901f08e2190433c8f1904c63fe403282bf10c534ee216842b1a764064237901c9a77119423d902a9a6f34842844d33885a10ac81384652069348623185fb0be619da68fc487085a10ac68f46999d161a6268fc47908da3cca68bc5410ba52a3e54793129a2b0bac1f393bc9a0f506c6a24d05870a55a2641c21104261e0262fc3df05d60e046804c29885a10aca3245098a122772456c5d70baa4492284c509115a158450048b1885a10bc2e588b0915b14242a085ab13e6315c41f88ac916303f426748ad8aae223645685d28a132234215842d0946029c28488b091c712ec80f488d8856238c614888c91c716e42de88ad288610b4aba8185126122b62dd89f8911b22342d585d3085a10ac25185430aa2238c05288ac911b16ac44685d298af0f744b3c7b321fe224e934880c911b10ac4b387bf085a10ac251842f0862171c53284cf02ae038c0fc85510b8e223405288ee911b10b4218888d2a62224a614c83f12cf1ecc87f8966984b12e425b899c951f45046884509885610c42d68a8f0a122b4637d812d1ebd2a3e2158431151d26c605f899da23e34424b3d10d1cb24c4a46dc03d1d5921fe368882290ef1864867434d869a4b4a434c5ed0bee1ab2430c4630c424512422c0530912020a3eac0550fa9204e02c802d1a41202e30986668fab00b40ce80848f530f8c9b5477b87b61a442d187548e8b0f8c68e461b8972186a396c6e7055a2ff201ac61700691c96392903708de40a2392c48508da40aa379c41f082e0f943b646d58ff6174a35cc6131b65196e2d794408c670f748958d108c6317343b646158932460a2cdc491230511666b7872f1aa10ce602b83388873116421c44678c7e1b6c233453d8b32163c8de45199a661c9c3998d37063e348a28ac2bf0b351166405955888a3017c960444f8dc2556a21bcf81229e18f436a9318806b00d422c443580b200ac0d1808488331d241abc65b06aa1c7211ec47108ca346a044c23d0112096412e8215068a18c470a8e1f0e6a37ea11ec23d1c110d163a58749085a1ae211ec345047a106468d835701120974693863d04b2345c3a487470e6a34cc69d917f064a120468286cb20f1106604484470e9616643a4858f085618cc8ec84cc86af022412e823d068a349c22391c0868b0d14044825d1c290d1604483450c2a196c1ab87350e72563a1abc089068a185432d82590e8a3a521a2c4770c7a01640448259068a39ec99a802f12cd0d161ab808904b210641a284351dbe10dc0ce8ded0e5e3bfc19bc52f066d10de23b8059218e1b2c2408f00886b01640448437064a113c21a878f063b457418e444f868a068c0ce8db91b4235943978dc2886f) (ReplayFast.packedGroup 6 0x343c14b8d2a883338ac11e833d0a7a146470c8089052e09c40448217068a18bc72787270832394a28cc5190a7a132c68586db09122ff452891d10dcd146628c853d0112390c7738d270db2186401682230f921f2c3f0879305c60b7c20780110092132c1d884450bea1cb46c780730166347406f472d8112390c0168053057a020c73384871a9e3b5c2aa87228a3314f426583390a323b9c6af86d90976301c5298e8f0dcd146629e8339099602243968d2b19fe12ec28c89450c5e0d14138472d8db6122439645198db60ce4044872d0912146219cc08912ca0ce47234965852e0a546b1472d8e5a3a3c528453d89961d2c3a3862b0d61132e04483c307620aa496a84ca867b08f419e8e14877b01b429e433d877a380c19e8941811237ca19ece2b08f61b6c66d847b0c221b7c70e833d2561185e055950b241d14ce12f82ca877b380c11e83bd01120f0c1d882ab0c2e14cc31d863f08f612dc5fd82971ca61064717461781120f0c1d882ab047a2774721453388f61b5c30b84b71fa6199a1dec0891c8e3b9c36d861f08f60ef431d863f209e106473543bda6320cf61de884e847b098411e43398532352a11ece2b0e960f0c1dc823d0672193c26486e11bd10ce619e808907860ec42c783b90b0e1d1c13589b7059a0aac19c8d2f1dba3bcc4ea84870db225044f68bfc867302242998e3f1cc6348c19c8ed88a67022436985331a26343c69582bf052e2f4c49a89ec8a67022424385331cd6391c2f4c2bf0c86015c94f95628a671b4c29988430c4a19c494285e88a6702244a08965052e0afc717433d87860ee418f82cd077e0ee492183691bee14cc19e8e228a67490c6e5433d9c3a0cf429949ed8ce2210a4eec297096e302a2f4c0891cb63a9c68d8e371d560ce614b8338847b38ac227826b1c121d2c2cc858f099a422c32586250d9208f415a85e91bed27560448e4b052e3bca4dbc6e30bb61db24c1c54719dd25de15f8bd292b700fc03481b5015524c62f6871a920b0de44b6490189ce155428348ef80220abc15580b322dd235613e8897080e0f1c634805100de1a2421682aa919f0eec1d68326917f0a545a948b78e8e1dba458c011019e4bb2451cfb71e2e065c7cd44d7802218b4a35442d8022135c0404321801a48fa06dc3f90631004645f832101b60042190c9dd064227cc500442b879e5602058c27d0161036e052842d0856036a342c0fb2845004600888be8ad33dac41f455b87960de4208446d879a518a058c40b26c1008e2e48436803311f42328f1a802300444ee8011064211b42b480b121e90046053842d0856004481390351e5200bc058905708c64b1a008c0190642156c0118011140202e43ba455b802210b4215900920163c5c80b802f00b21dd436584a50dc6404425b86848047008c008837f06fa260a011c01111aa0dec46740199162006423180b1085a10ac82b9027206a22dc7944019a90e30a400880230032228c0c5855b0ee9228e45182611bb9228e2168f0f1bba118c058842d0856099c4518ff91e2a3fec80188b7805e4b1a451c0b1085a228c45b8f1b20da3c8a45bc0b1085a00b4ab1878d100a49dc92b902e914702c42168ff120da3fa2008c0111146281a454c83d260d228e19088b71401178e20085e290c7100c8a3460587c244da300c0d3055114261f093c0802322fc008833f0a1252bc00845fb86fa1d022f1c381257d10c62e3853e885f03fc16740db8aca128a00fc5510ba500461908a0101b6228c21780b1085a13342e38011003e27742368569280a4fb406f40db885a02c4900843101b610bc26685b90bc615041908a01081e17ec4db8d2d10c517ee2a08321140237bc4f688628863036c21680b109a2038c21784cd0b9616e495e85e30a820c845008011003e037c48284310be7029408e44318ba620f487d843111dd036e21680b109a210bc26685cb0b7248042f185410642280430085fb0be6181445489770022007c06d832114024554a3f953f10c724042e945e390c610b41908a01016218042fd85f3085e181426684d10b96178c454947f12ed218e21680b1240213442f1850907c63a922f1c42d0856029c25144cb8786132a218c9311b3627e2190c321016302c45068431140102c65068a010bc6218c4ea8a0d140202c42e1895a90c728344318a009b631dac8dc4d6d81120aa24eac56113a902c65068a01016214243b28a0d27d6280269dc37f0c6926de4f689051a5a26da69ac38925d527ce26c89f2941b02c44f984d91b6222fa4e7c3df1ad9059e14b8166886f03ec21b488f817e0462446c4b9096e3d52322cd5b0a064fda060c0bf022d02c605880c108622832265c089055503060588a010bf618043648de71bca150445480c10996100c8b185088a37029408d44cb9402281c4e78a0d0a12223c49840c18eda02c62fd80b108c617cc33b8d3b016318042fd80c10b86280426585c70b72160436482b51bca150421686051bda37bc4828e051efa22347148e25206a20fc38d905d0c8a34d405887f70a3627e2702c6010bf603042e18ded0d92132c702811b0eea164412f92ea9c0b03046f285811bda37bc2658011003e37fe06f81189bdf18042f983f1271a4fdc35685030ec537b606085c31bd903063a385fb0c021b24216842f099e03fc06091250b5e37b64548a009227)))) (q (q (ReplayFast.packedGroup 6 0x138c1654d418026002406c4d2fa89a4c4a696c405294d349e0b283710e2a0ff48874d0d9a1a07ea691c15b0a8a0c6268ec0fd2535346e20580fb0405296e2058a5a9a27100c87b4d0f8a8a174a614c3e30b623c4461490ee9a17172c681d10325de146267fc54514c131f694a800d236130a6a828a011ac1301e2298a6489af09f426b4bfd84fa45ac26bc2cb2262135c15447a38a161e8c28347af83661ebc2084bd9a1f643aa5a9c4e724792ad61e594d494b7171497080112335294e1fc945103f525b61bf83d112d928363d990ff262644843a9429f8dfa0deca1a409f853e0a8c1e34093813e024c0124a07a5f248f221cc02f08fa10e2500c0b3008a00424fcd10313e70ea48fc49ed8e16515c8cc49dd8ca6457c33e833c93ab017492b443b887619f438086b08833065c20c49d1a56a475c9a646558cfa195419c49b788e2021a008c011220925de0088f6c92cb0044aaa468780221a1a4a2c0112aad25060089152916f004475a48ad802252b2412c0111d91204e0088efa8e8b0044a8a472f80225182159c01105651c9600893208d8b00443624723802238d234ec011271518ee0088e308c2f0044967460980223e3a2c7c01120c5040600881008a2f004428b453d80223b4228cc0111a39138e008946a8877004421d44cb80221a72240c0111bad11660089430829300440a4444f802250aa219c01128511086008916c878b00449dc43bf802247ca1dec01123b10d1600891a0867b0044210433980221822012c01100490cde23791c908a10b7602184910889081e6a99336812b1d94322939e80c7018c16e865f012a0224137407980221d12031c481068a10cc715809505ba0cf403c8337040e02247048df31c3a372c309806314b5081e1dc858f00d610cc715809505ba0cf403c8599078a133c19c8111040d0ce6008808907860ec4715874b08664d1c36f82ab0e9247641a2809506722fec1de8d46866f004403c80890e960f0c2cc87490762163c19b844f23b24d1c36f82ab099e14f419c8bfb08b20ef604483b1077e12e425d83bd1d12391c1948ef506062f62227c33700f2138c22785190da2132c4278941230214f498d8d51234e350484e85011aa914f601e924e8a333bf43978e8c89c7113c70e86d10996138c70444cb8112202c26544e3909a46cc9408d78899738cc3978e52868b38ac04a82dd068a0cf2219c43309030b7432f8095011209d2219ce2b012a0cf416e84810d9601e404483b107720efc0358345082e1c8c2659297064e158c035808907860ec40558247007a10cc1548e331aa20a5460044cb8b9a0ad40448e091be622fc6818d47022235e21a2c07908de382203cc4cb0cba353c03c83bf07721b3c295836322ca197c28c8217068a138c31580890786161c2ca827505a203fc94b850e8a33085c1a286290996138e373848089970efc6a7852b07721974367836322ca1b0c240444f8c7618e477e4419805a015404243bd8c5e18a4753433d85ba025470887391bf50c7e18f833d17b61a3c5f0433d8d2a1a44637431f98e22f8c3498c7c85bb385404a8e2b0e961d2416e8481060f0044a9d94e885bb3854715809507720ec420b88b70e8e1dc4227923b2629090e31086e30d5508f602b9562812b0cf420c8043260202520e2d333230a4d0204ac41904be071411e833d1282132c1e183b904860ad416682cb0992300414b8ee71d8639ac30986db0129090e11e833d0832250412181c50086132c3a582dd060e3f3418f86550c261b243658c01052e3644ac28e6a860f1d1c264853d0dce0ce44568bfd17f61a3c5ff42dd838a090c19e84190086132c2cc858f099e14f419c8c0084870ef420c41c5883216642c791af1c5608f419e84191282010c26580890b32163c121825f0c2e1df439282dd060e3b9c30c81c4860f38ac11e833d099610644a0824304be185c02180890efa1c9416e85990b1e184c0e2c4cf09fe0714021808907620efc0888339088a17b4280832f060e1f143e488050fc2209407f83390e961b2436582e3081e1c8c1ca85cd066649ac7618d590976138a183d22b044235ac1838d4085bb0f0c1dc87470dce0b343b7840f05ba3f3436d81110a310b767738ebf1dd60a5c36c82dc8e4b399c2378e5e8c2f1c94121c94109960f0c1dc825f04863b9c73382970db20c7c26486e71dd60b344bb431f9dce1b6430c82971cce363c15e805d05be1f7c3ee91810f3a49f4111424384be185c2428e63063e13fc1218e748c2f250412f804309961d2c1e183b90c2e0b2c7e686550d921b2c4098945057a12146c5831f09fe36743938d98928b00443a58749126a182431789451b3212146c5831f0e4e36724a2d2a52569204e14b8e188c2f0f0c1dc84c90dce0b3429e86db0a3114f62c783b90222185a28cc339180e2f4c15f8ef30976359a20cc33d099608f471580890832146429e881325ea390c7238d0f1c76016477880271569204e40991c11801204e7738d271d7e1864396c471102514f6265874b0e8e18ac35586df2ab5146626580890e961d1c28c862b25aa1aac36586df0a7a343c71d8d4b13a2392a29ec2951abe33fc9368d588a33022439685191c8e3b9c76186db24d9146639683390092022414b86d91c8638ec02c8ab488330cf411e8e2b011214f428c84191c860a5c773472d8112) (ReplayFast.packedGroup 6 0x257c9b18189082a23226bac8bb0c0617d46ba4df18d4a55b26c2c3ef1b0937be2018df29bdb3dbc15f8f789bd3169431a4a0788a6281a6e9c3f712f5232e1bf837b11950cee007801d01b2086410a8dd306760fbc1544dd3843208541f282a902a5372e0ec87471bd137261e785a903c927ee14d89fa91a30dfc1ba88d092ff0dec1ba897e853748ec14d4d978432086c70d8e1d078d36062b1921c9af317f42fa8217042a0e2ca8349ad87ce26b26b7d56b2ad9351e1c18d469acf085c10c824327860cea6b0c8c12a9526b610d821506520ac656883268537243c158829a91d7086c10a8f2c8563181c2fe871b14120ac410b821b042a0dac1bf837b06c223ac6b08990856316ac10c8215135a255c6b387b321fe20346888807017e1a2415889909acf0f3c10b821b0ffe518c208892d07e64dec1b088eb29160e0c4c849ad879e22ec4d687ff28c6104449683f726ca25ea4d6c7b31a8a27ba14dc6070bfa1c6c48783cf0436085450489f5135a359c2d583f50e2a10ac31a863312ea1ffc37d86fd0f662644989812d065e0f9c4ab829b1fe9359e1ba89ac9ac703f48a542b187ce0ac26b0c3a91e59357e2d18a5387a20dec6c0880693b3168ca9689c3a2b24c1a4c7cd591eaa261e14c8986927b0fd41fb893d1116257a4c3c2971e95261620888010f0e085c10a85510f5e537c3a04975a72610424aac54b0e2a1cf24a7c3cf127d25264a482d512e124fe2de85a5082218d43fe80bf21f607f40718116927b0fe41fa891a927716f42a889378b46174a48ac54b14a5222e10b82190816222a486c3cb079a24ea481c8c9248223d246ec90311ba49044c34907894609ac25048f98cee09c2460c21704324e923d3c5b71add0e9e20888750e7d0cee450889505b622d2149cd7912fe265c1bc88d0848706bc49a896305b625d20d7c1af127e0b644a741af85aa0b5c4e1415391821e9c1218403080210141f983a90bfa181c38e895712f624b40ea8279042e086c10a88bb071a54ec0a980a7064e01f447c88eb13b204b40ac83770aa63f547e48fdb1ba606bc19d82930f5a0e9a47cc017004206d40c448c1848610044d647a78486101449687a702a622ea3d3c243080625ec4ab827913220f4c20089ad05ce075420283f3002e00840c488eb02b21e9c0718dc922c11e9e201897b080226b447581590042005c2028189042e3ed415e8f6882a7028c0a9441582b23f12121c2430e8e282412190f70bea181c3a3870f12ae10542fdc6fd132110563a382151c9e0a5caa28ef48487090c6b5800f003a005c10c821b07ca0f1c06f8080848717d43038243130a17ec3d3890707be0f8c20a890d0e1e23e4460826b0d121bb46af8faf1ace04c46e58908918323e43448d6311821a446f7826b0dd924361c985fa920f1e9c121821904360f1c10a88ff852e37c23d3c5fb0432005c010821b11fe0e3c9a983df118a24f41e381d9122a06243d348ff8bf626142fa8217001e086400b8607043623fc1e380811bf61c3c08882cb126e255473782bd1b2d23fe2fa860707c61c3c4aa88f90726381247cc00f004206fc0aa45fb92ae17ec20b48c1842a263c708890c8bf7261412183df07c6282434886072982523c2fd85fd0bea003c10a801d1bde19dc6b080a701ad17ee30394c1291e197c0078215003a19d49718ded11f2241c47f8e030a9a168c6b094ed01ae220405187870bf623026f6c991001e085400e8e091b3a035c6f68d609c13003c0108155042a38444754d6185320a5c7b0498584862614704841f07c60f7c6b04e11826238426b0c5f5001e0084303821502a647b43878d6112aa0a5c7fb4d61842a425c6b08fae9c230a5c7cb4e09930a10726b0c2971ac126161218219043626141e38985082e08540eb85f5001e00843038df1052e43dc0a991ed12aa1c3c702cd611f4d261620a953a911703ec165424380a244cc44583e307be17d400780210c0e090c20a91ed130a1c3c70a42438c06085c00782190c0e085400e94c1083e3814a47824301ae04448088fef200241341658f7706060af44ae498587c60f7c0078021082a09ac8f68e091136263c49d80a7130a267430185f5042a02fc6ac86ab02321bac264829525e538262fa86070e1e0854792488b87c60f7c20785f5042e003c0108607042a09b41388153082a47b43878e151c2249e444d8e091115385610a8f2511f13846207899d11ce263c704c6030bea085c10a8f1302623e647d180570d561b7436595651f49054e10b821502a53816301841f0486181c10a8f5520223fbc6ac948f12760c0c8264e038dfa24326fdc00f002e00740eb80d7010137ce10c821b07c255b4ab583c69bdf263437e8a029317262c37e89fa9bdb22e437e889a9bd310141f291329bcf0db46cc4de58c0617d41f68ddd8d5255b26ebc21704364bda6e5c90d0d2223ca6cec0a32a7536667e894969b231bec1864d8f87f224b2529c5bf02b6294a6c5c3d5298935e66bc836f06da234a6bcc8cb06e626026b5c1d70e8e0fc48994d67931e1a444c6495592761bf44aa4d6391961bf44734d619276231409888f29abf239434888e69ab30a6414a8fee9aab239c4c78379138d354e17394e289af101c13e82d103ae0fb41e382f105e6135c06680d50049354604e822b04d9352e38591ba9a8f091c8c544e385a2)) (q (ReplayFast.packedGroup 6 0xf147e7493da482456c67f492987f2156a491c27d112d246e203827d059609443a383ef12360f140ed94a092370fbc3a3840704fa3f3c8c68bfc92330dec10d49098f7e43fc36c94fa83370f3c3fe87ff21f61ecc875819b03c923fe47f8050920b07846f2409f8112027a481c5591a9524062d989ec91f30f2c48248f583b2446a1acc3b306b1239636e914891a316b4480445188de114245ac61f2a8d0ade1da82b6868f101c1a3489f83b2488234ec5c70d390c560a3831491370fa44bb46878c761a1a44cc3d329e91e6e1e5943c8a7b1884a0b43c386ee4d9a19dc3771da90c3e007947c85fb188494742fb81120c3a15dc391233d0ade1e1853c854f100446b429389ce155c603421b9b86174a0f0c21b07de35bc0f0421b87de37c20f0c21904360a4a0c4c3a9116500864ab82190436062401083e12ada1a2402881e10d4a0a4e03f864683c30f84ab68219042a0aa414980d30c0617d4354897b042e078420294e5054e1b7c0d742a7a00e0af47be429387c255b43448219042a0aa405f8a09133a243a010c18912ae086410a80212ada0ab487983c907de0fb405f8991054e271c14988fc854f264405f890f05360a9c1fb82bb11820dac15b8d9d1aa90ade0e980bf042e08543a1880d0f621eec443910d05fa0c0c3fa82b71fc50aee48788b90b560dec31a42a7921e25e4149c5ab293e2032010c18912ae1a244e582a707520fcc010807f05f5008610c8215055202fc34486a50042085c0078017042a22e445383d10b4e1d5414988870f1610441b5826d01560dec475889a8043086410a86010042243c6f9899d06d6367419d42a78d12014410c821b042a191c17d879b0c020084487829b0b520a9c4bc8971133a3f4468880bf107e2214154878907ce26444818d5f260e2464a0f896e854f086c10c868900a2191c10a8601121e0f3c1fb81e105760f9c1538991298a5014473479b8d12086c10c80510c8e0bec44c81e111720fb415d42fb85f6226416c88b48c8f1d1ca7542fb842a0864300879b121e0f241f3899105f60fdc16c8a030b5623d4a62889f11c90bee10a82190c020a6c487897912e2344447a888512be1e24481838b1b950aee1fb890f079e074c3448217042a1d0c688863310f622141b58789135a4c4c4c882fb06021fd415b82bb20de1b7c8344021842a0864300829b121e003c00b8021003a27a44b589e3133a34441fb8dbf017e22141b58789224e367446e429391720f442d386750eaa5304443836b1cb9078634480512266085c6fb8e2b057e1b7c6cb41898312272c4ab821710c637bc6f5874707c20a4c3cd418992ae06240f0433b86fe239a149c6df1c5507860f088ba84873f1c3ff41e184320854300890f042a086430083cf03c20a4c1fc94630ffa1ffc40190fb0f663f443fd824311ce27ec2d285bd21d643b40cd85d28487086410a83ef04850a4e445821904360854149874707de55b415489230d1202fc2d48051239a18d2149c3cf042a086444589291b3223cc48d41e186d6085410c86011116103c2fa8217001e005c010821b298254ec053806303c20a4c0aa88d51bae48641f79225031614bc6ab850c83c30dac10d83e711aa23420c4c957042a0cec44581e1031236146c7864706d63672323c3cf042a086430084110ffe3f444fd8929014624fa0f0c2150432180448741898676222c10b82190c8e062420393c2831306241ba86030bea086410a81e1017e0ab415483ef0d51078649e83cf08221ffc3d986351182167c0f048c1801e005c010801d0c6a37cc2d289e2831324f410c821513520fbc6ce8391055226844bf81888c8f085410c833b0c02222c10b874d1fa21e6c14d87bf07520f9c165899101c623d46bc893d0c8d227e6bc89a6867708548b888c10676243c1e788b911f20dac6cc838b113d23e62fe85f5042e0854a8348f5879e379a460c2150432522415483a9118118061f6860091e7101ca87479b8c0617d46ee422380661e6c1114647923654944d24415879a0f3c47940ed8b8a03b42ed4243855202fc20a41e1802e0084051938501da04740c981e1039106bea948dec831302fc6f940ed8bfa17d410b82150146159c47c407f80fe0fcc1d481891176086410d8215048606bc9c682a9017e272c07682d906d624244f28d9d104216a44728d8b1319090e0c489cb00fe0ea40c488bb0c0617d412185b727ee4e34356876328121dd2121c07f07e6062445d82190436191c1b58d59048623d44b58d9d104216a44648d8b12b935661b5807f0752062445d821b042a101c6ac956d0eb20ca46ce82929ab303fc007801d1bfd191e1d486030bea086410a890f0c8e02fc15486ad1ab2255a323c3f3082b37cc4f740ed85b224246f989e480ff062445d8d7500fe372c0768415042e401c30185fd001e0084364840d20ae0e0c48782bf02aa257446481311f5503b610b90070bfa181c0fa840901fa1c747be905d0c8e03b26f9c5a90c69105645d81891b9601fc20380e1072901fe45d81950bfa17d410b8215200e3fdc05182711e5219dc02b802d00fe118c954878d20ae0b148e8903488271b6c82541898e8e10540c488bb0826372e2fe85f5298254ec0538676882b37cc0a9418987ca1d1c10c821b0312389c1e34189a6f2180c2fe86c90802372c10b900720ae0afc00b80211232) (q (ReplayFast.packedGroup 6 0x1b4410f879310a61224333860f20b2096480a873909fe40fa10fc04f209208347fa8fa90912021c0d182592029083602c8f7b009e41247d480370066184c802821f1e4e0b04827862b05ba213c8c09333041a08948d38f590512416480a843b0a52415216ed049066a3c9c824848909920cb2160cf27006640148248037043a1b5c3e787cb23021e4c42784891016106431c8fc320aa51dc9a2421f806640148248613043e1f248c0885b109e0b0482786d7052e0b7419ac6b920650b7682780710cba1324248846120aa19e437386970e9a417491d876c8583184c3158db305ba40ca10fd333041a41ec7ac4059809e412402c8ff50c26087c1608f27092240cc22892591b650b0610f846300b23fd40199005009e41247d4803726160b043c78793209e4604429862b041a0894144905908760cb682a86390da2202a10fc0591fea00cc802804f20923ea401b821f209e1b5c3e79181109e0cb41608f26865b013c824825f202a0cb4819888906690cb631e880b08e610e2160c04f209201647fa8fa9006e1f3c3e587930dae00cc802930b1b2649b42458fc32066215481f421f80b23fd40199005009e41247d48037043e0b0482a8657056a18ac96a8f5926661f2c3c984450012010c8bc8f2704ea364c1a98fc2843f087c82792d51eb21b6c45f421f8dae06963e782971445016602790491f5206940158f2704b601620d2c1a51e4e096c0d28f27009e412402cd005256a1f5c40c859b00b1069602790491f5206940d1901504b2401495a87d70f2621120d2c9d1200a460c0d29033091a09640d4c96b207d06968c18463269a1e348d98053258101662289032809f3ea402c8f7b034a40cc0d490050066013c7fa41a98a923c9c01592ff009e01247fa8f59052a098480a81a9043e1f1c9a641a5834a0c061319005059300cc1348ff4834b3ea4793802b08e249dc8028261202a10d40d2878f0bca4604130825d202a48347fa41a588e2471a02cc0591fea069430a903e834b01647fa804f034a40ca027c04f25fd069602c8ff51aae3c9c12e90051f520694015805708ea499a02ccfa90066401424b82c9207e098c7938261202a06a427f8fa9202a0c04793821d20b20cb46e78a1300b2071c921903285933ea40199005092e0b242f4854100fa121c0d28a1704c20742164c5411f52125c01b8463093a123c7939033034a01644db92c710ee1e3c82a904f23020b2436e826121d240545088a1d05ae087a24bc651042e00dc3128497207e1264231849d091e3c9c81981a500b24b1c43b8dcf20aa413c82c867d0dba0d143544499892e40fc24c85e984c63c9a24cc03700fa121c0d2811d010e4b543c7904f23021f3a24bc49904c63c9c08e804925aa4bfc82790330c320a5c39641a98352068c81f85011f5110e681f84ff066b1cd482c40c789e6131a019c033206610e479380c7204a152482486db066a3dec2649055057e125c08888bf1eb1125e063902508723c9c0199033066a3dec26490550a924124021849100da087411d877d12ee121481f433588723c9c0199033018e40942a490490db6124415e92b5117e1f4c7ac87e125aa0b7c14b904e818f031c7bd80332066088c0638f7b08723c9c01990330c861b4c2f4861b1eb200f4088907d2092125c19a45e98da6031c7bd8033206610e4793846308f611e4824903f0c9e1b3c7e1806110460a2414a924b1eb10bd626490328447132482a40c788723c9c1118f59007a017415e8033206601b46d690490c9e125c2f4861f018e1f143e4879d0fc203ac16f80ad0d961b6482780210c424ba432a82f50049187e019903308723c9c24b864f052e513c82745e9806640cc21c8f27092e01b4327805d01c641546fa86d30962208c1448297209e188435686e320b9088e30f8295015e12e411144398f32409423e897920921e64812861f00ae17a421c8d2520aa12dc144929d209d25e63cc90250c3e00b424184668f33015c019903312f241243cc9257256a41543e8c4c91ef51e6601687d1100a46043cc93330f9e118c7ac92d5209d25e60168057006640cc247897912f63dec15e930b0f1e1e348c088050f9e090482785e525aa48ac7ac497b806640cc26485e920a925e64bc8487207d25e60199033091e193c01685010d9e3ea47e18d93032e1e3c954918120aa49ec3e786dd209d00ce019897908e23c9a4bcc03312f2119481249799aae25e2019c97b00663c9a4bdc02d24ed25e6824861312f225ec793802d08cd25ee019897988de41223ccc02d0f1a020a019c0330f3241221b3c3671b6500ce9818f7b00663d6401e82c502221f145ca9025093a4b54827826b0c321f3c14b9015006e08847d48303101f141482c4033a0da415430d9025093a4244019864b0f9e4c1482790590dba4ba225ec7cb101e41d219ac335097a01a4055826b036a25e480a44bda06609ac25e8fc2866b08ec03680ab04d640544bd8fc306ca0cd453b497b836a25e68968fa892ef01b410e823b0a92124482480ab0c2621e413781b900c23f0a294c6d10c72085c24492c70a52199c819805510a63f0c3c98a01010e3ea40ca81a520ca14b481f496f84b60a94802924b13aa3dea4b5c739202921be2d186fd10de201a44cc37d0dfa4d7c44c420187e208024afc205040616044f9418f801a00240c7495d83b6) (ReplayFast.packedGroup 6 0x1d940b389ca803b4fdc1f885b703c21d1c0eb801d0dc63aa46ad86450236025427c89cb098e410429d8d7f1291059e0a9820d126a25c41e6837f1309054e46482d5118903b602a8d690bea181c3878a090bf6180c2fa82151fe6008414b82890d62413202ac05501af06a40a94055921e272c10380d701da059c3a38215004223fc02a83eb226601fc160821f1a8627ba10fc217042a0dac2c4826e80ab232c01083cf0822350c3ff87b300a9059e4e5820701ae03b43b882151fee008414a8297133a27ec47385a51a7503b64e5829b01da078403f8d6681af081c0b3821f01ae501445d40ed8eca0b0206bc29b03c21054007801d017e035c6ce80a306d6046c48780e301da18d4208856b0ffa43ec0fe892c81db16bc076421f82ce087c47e8215138e097405f880d0f76221c897910d13221bec1c88eda84bb09741c88d9d114109764e385f50c0e08544c0870f0dfa3fcc7ab82950041059e4e58167040e17f42fa8217042a09741378d9d2a0e0b1448788b9115e22446af899111d626b41d48d60858b243c10a81e1291222544c382c105ba1b8c7aa425d921e0e441b586030bfa17d4303825d058a07844a68d4313bd0b161e789fb131625d212ec36b1176169431a80bf2809059e2fe85f5042e181c10a82c52a0e0e2c4e5825d0e4200bc1648167134d0976a0f807f04ba243a164c71513e90b1610389cb121e09740f0895705ba078416282c885bb02fc0629405114d0b260078215003a0b247a542c585820784007801d052a0a5c1628f550593035c6ce888b06d637a44a442c58dc623041b594c0858307840078215003a3fdc010829501be3d6a12ec2150ee228247fb8021052a0a5c4ce42238e2a00ba10fc1e102a622846ce838b132e0e444c082e701460dac2d7811b270a038c4dd81ff123a03b606380ec841b0b5401042078352054c0ddc9cb1b1e374c44588ba83530a2401040c78b8a031a0b3c2db0041031e2d7923080b32234471405591ba277a027c567235100ee1168dda80731bac33e86ec806b09cc020826e80671cac017c0392092013c812847b00663c9c0279025005e031c429879326163dec427915d0076401410b80350072412430884a5175a132404180871eb2415402a85291f8640545008058818f00e482486db007241240279025256241540198f27005e1844333863d20664cac02987d08077013c81280331e4e00bc01c90490c22119a019c0c7209e00ec80280331fea00e4824863f009e409436d8daf1b5a3d647bd82a52495031e01c90490076401431f804f204a184436b86672b0a213c4268f7b22ba0b148198f81000221e4111403b809e409401d904f096e059c063403b8072412401a803b0c7a40cc24a903f0c72415401c90490e660b7201dc03920921b6c027902500724124840804f204a00ec063c25b1fe901660d18fa8806b00d4793804f204a00e4824831d109e1e3c0279025006a3c9c017803920921844958930b20aa3dec2648db3206500d60638035200a00e4824825b1fea097c80a873520b201642818fa8818f40fc01a900504be405401c87392091021617893f0806b00d481980392092013c812861106cd00d604280351ef502160279025007236b4824403580663fd401a904f0072412431f804f204a132482a86d125622134402896f1b5e3d6201ac0331fea010410a8039209218fc02790250c220214333884f109a457440280351eb2099480a92b514363dec7e18111140246c47d4847f207d021601c86d72091016601c9049009e409425e91a680af06ec63e403980720c0479340398072405402c82671fe900e601c900500ae013c812802f040e06a43eb8793103236ec042903f033a3f0c92180c6840f013c23e9024835300e4802804f204a00bc1068f7b035234e47e141a98072401402b804f204a00bc10681a92066020c3c6879d1ef601647fa924300ee40fc10f8fa9040e179442b421f842a00e4802804b0242009405682bd01d508360d490330072401426488f720a906a601c900500ae013c812802f238a00e416040c7a3c640ca02cc1a90073013c81282631e4e11f4027902504ba3fd402c80391f52013c81282631e4e00bc130901504ba3fd410b930b0faa3dec7e18a010c363d6201cc04f204a098c7938261202a09747fa847d0071016684e878e809f013c79380592092031c1319004818f0164824804f05923c9a027c04f00b2412428080c71fea099c81f90150a0a1cdc82c40c7809e013402c9049018e4bfc81940c78066401402780592092140481f8261202a031c40741a980664012063c61d005a36dc181933a80b3013c282905900b21ccc81f40598a02013e0639033009e412436d846f009e41240d484ff20b2183c06390330c7a199c4268059041a3fd4063821f206506a60278059041a3fd413281a88583478c80241a98352412210fc25b058a4012063c059041a166c7fa405980b23dec02790491f5238847118f270056087c160903305ea122c81f84fb018d0bd6793900500ae4124041878d100a145411142c19e4e087c802804f20923ea4015847724ed087e02790490582087c82a42c18582413c0279049041a3fd402c8f7b1f52096480a82f508ee18f45078434858308347fa804f20920b0482a8259202a1cd416ed05d10e24162160c04f2092087e1068ff50c72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4aca34ec3ed270d1a1e6de85d28cab075c8c894110966035a322c5c90d0d18ee38c80548c331564820407980b201e44ff46178aae48f21d0c7a70b6e515c100430982a224043d340798c3201e448883a1141618ec4888429084e0c242dc892f03aa16f47d9842327ee383c2808e008b73172434c8405229a4fdc219919a8613273431d8911061216dc2dc837f0c2d16e61cd85b90b7a24bc34388bc861318ec4888645073615cc2ba85bd132624bc32a8a0507960fc49fb942722ce04b44d7897d26a2525417387fd0ffe1fd43f394f704ee0c244ac821d0d4a0aaa343c5b701fa08144fc94330192059a32ac3f100b2108c36587751ab647f4813464586f6264a31dc07913ed0e864fb8615074224bc45e85c9086e25f445289cd067e0b544ac45fd8aae17f22cdc429084e07542de8fb2897f13bc0be813d263d0e862de863a80f3244445e807900b24fb40a290f122e207bca0183ab0752033c0648645074212fc4f585a113f912fe02c85a30b4e27821d0c0bf00b2108c2148427074227f44f0892712961d0c0ea85bf0d2a20cc40e84be874316ec2cd83a10b76272420a89ab0caa05d4333c0a3038d05d60b58175067919561b5839a8b37166c4954645a0d618f415982028c7f18f44af459b817e033c06480d30b360acc68e459b8846109c48b859b12490e863a183a08c7b03d4077801c8c77075421384290b461d0c7d944158852109420a407980f223b230fc51f081216d4101910302f6163419e84750c21147e07a941c874310a421381d51f6501e628f815b00f223c40ae88fb08124a0a1cdc429084e174c1d0883d073a0e6c41940798a3e05740ad86150b7601e431d863d125e05740ab8a0b135e187c986463d884610a421387430b460f447d983a11bfa382c0cc85011b4518ee0ab891f13321024841461f87e24fdc30f82068c73168c4e18806874310a4213821b07420e8c7d9407987c647ec0ad892f02ae4cbc03c861f80e6108c21290190a0240a230ec695097d147e30a85bb084a10a428f882d1082174c30cc5a113e1185602c89fe8c23035c91445498812003a1b3d12b10750d3e1f1840506cd016602c89cd069e24442d684232352158c476854914161da432d80e10a0613fc4c981311f3915262d691a90ac623b491d89f70e8616ac2a48515925e229445e434f8c2a077c41c93ed1ad24f643b4861114160d3c47689db1326151c1be86650dfa16fc28a88730e81185e88988ec8c231dac502405980b227c2307c60f1d5118262d8937e882b059472087610a3d01662d680592351031e1f687b9019a43bc06a841480b322f402c89110aaa27dc2a0856311da1844497939d26ca256416a897c80b315544fb8609140a20e42a085a9079e22f42b188ed0c220dfc4979365018e25f450583f71a0e1044319863512b21ffc34480bf00b2460c7e84615a47627da308c5bf0a2a1d849c4460f89664642304c83909b6276a303c5af0edd180e220942e8bfb108c2128453096613ec860844102cd17ee1cc83c28beb1c7c111444388a629948fa926109da13bc3709509043e110c10645e988a6347a2cdc83b0d2a220c2c7c81f097d0d3e497834f122116260ea8429084e15fc3e181fa8acf0f44a31454983aa10a421385bf0a961fdc41585148a7702940e44115814a0452294c0a5039914663478d108a2b10a4212815b0a3d13ee2e4938e89f30f7c8ee44d786fe06b47eb873c899708b433882748433324410c44bd87064eca24ec27d07560bc41559131008e007224cc5b501ae143a24bc2eb1ab912566c492991aa512461ba837706e22b62247d009201e11a4805448b87a2398491b448180e6429223fc5af0ec511d619e8af1017911ce02c8f4e826f04dc19e44598b8a0b148cd445182e2508c0e380ef01ea0522227c3f12acd10ee1f691f8801f003c6854439801e246a21ac00f12b910ce0078a008127003c0494421801e195220cc00f13b910560078a5a878b003c26b4367801e340a1a7c00f18510d1600788ee867b003c4584011801e004203cc00f00f10ce60078842866b003c44d432d801e1a1a18ec00f12890c0600788ac85eb003c41242dd801e204a164c00f0e890b16007872e8567003c15942c1801e1c9214dc00f0d890a56007872284bb003c34e421f801e18ea10cc00f0c2d085e007889e842b003c304420d801e163a080c00f0201081e007851883c3003c26541bb801e12020d4c00f15b5059e00784588293003c0a44153801e113a076c00f0865035e0078420812b003c1e2407f801e212a02ac00f06890096007833c8043003c19c401d801e009200bc0fd2a25003e02a80d70c0617d40078905002e1aac3b7821520a23fdc14b8020802f01fc6b5400f81da015400e800f07e208640eb874721e235a406b94c1072a0d440178d6b080e0dac00e807d27ee04b40dd81e1012a272c486816702a61ca43d7400f80aa43c49fb812d01ae06ec8a681e10d96085c007801704d619d40558095022206a437186dd1ab63df48039057059e1bec02e95290c86059c8e541a9812a19d46b490f127ee04b41f885b703c2035c10b820122be1bec28186e1059e059c4c088d31366258c4df837d0a9e426a00ecd6921e24fdc09680d703760fc46b585b703c21d1c0eb8217043208541368271072a0d441a78675080e0074100915f0df6) (ReplayFast.packedGroup 6 0x118c305843f204e49d49248f29036a3eaa241c043260111de27385cd10e221f42ab835d88a640d42318333247a301c1ae8511200d112e02a87628893112c8f1844900be401c3208f7d268a415a235c4c10a4d11a623b848308d211aa241d02b09063c6a23bd019203a11dc78c4871872a124490d449b8722384a11bc3f92729089e02a83a0805b0be4144860b046e3fdc11388b5005a409c24d8f28908b0e54248900c8fa70fb487746b9a5f214fa248c4910d711bc622987d289231244378473d830e05fc00e4705845243ca378c37f06f62b5a35cc49115c60df462a407b951201ec68c8a9707da173440586b90aa207bc51046b9861229d41bd83cb0b421ae4a1b8a4707f2086a35cc30914ea0dec37d84e70b6e1d1c0eb85c90b3a12c4259805502ce1174590853f14d61c441fb873d10ea4e5222dc36d14f910c62a88a1886af1f0c21d40d5886236a203dd56f01aa0fb42da8d190aae21146d4814520be18bc0f980cd0fc201ec91186f122fa4fc43e1407b9a320fb42da814503e603343f0905f0aae3ac435c87050126116c8be807b06ae0732422c5570b6a17343b8953d07da41046b490ef025a15445098a151b3e287a245c6fd09151ae61f681431d62211206ac0d500e60fb41034431a752417a06ac8710a82038ca9e84e71ad21ae443b80d50e2210c243bca8915420a7c53a487395122a846af8a7490e30fb442d806f040d216e2738a6481ab055c06a87bd148d0c4e044831281ab033406a4857a9720cba42acc6727e6333a429c37306f2317206ac0d502cd16162c280bc909b09f44264851807e1e9a37cc4ed0df1213e263853e909b0fb4945484b8a82086a424c3cb29011f860bb87e0908b07cc3e1c0cd0f85210e352913090671b0ca6c482d82ee14dc03681c8904b0bc4323481f8b461684675481d9ad22e4a409c07d04d9203e1148d849017356c10086a50ee91fe613e82a88fef0ed497783be8fc305b400e47d58abe007404993fa8fa748bc0bb91f48fa30aa4156862126b11f2ea0f83b302e641ac16047c98452449c15687591d991f1e2e592b9042d1f0e06a801c8f83459c5e0469f8d4e1a7c01047b9880e4f523d7c3d503cd1e663d988508f2f0fd465047498e9246323c9c12b00391cc61fc8bc0818f16c4063405980b21cc2003c059000d1de602c87788bd701642f5478f80b221223bec21904fe0b123b0c6650e7d0d2620183e104fa0d24975475d87ee311a3a2c71f0e73520c0174735871a3832397c5a516d11cb689f883e8e4b1544a6b47238b4636f449d443d8dfa10f222cc5b11e2243bc022840908b202cc970472183c21272372c401070e378230ac5b71b2917f63e091a28bd31ffc215459b84523f422bfc37f043514563ae86a526861c0c10f832d0cd21b92274c7b321fe108a214d0fb084f1ff441e887b0822109649b87372a59108e02c83dd0b564c4c0f38e39023e00c43cb44158b561ec443d89131a2105460a89368873b17348ed439b8a1a13a4a474079817e18d202cc9f1082a16cc3a3805903b2185403c87232322173c26c85fd13b501e620a839d139a016403c86150b4a108c8cc89931a7e0dec476839b0a8615344fb89db09ce17a220ac079073a27341e786150b4a074c214842714161d0c4f88415073a273430a84dd140a22f403c8d0712b201642d2872322e654644be88ed07ee0dfc31a84bb1b7d105641983a38f6221ec449405980b224ba1cec51500b3016430a85bd00f216940e98429084e282c3a183dd0afe1fe43dd888503ce49a44f840598c2a16f403c85a500b210542cd85d307460e7441e883f063243ec3d981e5025a10942ac88ed1b12468c0cc8993135e0e6c38589511399109603c86150b4a1054707859a882b105407085b300f2264c4f8842327de457c4e683ef06f618744ac44238c2a1c8426e8a04882b108c1fc8059082a15042d986150b7a15442a688ed13b6240c4c9837b1a1a171c0ab8453271d108e4e68767140a185426e89f0882b16cc30a807907aa154447689031325016603c86150b4a1054392859b00b2108c2128e0f1c023d4470347258c2a15442a188e0882b18542de80790b4a1c9420a89bd079e0fe4396839b0a9a274c45580a5127d1cb61ba837b134647844c444158e4a18542de8543082a01e42d2859b07460e7498388470f161cb2294c5650a511cb64e689af29521cb2392c6150b7a27dc2a184150e4a26ba396d1e113251c961f28fea8e4718542dd89f68e4301e430a85a50846109c34486a512b203146a2858f8b1e1eda36ec38123d11b1631e91028b7f0f3c0b285bf1a1918762d480c507f218d203cc05900f227fa105c5c902ce082a03cc0791221162631186210401053e22f8a6480f3053c03c858921e2282a2c4c55111d9053e03c8423084e168c2c485b51ad21544466814f100e48a48778883017e0fb440f88c70c3a237a0a7cd690b461d0c2a08429084e23342a68543100e2364470887b029e230c0ea95268b1301e49f689cd03de0f240a285a30e86150421484270d8a07542de83f90b1220cc0ab87fd2a6e072a362c1ef07521b14a0f892e8d8b150c4fb4189831207ba35cc5b50875122e1b6848a8773050c75893e5067a05dc04581c8829f1724273813f029e0ee46e68167003a116c27d43b98b92139c2da81d7040a440c4fc81670772)) (q (ReplayFast.packedGroup 6 0x866276802d002a02e410c8557088508662028229071a49fc10c81830155110e27380b90cb210fc22986e1088513b600a802d295e13b45108a4715421c8c53a452f8aa22882276c02d002a52bc2e4834f14422a8453a948b1469110e9008ac4841b4e643cc4015802a00b49b1820d005a0f8400a94b708863e149fe435da2ca5542106c01510fa114c2e3846309ce155c1498535240a3df481a9303200d043e3a5946e802b00b41f093c1002902ee38b94da80e3114c7c684ec802b083401683e10a5e0d7400a8071258a043c29b9179085a14f405d85f710ee1aa200ac20d06ba005443e80a91105005629782730bce19b4106835d08a6171c00a91f10a5e00b434c80130faa0834441835c8d330f849629227245d179e106835d0a5e179a32bd1831a7a0aaa30bc5890ced13b622985c7231e21e497c84ec8a5f00b41c9820d06ba4ff4221c29310f90d7632b887c841b509c016840507c2083420b4257953e137454b420d8d3200b4202820d005a0f8434c85c9080a466c0be92ef04ae0d140ec838d0886173411582a9008a0124699876c84af17240168405233605f43fb8257014221f212bc02d0b921014977835d04ae21f4273861686bb00b431885b91a920eec1f085c9080a466c0ec817d0fee08ac140838d04e221f422986730cda0d74010852f055a01242ab89068a5f1d643ad86f90a5e1e8a12ccaa704fa096412487f91bb61f0ca2e81e085831f84160467d8cfa192c3c845918c520cba29bd1a5241e0aa2206c557140d0f161c9827285e70944179842d078d0d462c8825107890416361840d020a480a1a6c5c70d8e042c8bb853f0dea44f429b886286931a246984347a5d609f41f0835106920d1c1a692630992218a206c4530b8e100c13e83e10d86480495e920310c610342c9810b078e0bcc8bb85370dea213a363c5c7240616443639501251214fa179c2f304a61c8229bd17726de14fa163c5c7058e110c37a94bb0e3a117429b489b82f20a4a44ac14903a10bee17d82a890ef1d1c43b4883a7fa0a4a43bc5b3232121d6310949c90af0eec09583be902f114c7c68816905b2bf45dd94d71935205e44588828caf114c2ab88568bcf171c43a865700e201bc40b882d0bce10c232bc87510ee48bc32b882c9127233c8934505a60214143b1489180d201b49c745398b8e299429c845d0e2e0cb2446c3bb05020d8c38b802090eb459443a488b8b8e21e426892f90a7e1c642764889855e112435448838b8e134497c925d0a7d21e622992d6810b05fc0424877a2f210c243ac4310c9e09ca42bc5c709a2133c94684b127a510c6139843104d920b6139826d0c4e422a40dc2712b0645e2106c5c7233605f4106481780e2019c13948159792344458947cda21a1d3c5b1868f16e91a6634c802c8f3f17b47c44795816e133a37bc3bb04fe550a316c1db0f99184e9ad82ac8b3308a476691268b2b350495b44fb8b46168457d44ed8d061b22224c2af0c5a0aa2163c4430b8e48f41638063078d110e2ca86f7078d10362cc92bd00c50d7627686f7211e0082163c6f70a6a14e422f91768583157c603423d85ce04c4a7842218aa22bba0dac5b3120501ee25080430951017e36582f9051208a433a82df1fee412c3ef86131d0100b611e802d06ba1b0ca2c956e805b06d41ae80e100f606d411e835d10fa0ad413e8453206a144c2318e2b1c4e447422488170f3e017c01685c709ce155c90092ae805b144c2318e2b1c4e447422990350892206c3ca8815230209f41f3802d1d360b1c1109006805b1b1c28984631c56389c88e8453206a112440a91810e3a0a6c0168b5281d70b04813405f87ce0aac1578e97046a03647be80ad00be03aa1aec1b50b9a55e483942c1a30222d211ec23d0aae55ba11ec1b5047a052c6e2835d09f6139c42b90411c4e0f9c2e3882d05821034439845308861afc89e94b91d36142c8d292d690e7153454842c1a84e0b0227dc857036a00bc820835d09f61c34394905a847b06d442b9041232621cc23184e708a6301c81a9205200e478c40a823d103521ce42b904116a6464a42bc1b51e3a0d7627381b50a2617343ba887d08c6114c91e835d180e40d42249205102a206c803823da3021e54110c2f9051208a47fb88b5044208f481386131e52355c825465988a602e496c843e89f7171c273853508ba377c19642c189ce0f9c0a58eb102e6507c91c82c109f60ecc11a865910ad21162a88afc8e670fd45ce46f18a9a334a305c3751685122e2d185a5169d10c63138676836b2a242e681b52ade155c03d843109ce301c305877128ce171c22985350de21b0c37586e90cd20784439871709151bc681a8463240a401c9328477015219d422a44318aae139c60384531a3e061425383950922211421f8431001611048f284a1201252fc371888c8c171a942d983ef0ec61c1c380832d08ba087c2e3825d0c1601bc917448b948a28e42458a3a8c83153453f460b87de1a943618d852262134402391f6894f509c23bc3950922405a221c55f0de110fe22985c70886059c081957a836b171c28984e720e611dc2ac887d08c6114c91e8c0702da05e47158e27208240d4224881522ba06d421f905b2972489432685b30b3a12cc04987e10882129a21fc1950e6e1ccc80b904b037206dc1308f291f56401c01591c2836b) (q (ReplayFast.packedGroup 6 0xc4e19183128e670f9c9df44f9880213e235dc3f90e651ae61f788428ca7005454c463b880e351a17dd2eb04fa100c7e783e105f512861e78d9888cf0fe4686440d86ee255204dc48908cd01c603884a10e8e009c2c2802d0136075c2db83f10caa1fbc00a945a8137103404d460f87de1a943b1425d8e021c1c12e44a18b0a009c03881d90e8e18ec2db83f109421914307463b95fa2d8c3d285a51b16310c63995770bd30b54605444b879e15fa038c02700e2089e66984df19d101c62c2802706c6103401684530b8e026c2db83f100e20054227914d0f2a3aa2038c585004e00b41b1840d00e2195404dcbbb0b7a1e645b14071804e026c3a3844b03ae139c2ab82270fde48f432984c500e1112e2e684e70526155c2d9923d0eea389c070810f0f4618ec438440d87ee0fe45c44363805a1aec013840d01370054a97402d95fa009e26c85850896009c2f4809b005a1b1c5d885bd0f4e3372016c5a10d8e2ec42de857f079a300401685510b7a174c42087870f5a15fc1e783cb07920c640ab941901c6535c2e683628137112c35c809a902f029c05c46b98b0a009c363844b0b421ae400a94370afe0f3452c46c787ee0fe45c846b9889616141bf855108a617a42d088170b7a250c18c857f0ba6038c0ab83c9108221e48c786b90d8e1e1c36f87111dee1d8a40bc44b004e17a42c288110caa2c5a408c37f0b42362c6a18b932aee2e1a2f4c4dd09b2336c2c284dd004e0d2422585a10aa21be45e5434987ee0fe45c74027889613642c285cd0bd220443b8834901fa129c0138a41222213645ac837f08221ffc66e8c5716b520462f4844b09b2161440888171521213e1e6821a902f03f43228a4122220dfc2d08b5b1b16350c6359577180120462f4844b0d77009c1a4407b87ee29aa013c5510aae01ec01345e989ba136466d8257081b03f4520918f24ba10322e4c3f51951112e26c8af50b0a112c2f48b0d157a0f442de83f9084e43ec2e490ea8bd313742258b0b1442161455e8ad5064a17a41b5837b15c219d40538e0d09d917a61fc85bd0bd10c961e683cb079e2b3c5708325156117a62e48d0c889716142e6844b0ee22c3451080fd094e29045588ae718ae17a2225c4d915ea1fe42c28ad5144203f443c918f09da1aec35f83ef0d4a112a3fcc4dd16151e9e2d187a68fef168c1e8821a8fab0f342bf46998b7a1a623e1c3d1079e2d823d3c3d10aff15442bf47a587ee310a3ccc3cf0b4a21142bf47918b4a1a661e7821a897f0dcc25f4585997e161426c8cb48137173404d45858b0a1734577809b8ee2155c34c40278b8e114c07e84cf09664be4520846321b251d403f8167214e009c04d92771e7d1d2e49d83dd12ce20fa32ac3f10b6e075c0878655044f0fc4a088207044d1ae62e386b88b0b161465f472192860c6407181570d8d16162c284d90b4232d461d8bab04421a0e1ff83190b93055c1494585997e2a2426c8cb501fa290432287210e3a2bbc2e481d908a621e48c792f91b421a0c35f8723072a30ec5a88c8f04422fe41bb8d450f6216142ab8e828e470fac076875e8e431c7426c8a89196a155c03d471d997e1c2626e8ccc8df30c644a1815701c6205a37acab11a8a2b3a363c5c708a6463c97c84190a7d1ab634794fa8d33154482043258b9a00b4069880b0d4a0c921d0c0d7074119661e790ed0332518a26bc8cf0df604b426b43638d4a0d8c62e8b3b1016034c37d87a7022e0abc156812d04ca0eec1da84d686c719641b18b448cdf0b645e5466d8b6e0fc48a68ea9016e21da192c3250f4d195635f83018602015436f8200844f075c2db810f0e8e134432a845d044d196640587090e06097610f825c8c7f114c7c6888a8c630b54abb8ace86c71a94175870504520e0c1da828110220d8c38c80ec8c0b323441d8be6800f1e9400345f78df61a2471e45e785aa2b2a2eec2d5165516160e98c8f17f2319c1fd827907b2177221fc5b70eea4f3c6ad8629087d14f66a28bf88a6f55dc1ce4535867e54fa285c59b107d13b616a8ace897f0f3ca4a44a7869a129a250d38d0059110e04a9126869b172425f834d019e032431e816704090d362e484bf029a18fc0b3863d069910fe08786ac829b0fa40a681ea80f7114c07e843f158601ea210c0fd116634741da817d03060cf49f38610878b306c3478c1c86bb33a43bd8cea869b440c1da858513f1012e11c804b008e1e9a1a4c0152abd0d1e01e88508623484c21042f384de09cc02080aa8043075c3f74015805a00540109390820b09f41794021805a0054302802d00421d9ca9e8015058e171c8b981052326018c1a38a5c8043008400a8605005900860168015080609f42e6802123d21db43a38e6d0d12014473c831112010086016801522ce18c43a38021058e171c1a3402180420b1e02883491f9d00862d9874709ce100c13e83e1078e21dc163834d08d6130c9014015805a00849f480210ab2139c016801500fe55bc10cc0a90cea0f1203fc5c722ca0d745324021805a005403f84ed0042273ca578aa10b4614bc52e407f8042528c016406b95423f4451a4021843213b4273802d002a0f842e380b900d6155c1498453247a224491786df0dc21afc35d866f258a1284010887900fe1c5c8ba850a80d74a9c114838d24fe02ac22f806b158609ba106d0ff0419) (ReplayFast.packedGroup 6 0x3fca0940818042020431dcda703e117e612f82ce84b3100c6f0916307c636ac12c86df10c507c61f181f124120cf2283c0ff0d860b3c13086ea891f20f441f90fb0f66468c20c4081891e02040ccc4dd17950206247808109ba2dd2040c5bd0a0e00842d085f901021544a6b85d3107e1ecc20c40818b7a16840cc874707ca15442e9883f0f66185417583810c7613e40ee95490102061c9e3463b87020bac141828518d218ec0c3817f0e320c3c00e41998b7a16842a885d3107e1ecc0cc45f98b7a008420185a107c209f439085f90e8e15442e985cf23d23e1c73686890d4e014473c8e9b012a03dc27145f980421c842d085510bf11c963928c5a8e431b74390873b81fe10e2390c5bd1a7e320231fc63f17611c462d085d3207a18fe07f86c3231d185e6a28615183a1d9c4e743a387ba0e8a30acd891a8a2f922e7c83d107e43ec3d991a30b3f362462e4575a916341c5f283dd1a0e15442d0893b29ae20fc3d990ff03ca443409686fb12a22fb22abc5bf0dba2cea17dc0bf05f5141e3a680210b9a123c3b6939126d60f7c3a686af20a21a3c34a831f29162c9a247c021069e100c07f86c3285a108e08c811b007a037a1a7c40304fa50021a5d35f100d0bfe349936c8333351460e410f87b61a543a18d45018a1ec43db87570fea1f6c17f40b5813209c2038c4d914a1012e9e786a10c2a012c6ad869b00aa0f8c8a69209067a19ac127808d04e1009610f8506804300940108a96809b16945b14027871a09ca010c0251886009c4528071004a066457e8bbb0b4616942b5859f0b8e009c5b18ceb03ae0f8c9fb914d271a0c240108747021e482409680b518e6211419e837d249a326c2008187078e0a4c931834b19a6013438c8617091d066601388a5004a2eec0128afd0aa200940388ce90b7a535ca90954f01c60d3c0128c9b004e00940ab80710c7e334c675866503322d8c9c682d7181506662e988410f0e20fc3d981571a7e31cc1c082eb0bc61c44a8d873b03321bec0f28d8707b2302a1a7c5bd0ba620fcaa7952101ce039487f877b0f6600941a7899f17d2108c19f8b3e869f00942ab802680e3009c452802500e2168c1a74071908a2eec2de8afd105a174c200883f0aae01c44e7916318e634fc5b14557a1fe4fcc254d35318e50d3e03885a519d621146ea8b6280e31d9c675402580e229ac03884a9051200942d080270b8e2a84441956f1a0e21ec4428a3521f61fec390834f148d01c625484dd004a009c0388557189e2b4c41d88a5110a2e3c3fd893a8aaf0094254828900e21abc26e802719f620ec44287fb10f643ec34a88a509ba13642d085750e42210c2ab90388aeb2ebc49d8af280e300940138071004e12a426c8025114a16842ba85cf179a2c342a886e50bf115d645282790b421d0c68383db107621ec44290fb0ff61e543908799162e174c2ba86e5173a4e5c173881c8e4316f41ff81fd03f6174c07181570e411e565d8893b15e912a644584a9004a009c038c8a518a62e4456a85a10f2a24ec016883f21fe4fcc038474ba81e5482254c4a909ba00940138cfb114a13743a5833f18351d2e26e8b0b17961d2c5ba44a9804a009c26c85a1095222942e78cdd183a2c345e68d710aa20ffc4a180e310f1173e66e8b0d16ee2f342a885bd0bf234fc40b8c80895316842548acf0aa222945c394d712762fb441f935321fe4fcc5f244a9914a0cfc25485cf0aa21e6481e8ab107fe0a4c62b8157259512a626c8891157a2ec458b948b08a6315c5c987ab10da139c2ab8293247a055c3889353173a0ddc0d8873f00fa197c254489189b216842de85d3107e43fc62b93f316b616fc59d8817902e273a445c01514b1220e550883b14b121465e6883b170d210e2a88ab88fdf314c41d8bd48f47083459a47998aa22af23cac55115a91c862a094748df32f345c994c717951a0e5e688071725180e04c811c8bf32c34a6b8caa8b7f2d14a6b8ab08b7343fc58b8bcd0a322f2a1d0c68f0d262e12012c025207a009c2dc802509b21d9c1d094b10ece16845ad8af51762535c2de8c931a7e273c63543a18b6e356c6e8933080431d1c01084b30b66075c087845d08be01541d045b9804a061220ccb451a8a2fb20c2c4d909ba336a038d3531841009601383e5030a1d9c03885410b66139c8af923d0d36106401285078cd21baa038c5a100e2141c523868314d5141e013818500e219543b385a10a0e2b545c8802d166a16f44e78d3f1841141e2d094af0ece0f942fc8b17157a0bdc3da87ad01c20a4c5c98157062f0df46da4071830a009c2dc88a5002a037403888a50b721d9c00a84a70aae3d9a17bcb871a8a2c5a038c54100e10a1e5188d4514ad06162df825680e3139c91e82930b660f943a381d9080a05f40c28877021e12cc1438167078e110403882f7062e141a2fcc45307fe1c844a180e325ad16fe01388a50b4213745e58c51161615441ff86f88b0b03b476244a7946a031452c40718b66180a016cc2d29ae2e42013c02d0b0a009c3d2807115fa0d8e6758bbb0b7a1e9a016c02d00e217343b884a706c655ba2b4c1990ad114162de821a805b00b42c2837f005a01c4a9f8585004e1e945b18d8b0c6a02fc3d28ceb188631cc6df8689242217a2026c04d0a090c8e1fe85be833716940cd43118bf20c4211ec3d50479)))) (q (q (ReplayFast.packedGroup 6 0xe041064021803e008457e408587ea326a010c347094e008400a808503ae007c3368362804300840118569010a007c189837f0a2e4e342c483cd07960c245ed45898b1210443fe90fb193629e45dd458987ea0fe45cb4313810a129c01085cd0a2e0c4c0108517010a06669fb914d019206622b4c4a7003e32fa042c085003e28bc00f85690042066c8b38bba8ad3129c042801f1501066e1e785a50b7a0fe40cd85d3043615a418c452f8c5a0552282c4df195902162828021010a007c253852f0b110d661ac84108b1332fc67482db181514be20580fb27c6060c0be8157148209f404a82cb0476449c65f8c9b0f3631ca282c4a7003e32fc5b18bbb108a0fe41bf85a50d3102160108023003e02145b18bbb108a326c2d294d6810b145c010801f094e021465f8b631776211460583f9079a0dfc2d285048a2f129c00f8363997e2eec1fc8362894f007c57e802122ce129c00f8a96894f129c31d8020894f007c5dd801f009a00842a885bd105a2d8c69f86dd18e511de096870b12a111b641e90fb23463af464d44498d26332a1adc37328750d6616d85c8863b1c8c36f831c845f08bc13a4347a2ce008200fc02122ce007a192c3731a850b760538116850f025435c41878ce21ac200fc187003e2af2100c08f0235066606b847701ee356c10086df0bf1061e0c3801f0ff1061e00f8a210042061c2de801f03322bbc388832507f220f442390fb0f1643ac0fe94632b02055c071836b29562b9a0ccc1870b7a007c0108aef0e222c341fc883d107e211c1e890fb21fe1e2cac081fd10762b9c0718923159d061e0c3801f1441061e010801f28fe16f43888b0d107e43fc41d8acf07c2096489f8ab082ff1b04a3440bb97061a545e4401f8892007c3ca8198803f02ec00f8a468177007c00a85a10a5e007c14383e303ae008420182dd0e8e20f487d85bd234629f41c3824701760d6438c846d02fe061c1ad83c70a2e0a0c2c4801d068e09ca236c247070e100c63494ab07760b34262887686b3091c9ff836102ae242c1ac4287907e1ecc224801f002a13741434449803e129c00f8a47003e11b40eb80150cda112231fc40723b914be2de8a8914b20fe43ea4449803e112423680150b4235a4423878b107e43fc40e885488db007c23684a7a86e168429785d288db007c00a883f0f660bdc423878b107e1ecc41e90fb003e11b48758659146911b600f8449107e1ecc00a853c8893007c010947f05b910fe2538f5a85bb20fc87f80151105054e13e8600803f007c26e80211796136431f4081880e075c1f6827d01a644c4224874903c206ec891405f81e203dc00e401f8b4216f400f815300be0b742de883d21f6468c65488470f1620fc87f80810b4210fc1fc86ad05b6156c2368beb06122f5a236c83f21fe16f441e90fb234632a42d086ad108e1e2c01085cd07da09f40698601226211b42db87172692202a38bc3f90ab616f487d91a318b911b61fc855b224e1c9221fc2dd107a02042de90fb2346323a110c5bd0b42088216ec7950b9a0084040805f02a60b7418985bd07f220f487d81fd01c618142d0881085bb054c02f808105ba00842e6831383ae03fc21c843e85bb017c04080210f2a20fc87f8312834f0224082415380be020401081a7102e16e42de85a102a6007c1fc85bd107a211c87d878b2346156c184849108da2f5a0a9c5bd0b42007c20385b907e216dc1fc85bd03ae20f442390fb0f1643ac0fe815701c62074175926f04a20b3c1b486c10e2e054c18e42518e8e075c1f8840705d60f1c141926f04a6094407682dd097920761fc855b0b7a1f545f24817834e0fe42de805f0042205c388883d21f6468c3d38caa902f0fe42de85a10e2220f487d81fd01c61814408c57f0f4e1d5e1e68c1c8c0b101c0eb83ed04fa034c6d5874909c711242714221907a20fc11090fb21fe39a48d180d30c09069e04081a68bf3101c167942d04a2035a189c40703ae333c42a883b17f209f454683130c0116e606986b8844320f441f90fb21fe468c646880718a9069e01085a10442535c0d3447781ae1c1c38080f704a206ec16741a78e42323a0d0c2db1639066e1e781a70336518c3d881a117b1069e87683cf0336069ca3140eb8f662d446678d89227e0f9c633405f80be03ac0cc43c596360b6c59c40eb81d602042e6805f0b421dd43ca883f108e1ecc3c5875701c220fc3d986af20a20f146a282fe81d7020402f84770bf217343ba887101d603842dc40eb8ffe20fc0759415173a10ac58b40eb8b4203aa2fcc5bd0b9a1dd4438879501c217e23cac5bd0b42007a2fcc83d107e43ec87f91a319522d1428c8caa88ef008413e88f281d7137442185d280bf03ac3ca808100be11dc40785cd0ee2405c2fc87bb110e21422fcc37f161d11de02f87950bf2008202fc79500421734040847700be1dc4407cb9d162e2eac1fa881088ef16f43ca80810b42008423b86b9017e1c4441e883f21f61ecc8d18b452ae6323a23bc0210b9a1dc402fc05f08ed03ae3ca8081004203ac1ca45f98b7a123c388405f80be203c3b840eb81fe1b0c28385f90171017e17c86cb056a0a2413e822907ce017c16f87051fee34f407587de8f2b1c84010453d8a7a2d423abc61516a224a459d40858e8e101c13e83ef0d7210e406880cb01ee007431680848e43) (ReplayFast.packedGroup 6 0x311c16d941319e102c62d080b103020b742dd85450ba620f442390fb0fd61e2c9c4834f089628d458b8b35168a09f420580fb06e60fd40ae82cb292a08ec9ee444b8ba620fc3d983e7079e079c05f848f08960fcc1fa93510d7629f413e80fb03b2466474d84e2891f0f3c2e9883f07ce123c1fa9351227e32aa247c5d3108e1e2c41f841106e60334655434f8b7615142e9883d0fd60fdc1a78399079e0f0c5a2434f87ee15fa16ec5a103022dac650834f05ba33ca1a7d57703e50b761b983cf292a315c3ff418190a606042dd85450ba620fc3d982dd07ea167c5a242dd8ba6211c3c5855b04360f3c59d41818f2e0d3a058c0b103020b74207853685bb16842dd85450ba620f487d9389093a20fc87f82eb05ba2c5c59a8b7711ea0f443aa86891bd50b762d085bb0a8a174c41e90fb2712127441f82eb07ce103c2e6848f05ba48b447a42dd85d60b7462944d787ce09f46b688f4893b174c42087870f5a0bac1f383f7093a1d1c2258b1708123924114838309ae361a24ec3f7093a1e9c5bb449d8ba620fc3d983e7079e43b410d812d06d64ef2247c2eb162e2f3416ec3831a01060654c8b6b03362f0420484d919aa03f4101817b0302025416e40b1891e168424e85bb0a8a174c41f87b30a2e15d441e90fb2712162405884dd0a91162658b8d89172515d653a9241146915263618c7f24822dd228bcc2124822cd224ec5a1153231dc5b5834f188e362439880fb0f7610e44438cf3298e45cc678448f8b420fdc1a785bb0a8a174c423878b0ab6112c59d434f98ee362c5b5432b87760eb419540cda1fe0f44a96875504361bec344836b10c9023e34480cc80d716d406983ed011d00b6016806b1511041e175838328a90416175838323a60b1463440cd84fa10241f681d722620aac6f580cd020a0f1c165810709390d1e1f6854880d700b4035431d8e8e16dca1987c727ed01ae010806b0dca0c2654c82fb8bea29f2035c5a1004228d454c8cff107e1ecc87f8d4514b201ac54f8519154228d40108a9919fe20fc3d98d8914ea21043c387ad0a8a0bec53e815d0e2a0ddc0d8951b00fa197c39a42fb80422a6451a8cff107e1ecc6c48a7505f61d1c1f08e4907021bdc07542fb8a8a291c52e83130dba29aa035ca3519fe20fc3d98d8914ea52bc114806a84b31d9c6ea40eb8f9235f2016c0eb005a1c2445285a100421b9426e8ca919e22f2c2a294d6844303ec30f402d81d600b44528708805b03ac2d08021052207cc2a285d3005a20f441f8b5117560c2466690fb0f6643fc6cd94d70a3214f40718c8f0872333a016c291044200b4128c5f5173900b62d085450ba620fc3d98d23062616fc24785cf072e00b417d81e684430a442d085450ba620fc3d984dd16ea36249a98c7e83e7137467841ad840a1384089408f9a3207cc09f808f01ae0efc9db408f81f2023c08b40eb869e459c2d0802101d60d3c0d694250aa2174c41f90ff107a43ec0eb8cc504422eac5fc8d2329ae366c41d83f3191e038c66785b707e20964175825124de0b3c360831c84b316842e9883f21fe2fe441d8ccf02b621043d68c6706fa50fa110c0810b7208845d541ad835a03ec21b8d1b0b024cc48aa8121067a01a408d41ad880637841b588d707c609642d08291068e15142e9883f108243fc3d6885102b61f940d643478522100c46b8259068e20fc87f8c11107633ca1a7c0eb0b4200841a794250aa2174c41f884121fe1eb428b8cc5067e2fe441d8ccf27ee155c096833b191d155e8a680c927ee147c06b45178b4200841a78308894f3ff4375434f81d6008445285a105220d3c2a285d3107e43fc19f85170e3e129c01645178b4210049a988d70d060c4c3f7436382ba056c5ce434f85220cfc1a3883d107e43ec87f8c111782468c41d8ca1054e33ca1a3c5a10ba635fc111c1f1040303e410040eb844600840758b51114a16845b58b170a8a51fc2ab863916ed03ae11185a1004203ac0ec840b01f60d1ca1285510ba620fc3d98d890a7a319c13e916b1bc60f9c74d81ba868f2294075c2230b42008414883470aa2174c41f87b31b1214f4633957701d50d1e0108291068e33fca3f883f0f66351487f85a1069e214430a8c1d18be123a1a3c02128fe0a442d0834f0aa2174c41f87b31a8a2e042ba8c0e86132eac61d8313198908d61d98d00844716840108223046a0d1ca588b50846b088c2d08021046a52c4a1285510ba620fc3d98d890a7a55dc63342358b420a4411a85510ba620fc3d9802d06c60c4c40794af05ed08d614885a10aa2174c41f87b31a8a08d41848c3b06262eaa184c74d0b4252bc30b4235998a52bc6084223804208d438f830916d6088c5a24309804208d438f85a10a2e0c24983883f0f66088c20c45178b42145c2b49307107e43fc4528ccf0b3621522b4c8a51989145e38f85a10aa200b41b184a78626088c5ce43639942535c5e04235804208d41b185a106124c1c41f87b30a7a4d4c30a430999e6341c608423580420c2411a836396d62d445bb863926a62cea11ac40903b216844528cc5199e4c1c31c883f18ce3f4417583e7011208d43be83c6861316840108309068f2dac59a8313162d0c2601082910b420d1c5e68799175634fc2e983e117260c2441f434780420a442d085510ba620fc62b8cf318a60c4e1ff8d228613)) (q (ReplayFast.packedGroup 6 0x169c9b28abd0b62294c5708da7027b0fa4716813d067a47e21bbcad509da2bba03dc34d00f50d761b5820c86530ca4583432f85d60cba1acc5a92ae50d4607e811886532c2c1948afc869f025408b432990720ca21a1c6d320890cd61f786a70c461d8a192c3ef06490ca626d8af4864b1a9c01d431d84fa101c412430f959e341c55843018c260eec2c842dd823e016206bcd1901ae4e8c00e423b8ede4142110c36f03d707ac6c44153861e362204fc3f50f21023e38a886e810b05740ad8b96809b168ca7d400f805a00840138ce10b7615140078cbf009a023c64d808502ba0dcc54b879116c60fc42db938d181643bc1e68359025a3b02047c02d013e2d8c0108ce1001e32fc013804d05ba023a04fc02d004e0084670800f009a32fc2d28cff079e20fc3d981e51b1204b41a78c72811f2eec47c819b18e6041c5b1404d99d232fc2a285bb19d60f4449b883d107e211c87d90ff0f164e241ae925305b22eec6058c9b2996310a007c021005a003c64d85f519c1003e2008021005a003c0478bbb009a0c745b1404d805a0084013800f011e2eec0ec83e50e8e100467085a519fe20fc3d98d89009a31ca047cce1011e1b945b1408f8b4a33fc691883f072e1ecc6c481e508ee31ca007c401004200b4670802719d6168c0a9883f0f6643fc1ae8c0b07c2023c5dd800f16c61f349898d890df604b44a88c72811f0f842d18153107e43fc41e90fb0a8a056c49083130f7a0e5c62180e30eaa1a2489f8deb06a22d8a026c38105d639248cc870b0d020ca404f917a804f00b4013804d0b4633ac0108ce10a8a15b42b5823b044232fc1808c9b02ba1c5429088310f161fcc0474301805a009c11d82dd83322a5a11dc02d004e01342d18ceb004233842a2856d1776056c12c823b193509661fe87150efd08ee670810718e623e412c8cbe80971d9c025404d804200b4670804d004e054c41e884721f61fac3c5823b197e4e245dd808f1936155c54b423b809a009c3b3802d004233840a985bb044211b45dd42218ece53ba026c027005a00846708ceb0c7235a46394027805a01340168b63004200b40138221079e33840a9883f108e1ecc3c590ed1b12494c0968c73069e326a110cb630f86066c67085bb02a620fc42387b321fe1e2cab98d8919d62eec63994fb24a6326c17580bf0afe1e9414c84d71815009e016804d005a088416e830105ba32fc5b1815310821e1c3d6883f21fe1ecc41e87eb0a8a33ac989910d025a1bec4a88c9b02ba1c541bb81b106861cfc03e823b0cbe009a187c13106fa5132180d33d197d0b760a9883f0f662d8c6c48c72844300840168ce0840f0de46da41eb826251320ccc51f0c3e03bc103861101ae0eac067833d058a42320a6c15d0e2a354a012c3e50b664fbc3af86a10d361c04012805480f70fb4069807b029a07ac6b8813d0b0218f40d6418186e60d0a0a9c5bb1a1d04161c192fc81630b64593408f87ea17ecac0408186fa29b2035c2830c7d00b6058802d004201ac0478d690102041442985a102a616ec2a2821b22ce1aea0a9c797194210443fe90fb14f21f02040c10510a616849a880810b76151410d4105879a0f2c5f24081a6a232846088c77188e0b9c1e68081109209e485a408f8b42023c0828d65153229f42dd854506e6174c10d883d07321fac1e1408f820a214c047410587e60fd49a886bb14fa09f407d80d30596054c12d8112811f168404785bb0a8a086c1e883cb19024e3453a408f867e2a62035c0b1005a1684010806b011e0fa40cc81810b7615142e9883d107e43ec87f93890442291c44187471c920a0c082422185ba041c4284181953230440c0822105bb03ec21b851f1a3616042c6817b08ea0cd2110c3cd0b421cc42bf419980d616840cc85bb0a8a174c41e883f21f643fc9c4810104420a1652c82d514d5088628f82210b6e453406483348443147c17587ef05aa3074a96838323a61bec4b280ef0c3d06662d08a9918221d740c087d4811f008401680b100d6168404785bb0a8a174c41e883f108e43ec87f878b27120b740cc8a6b14b2220c16d8a9f089e091c1f88897059e05fc142830083330c3c110830f170e214416d819917950c3ea79810085bb0fdc16a855b17c904065c382d51721023e0358a991822023ca798730811f06041e685a10afd02061e685a10eba15fa035cd6900d501ee06983ed25a210ec0f5851f0b0e04f41df8e4880d701ac2d085bb0a8a174c41e90fb271220fc87f81d700f6101c13e8081148e29d41e5808f1542191c178884d0202248a047d4c70eaa023c54f408181024e3430280fb0df101ee03585a10b7615142e988470f160cfc53a807b0ab501ae54c80d303020b740358e6918ed0b763ae873101f618120c0d4f3052101ae1e583790b42086c2a7806b19a902c601685a1004202c40c082dd16d62d1459585bb0a8a0dcc1fa884e85bb0f3c16e8cff107e211c3d9878b24a6106216ec79719420c946084181804200b416e818085ef0e0c0bf94ab061e0b120c0c5a1016206042dd85450ba62cac16a8b35107a43ec9c4883f0f660bdc16d8247264e2dd216ec02d004202c40c085a10b7615142e9883f0f661854876812d05ba0d3e1f5870b09790b762d085bb0a8a174c41f87b31a8a315c60e418195322dac608819b05aa2f0462380fb05aa) (q (ReplayFast.packedGroup 6 0x3ac1c7913509c6107a075c04b178e03ac06880cb19ee32941f78c7b0b6606ac3b18ca5022a1f842ac84e70b8e29948cb845d297106ae0258c7b0b6603440658cf703ee1d6408a87e10ab2139ca2b814f029104561b882e7290633bc69381ff0fd6038c43585890a36335a075c04b01d604541c9908681d70e3c0754115994a04540258fcf03ee1d6c3ac85f30ab2139c9ab8876822b31ec1b882e719ee520c6778d2703fe1fac071811510d6162466b41378096090c02a83ef1fd6332202ac04b00aa05a412140798566160c2c0919b040a0ecc07a863d05ea04aa02ac1371732103c025844b0356339c65285a900aa0dd403c86b8835708e402541378486339c09b840f00a904de2c3804a818b4e34025cc17009604dc99e80c4826f332409b837903560dfc0ec41ab8356012a0ecc0c503b2012c1f5874707ca0fcca5e83f705d63924626926f050603ec17b4379826e090ca8b857e8517098c08d41379992012c1bc819527f204dc5da83d305160dd41fc83e487a74784025437986f22b941e98b9907cb339c6a18b7087a735a4025437985aa156c626433b8d8610ba103c78f10ce1bfa025c04b018a4f44103428fa252037c0a49194851b03c4a16420780960654103413b85e204ec846428b991204dc64b4207999204dc673404b982e0a2c062820707ca1d9c02585b30ebe1bec63d824316e20a348a8823c851713e46524207982e31ec664828b0ae613e4583839506f232942cd80fb16e204c40e9840b07ea0f4c14793e302ae081c208428f85ce1c7ca418cef1d260cec14787aa8b370b54626428f87a61f9c9f08780851715cc27c8ae5072a2bac27c857315ca0e546fc828b17322c441e9859b05ce1fd43d8828d96e23514673428b851a0a3c1458f4d20221e0c7f2459b9682350c64b457398f6031427c8573178e329469b865519dd15ce322855689f3031415384f88ab71c8406244f9818a1c8427c420381fa080a27cc59b199103160628cf688030f9490b841686df02942b940ed86de03b20d5c5b7069a04f428f8556818b0314452855a818b305c06285cf0ab60f9489b40c5982e2f1c2ad85cf1a2603142ad81ab0b9d0a768d185fd249a1efc39485be8357339c63d8b07194a0564a7c863b16e235142d487b5092a08843f48729047903b61be8c58818b156c0d585cf19ce10041c08de116e20f6417583e50e8e1a4c6a280c500a21edc27c926f01fe1f6c13b9119053a03b48d641ab8ab617242e78b71160e31ec1be8ce702620f643498d45018a1edc3da80ff0fb61eb41c388f3048e52ac13b8157053a06ac10e88128b9f0b5c62645c98dca156e2ad8cc88b7f1f9c11e42078ffa1ffc40087eb0fce1eb411e88370e52081a2c4c5470ec115fea8c85578e3e1ce465244bd86fe2452183c5a91b150156225813700aa55dc63d42af9c1a0a04381830682d305a404b857e80ab0be402a94b3048604dc9c6844b055e005c5e342af9d3e0f2c35281f516e237cc25e80bf0ffe0ab43f3821d194a0c2c2d986fb0c1d0156121844b026e08e402a9517178d01561fc81f507960fbc352837b1be612f405f8801055e1e1c14085b30c1e1bec02a86bf0dce197c32686690e82526c4c18cd684734e345b84137982e090c2cd8137047216241218557194a0dd430e45578aae4fe45b84557a1e22cda11ccc170aae0be4a5980a30c3a46ac5e341378486112c2cd81370472478463d4239982e031417c837b014639941c58247288e335c13686711a9a08e40238f6308fa3c1a09bcb710b6e0fc4877914d026e022c07b811a8b37166c62645b9829207222cfc0ef014604e40e3459b85aa305a225c44b19cd166607c801c8b1b05d40e3416f81fe146a0b4c8b31a3a0ed40b4816f056602549db457f9a3a03f40b4816f069d112e2258cc88ae715940e8444b848615fc2c68cf919ee15cc2258bc70abf346c07d816902de02542af444b87a238e4443878b110a1e241fc8587194a0cfc5b88359109202fc2258c7a8b0f091c94989230716161a2b9c57319ed1646045801c8b1b15fc609947a8aff15fc67b4589a2ce2f1a2bfc2430ab615cc9c68b710b5215fa2c3c0f701e2354400e457fa71a2dc439d80ff194a52f41ba86350aeb02fc2af457385b231322adc55b19ed157e05181128ab70b6c60b4557a1e22dc209cc139028e00722a7c38b295515262b981fa8a8b08a41c888928a6f09fc9db451786ea350a271c3b507660e4441044d78abe51d2191c375064512f6a31841107ee2e3224ec0070269084610882130fe9124e2d787690bbd123e04a9089023911de2d885c51166347407e94f3075227e487780cf019204840b39295235511d623a85e715d911d616c82d715810ca607c940c84870ca45838db104850dde24084d285630e1c9714243960e0ca41bb82b115de2bf48b98abd27421b0c58685a714a6090c570446d9ad22ac2121c3d104fa53643828ae70d12090cac042b185622bba227c3dd14190ac65108b0706520ac41bb444ba42210ec344836b0c6510ee11491270b322b4446742b1a73a4e8456a8b0d15620fdc89d83d115c20f9c1148fd10ffe10ac2088ae706d60bac1588d8686ef2c1c194837714422bf45778acf08762ac46a287bb110e112c36180ff25ca1b0c07f92a10dd6134416784930b82353a225c76510762c3221dd3c9161a) (ReplayFast.packedGroup 6 0x194a270c01704aa050c270802109d213b426c849b176113b616a8b8689d3005c5dd420d8f220dac10644e393360082270c0171742008451e8559089613645cf44d58a9a3352267c3ff0b7a1fdc16a836b16d6083460844a3829615646e2446d8b46169458a44539c8a43aa212c5a30e5d0f4e04b801c8287050c678825502860b6466084dd196d050e12a83d3028635a417b842505b2114c2a0846d0a9a00842258cd119b20e8c87d84a1a1d612760518157288911b62a083ff0b7a2dcc3d3854d155a112c5ab44538b7a2dd42d294190ba6038c41f87b3111e55ca212c255084a332c5a684530a8215442a68aed089632c2229c3dd0b4627041ff85bd0632250c2e9883f0f660334217c195001d1096217854100421094225c4e70b8e114c05284a308820b0425980f3099d10be2e687770c320082212c4dd0a090f4e00b8255077319bc5d542f7836a008216ec2dd05b20b545c142dd974e0b5c5be4255809a3082106c3e7041a24da06dc38f05ee107a026c255009a036c1c7932305be057e2ac80a32215036e12a844b009a036c9f686530b464c1c41f838f07be1e8a06dc255089601349f68a49144a341c531404d802e112c5c8804d01b6150412a85bd07a20fe421390fb21d6052c0ab83910395036e22583d10b7a0fe421390fb21d607f42d181d50e8609540ca85d3107e1ecc64180cd13362cd2026c2550896013406d85410a9a10bc6178c3102be2cb4683849b179d057e1dc8a5e81b7258400b825508962e442de85a3032a174c41f87b321fe266c59683dd221a1bec06d83e72706308c1fe8319019a250a06dcbcf1a0e30c2026c01704aa112c5c885bd0b4606544cd804d12e630dc59983f907a2109c87d90eb03fa03343d987bb0ffe20fc44384250acd033602d82dd03c9013600b82550896266c0268b910b7a168c066854d01b60fe448481fb03fa13740ab814b02be0e142948c3c82bf065402d83d1165e309c4b4958102be1ffc3d9805881b7137461840cd8b7a168c2e9883f21fe036c1e983f901990f4e59685191861036e2de85a30ba620fc87f877b0f661d341e98b1912660f44a0c80db03ce016c05784e8809b2e44026846d0b7a168c2e9883d21f620fc53383e70ca612741c2938320ee1bec4ec8b2c893b005481d404d97220134236c5430287194c533404d828616f42d185d3107e43fc2368c37009a54b42fb8a6688db16f42d185d3107e43fc0a183e908da0e149d986fb2a5a46d43478c3088db16f42d185d3107e43fc3bd883d21f629243298e4118461ab4613444b84aa314c0da91e105bd10e6018849c885f150c61943e582ca09621e9cc390b461e1461b877b179d0efe58c82db1665009e28e802e802f005c4528026802f005c53a4027802e009c63343798fb217aa18ec15d0e2a1482127c2312a81005e127801706390c962a18cae863b093c013935d15110c3e0078aee861b1c54655424f8472009c00788a515dd08e60078a2080f715343c840278472005c1278239004e095403d951905bf1c7c0178c2d0e2a311a013c027047101e66a28ac6804f103c2e680790eea009c03d95190e3e00bc16f8ca106ea0e4480b42df8e2a0b646544079804e01ec03c82df05aa05a459542f7814602e216fd5190e3e00bc16a82df026e1c7c01785a507ee0bdc2dd85430e2a4c1c10e8caa85ef33cc650837505ed0b7e608871517d90a1e6708715193501eea11838502e2147c2cf4027881e173403d91db00f655dc01384ec80f70a1c16f807b0a6a009c558802116062c34285930685bf009c23681df05be0c3c57e42f78452128216fc2d5159902c616a80b0855f0b5416c8c18850f003c16c8b0a80f3444c9f280cf019201e2142c00f15f908e611c8a6a84ab003c56a4239847229d2127c00f15c108e611c82852aee0b6454f42399ad22a84a3383f7050a194c2dd93070a860876066883e841b083441f420587a21d5a101c559112907fe17383fb29ee1fb20fbd403028a16320dfc097037e1e4a0c9c00d0012064a08ac07703150316821847b203d01562708d1c80970154070804b018a01541c681f705da04520fbc38d10420ed487b4115a3321c2c3e48d87012a0bbc046869f049e4ed2076c7470872447407b8434818b03140708054818b1dd402a95770095015663d8055009603149c681f716e203b40ff840304fa339c65285a905ce04543a241ff98f601540fb80ed009603149c68c4d16e2339c65293710b5222941738b7107aa2f1c6c481590f6243ec2a4951083ef031402583ef2781045602a8d890f6a1fa409883d5032a012c1f7874729220c3410e86fb05520aac2d980d10a5e515a062c04b018a0ad402a819505121d340fb86cb0d4a045456e8395202203ac19282df03761f7c3ee901309aa217433c86970bca1ada0fbc0c500aa0654438873b009503160628cc883b3193c26840c58096031474f938d03b20152062ccc903ee01540ca8add018a509c5e340c5818a2dc402a8c7b03fe16a467341ff9b160fcc1fb8b8d188a080c2a5815703d507de1fc8055018a07666738c7b060e2dc20d5c3b5070a05e47588d05111a09541df41378d4a1c140518391055e219208ac43901ee0a1c21a831c81d716cc380860e80ab015407581152962332208ac0eb114a112a075c055009603aca578cc881d704dc121804b0896))))) (q (q (q (ReplayFast.packedGroup 6 0x3b476d850d0896460a076c6fb0ea621ec87d838081271564225814281232fd426e8bee80d716f441e883f21f643fc87581fb07fa322c6468b3d106a2f9a013c231001e052c013806b01222a6404993070b4616842a180ed1931024e04983f9004e024454c800f029601ac1688391046216f441e883f21f643fc72081fd01c61c7c8f3824f0766363437d952d14f5024e01380911532003c0a5806b27da08c4049817f0ada168c646821d07c905fe9838a988127009c0488a99001e052c03593ed107a43ec7208c8e8123009c734800f029601ac2da82d10ab2139c6d4905f0092482c903817f297248f2013c2d10462024c01390fb01222a64a3388a88123024c11882d1004e43ec3fe9553001e0adc04885a30b4a182a048c00f04620b440498027259243ec41e85bd10e6174a013c00f25920fe420783910b7a052c2e690eb065607f40ab80e30396071c0bf85590122118454c87710e3e009c81a4093846254fc0498a9906624c1a049c331001e08c42de809309164b2432085d28127003c16883df07225234758809301710cae1c8832a86630cc452c438183f60d7e1fe8c8e866320fc87f8231154220ec54b432b85d6101c123929326960d7ca81801d02ae0a0ca5281f885db036c5f5406b87d20e4403580891f050b4600792c910f908c6385800f02960e441988cfd1db60cac1d982ef05da08c414d821505a101ae1c883e905d64a4c035934b23a600721aecb2501da2c721acc7b31a8a2eea187c6bb173a145c5dd42f785b62f2a15bc407056d0bd61fc83cd0b7a174ca0c821b0632211c16d80e306d6055c3c594ab2b0232a2172c7370ea50ae61fc83dd0e8616f40ea85d328320c6441f87b309f10ade1238d0484b316f42e9883f03aa1d0c1ee8c830a15024e049956e843b150c54c40dd8b46169459440938126037487c4107a2ce2e1a076c3fd02ca0f942b6831880d7077403540798a7a32fa007c07905f2016408385cd001e03b436e87710dba48b4739400f801e0ada083c2f900b201e42e681070dba48b4163911c820f01e4329800f057101e603c800f0a860084581407980420874148800f05f201e408384fb0ba620fc87f82f505ee35a40078258820f01e408382e480f308746b4807885cb008410e8291001e0b942e9883f0f661bd457e425984b22c3457788e915620fe428542f789f60e0417583df0b7a174c41f90ff161a2b3ca768d010df63b9455842af967a0abc5f342f5956e2aec41d8ab2856f00840d5c2b9160501e600782e500420a442e9800f107a20fc87d87b3056e01e457e8e41083101e601081ab00f22aaa15bcab715463514559424b96d239045a1422f84e609d4124842d045e09cc00e8941116e092c93782b709e21612172c5a50b422aa216ed493107d08be04c822e8573144c38f91ff005d0a567d581a31e51093e0bf83e9049e0b2c16886bd077a1c3414a424f8776093c15b42af87b216940f2421d85f2459c02cc05926a6087212cc5a30b4a2aba10ec00f003e095400b8d69157a2ac42d2854307fe0c640afc16515cd036e720816521f620f4983856d0ba2096202cc255003e036c007830f002e2af402c8631161901661e885a30e8607541fb85bb0a86276498387f728320c6437d883f06d60b5415c80e702c21ecc641878100b20b947728d871549036e00f85bb0a26095406d839d001e057c1fb8d6905b22ab45848aff0419057e57684dd15d1036e00f8255002e0e7423a8d6901b5050e65984df1995036e06d85a3055e122a06dc31305b9007e0af801f02860f7c00b80db0ca64cf410e838f09d21094148841719e60ecc1f98bc116d634043df883f03f607f42e9815701c615040e781190396022c06582f4843b007c01640db82be007c0a1821d01b62a6210ec143003e057c99e82f70356003c10e8ac685ef007c6b48b6a843b341c580415f8286007c2e6802d071e107c3b6838f080100b601681aa803f050c17b821d06b2007c1c7815e86b34cf41ac801514b228d46838aa086b34fb400f42f7828600841c7815f152d08760a180210b9a0872169c0970b2108760da947282f310cc0e7414382f2050c12a8017043a0b4c0168bc106b2266c17b8cf3099e126c26a4359aaee0bde16a8c10805b00b458142d382f2331210ec17919c106ae0078af682f3138428282550042050c17b84e3036a0d6432985a107fe06ac2a0854d043a0b4c1c2817905d60f9c273814b289614e2169c3cf0b7a0b4c1d190fb03fa43ac62b80e302ae1ffc26b958119250b4e2258cdc843b15342a0844b16b506ae0d585bd0ba6211c3c583ff043a2ddc2158caa843b08742e941ab870a0bac1f38eb10452028c26582bb05a606ac221435980420d741ac85410a9a112c16a8c0086bb173406e8771087d0d662de85a10ba60b5441f87b307fe250c0718b2b0aea0d6217bc4e10a0a0954010814309c60bdc28a849b0de20d7228ac5e904a90d761f3953f0f860ffc2de85d3043620fc5b1835d19d5141601081b52a561564270825509c614542908529089614142a68cb48a5306d46674521802a28ac5438d07149d145601081b52a5615641ff8195197a26d45a38a810a1615342258cac8a170f742de89430632174c8ad80cc8a0b1d0c1ff85bd03aa06544a183190ba620fc3d98b5107ba13e664180cc89db02e428a44e995f2) (ReplayFast.packedGroup 6 0x40c0a481c9013a1f2a060c0c121e2008ca0181ef075641ac1d883a9028a16d40138217009255bc2b28e550736236a060c02314b2008c2e580e503a6009c54b8a7501ce10148849167233629f40ab80c081cf2a246a282d50f6629ac3ff8eed109229f2072c0231469033631c8aa0818329ac52c83fb05ce16ec1b885430e2a07fc1a0857922ad008ea8c8023019a459c00b86390181037613c81d3021d0306a8c802301820336a798ca081870dec6a140c18046459c06080c319562fb461694b105ae32a2061d4230a3e05c41c480ef02760f4c22840c180460304a798c8e818303042dd80230186508c342851f02e203bc09d8149003a025c22881c906d615043c88a6107ee1e9441f953917a9030e2d28c9b17da370498340c180460624a798b448047030ca8c856907ea030c013802306da0304a8c8c111a863382061c3330a2617d2060c1892a322daa011c017004631da058c2db1a8a31ba047c543011d027e38a8b44811f0dc4047409381620efa048cbc905b62ea2026c14b06dd009e04980c105f2009c00b809f012211b400f804d260e20fc3d982d501862c3c5d040c385f2009c00b8091162e0be4007838f07be009c00f8017013e02442369307107e44d411a8bcc81830be4013801701222e1a04fc2f9004e005c048800f23c2007c289825081230be4013801f0a860242049c99b001d0246007899b012216942d1809316ed0246007899b05f2009c00f85bb0ba620fc3d9804d07fe0c640b0883d1286039c072809f0126003c0ca80c105aa2d4408480912afa4ebc4e2843881830ffc17c800f032a2cac084809103ca079c4a98438813f0be4013801f0a860be400793ed0126009c00f8513013e168c2d293230399027e17c800f071e009c02683ff02960c640ab866705f2009c00f804d07fe0c640ab800f07be4fb40498513032a027c9c185e31f16251a04fc3ff0632059453d809f113a142a049c2f9004e007c06085430125030617c800f133603048f08027009a007c28985a501ba0b5406d8b1c81270be4007899b01824784013804d07fe007c2dd8513032a250c2e9831901ca20f441f816521f61ecc04982d5167a0abc9d780c30199024e007899b23c2024c58e40c1801e173499e838f19fa0ecc379409f87fe0c640b28a2881270be4013801f009a0ffc2d2831902ca2fb2035c54304b1009e013800f22ce266c58b800f018203c40358093004e459c04f8b9d0b4a0fd421583751a86200c3fd93071765027e273800f0ab2027c04985a50182009c8b380ed173a10ac3ff8bcd280e113a076c06b013e024c01391670b4a003c4cd80ed05b62e6a076c42b0ffe1ecc87f82db1226205204fd167004e024c00791e1036a0c3c5c0951f16f6150c2dd809e8183009c8b38a468127009c007916724b62eaa035c107004f003c01380f1001e009c4cd809300d6050c06080ed039a0f341fc85bd084e43ec875815702fe15043fb8375168907365a180db16d103b61e683f9001e266c2de855902fe055c875846721f6109c305406b804e01ac00781b504390306007899b1656024e007802701e2024c0768143004e01ac1e785a507f2075417c800f032a08740608743082a084487d850b21d6150424e40c1801e028c060854102fe055c87587bf0f66351464c832319bd03062d285bd0ba6506441f80e30f660304ab94093801e009c07880ed02860f3c2d283f9004e01ac2de82f9001e0654051821d127e073415c809305c907361768c0e81db050c013800f094603b400781b50ab20f3c1fc80a302fe24fc0ab90eb0f7e43ec3d984151a8a0dd464c40ed804e003c2ac81430b7a266c1fc81b501da12820bfc0a3288903b61e790fb0ffa03b2049c87b110a43ec3c480928287003c013899b24b616f40a58391014603c40a1817f167a03741fe8559036a07345a7815703f61efc87f883b168d05fe007802724b6266c1c880a301e2050c035817f043a08bc6838c8501b632da117ccc301b6323210ec0f101460e443a383eb01c2466467e86df0dc61a8438f83b3051a08ba0bfc00f004e496c4cd8391014603c40a185bd029615640da81cd02ae05fc1af81fb21f610520bfc5bd191a0ff40fd87bf0f66351465e41438b7a003c0a58be7163e08c41fe8559036a07345fb815703f61efc62b8bee81bb2cf406d8b48819b07f40fd805b023e04d43d08779132a05944dc409383f6024687d874303aa07f410880cc80d70be400780271336496c2de814b0b9a0e440518091043a03c412783f92a6a024c03580dd126e15040e68157085243aa06ec5bd01ba1ff487d90eb0496055c2d28d170399037616d817e80d7211c035878b02ae0b6c0e6817f0a82168c17a409387f216f40ca80dd028643ac0ab81cd0a82174c423878b01260ae41ae40f187220bac12392932696540c00e80f10506225a127c48b0b7a08c412785d30a8207340ab82b705a221ec87d81fb07fa4c1c64342d190761dec65d42b7a60e330a127c83d107e01ac87d90ff049e1dec6458e411981093e6618165191908c65f380db17e1087692d91da8123003c01380a30722266c2de814b0ab206d415b81cd02ae02441fc953521d643ec3fe814305b6109c0bfcb730856329a0a1d0fb0ffa54d4076c42701272ca42158bea8123003c013925b133606d42ac85bd0296122c048809307b6)) (q (ReplayFast.packedGroup 6 0x45a4aae84548287001c0818107014a146c33a85cd094e132422a4139872204e43994107820e2d6a09dc0230b3104d627782c0821f150c00f4103800e45c408140e78be6080404a40c38a960c7203dc40725cd01e60c2822680e30fe4073405984aa307a012c2f900b1007e17c801e8047032c29b40178abe005a003c02514b2001c9f6802300f202942b2807080f30094003802327da030c03d807909b2300203cc02718122f6c5bf8bfb0b7a01e2061c007004a4f4460584dd183501ee2d285a116450096012807b021e2a846838a96804b01ec00380c3004a095a087c00700f64fb451a40258ece009203dc0c30aca001c9f68023014a01c628d811d00f60e24038410396ea13745b140c382062a4406181350206009c08785bd0b4a29d42a68785225d043e081813b021e2a8209dc10304ad04d6081800727da28b4081800727da1364517410fa7a2001a081c0c30b7a001c08785a50726028ca0281032a25043e00393ed16b6001c9f6810789b22d8a081c0bf01c64ebc3d887b321f620fc0fc85d302ae3dfa061c0c3000e040c05285650a3604741c9807a8207008c5d8802301ab13645dd40cf89ba2eea049c17903a101ee052817913cd01c6052851b023a02cc06f8045009207248f28192802716f416e85d2800f001c0098bf8800f001c0098a88800f004c00380270b9a01c40a290f12452033c049810301aa01ec19241038d5e1ddc02d90508127150c2a68cb7012632b2038c007028a48a4067807101ab024c06a4071804e008c009800721e2040ca958145245201c42e9883f21fe20ec5d4822f015e0cf4045838b03ed040ea958ba118c232f42de8686820318a4387407b814a05140f792290aca0ea41d681c902ea19d422a84ab1a9a517ca00916480e316ec2de8ba280b71a5422440138206004c03d805b020e043c54c810100e2226c5264101879616841fc85bd06da212c080410f879602462d08090820f016c087410380b6302a080c3f90b7a0db442484670ffa055c87d81fd01c651d4038401380f6016c00380270026040c09a85a1004e06442de813b10061fec2e984d90a820404083413b846e04d6013819107f216f45f1842721f6051491490eb02ae04ec5ee80db0a862f5c3fb80af06d60cf404581f682072f6c6af8c08820302940a2836f03920dac0814093828a36a409d9229088203243f0407b8126016e0a185bd026a168402d8101004e29d41e6823707f21ff487d90eb02ae0a4c03d41438202030a09dc1450ab2139c0f79229039607241d580c9011606fa09ac05b000e008c0138013177616f4080905f1b52488c09a8d5f14dd04d61e68c7106f65264233410180b6001c0a285591b5248a402480c901aa1f8429d40ed8b76050a048c54307f203b202dc02701222a64061805b152e16849834091826a008c00390f103de0ea41d680910522009c40f83f9028a04040a5883b027622142a086d482970fe487883cd1902050e2a18918820343c46758d5f18e5024608085cd0ee21abc82880910d2a2eea09dc83b0d2a21ec6df90fb06d6114a09ac2d5188e047e07f951282030b54a008b9080b7211c3c583f9272a29d2009d0f1000f001c544805b0b4a001c00940e787fe30ea072c565039d016e5a88007800e038c02d80e501ce16f41fc81fd0f7e1ecc98880e70b7a001c07183f903fa43ec3fe80e5004e4e5452540e78046291c072c00701ca16f407183f903fa43ec3fe80ff01ce4e5408740e787f20b549ca825481cb024c011805b000e03fc07286c7272a0d643ff40e5804e2de416a8254815f05ac09d405b800e038c01380af00b616f41fc81fd21f61ff407283cd28c60dec51340af800e016c2de80e307f207f487d87fd004e03fc05780e5a72a2c6a057c2d51669001e0038a89000e2964073800701ca02bc0138a7507f22a5cab7955f1a86399422d40e7800e095a072c023000e291a061c023148d02be0038a3480f721cc48c4079a7e615343c24007800e2d442d280138046505403c8cbf0f6620fc2e984d90a8232d422580e6800f001c01186c700261594225829100f6040405782d5004e2f940728c10815f2f5412a80230d8e030a03dc5e91885004e00380230d8e004c2de8101015e0b54087807b1801043e0138be48203177459a4013800e008c0804007800e146c19d86c30846134400984b30cba37d2083cd5f17fd040e0ab846681cb150c07240af8b7a008c3638255187e01ee1bd807a800f001c05785bd02062d345fa8cbb0b4a35143d9883f0ba615040834109893e0c4497c410789b232c422585431981040e00384dd197d039e2a18cc48163162c2cb82c8815f008c5d58007800e02bc2a1854119e215342258cda815f001c16d85410a86153405784dd17f502be22584dd1805024e0118b8680b7008c58b4007800e16942d08b62800f016c1fc85bd0ba620fc42387b30f16001c0499395004e02c45f040938126039a003c05b0b7a174c423878b107e1ecc1fc83192832065416d9395000d016e011805b05ee2e0a02dc02305b613745bf40318ab2112a003c05b004e0f1449c90ed2ae600c408f8135015e001a076c5bd1231039e01383c481cb0dec3c840c18f660302049c3f90b7a0f2c18c821b02ae0db404940c1911e1eba049c0930a9e068465440238182008c54c809d8ab2139c0b9814f2842) (q (ReplayFast.packedGroup 6 0x46dc5e340eb812e0352073c00727022dc2070c007270231ea06dd4052a2602fc071880d24e2394206ac0950239033600393a7009503060038cd6811f1824010406b8b4e294a016c0071949009e0038c16804b001c63d4021800e2a6a00fc0072909005e0038cc8802b1a443478bee8027001c626400f9506001e00a9167000e003c00b8027058e001c013800f002a496c2e68017003e09f41f382f9245a01aa003c02d14ea00940038543003d001e01680e70026001c01080db0b4a00545868cab0442535c0ab8b211799008606680078042001c04780e11541023e010801f14c2211c3c58639199e21246554021803e00845a2808f16ed004e07380c100260352070c0150ca60f843968a608027004c06dd48b1441004e00a83d50b4a2c3449e81311532004ca7e8bcc81ab0304066c02101c1030606a80db019a288454480eb127a0302066c0e7019a007a073c0e7004b10bc01240eb9442066c52340e781b6005400385a5003e298441f87b30f5e02fc35c825681c310bc55840db804228d206ac0151a6a001a010c42f004101c613e84070e9206ec03840b98d8601c613e84070e92451c12981a703c20aaa035c01514ea291c31f80db14f9007e00380170ca500562178025005a001c3298015003e442417d4021804200960168a20803f00b45238239000e194c00f802504aa18e45344025804a007c1ff80070ca60654550806b1469009600f802500e2095431c8c52804b01c40128007004e007c06680e0804b02e49f68025003e10bc06a40b9803e08e41f68aa11512039c4ec80db0df64e0c53e401f94d6007c0038238803f007c12b8653295e55dc1ff8a35151203ac53a4071802a2a6200fc01f0472001c9f6865300e209546218c3b0b4202e200fc2570472001c9f686532aee2a5c5448a750b42007a073c63914e903860708a12804345c400340158042005400340d581aa284a035c6390b4601aa070ca3914e6168c18940d58c72287a067c65106c90306a138a98814b1c5464740918d860cec07f8f72805b005c0168017001e10bc5708091002e10bc31c8b0c805b008401640918122005c1424091802e024421787f88123005c010842f160603040488767014a005c010842f03ea06348ff871f02be3f82060c2a70123005c2178aef002e10bc05280211606003c57083cb01222bf205cc3cb01d9029600b842f014a2af200fc3cb003d029600b8021085e53cc0d5408b8396073c045814880ff30ec1fd8c8e80f3046c08e80ef01ea034415985b8802f01e40b780168063006c09c401f87ee03b200bc079000e005c12a803100fe007c63b8023014a039a03fc3ff020616942a1894301c6146a00bc00700fe01e400b802301ce003409a81f319c102960068134802f040c1ea8007002e4fa403c80a50b4a144c2a1803100260b7c09683ff0aca4eb418c4031802e01fc45280cf1795005e03f80790b9a1dd400b80b904aa030400f80d50062318a06ac2d918fd0306038810303ea16940ca9307107e211c3d9878b0182043c0708c668173005c038807901aa02e40188cc48173040c03c80a50171035600b8071020601fc075871c802f035412a8007002e01fc1dc40eb87aa1694076407f80f2029408185a5000e01fc2de80eb295e047408d80bf01c6047c12a83ff03fa250c3df85430f66007c4068c80823f1ebc3d887bb21f6221c0fe912f07fe314a087c5a50a86096466740eb80f201fc075810f00e20294081811f003e532463b411f8b4a001c0ca854304b2126c640410f81d601fc038810300f2029405c8ccf006218e466240eb80f2001c35285b301d6183c383832d043e4d3a05cc37b129d01fe03c8007014a040c087807f023a02fc08f801701722e4a08fc5a50f5e1ecc3dd883f110e4c1c8978cf31a922f3203fc10f0206001c06a801704aa2eac5c9801f0a862f342dd807e821f001ca57800700f2029406a801709da2e4a06ac00700f205a45d5800702d2040c1ea85a50d8e03b40188bc080ff0fdc106407980fe01e2060c1030b4a001c0a5957321da095416c80bf025a151463f407f823e0304003810303a603541f093e9295e4f6c0878bb1187e275c66e8c930b7a0ffc1ee80db003e3354273855918d6334c37e912f06e20b9c1d18f5f110222143fa90fb2a2204bc09987e90f1209dc13d81fd02c601fc3bc830b101a195c16188091b063fe2087c8a501ab030408185a5032a04dc06a8cb5176233743638d5f04b2043c63541378182040c00380d5196a2ec43638143026e31aa0a1c5bd079e16941bd80ed2a4633542d980e304ba183a06ac169000d030608f800702d20304a57814304aa040c2d281950a9a03541ff825909b233aa0a1c1030b4a15340a185bd0ba620fc3d990ff0f5e44bc05f874b18a50306060814f000e05a408185a5032a15340b085bd00e2250c12c85d301c6333c41f83cf0f6615d40f34161972605842dd801e829f030400386a502d2040c2d2854d029e16f403889430ba6038c41f87b302ca466463341658aea55ca0a7c14f000d03060038169020616942a680d50b7a01c42e98943107e038c060416197562f345c986c70419053e09b8b9282971b1c9ca4143800e4fa40b48023179a2e7404780a306520e4c1018bc08207001c08181078146547205cc0b91a41040e0038103020e029433a81430432) (ReplayFast.packedGroup 6 0x65c79041499aee05220cbc1971f45072685584b91ec906ae2b09182830b02140ac8bb2819718bc23f40bd84fe032c05e84b51111058e5a6816316cd05e61e78ee882c7058c0da938100e1058e54f81850356012c0b1896d02f106ae0c28a9f16ea4e740d593f7025a12f45e541ab979608147744185953e53cc54f818519522dd40ae8373032a152c38a83f1153e50cc289871f081e35a49048c7f072a18f49d88fdb1f221faca24886b216606ac39f4185881e1dbc8dc81950a26103c050804b012e1ddc6b4819902f231fc65483950dfa06120e2c04b02f1061638a90bf0dde42f2057c0af023e0b640c2416182c20b640bf40af85ae0b6c05741bf818253cc649923b0bea33520dec5e10c0e176a09ac133009604d2049c111012506ee591869116c1068e1d08b7f0d222ee205dc0bb176d05de59382ff16bd05b60ad815d173505266d28d09032e371a083d35f0e9d03b68088f2103463e8a074c0eb004203c407440eb812e04e2074c37b0049025e1bf80168117012c3bb40798c4a18ac376404d818e0b64050403181d2022c0838079014605240268e0d157e0bf4328867701da046c1948031027501360a4804c81170524011808b0292008c0bb87e1012e080a074c02301d206ec0bb87e102da03aa0ddc02301d2052404540e98292103c1f08417076a4fa400f871f0096107c3b686cb0376028c08d80f901aa00c407441bb85120b8c3f1882702e2118c32b90af08fa11ec2328f31216e4c5485941498726041c0a4839100f1040e36c86d30db6438a05cc0b90d1e040a0dcc7710dd905260a48177037205b406a41498146008c2ac81c90376117c0a441bb8ab2216a0dbc85707560aaa045c5590115001e0038ee28097001c02541b5800e090a0d5c007066d069e00394e08343001ca7c419b800e304a0c9c007297906460039354830f001c5644185800e2f420bfc007189505e60038cf482eb001c6724173800e2dba0b8c00709c905be0038c2a82d7001c62c4169800e328a0b2c0071749058e0038bc282c3001c663415f800e32e20a7c00717bd052e0038c6c828b001c6324143800e31e209cc007160d04de0038b04826b001c52a4133800e3052097c0071809047e0038bf2821b001c5a5410b800e2d72082c007166d040e0038c40818f001c59840b9800e3122057c007186902860038b6c8137001c5e24071800e33da037c00719cd00ee0038cf88053500c0a280af0ac603240ba82d30391003e491810d0076118c00794d91066047c1f683e104fa449c037802904d6099405382ad25b618ac03886db1462290c54e8a7115262a142d48a5280e33fb47a9861b203900a6037824729b2003c419811f07c202e415182670ede412c7948f5b200e41443068029013501be01d824700de08ac050826c80df091c00794d91066047c1d5921900760fb41f0827d224e248c0388103055a1dbc134806f000e090c9198295202d01c6203824707560d8490c83ed07c209f4893827304de02a405382a3045a48cc912876f202e412c82d90511f561b5c1828a708077003c41994d9023e00ec49194d90992091c13e810b11e6085494980ab00e209c4151918308e611a4545403b92465364264800f1066047c1f0824704560ab496d86210ede00ea05cc12f055901c6a6c864b10ea19da037d293042900ee825903508de3fdc8258f5b038a401a007c9230166003c0eb83ed0172101c00783ed04fa075c3a4884d22e2248c05994d9048e0ccc03886e50ede031c162806f03160bc4264829b078e00ec3158ed31d6e39dc2328510818f091c2038105000e003c37280d300e22a648b882430042031c5448a7511f2291a06bc76f26d21db2038c00f109a248c059873d00e204cc12680d68267003c20383ed04fa075c3a494d9045a0a6a038c00f07da101c13e81d70e925364081803b0535003e49180ff000e248ca6c807107c20f9c150824701b209c41368833001e0e2c121836b0cbe02fc0998aa1101a1eec44381350a32522c5374135a91631fa099ca33000e289c12183b1075e131437e8133026a2d7c5b685a7246e294c4408b130f0e17142d687410b3a152c2738a98826b1a3c5174133800e47dc024824301b20f243a888810f0e1d042a085530a962a648f2876f0bc22d52007c00f0ede46e206cc0b3022252fa038c9230166536413e8407026601c4155803b008e06ec06c945d00bd01c634486a300a201c2099d4d91246091c13e80ff01663504a6891f7297e0d14115812fa5b61884138411f84fa539c898410f8dd61ba425881868207188496d40fb800e2cdc7e88c7881eb0ea484240ef80da1182076c3e70722530c18a82bb0cd60bbc0f040e9800e32941b88c7a81c3001c2ab40ad800e2f1a041cd4f00f7130c29340798056005a029c64b00f500ae003807900564e040258c7516ca33b41bd912f10f6221c3f5878b236e0b545de8c450d0a346c64e801f29fd00ae0039381009601e4144877101c207d4012837b01ce0ad43428d1b01f610dc051801f0e3e3e54089858b0b023d2485f8053037a06dc8708fb10a8e00ac041878d0f3a03a4056828e81cf001c2cd40e1800e012c0128b71000e538489d8cf8819b001c5b84079800e033403c938119f101e607080e70b564e040768007182e028ca8b8079003e150414f40ed800e0dec89788870f16)))) (q (q (ReplayFast.packedGroup 6 0x31fc2d48152800b04ec025804f06a23f3c06585c327be008c9ce93a1018e1d1c8d493eb023a150403e80d90eb201540968011024a048c0e0859d098e06d42628059000a0dac0d987ab0f6609ac060816f0219030636d8342800b047414480c11e9a402480590130da60012060d1a9038206d40608d8701ed03068d481c1014e361c01486db09220d0c430836480b3012c2e1804f1f9e1d1c063813b00aa04942ce84c5098e04748d493eb01b21d6406593a104c615840a0802904be096c060805920fe0c0c0b58c7e821b33a40b185a91b9207945d38cc1072e338a02ac04b27d603643ac86a7018e032c2e193a10e8e015206cc04b009e047406593a1055a0316134809588e633a404a86db2085025636b810c809f012c2e186b30096031c04a91a901f210d408883ef009e11fc0658747003213d42634019803200a204ac11b014603640da811b012a012c06383ef009e457c06593df273a4e84053802902e6056c08680c482e7012c9d080c7066a02c20adc65f018a1b5c0ad847b1f39056e63f81312476058a086d01d0db212dc67440d980960fbc027870b08fd025602580c707de013ca04847e809f012c9ce86890d4e0144027810d012a056c06c804b274220e405887470096170c06391a9107213f401480cb02e61304332901d08ca40aa0b9c02902d719941a1415b8096043434480510196031c3a388390052046c09d8125098e006600c815a821b012c06392350e8e031c02593a10b86032c353875900a902c684581d90ced015634480510a1e04242c9813b00a9013e02580c7246a043409d804f00964e8435380cb018e1d1c3ac850f0b2602c2086c04f0196031c04a8759021313ac2874095a7d6012a02ac2c90211013e3a3804b018e4e8435382a50d12013c0da8173025a33a405f93df273a46a402a854102c616a40f187b50f5a043403e8d73036605ac046809482d7324407b410d825a01442e1811b027604942ce84c7095a05ac00c86b30051013e02791a9038607040864055a9e601548d541738196012c0b7c8d10eb217020b5c5a90b1e078a058c0b10211032e1f7804b10724c04065844482cf00240068d630315056e78c84712031016602c846508de43420aac1c9096e3d8a0a3c4a508d200a2085c5250ade148a06dc50f093234a2060d00b08de403a047c18908ed00ae2b181b48053030491d8cd500562bd40148b5b011e32d40bc8bb1037e2a42047c02916b633540158af50a9603040478c6b02620f541be80db1762056c67183171a5e0e7c3d58cdd0fce364432d40db80562bd40478c6b06fa00a45ad813119aa152c0608d2d2a0a042c66e408fa6a6051a015c02b018200a45ad8147083633749f48c011a0e334a015ca91011e337465a8029028e4784015408f996a030466a802916b6051c9bd8bb107f2036c5484029828e00a43728cb4805333540148cdd018205544b68bb103322a42014ccd501820fc422c8bb10052023c57a4029805203020aac02915e9023ea1c84bc805300a4047414ba20211120a3c71f005e335438a8c92828b053ca458186817302e40bf411f80620082085c1571a5d019e2d881ed21de4adc033820881c30f441ed811e817b025c01d405d80ba201405e404d809a0382082d4dd047903de1be8c7e8037006c975827d0806041200dc63b00360a0c08540ed86c647fa00dc5ad26fe03dc9b480ed0036042e07f842281db48ec07a80f70806529c085876b1a2604149b2818d036a1abc0a280ed11460df418f41459b4e029c04c805f003a0b2c08c80b71a9e475208bc6d9209d043613a93bb04d903de96f85ad008a03dc0f880df0036344c9bf815481ef100c07b82490595042e201841d075a107c082c0ff0a6649ca042c185010a325207dc5f1126103d62018387082e0eb447940c78b5e012a05ec643258502861c68326813b16b48c84059a1b611ec862404d809a027404b8021114a005c0508059026e050c2108173060e05d202cc021084201640508021114a005c026809d029606d455a810a81430084452801701fa29040c940598042229400b83d101fa29040268097013a169c0da819308420284082816b06e6494c02c86350c661ffc0a780bf0d1203ec011811701ea010410540a1813a06d401088a5002e03f45208193060e1084066409780960082026c021017a02740da8021114a025c01080fd1482229400b8193069a013402580c7014207140cd8632818f008407e81190042031c1a680fd0096004c20594010d8650b41dd83ad2a92558428340c78042229400b82d5004d01661e68366809b01344529167015d01368b381cd114a031c026810d002e00ac02c81b4821b01340e680c71d7222948b38031036a01640af8145021a14641eb8131110a1e240f48d1d017e03f401181ac809b013405ec02301fa22cc68e83b502fa060c0b39291069d013645281cd22ce031c00b86cb017a02fc026816f133902f63658d1d009602f411483e7055a0c0415440bd87ce012c09080bd0012051c6b140bd8c7a02f408980690039031e06380d301fa008c68e81ad822602640b340c79ae21604069869d29e603f40d640598d96031c02c816f85b202e2063c2d9018d01662d583d10eaa2a3c02c8887025a1e2c16c84bf02de073e1c18d1480b32a3c09882d900b10736025803a83970f9c19741979f7e) (ReplayFast.packedGroup 6 0x25c02f88e50d561a049fa80b880bf009404b805f299a007a02fc27d11e60082018c021010e09b4044803b0062037415282a30456044c00f805f05e2235206ec025012e502ca36868101731ee400f40318076021c33e8025012e1dcc01080b9002602f401880ea817b42ec15f909e817300ec08740ad804a025c01086a905021802043c021004a00ec045802500e21b64828406f804a008404581868077009404b930e805b009404b80b8804b037400f80bd005a00ec066802510f6220487d87ad27da04e402680ad00420594071811b00fa3eec0a8402580de169c0108807010e3594012403b81ba007c05e803b017e20343dd8887225e443401286fb01c2061201dc0dd017a007c0728013007606140ef811f027210ec06c40e58042100c36180ff22d6061201dc0dd03be007c05e838d004a03640da811f007503861c688650d1205d206ec0e126a6038401080f50026039407380cd004a00ee0268191012e00ec01380dd00dd039e37280e181c2005a072c0e1002e4d4c08f8097033203340d181b5012e00940988f5f0075038601080e10062039c07080bd081e025c010801f0ee2009c03780e90d2a03c41c590b9034617fc08090bc81c3103c05e83d103260384443878b01d61042070c0bd012e038403785a7034648da070c01f017a025c01081c31aca021e013883b00dd007e00f81b5017a021c03880e501c201bc09e802681cb007c0da80bd009a01bc2d380ad017a007c00b83d101d6025c07284110ffe200487f87ad0eaa48dc34486fb037219d401681a302b200a488b8e3c810f01bc00b80eb01ca02f41e8912b1bb1007e0108031003e01c400b82db004d007e00f85c7012e1dc40108031010e043e00b80e781ce009a043c021012e1b0c08793cc803f025c3b8801f0e3e066c36581950042028c7a4808702f204ec0ad90d721ce43740b8d0a50012419a043c17125e2021a0cdc01f0042025c38f80310d5e066c82740e581ca01360e2804c8093026402441a78d861ee2005c00b001200f43084193834e07140c941a1809e2a7a067c19f019e19da0cfc00322890126024811c82eb0e340df414d87ea05320b2c3fd1c9905460ac80292a1904f641d802d110e1e2c9298016820b0a6478240e58342069c0b240a981520392065c5ad0ac2140427984ff2a9901860a8802080970ca485240338dfa0d2a001c6250c42188c33886730bda018c025807119d22a7c0018105096e05e40a08e17205a00cc1358f3d1e8e175c08d8329019500ce0388a9f096e0504816803311a24c52019ce1702f204140318f3d1e8e10c42eb80830235000e33986250066000c135813c800719cc31280330006098c09e4003809619c467486270c42189401980030c4a18842394003a03e3fe454f826d022240647f38f710c920af40cf8003034900ce02586710ce62a7c03880630c4e1894310862302ea028c04c808d04d6098c0da82330052408c98a901b248614ac01990ab216242648388fd90bae0a5c030846b104642b20bac67100962a7c08d86730ce2188c312804b00e22344240413d9e32056c80c411782f23c82025c673009e01bc08b8175009619cc02786250c421b640e98c0b027a06d4051811b011e1324240855d03761b4c7a1413d809e197c014889905b63184194813d05ae2d1c61889b125bd074e36c804b0ce6013c31386250c42188c1448fef209a10f480f41178ce6013c3128623022e2344037411783a619cc02786210bda17c438d811716c61b9414341d382ea012c31286210ce219cc2f685f10e36074c05183930862353c0e841d3809e06d408b8287291612a20bac673009e2a5a025c673009e188c0ba804b0042196c54a404b8ce6013c0258673009e05d4311865b19d505d6339804f03a60084025c04b02e9074e339804f152e1884339804f0c4619c436c81d3199e001423f8bef07520eb416b8c3101fe0a2c16541d385b6302c002823a83a31b64047c08f0282056c79b408fa18605e479d406b865207c4662806b19e216c46b882db182101ae0ef91b90eca2dac6b4808f19e631dc0358ce0811f07440478b8b0b861acc04841d1867e023c16a8b8083933e8409d8f0a827b16c409e41bb82f205bc865419d833a33c20bbcf3102b642ca0aac1c90976055202dc17716561a4c0dd4015999e00545fa869100b633a20e6c48d0a02052c23041c7838e40740a0902a838f05cc0a99018838703340e181850075070e0e181c5a9e600820e1c03b019a069c0378021006203ac6f984bb0c6505ae086816b0e7d034e06987d0837f26c421d41b380e6032a0d6d00b02b63c5a0d1c0250dfa00ea0cec7151951066619f802083171984389873e8313404c791819d1f81061e0759016830b009c683806e82fb09043eb881902f9060e021814a82e3118c0b8408788c6021a0bec463089900a62a9802882f311f4014417388f600a20b7c487005105ae2a3802882b711c4014415388de00a20a0c465005104ee2448028825b1214014410d8cca00a2050c3df014101fe9a8807e820b11e401440f782620ff40ac80f70ad60a7207bc37d020a07ac394849481b30334a4580248177068c05d40d19d460e52065c64f018f01ec230408186fe0202060c099011a007202cc1c7036a12444514005800a0344301404f89b600a2002c04f000a046202acce902c6)) (q (ReplayFast.packedGroup 6 0x4407980f9014e014c03184c3005a131c0ed83b7085a007402a80971a9e0ddc05a4055829206d2016c05300c6165c03b805300c6165c04181b301f203cc00e802d008e02d2016c04900a20252008c4f70a02003407e80f301f2029c029805100c600b401f83b70222070400e8011098e0254022c1b5033e09ac001853f019e32440228473010a1b647ef81411fb901166748c7f06fa0552016c0f301f20474022801d027e037a006c0f301f2014c0288063086a003400e802d00aa015c09284c70136014428080a7024a051c0cf853f003e19440918c9100b2099c51f8369028e067c01781d1033901660da8147003e17b40cf80510312033c02c86cd011d016663f819d06fa05da02bc05101f20154006802d01e6007421a80a700a6018c02b80e100ee13340a38593265204ac1148267076644e402c407789d6131a02bc4eb036e423202ac111055a0384062400d801a123a016c0f9086a03f4079805300a2018c008801d0252131c02b805520ce01d4016873280eb450c287405582ae0cfc2a080510206051c07080e309fe4dcc04d818d036a142402a405782220ab413480e1038d0146075804181d200840114035881205ec36240238dc6008c0e380e90076008c0da868900a20224371807500f6029c02980630a020384980862b090603d427f84f3031e167433f86b103960204a6783530359008e01d868900a201ec074805300c614b403b8023260213cc00684c72295008e074805300f601dc04486cf28a600ec29680570cba2164922868900a21b7c03a8063006a02440118167018e007409081290212131c08080f1039e0dac03f8041035e311a020c02f013e0294319830c806b03a4029807b00ee02243679453007614b402b865d0dc601d405380350081015e3e9813f06ad010602b80d105e500d6367865d28a61a2402881570a82018c076840902f6440c10b84c709ee06d454b94cf00fa010401a81cf06d628d40d885a903d61eac7e88a7281db14b4367865d28a601dc9228321022a48548d881290a1e3a8c080407b81d200ac074802100f503568078173201101ee03180e900a603ac37180890dbe043c03d868900a21b2c0e38d4f0122031c077863728a60a2401180d5098e06bc16f8333254a08fc7ff81731ff1035627580c0818f1a24028811b01f2131c06384eb01aa514a03dc10f0d1203ac02886df01121b8c03a80e9014e014c03181c7023e01ec0108a991a9e06bc167812e80f7018c074805301d61b8c3448051021e071c03d80eb0dc6043c07481c700e6018c02980a70d12014408f80891532131c230853109ea514c01791a5032a03b4089901c81db05cc0bc8f1f1f7a4a9c0d380ec823f071c8cd811f08120c22097ca3714be25b4534411fa5361174063410f8d1203ac02880890dc601d407480a700a6018c28080e10c564b5424180f52452026c01084ff09e606d454c859d0cfe1ac40e483090396020451a88a30262043c51c8a6d12da29ca075c0eb01ea005a087d21f233503ae087801701d6071a087c10f0066005a089c7272045043e0878016818f01cc063410f81d2014c344806300a2044c087811a822703e4063410f804203ba07bc04d004d03d6024930081e30f9c95d9247003903ae3718033003d03a6045802681cf0ab4239898f181500ee049803a800f0734003406b80d6001a065c0cb000d03960c18006805700ac00340e38296001a04ec09d000d019e03380068037006c00340e18356001a06ec1bd000d0366158800681a7124c00340cda372001a05ed3c9000d02e69ec8006815f487400340ada476001a054c6b3000d029e2ea80068137158c00340978aba001a049c5c3000d022e2d6800681131d9400340878b8a001a03ac76b000d01c63b4800680df177c003405f8bb2001a029c5d7000d01362d7800680773604003403390d200143cf40318092051a016c38d0edd00a62b08006804f46a40034025a46a001a010c555000d005e0d08a9680270b841664007800e009403880970eda104a003c013000e098401d4013800e098403780070ca20094009801f048e005a00fc0030ced005e0098021002e0e247dd85f30aca024a00bc02500e2047c0574013800e098c0128651000619dc0108261002649cc8bc401380ea02a2003c0070042029c051826b0006009404b86770c961db400f8017002602f420f80ea803f009404b876d083e007a00bc007004a0084001826b014e19dc0cf8052800f197c0128021012e00c40138007002600b41f1826701a6005c01280710052169c16b812e80530e4c0da838d06d600cc0148223004100ce012807100660b5c0a7402d800e00c4013802d071a033402680d9023e06d2016c0cd0026017c016404d809a025c04d8387071a0e4c0b4814301ee04da02fc02505ae01c2016c09702660e341c98144802f00940388097026a0b5c0bf4007804e009403880af004e0094038809702c200c4013836b005a1a2402f80cd002e0134003863280bf188413380ac805b022402f802500e2414416c802c80bf00940388e7d02bd009e018802100be099c0138a3f2789009e0128071012e009c09a808705b6333a044c02501160082043c04d012e009c04d80310042344c07a8393028605a409b80f7019a021c3d44027804e017c01280710d224144043c025012e1db202fc621004a) (q (ReplayFast.packedGroup 6 0xf0c3f5886b0db61cfa001c001000a1c5400381b50a960fd41bf8a9f152e000c2b885770af615f425780c3105620c441490ff0fe621ac6ec814d0786103439f818b05d2198c6418206800700040028a9f000e06d400487150a960fd41bf80030da20e9a004c001000a2a7c00381b502ba1c542a583f506fe2a5c346868b0dae1cfc43587eb10520f0c0c0810b04260ba432483791af5000e00381b502ba1c541ad8001000a2a7c00381b502ba1c542a583f506fe00241e187f10fd620bc435810b000605aa004c001000a083c00381b502ba1c542a5837f153e2a5c1d282e905ce0024085882b105243fc33d886b1bb2103439f818b0cc6081a004c001000a2a5c54f8003009d001e04980050136103c06e40058126000400280af00420c22002c093000a00ec06c8007015e00040da8a89148e25b40108a98800b024c00080070076022c0378009068e2964054803f152e1a54002400981260004a13803b036a0364544837f0812001c51a948b015229d4005838300b6402a003c001017a2a82002c05100550006039800080071924032817c800303a40038003019a0264046805300c6003406081db006201dc056804b007a03bc00080050012108a006c003019a018c0748053000e024c0ee80f3096600c42694003801a001c08d84c901d2000c045802500a20112006c007015a012a004d14d07e203249e540078012004400f8033003a001c268800d04d204440734011800e071a004c007038e001c06686e3001201fc08e4009819a0024006c007003100260888ac2800f002400380e90a020124071800d0889002600480e90a02016402480f501c6111408185ed0bde011c36491671b4e118400a4007a30601640038275001203a428080490006038c066876f070e0672003c00901d2140402c80930076033402180e5000e02340298445033a13cc0d48063006a167400a80470036034c9eb850928f20152004c009008603a402c850101ca13fc003844501f600bc01690310e4e40aa004d18300b2024c074800900a601040318049023a046c373844509e61314008859c801303a427f80590072002200ac015002e071c024809b019a06d4280930100ae1b640b18023006e31fc0988fa102a63e7a01bc50109fe0e0c24b876e80470634036805c802b005c0e38049013606d4280833f1ad2019c9fb930100ae005405d88f9063d003607d802e801701ec54c808b00160104012400b888e008c006807b0016071c01d859500fd002e011800d00f602e401d800b2afe0202011c447001a355c01d807b0086111407d802f0a3a02ac034805c801b01ac0458025001a189418d918300f6008c01b82ad14b10036223804c8013460c13882750dd601e400683bd0d86002440d835510bd01ee223807b005a013203dc059005a01ae0ad81411e3100de015815b052e0412016c07d1aae03a403e8153005a00dc035807b023101ae07484ff04be1bb437386b502320c6c07d802f00d61cac807403782a603a403e8501088e1b2c2419183048a3ffc7ba80571f420af401b81a480fb111c041807d038d020e223802d09a102062238ac3038d00b62238111019a00b40e386e300ff09a4073402d819a018c074802d076e022c279859d0082355c26286e680d7414c3709046806b021c01a406780d62a6201fc067007e256cabf929a80fb1b84066407b80524b5203ac029004d01ce04980a8809b01340ad813b205501b60b68c9f02b22efa01ac409006a466a02ecfb902a63ef202dc2eb1a9e115c97e404d9e3e054c78d40478bde17b400d86c8808b1b9c000403da62e00f402886e6807b4c5498b86ea806301b42359316805700ac0ad8f20805740b408b802b00623b9c7538625067100c680f8093006200ac70b803d013a385c0b8808b0b3a05bc27990de807b460c018802b098613040568d4f02e205bc86f84ff0a02424c7c990e3215243947d689d5220e0892018c02b1e6e3d043128445011600248528021004d00ae09d8f37005604b479e402b806214b42808197005500c66a78f2f1a56385c8c185011e563c3404584ff09e6024c2638f450b3a3c2411284c10f8a01747a1400780da010c003402d814e033200ec64b003d00460eb83af078208cc1559128801b01e42224003800a013408e811b0166000c28084f70a06051c03980da8007008408e811b016600149fb80df0062011c6a780b48003003408d811909a201b401e80070002000c058400795be001a000c00d0236029c2698119016e00f4028801101be000405181b48003046c268828902064b7400e8a3f22d61dbc207850922ca0084122819d209e0b8c3ef91810f9e309400090d3214621fc86a401d84ca08a463f837d01a9004600684d1023601b405384d3023202dc01e801d027e035a006c0f301fe03f40068011005a026c02281c70092015406b80de80ab06d402a811c808b011402cc04920cd011600880d7003e194407980ff001a00b405384cd0b2603f40298051008a016c02c80bf0222037c0e88075008e33a4136836b071a00541a48df280b311cc36c8ce8808b0044079802d014e13342c9809b01fa0144047811104d20304022812700a6143c8a180a10edd015691480510206071c072805500af410c0a9902c80ab038467480bb00b616a44c78c0d17a630646dc896d063e00541c680ca805b) (ReplayFast.packedGroup 3 0x28001152e000c06680711542169c54f868f007606d4045800b14ea1bf41be80070012041a005c00500022a7c00180cd00e22a8454b8061146a1a3c1c68d1314d60b5c0df8a58800700040018a88801301d408640078a82009a001c0050002001c54f800305b60b6452c8a7d001e29aa003c001000a2a7c074802900060b6c16c8a5907de00040028a7d14d609f4123840729b2004c32b801d038d000e00080031532008407b800501260004207800315321dbc045802100bd000e0028001153e0b640008005000e06d438a854b07ea0dfc54f80030732)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35982 : (runProg 6 (evenMask 217) (s35982,get4 s35982 0) p35982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h40 h60 h63 h64 h80 h84 h88 h102 h103 h104 h106 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35982 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R (R Z7418 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z767,(R (R Z4708 u63 63) u127 127),Z767,Z767⟩,⟨(R u93 Z1580 93),(R (R Z5472 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3876,Z7526,(R Z163 u8 8)⟩,⟨(R u93 Z1077 93),(R (R Z4850 u8 8) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,(R (R Z5652 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u113 Z2714 113),Z6506,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z340,Z4152,Z340,Z340⟩,⟨Z1321,Z5045,Z1321,Z1321⟩,⟨(R u106 Z2177 106),Z5958,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u106 Z2978 106),(R Z6708 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z555,Z4426,Z555,Z555⟩,⟨Z1440,Z5216,Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z6128,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3323,Z7084,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R (R Z7449 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z905 u20 20),(R (R (R Z4750 u8 8) u63 63) u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5520 u63 63) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4006 u8 8),Z7590,(R u84 Z183 84)⟩,⟨Z1138,(R (R (R Z4903 u8 8) u63 63) u127 127),Z1138,Z1138⟩,⟨(R Z1865 u104 104),(R (R Z5697 u63 63) u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2771,Z6544,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z434 65),Z4214,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,Z5092,Z1349,Z1349⟩,⟨Z2212,Z6002,Z2212,Z2212⟩,⟨(R Z3049 u124 124),(R (R Z6788 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z575,(R Z4478 u102 102),Z575,Z575⟩,⟨(R u29 Z1475 29),(R Z5259 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),Z6172,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3412,(R (R Z7196 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨(R Z959 u20 20),(R (R Z4775 u8 8) u102 102),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u106 Z1753 106),(R Z5554 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2587 49),Z6378,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z255,Z4050,Z7734,Z255⟩,⟨(R u24 Z1158 24),Z4955,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2015 103),Z5739,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2820,Z6582,Z2820,Z2820⟩⟩,⟨⟨(R u106 Z495 106),Z4330,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1383,Z5133,Z1383,Z1383⟩,⟨Z2242,Z6036,Z2242,Z2242⟩,⟨(R (R u60 Z3078 60) u64 64),Z6869,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z606,Z4537,Z606,Z606⟩,⟨(R u93 Z1496 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),Z6220,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3463,(R (R Z7303 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,Z7491,(R u1 Z102 1)⟩,⟨(R u84 Z1024 84),(R Z4816 u8 8),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1815,(R Z5599 u102 102),Z1815,Z1815⟩,⟨(R u60 Z2633 60),Z6422,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z299 u102 102),Z4099,(R Z7832 u64 64),(R Z299 u102 102)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R (R Z4990 u63 63) u127 127),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),(R (R (R Z5806 u63 63) u102 102) u127 127),(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,⟨Z2871,Z6648,Z2871,Z2871⟩⟩,⟨⟨Z525,Z4377,Z525,Z525⟩,⟨Z1408,(R Z5163 u102 102),Z1408,Z1408⟩,⟨(R u106 Z2279 106),Z6082,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3208,Z6956,Z3208,Z3208⟩⟩,⟨⟨(R Z692 u16 16),(R Z4603 u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),Z5439,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6268,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3547,(R Z7397 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R (R Z7434 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z774 u80 80),(R (R Z4730 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5479 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3881,Z7532,(R (R Z167 u8 8) u20 20)⟩,⟨Z1095,(R (R (R Z4858 u8 8) u63 63) u127 127),Z1095,Z1095⟩,⟨(R u40 Z1837 40),Z5658,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2734,Z6516,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z344 103),Z4174,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1328,Z5052,Z1328,Z1328⟩,⟨(R u106 Z2184 106),(R (R Z5970 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2990,Z6743,Z2990,Z2990⟩⟩,⟨⟨Z559,Z4447,Z559,Z559⟩,⟨Z1445,(R Z5226 u102 102),Z1445,Z1445⟩,⟨(R u109 Z2317 109),Z6142,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,Z7089,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R (R Z7454 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u84 Z920 84),(R Z4756 u8 8),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5526,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4016 u8 8) u102 102),Z7618,(R u84 Z187 84)⟩,⟨(R Z1142 u88 88),(R Z4912 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1869 u104 104),(R (R Z5704 u63 63) u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2781 u102 102),Z6554,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u65 Z447 65),Z4246,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z5100,Z1355,Z1355⟩,⟨Z2220,Z6010,Z2220,Z2220⟩,⟨(R u60 Z3055 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z585,Z4506,Z585,Z585⟩,⟨(R u93 Z1484 93),Z5266,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),Z6182,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3427,(R (R Z7200 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R (R Z7477 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u84 Z968 84),(R Z4799 u8 8),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1786 u39 39),Z5577,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),Z6386,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z275,Z4066,Z7748,Z275⟩,⟨Z1193,Z4961,Z1193,Z1193⟩,⟨(R u103 Z2022 103),(R (R Z5746 u63 63) u127 127),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2835 u127 127),Z6590,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4350,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1389,Z5142,Z1389,Z1389⟩,⟨Z2251,Z6046,Z2251,Z2251⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6883 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z613 u80 80),Z4547,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1500,Z5308,Z1500,Z1500⟩,⟨(R u109 Z2421 109),(R (R Z6235 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3491,Z7309,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,Z7497,(R u65 Z116 65)⟩,⟨(R u84 Z1031 84),(R Z4824 u8 8),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1821,(R Z5608 u102 102),Z1821,Z1821⟩,⟨Z2660,Z6430,Z2660,Z2660⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4117 u63 63) u127 127),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1267 29),(R Z5003 u102 102),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R (R Z5813 u63 63) u102 102) u127 127),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6658,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z539,(R Z4385 u102 102),Z539,Z539⟩,⟨Z1412,Z5181,Z1412,Z1412⟩,⟨(R Z2293 u124 124),Z6090,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3306,(R (R Z7053 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z696,(R Z4614 u102 102),Z696,Z696⟩,⟨(R u93 Z1532 93),(R Z5445 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2497 49),Z6278,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3566,(R (R Z7402 u16 16) u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R (R Z7439 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4737 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5498 u63 63) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z6324 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z175 84),(R Z3982 u8 8),Z7546,(R u84 Z175 84)⟩,⟨Z1105,(R (R (R Z4867 u8 8) u63 63) u127 127),Z1105,Z1105⟩,⟨Z1848,Z5666,Z1848,Z1848⟩,⟨Z2749,Z6524,Z2749,Z2749⟩⟩,⟨⟨Z380,(R (R Z4187 u63 63) u127 127),Z380,Z380⟩,⟨Z1336,Z5068,Z1336,Z1336⟩,⟨(R u106 Z2188 106),Z5978,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2999,Z6770,Z2999,Z2999⟩⟩,⟨⟨Z563,(R (R Z4466 u63 63) u127 127),Z563,Z563⟩,⟨(R u84 Z1453 84),(R (R Z5234 u63 63) u127 127),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2321 109),Z6152,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3353,Z7126,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,(R (R Z7458 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u84 Z924 84),(R Z4764 u8 8),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5533 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z6358,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4032 u8 8),(R Z7696 u64 64),(R u1 Z207 1)⟩,⟨Z1146,(R (R Z4920 u63 63) u127 127),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5713,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2785 u102 102),Z6562,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z471,(R (R Z4252 u63 63) u127 127),Z471,Z471⟩,⟨Z1359,Z5110,Z1359,Z1359⟩,⟨Z2229,Z6018,Z2229,Z2229⟩,⟨(R u60 Z3062 60),Z6837,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4512 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z6196,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3451,(R Z7292 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3795,(R (R (R Z7482 u16 16) u64 64) u80 80),Z88⟩,⟨Z979,(R Z4803 u8 8),Z979,Z979⟩,⟨(R Z1791 u39 39),(R (R Z5583 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),Z6394,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,Z4074,Z7756,Z285⟩,⟨(R Z1198 u88 88),Z4967,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5757 u102 102),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u24 Z2847 24),(R Z6598 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u106 Z504 106),Z4356,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1393,(R (R Z5147 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u60 Z2261 60),Z6060,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3180 u64 64),(R (R Z6939 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4556 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1504 29),Z5426,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u40 Z2446 40),Z6244,(R u40 Z2446 40),(R u40 Z2446 40)⟩,⟨Z3500,Z7314,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,Z7512,(R u65 Z126 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z4834 u8 8),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u40 Z1825 40),(R Z5623 u102 102),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u84 Z2667 84),Z6440,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z329,Z4123,Z329,Z329⟩,⟨(R u93 Z1292 93),Z5015,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),(R (R Z5859 u63 63) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2928 113),Z6674,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z544,Z4402,Z544,Z544⟩,⟨(R u60 Z1417 60),(R (R Z5186 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2303 45),(R Z6098 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7072 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4619 u63 63) u102 102) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1536 93),Z5458,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2508 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3578,(R (R Z7407 u16 16) u80 80),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R (R Z7444 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4742 u8 8) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u88 88),Z5504,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2529 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z179 84),(R Z3994 u8 8),Z7578,(R u84 Z179 84)⟩,⟨(R u24 Z1111 24),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1858,(R Z5678 u102 102),Z1858,Z1858⟩,⟨Z2757,(R Z6532 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4198,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1344,Z5088,Z1344,Z1344⟩,⟨Z2199,Z5990,Z2199,Z2199⟩,⟨Z3045,(R (R Z6783 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z568,Z4471,Z568,Z568⟩,⟨(R u29 Z1469 29),Z5253,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),Z6160,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3373,(R (R Z7189 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R (R Z7469 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z934,(R Z4771 u8 8),Z934,Z934⟩,⟨Z1735,Z5540,Z1735,Z1735⟩,⟨(R u49 Z2576 49),Z6366,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4042 u8 8),(R Z7726 u64 64),(R u65 Z232 65)⟩,⟨(R u24 Z1151 24),Z4933,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u40 Z1937 40),(R Z5720 u102 102),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2810 u39 39),Z6574,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z488,Z4317,Z488,Z488⟩,⟨Z1370,Z5123,Z1370,Z1370⟩,⟨Z2238,(R Z6026 u64 64),Z2238,Z2238⟩,⟨(R u60 Z3072 60),Z6849,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z599,Z4529,Z599,Z599⟩,⟨(R u93 Z1492 93),(R Z5283 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z6208,Z2382,Z2382⟩,⟨Z3456,(R (R Z7298 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R (R Z7486 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u84 Z1017 84),(R (R (R Z4812 u8 8) u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1799,Z5593,Z1799,Z1799⟩,⟨(R u113 Z2615 113),Z6410,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4083,(R Z7781 u64 64),(R Z295 u102 102)⟩,⟨(R u24 Z1210 24),Z4980,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u40 Z2041 40),Z5784,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u40 (R u24 Z2856 24) 40),Z6636,(R u40 (R u24 Z2856 24) 40),(R u40 (R u24 Z2856 24) 40)⟩⟩,⟨⟨Z518,(R (R Z4367 u63 63) u127 127),Z518,Z518⟩,⟨Z1400,Z5155,Z1400,Z1400⟩,⟨(R u106 Z2272 106),Z6068,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3195,(R (R Z6944 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4586 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z5433,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2482 u104 104),Z6256,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3506,Z7343,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,Z7520,(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),(R (R Z4840 u8 8) u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1829 40),Z5645,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2682 49),Z6494,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4138,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1307,(R Z5025 u102 102),Z1307,Z1307⟩,⟨(R u106 Z2172 106),(R (R Z5868 u63 63) u127 127),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2942,Z6692,Z2942,Z2942⟩⟩,⟨⟨Z548,Z4414,Z548,Z548⟩,⟨Z1425,Z5209,Z1425,Z1425⟩,⟨(R u45 Z2307 45),(R (R Z6112 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3317,(R (R Z7078 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4692 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),(R (R Z6307 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3593,(R (R Z7413 u16 16) u80 80),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R (R Z7419 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z771 u80 80),Z4714,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5475 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3877,Z7528,(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1082 93),(R Z4854 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z5653,Z1834,Z1834⟩,⟨(R u113 Z2719 113),Z6507,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4154 u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1322,(R (R Z5046 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u106 Z2178 106),Z5962,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2979,(R Z6712 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z556,Z4428,Z556,Z556⟩,⟨(R u84 Z1441 84),Z5218,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2314 109),Z6130,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,Z7085,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R (R Z7450 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z906 u20 20),(R Z4753 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5521,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4012 u8 8),Z7595,(R u84 Z184 84)⟩,⟨Z1139,Z4904,Z1139,Z1139⟩,⟨(R Z1866 u104 104),Z5700,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2773,Z6546,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z440 65),(R Z4218 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,(R Z5093 u102 102),Z1350,Z1350⟩,⟨Z2213,Z6004,Z2213,Z2213⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6789 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z579,Z4491,Z579,Z579⟩,⟨(R u29 Z1476 29),Z5262,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2332 45),(R (R Z6173 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3413,(R (R Z7197 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R (R Z7474 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z960 u20 20),(R Z4780 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1754,(R (R (R Z5558 u63 63) u102 102) u127 127),Z1754,Z1754⟩,⟨(R u49 Z2588 49),Z6380,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z264,Z4055,Z7736,Z264⟩,⟨Z1160,Z4956,Z1160,Z1160⟩,⟨(R u103 Z2016 103),Z5741,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2823 103),Z6584,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z497,Z4332,Z497,Z497⟩,⟨Z1384,Z5136,Z1384,Z1384⟩,⟨(R u60 Z2248 60),Z6038,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6874,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z607,Z4538,Z607,Z607⟩,⟨(R u93 Z1497 93),Z5303,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6228,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3467,(R (R Z7305 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,Z7492,(R u1 Z103 1)⟩,⟨(R u84 Z1025 84),(R (R Z4817 u8 8) u102 102),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1818,Z5602,Z1818,Z1818⟩,⟨(R u60 Z2639 60),Z6424,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z300,Z4100,Z7833,Z300⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),Z4991,(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨(R u40 (R (R Z2054 u8 8) u39 39) 40),(R Z5807 u102 102),(R u40 (R (R Z2054 u8 8) u39 39) 40),(R u40 (R (R Z2054 u8 8) u39 39) 40)⟩,⟨Z2877,(R Z6650 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z529,Z4378,Z529,Z529⟩,⟨Z1409,(R (R (R Z5164 u63 63) u102 102) u127 127),Z1409,Z1409⟩,⟨(R u106 Z2281 106),Z6084,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3209,Z6982,Z3209,Z3209⟩⟩,⟨⟨(R Z693 u16 16),(R Z4604 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1529 93),Z5441,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6270,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3550,(R (R Z7398 u16 16) u80 80),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R (R Z7435 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z776,(R (R Z4731 u63 63) u127 127),Z776,Z776⟩,⟨(R u93 Z1593 93),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R (R Z6321 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z172,(R Z3974 u8 8),Z7533,Z172⟩,⟨(R u24 Z1096 24),(R (R Z4859 u8 8) u102 102),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1838,Z5659,Z1838,Z1838⟩,⟨Z2737,Z6518,Z2737,Z2737⟩⟩,⟨⟨(R u103 Z345 103),Z4176,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1329,(R (R Z5053 u63 63) u127 127),Z1329,Z1329⟩,⟨(R u106 Z2185 106),(R (R Z5972 u16 16) u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z2991 106),(R (R Z6749 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z560,Z4450,Z560,Z560⟩,⟨(R u84 Z1447 84),Z5229,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2318 109),Z6144,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,Z7091,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R (R Z7455 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z921 84),(R Z4757 u8 8),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5527,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z189,(R Z4027 u8 8),Z7692,Z189⟩,⟨(R Z1143 u88 88),Z4915,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1870 u104 104),(R (R Z5707 u63 63) u127 127),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2782,Z6556,Z2782,Z2782⟩⟩,⟨⟨Z455,Z4247,Z455,Z455⟩,⟨Z1356,(R (R Z5101 u63 63) u127 127),Z1356,Z1356⟩,⟨Z2223,Z6012,Z2223,Z2223⟩,⟨(R u60 Z3056 60),Z6801,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4507,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),Z6184,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3433,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨(R u84 Z969 84),(R Z4800 u8 8),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1787 u39 39),Z5579,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),Z6388,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z276,Z4070,Z7749,Z276⟩,⟨(R Z1195 u88 88),Z4962,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2023 103),Z5748,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2840,Z6592,Z2840,Z2840⟩⟩,⟨⟨(R u106 Z501 106),Z4351,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1390,Z5143,Z1390,Z1390⟩,⟨(R u60 Z2252 60),Z6048,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6932 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4550 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5309 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6236 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3495,Z7310,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,Z7498,(R u65 Z117 65)⟩,⟨(R u84 Z1035 84),(R (R (R Z4825 u8 8) u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1822,(R (R Z5616 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u84 Z2661 84),Z6432,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4118 u63 63) u127 127),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1281 93),Z5007,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R (R Z5816 u63 63) u102 102) u127 127),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6660,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z541,(R Z4386 u102 102),Z541,Z541⟩,⟨Z1413,(R (R Z5182 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z6092,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3310,Z7054,Z3310,Z3310⟩⟩,⟨⟨(R Z718 u80 80),(R Z4615 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1533 93),Z5452,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),Z6280,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3572,(R (R Z7404 u16 16) u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R (R Z7440 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4738 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1639,Z5499,Z1639,Z1639⟩,⟨(R u49 Z2526 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z176,(R Z3984 u8 8),Z7552,Z176⟩,⟨(R u24 Z1106 24),(R (R Z4872 u8 8) u102 102),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1852,(R (R Z5671 u63 63) u127 127),Z1852,Z1852⟩,⟨Z2750,Z6527,Z2750,Z2750⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4188 u63 63) u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1341,Z5069,Z1341,Z1341⟩,⟨Z2189,Z5980,Z2189,Z2189⟩,⟨(R u60 Z3007 60),(R (R Z6779 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z564,(R (R Z4467 u63 63) u127 127),Z564,Z564⟩,⟨(R u84 Z1456 84),(R (R Z5246 u63 63) u127 127),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2322 109),Z6154,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3357,Z7158,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R (R Z7459 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u84 Z925 84),(R Z4766 u8 8),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1712,Z5536,Z1712,Z1712⟩,⟨(R u113 Z2558 113),Z6360,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4033 u8 8),Z7703,(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),Z4922,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5715,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2786 u102 102),Z6564,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z476,Z4313,Z476,Z476⟩,⟨Z1360,Z5111,Z1360,Z1360⟩,⟨Z2235,Z6020,Z2235,Z2235⟩,⟨(R u60 Z3066 60),Z6839,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4514,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5279 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6198,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3452,(R (R Z7293 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R (R Z7483 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z980,(R (R Z4804 u8 8) u102 102),Z980,Z980⟩,⟨(R u103 Z1796 103),(R (R Z5586 u63 63) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),Z6396,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z287,Z4078,Z7757,Z287⟩,⟨(R Z1199 u88 88),Z4975,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z5760 u63 63) u102 102) u127 127),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u40 (R u24 Z2850 24) 40),(R Z6600 u64 64),(R u40 (R u24 Z2850 24) 40),(R u40 (R u24 Z2850 24) 40)⟩⟩,⟨⟨(R u106 Z505 106),Z4361,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1394,(R Z5148 u102 102),Z1394,Z1394⟩,⟨(R u60 Z2262 60),Z6062,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z3181 u64 64),(R (R Z6940 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4567,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5427,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6251,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3501,Z7316,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,Z7513,(R u65 Z127 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z4836 u8 8),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1826,(R (R (R Z5624 u63 63) u102 102) u127 127),Z1826,Z1826⟩,⟨(R u84 Z2670 84),Z6442,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u103 Z330 103),Z4130,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1293 93),Z5017,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2164 106),(R (R Z5862 u63 63) u127 127),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u113 Z2933 113),Z6676,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z545,Z4405,Z545,Z545⟩,⟨Z1419,Z5188,Z1419,Z1419⟩,⟨(R u45 Z2304 45),Z6106,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3314 u127 127),(R (R Z7075 u16 16) u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z722,(R (R (R Z4620 u63 63) u102 102) u127 127),Z722,Z722⟩,⟨Z1553,Z5459,Z1553,Z1553⟩,⟨(R u113 Z2509 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3579,(R (R Z7408 u16 16) u80 80),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R (R Z7446 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4745 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1655 u80 80),(R (R Z5505 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z180,(R Z3998 u8 8),Z7581,Z180⟩,⟨Z1114,(R (R (R Z4897 u8 8) u63 63) u127 127),Z1114,Z1114⟩,⟨Z1859,(R (R (R Z5679 u63 63) u102 102) u127 127),Z1859,Z1859⟩,⟨Z2762,Z6534,Z2762,Z2762⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4206,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1345,Z5089,Z1345,Z1345⟩,⟨Z2203,Z5992,Z2203,Z2203⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6784 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z569,Z4474,Z569,Z569⟩,⟨(R u29 Z1471 29),Z5254,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),Z6162,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3375,(R (R Z7191 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R (R Z7470 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z936,(R Z4772 u8 8),Z936,Z936⟩,⟨(R Z1736 u42 42),(R (R Z5541 u63 63) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2577 49),Z6368,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4046 u8 8) u63 63) u127 127),(R Z7729 u64 64),(R u65 Z233 65)⟩,⟨(R u24 Z1152 24),Z4935,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u40 Z1940 40),(R Z5721 u102 102),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u103 Z2816 103),Z6576,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u106 Z489 106),Z4318,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1375,(R (R Z5126 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2239,(R Z6028 u64 64),Z2239,Z2239⟩,⟨(R (R u60 Z3073 60) u64 64),Z6851,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z600,Z4530,Z600,Z600⟩,⟨(R u93 Z1493 93),(R (R (R Z5284 u63 63) u102 102) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6210,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3458,(R (R Z7300 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨(R u84 Z1018 84),(R Z4813 u8 8),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1800,Z5596,Z1800,Z1800⟩,⟨(R u113 Z2616 113),Z6412,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4084,Z7784,(R Z296 u102 102)⟩,⟨(R u24 Z1216 24),Z4981,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u40 Z2042 40),(R (R Z5785 u63 63) u127 127),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u40 (R u24 Z2859 24) 40),Z6638,(R u40 (R u24 Z2859 24) 40),(R u40 (R u24 Z2859 24) 40)⟩⟩,⟨⟨Z519,(R (R Z4368 u63 63) u127 127),Z519,Z519⟩,⟨Z1402,(R (R Z5156 u63 63) u127 127),Z1402,Z1402⟩,⟨Z2273,Z6074,Z2273,Z2273⟩,⟨Z3198,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3198,Z3198⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4587 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),(R Z5434 u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6258,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3531,Z7351,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z139,Z3873,Z7522,Z139⟩,⟨(R u29 Z1056 29),(R Z4847 u8 8),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u40 Z1830 40),(R (R Z5646 u63 63) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2705,Z6496,Z2705,Z2705⟩⟩,⟨⟨Z334,Z4143,Z334,Z334⟩,⟨Z1310,(R Z5027 u102 102),Z1310,Z1310⟩,⟨(R u106 Z2173 106),(R (R Z5871 u63 63) u127 127),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2946,Z6694,Z2946,Z2946⟩⟩,⟨⟨Z550,(R (R Z4418 u63 63) u127 127),Z550,Z550⟩,⟨(R u60 Z1426 60),Z5210,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2309 45),Z6114,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3318,(R (R Z7080 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z747 u16 16),Z4702,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5464 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,(R (R Z7414 u16 16) u80 80),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R (R Z7421 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z772 u80 80),(R (R Z4719 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5476 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3878,Z7529,(R Z165 u20 20)⟩,⟨(R u93 Z1083 93),(R Z4855 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1835 40),(R Z5654 u102 102),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2720 113),Z6508,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4156 u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1323,Z5049,Z1323,Z1323⟩,⟨(R u106 Z2182 106),Z5964,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z2982 106),Z6717,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z557,Z4430,Z557,Z557⟩,⟨Z1442,Z5220,Z1442,Z1442⟩,⟨(R u109 Z2315 109),Z6132,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3331,Z7086,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R (R Z7451 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z907 u20 20),(R Z4754 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5522,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z185,(R (R Z4013 u8 8) u102 102),Z7616,Z185⟩,⟨Z1140,Z4906,Z1140,Z1140⟩,⟨(R Z1867 u104 104),(R (R Z5701 u63 63) u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2775,Z6550,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z441 65),(R Z4219 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,Z5096,Z1353,Z1353⟩,⟨Z2214,Z6006,Z2214,Z2214⟩,⟨(R Z3051 u127 127),(R (R Z6790 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z580,Z4494,Z580,Z580⟩,⟨(R u29 Z1477 29),Z5263,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3417,(R (R Z7198 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R (R Z7475 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z962,(R Z4782 u8 8),Z962,Z962⟩,⟨(R Z1761 u102 102),Z5572,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2589 49),Z6382,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z267,Z4062,Z7738,Z267⟩,⟨Z1167,(R Z4957 u102 102),Z1167,Z1167⟩,⟨(R u103 Z2019 103),(R (R Z5742 u63 63) u127 127),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2829 103),Z6586,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4334 u102 102),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1385,(R (R Z5137 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2249,(R (R Z6042 u16 16) u80 80),Z2249,Z2249⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6875,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z611,Z4545,Z611,Z611⟩,⟨(R u93 Z1498 93),Z5305,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2412 109),(R Z6230 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3488,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,Z7494,(R u1 Z104 1)⟩,⟨(R u84 Z1029 84),(R Z4820 u8 8),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u40 Z1819 40),Z5603,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u60 Z2645 60),Z6426,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z314,Z4106,Z7834,Z314⟩,⟨Z1254,Z4997,Z1254,Z1254⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),(R Z5809 u102 102),(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,⟨(R Z2887 u104 104),Z6654,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z531,Z4382,Z531,Z531⟩,⟨Z1410,Z5178,Z1410,Z1410⟩,⟨(R u106 Z2283 106),Z6086,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3304,Z6987,Z3304,Z3304⟩⟩,⟨⟨(R Z694 u16 16),(R Z4606 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1530 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),Z6272,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3563,(R (R Z7400 u16 16) u80 80),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R (R Z7437 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4732 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1604 u127 127),Z5495,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2523 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z173 84),(R Z3976 u8 8),Z7536,(R u84 Z173 84)⟩,⟨(R u24 Z1098 24),(R Z4862 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1846,Z5661,Z1846,Z1846⟩,⟨Z2746,Z6520,Z2746,Z2746⟩⟩,⟨⟨(R u103 Z346 103),Z4182,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1330,(R (R Z5056 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u106 Z2186 106),Z5974,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u106 Z2992 106),Z6759,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z561,Z4454,Z561,Z561⟩,⟨(R u84 Z1450 84),Z5230,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2319 109),Z6146,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,Z7092,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R (R Z7456 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z922 84),(R Z4758 u8 8),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5531 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),Z6350,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,(R Z4028 u8 8),Z7693,Z194⟩,⟨(R Z1144 u88 88),Z4917,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1871,(R Z5708 u102 102),Z1871,Z1871⟩,⟨(R Z2783 u102 102),Z6558,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z459,(R (R Z4250 u63 63) u127 127),Z459,Z459⟩,⟨Z1357,Z5104,Z1357,Z1357⟩,⟨Z2224,Z6014,Z2224,Z2224⟩,⟨(R u60 Z3060 60),Z6809,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4510 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1486 93),Z5271,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6190,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3434,Z7278,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R (R Z7480 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u84 Z970 84),(R Z4801 u8 8),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1788 u39 39),(R (R Z5580 u63 63) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),Z6390,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z281,Z4071,Z7750,Z281⟩,⟨(R Z1196 u88 88),Z4964,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5749 u63 63) u127 127),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u24 Z2844 24),Z6594,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z502,Z4352,Z502,Z502⟩,⟨Z1391,Z5144,Z1391,Z1391⟩,⟨(R u60 Z2259 60),Z6050,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3158,(R (R Z6935 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z615,(R (R Z4551 u63 63) u127 127),Z615,Z615⟩,⟨(R u29 Z1502 29),(R (R Z5312 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6238,Z2435,Z2435⟩,⟨Z3496,Z7311,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,Z7499,(R u65 Z118 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4827 u8 8),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u40 Z1823 40),(R Z5620 u102 102),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u84 Z2664 84),Z6434,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4119 u63 63) u127 127),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1286 93),Z5008,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),Z5855,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6662,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z542,(R Z4388 u102 102),Z542,Z542⟩,⟨Z1414,Z5183,Z1414,Z1414⟩,⟨(R u45 Z2298 45),Z6094,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7068 u16 16) u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4616 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),Z6284,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3574,(R (R Z7405 u16 16) u80 80),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R (R Z7442 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4740 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1645,Z5501,Z1645,Z1645⟩,⟨(R u49 Z2527 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u84 Z177 84),(R Z3990 u8 8),Z7553,(R u84 Z177 84)⟩,⟨(R u24 Z1107 24),(R (R Z4874 u8 8) u102 102),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1853,(R Z5674 u102 102),Z1853,Z1853⟩,⟨Z2754,Z6528,Z2754,Z2754⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4194,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1342,Z5071,Z1342,Z1342⟩,⟨Z2197,Z5986,Z2197,Z2197⟩,⟨(R u60 Z3009 60),(R (R Z6780 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z565,Z4469,Z565,Z565⟩,⟨(R Z1462 u124 124),Z5248,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2323 109),Z6156,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3359,(R Z7172 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z926,(R (R (R Z4767 u8 8) u63 63) u127 127),Z926,Z926⟩,⟨(R Z1733 u42 42),Z5537,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2574,Z6362,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z226 65),(R Z4034 u8 8),Z7714,(R u65 Z226 65)⟩,⟨Z1148,Z4927,Z1148,Z1148⟩,⟨(R u109 Z1917 109),(R (R Z5716 u63 63) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,(R Z6566 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z483 u42 42),Z4314,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1368,(R (R Z5114 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2236,Z6022,Z2236,Z2236⟩,⟨(R u60 Z3067 60),Z6841,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z593,(R Z4517 u102 102),Z593,Z593⟩,⟨(R u93 Z1490 93),(R Z5280 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6200,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3454,(R (R Z7294 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,(R (R Z7484 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z982,(R Z4808 u8 8),Z982,Z982⟩,⟨(R u103 Z1797 103),Z5587,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2613 113),(R Z6398 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z290,Z4080,Z7764,Z290⟩,⟨(R u24 Z1203 24),(R (R Z4978 u63 63) u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5778 u63 63) u127 127),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u40 Z2852 40),Z6630,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z506,Z4362,Z506,Z506⟩,⟨Z1395,Z5152,Z1395,Z1395⟩,⟨(R u106 Z2269 106),Z6064,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3182 u64 64),(R (R Z6941 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4584,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2467,Z6252,Z2467,Z2467⟩,⟨Z3503,Z7321,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,Z7515,(R u65 Z128 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R (R Z4837 u8 8) u63 63) u127 127),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1827,Z5638,Z1827,Z1827⟩,⟨(R u84 Z2673 84),Z6444,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z331,Z4134,Z331,Z331⟩,⟨(R u93 Z1299 93),(R (R Z5020 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2165 106),Z5864,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u113 Z2934 113),Z6680,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z546,Z4406,Z546,Z546⟩,⟨(R u60 Z1420 60),(R (R Z5189 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2305 45),Z6108,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7076 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z724,(R (R Z4690 u63 63) u127 127),Z724,Z724⟩,⟨(R u29 Z1554 29),Z5460,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3589,(R (R Z7409 u16 16) u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3671,(R (R Z7447 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z883,(R Z4747 u8 8),Z883,Z883⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5508 u63 63) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4001 u8 8),Z7586,(R u84 Z181 84)⟩,⟨Z1120,(R Z4899 u8 8),Z1120,Z1120⟩,⟨Z1860,Z5693,Z1860,Z1860⟩,⟨Z2764,Z6536,Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4210,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1347,Z5090,Z1347,Z1347⟩,⟨Z2209,Z5994,Z2209,Z2209⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6786 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z573,Z4476,Z573,Z573⟩,⟨(R u29 Z1472 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2328 109),Z6164,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3382,(R (R Z7192 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R (R Z7471 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z957 u20 20),(R Z4773 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1737 u42 42),(R Z5542 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2578 49),Z6374,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z244,(R (R (R Z4047 u8 8) u63 63) u127 127),(R Z7731 u64 64),Z244⟩,⟨(R u24 Z1154 24),(R (R Z4936 u63 63) u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1943,(R Z5723 u102 102),Z1943,Z1943⟩,⟨Z2817,Z6578,Z2817,Z2817⟩⟩,⟨⟨Z491,Z4322,Z491,Z491⟩,⟨Z1380,Z5127,Z1380,Z1380⟩,⟨Z2240,Z6030,Z2240,Z2240⟩,⟨(R (R u60 Z3075 60) u64 64),Z6864,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z601,Z4531,Z601,Z601⟩,⟨(R u93 Z1494 93),Z5298,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z6212,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3460,(R (R Z7301 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨(R u84 Z1019 84),(R Z4814 u8 8),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u103 Z1808 103),(R (R Z5597 u63 63) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2617 113),Z6414,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4086 u102 102),(R Z7796 u64 64),(R Z297 u102 102)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z4986,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨(R u40 Z2044 40),(R (R Z5788 u63 63) u127 127),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2867,Z6640,Z2867,Z2867⟩⟩,⟨⟨Z522,Z4370,Z522,Z522⟩,⟨Z1406,(R Z5160 u102 102),Z1406,Z1406⟩,⟨Z2275,Z6078,Z2275,Z2275⟩,⟨Z3206,Z6952,Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4588 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),Z5437,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2484 u80 80),Z6260,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3545,Z7357,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z7524,Z141⟩,⟨(R u93 Z1070 93),(R (R (R Z4848 u8 8) u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1831 40),Z5648,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2708 113),Z6498,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4146,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1311,(R (R (R Z5028 u63 63) u102 102) u127 127),Z1311,Z1311⟩,⟨(R u106 Z2175 106),Z5954,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u60 Z2959 60),Z6696,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z551,(R (R Z4419 u63 63) u127 127),Z551,Z551⟩,⟨(R u60 Z1429 60),Z5211,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2310 45),Z6118,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3319,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z748 u16 16),Z4703,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),Z5469,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3614,(R (R Z7416 u16 16) u80 80),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨(R Z773 u80 80),(R (R Z4720 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5477 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),(R (R Z6315 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3879,(R Z7530 u64 64),(R (R Z166 u8 8) u20 20)⟩,⟨Z1091,(R Z4857 u8 8),Z1091,Z1091⟩,⟨(R u40 Z1836 40),Z5657,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2731,Z6512,Z2731,Z2731⟩⟩,⟨⟨Z343,Z4170,Z343,Z343⟩,⟨Z1327,(R (R Z5050 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u106 Z2183 106),Z5968,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u106 Z2989 106),Z6720,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z558,(R Z4434 u102 102),Z558,Z558⟩,⟨(R u84 Z1444 84),(R (R Z5221 u63 63) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2316 109),Z6134,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3333,Z7088,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3694,(R (R (R Z7452 u16 16) u64 64) u80 80),Z35⟩,⟨Z908,(R Z4755 u8 8),Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5523 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4014 u8 8) u102 102),(R Z7617 u64 64),(R u84 Z186 84)⟩,⟨Z1141,Z4911,Z1141,Z1141⟩,⟨Z1868,Z5703,Z1868,Z1868⟩,⟨Z2778,Z6552,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z446 65),Z4235,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,Z5098,Z1354,Z1354⟩,⟨Z2217,Z6008,Z2217,Z2217⟩,⟨(R u60 Z3054 60),(R (R Z6791 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z581,Z4498,Z581,Z581⟩,⟨(R u29 Z1483 29),Z5264,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),Z6178,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3422,(R (R Z7199 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R (R Z7476 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u84 Z967 84),(R (R (R Z4783 u8 8) u63 63) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1765,(R (R Z5576 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6384,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z270 u8 8),Z4063,(R Z7740 u64 64),(R Z270 u8 8)⟩,⟨Z1192,Z4960,Z1192,Z1192⟩,⟨(R u103 Z2021 103),Z5745,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2832 103),Z6588,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z499,(R Z4336 u102 102),Z499,Z499⟩,⟨Z1388,(R Z5139 u102 102),Z1388,Z1388⟩,⟨(R u60 Z2250 60),(R (R Z6044 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6877 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z612 u80 80),Z4546,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6234 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3489,Z7307,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,Z7495,(R u65 Z115 65)⟩,⟨(R u84 Z1030 84),(R Z4822 u8 8),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1820,(R (R Z5607 u63 63) u127 127),Z1820,Z1820⟩,⟨(R Z2651 u20 20),Z6428,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z317,Z4114,(R Z7842 u64 64),Z317⟩,⟨(R u29 Z1255 29),(R (R Z5001 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R (R Z5810 u63 63) u102 102) u127 127),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6656,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z536,Z4384,Z536,Z536⟩,⟨Z1411,Z5179,Z1411,Z1411⟩,⟨Z2286,Z6088,Z2286,Z2286⟩,⟨Z3305,(R Z7021 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R Z695 u16 16),(R Z4608 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),Z5443,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),Z6276,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3564,(R (R Z7401 u16 16) u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R (R Z7438 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4736 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z5497,Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R (R Z6323 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z174,(R Z3980 u8 8),Z7537,Z174⟩,⟨(R u24 Z1099 24),(R Z4864 u8 8),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1847,(R (R Z5662 u63 63) u127 127),Z1847,Z1847⟩,⟨Z2748,Z6522,Z2748,Z2748⟩⟩,⟨⟨Z347,(R (R Z4186 u63 63) u127 127),Z347,Z347⟩,⟨Z1335,Z5062,Z1335,Z1335⟩,⟨(R u106 Z2187 106),Z5976,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2994 u124 124),Z6766,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z562,Z4462,Z562,Z562⟩,⟨Z1451,Z5231,Z1451,Z1451⟩,⟨(R u109 Z2320 109),Z6148,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3352,Z7093,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R (R Z7457 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u84 Z923 84),(R (R Z4759 u8 8) u102 102),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5532,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),Z6352,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4030 u8 8),Z7695,(R u1 Z195 1)⟩,⟨(R Z1145 u88 88),Z4919,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1879 45),Z5711,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2784 u102 102),Z6560,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z465,(R (R Z4251 u63 63) u127 127),Z465,Z465⟩,⟨Z1358,(R Z5106 u102 102),Z1358,Z1358⟩,⟨Z2225,Z6016,Z2225,Z2225⟩,⟨(R u60 Z3061 60),Z6813,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z589,(R (R Z4511 u63 63) u127 127),Z589,Z589⟩,⟨(R u93 Z1487 93),Z5273,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),Z6194,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3437,(R Z7291 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R (R Z7481 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u84 Z972 84),(R Z4802 u8 8),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1789,Z5582,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6392,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z284,Z4072,(R Z7753 u64 64),Z284⟩,⟨(R Z1197 u88 88),(R (R Z4965 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5752 u63 63) u127 127),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u40 Z2846 40),Z6596,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u106 Z503 106),Z4354,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1392,Z5146,Z1392,Z1392⟩,⟨Z2260,Z6058,Z2260,Z2260⟩,⟨(R Z3179 u64 64),(R (R Z6936 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4552 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1503 29),Z5420,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u40 Z2440 40),Z6242,(R u40 Z2440 40),(R u40 Z2440 40)⟩,⟨Z3498,Z7313,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3860,(R Z7500 u64 64),(R u65 Z125 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z4829 u8 8) u102 102),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u40 Z1824 40),(R Z5621 u102 102),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2666,Z6438,Z2666,Z2666⟩⟩,⟨⟨Z328,(R (R Z4120 u63 63) u127 127),Z328,Z328⟩,⟨(R u93 Z1287 93),(R (R Z5011 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),(R (R Z5856 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),Z6668,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z543,Z4398,Z543,Z543⟩,⟨Z1416,Z5185,Z1416,Z1416⟩,⟨(R u45 Z2302 45),Z6096,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7069 u16 16) u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4618 u63 63) u102 102) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5455 u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),Z6288,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3575,(R (R Z7406 u16 16) u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4741 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5502 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z178,(R Z3992 u8 8),(R Z7565 u64 64),Z178⟩,⟨(R u24 Z1108 24),(R (R (R (R Z4875 u8 8) u63 63) u102 102) u127 127),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1854,(R Z5675 u102 102),Z1854,Z1854⟩,⟨Z2756,(R Z6530 u64 64),Z2756,Z2756⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4195,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1343,(R (R Z5072 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2198,Z5988,Z2198,Z2198⟩,⟨Z3041,(R (R Z6782 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z567,Z4470,Z567,Z567⟩,⟨(R u29 Z1468 29),(R Z5249 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z6158,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3372,(R (R Z7188 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R (R Z7468 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z927,(R Z4770 u8 8),Z927,Z927⟩,⟨(R Z1734 u42 42),Z5538,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2575,Z6364,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),(R Z4036 u8 8),Z7721,(R u65 Z227 65)⟩,⟨(R u24 Z1149 24),(R Z4928 u102 102),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u40 Z1936 40),(R Z5719 u102 102),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2809 u63 63),(R Z6568 u64 64),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z486,Z4316,Z486,Z486⟩,⟨Z1369,Z5122,Z1369,Z1369⟩,⟨Z2237,Z6024,Z2237,Z2237⟩,⟨(R u60 Z3068 60),Z6843,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z594,(R Z4520 u102 102),Z594,Z594⟩,⟨(R u93 Z1491 93),(R Z5281 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),Z6206,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3455,(R (R Z7296 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3803,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨Z988,(R Z4809 u8 8),Z988,Z988⟩,⟨(R u103 Z1798 103),Z5588,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2614 113),Z6408,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z294,Z4082,(R Z7768 u64 64),Z294⟩,⟨(R u24 Z1205 24),Z4979,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u103 Z2029 103),(R (R Z5782 u63 63) u127 127),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u24 Z2853 24),Z6632,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z512,(R (R Z4366 u63 63) u127 127),Z512,Z512⟩,⟨Z1396,Z5153,Z1396,Z1396⟩,⟨(R u106 Z2270 106),Z6066,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3183,(R (R Z6943 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4585 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),Z5431,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2473,Z6254,Z2473,Z2473⟩,⟨Z3505,Z7323,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,Z7516,(R u65 Z129 65)⟩,⟨Z1042,(R Z4839 u8 8),Z1042,Z1042⟩,⟨Z1828,(R (R Z5642 u63 63) u127 127),Z1828,Z1828⟩,⟨(R Z2675 u124 124),(R Z6448 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z332,Z4136,Z332,Z332⟩,⟨Z1304,(R Z5023 u102 102),Z1304,Z1304⟩,⟨(R u106 Z2166 106),(R (R Z5865 u63 63) u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u113 Z2939 113),Z6690,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z547,Z4408,Z547,Z547⟩,⟨(R u60 Z1423 60),(R (R Z5192 u63 63) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2306 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3316 u124 124),(R (R Z7077 u16 16) u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4691 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),Z5462,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3591,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,(R (R Z7448 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z904 u20 20),(R Z4749 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5516,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z182,(R Z4002 u8 8),(R Z7587 u64 64),Z182⟩,⟨Z1128,(R (R (R Z4900 u8 8) u63 63) u127 127),Z1128,Z1128⟩,⟨Z1864,Z5694,Z1864,Z1864⟩,⟨Z2769,Z6542,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z408 1),Z4211,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,Z5091,Z1348,Z1348⟩,⟨Z2211,Z5996,Z2211,Z2211⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6787 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z574,(R Z4477 u102 102),Z574,Z574⟩,⟨(R u29 Z1473 29),Z5258,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z6170,Z2329,Z2329⟩,⟨Z3385,(R (R Z7193 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R (R Z7472 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z958 u20 20),(R Z4774 u8 8),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u106 Z1752 106),(R (R Z5550 u63 63) u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2579 49),Z6376,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,(R (R (R Z4048 u8 8) u63 63) u127 127),(R Z7732 u64 64),Z247⟩,⟨(R u24 Z1155 24),Z4953,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1949,(R (R (R Z5724 u63 63) u102 102) u127 127),Z1949,Z1949⟩,⟨(R u103 Z2819 103),Z6580,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u106 Z492 106),Z4326,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1381,(R Z5129 u102 102),Z1381,Z1381⟩,⟨Z2241,Z6034,Z2241,Z2241⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6868 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z605,Z4534,Z605,Z605⟩,⟨(R u93 Z1495 93),Z5299,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),Z6218,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3462,(R (R Z7302 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3821,Z7490,(R u1 Z101 1)⟩,⟨(R u84 Z1023 84),(R Z4815 u8 8),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 Z1809 103),Z5598,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2628,Z6416,Z2628,Z2628⟩⟩,⟨⟨(R Z298 u102 102),(R Z4087 u102 102),Z7818,(R Z298 u102 102)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),Z4987,(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨(R u40 Z2047 40),(R Z5805 u102 102),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2868,Z6644,Z2868,Z2868⟩⟩,⟨⟨Z524,Z4374,Z524,Z524⟩,⟨Z1407,(R Z5161 u102 102),Z1407,Z1407⟩,⟨Z2277,Z6080,Z2277,Z2277⟩,⟨Z3207,Z6953,Z3207,Z3207⟩⟩,⟨⟨Z671,(R Z4602 u102 102),Z671,Z671⟩,⟨(R u93 Z1527 93),Z5438,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6266,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3546,Z7365,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3875,Z7525,(R (R Z162 u8 8) u20 20)⟩,⟨(R u93 Z1076 93),(R Z4849 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,(R (R Z5649 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u113 Z2713 113),Z6500,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4150,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1316,Z5043,Z1316,Z1316⟩,⟨(R u106 Z2176 106),Z5956,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2971 u42 42),Z6704,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z554,Z4422,Z554,Z554⟩,⟨(R u60 Z1432 60),(R Z5213 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2312 45),Z6126,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3320,Z7082,Z3320,Z3320⟩⟩,⟨⟨Z750,(R (R Z4707 u63 63) u127 127),Z750,Z750⟩,⟨(R u29 Z1567 29),Z5471,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,(R (R Z7417 u16 16) u80 80),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35982 ok35982)
