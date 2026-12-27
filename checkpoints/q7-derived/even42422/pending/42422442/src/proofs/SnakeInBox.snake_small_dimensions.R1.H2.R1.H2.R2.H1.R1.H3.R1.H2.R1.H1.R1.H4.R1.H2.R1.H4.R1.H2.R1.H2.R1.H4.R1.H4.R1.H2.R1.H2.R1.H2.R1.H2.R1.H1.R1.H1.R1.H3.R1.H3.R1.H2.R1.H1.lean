import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s34645 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490133) (lf 1071975465952673872) (lf 57349)) (node (lf 1269899) (lf 6420241635954756255760) (lf 1269899) (lf 1269899)) (node (lf 516127) (lf 11543412780) (lf 516127) (lf 516127)) (node (lf 7986815079) (lf 7969732104954111623176) (lf 7986815079) (lf 7986815079))) (node (node (lf 13745036271623) (lf 79170474893328) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727649128487) (lf 6641602569237720039448) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 117661166649416) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941677) (lf 107762072190996) (lf 1941677) (lf 1941677))) (node (node (lf 17043571204103) (lf 1080950779504255006) (lf 17043571204103) (lf 17043571204103)) (node (lf 61026184060943) (lf 774704903452196892) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426915254343) (lf 85221681004558) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913337) (lf 127555697705016) (lf 7986913337) (lf 7986913337))) (node (node (lf 99516071190675) (lf 15033983072) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 105563719991326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794719) (lf 1044926383417786406) (lf 794719) (lf 794719)) (node (lf 3473693) (lf 9076689887159191650340) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3539297) (lf 1597579) (lf 1597579)) (node (lf 999886538786652302) (lf 7084360451406527102992) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922748) (lf 8855446056262632734764) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781959) (lf 7969885227341442498568) (lf 16577781959) (lf 16577781959))) (node (node (lf 110512261111943) (lf 864780748853870616) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447402149) (lf 7379508360984463310872) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 963880277192114248) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856946257) (lf 135249997512726) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 96217938911371) (lf 13087637548) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416622125) (lf 8264952078723155656732) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798002144061571270) (lf 891797948303196180) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17181868220) (lf 15570108496) (lf 17181868220) (lf 17181868220))) (node (node (lf 47830836371475) (lf 117658683621460) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288703129) (lf 1080950779504394270) (lf 106115288703129) (lf 106115288703129)) (node (lf 1585320401457348688) (lf 972878684984377400) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227943) (lf 882806686598234160) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044227608610) (lf 8855337954478412857360) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13490495621) (lf 8855301942174068244526) (lf 13490495621) (lf 13490495621)) (node (lf 1080992019110461640) (lf 17181016076) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1138699) (lf 783715955829489692) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 7896107267041817853976) (lf 11745468587) (lf 11745468587)) (node (lf 16040648847) (lf 85221278351368) (lf 16040648847) (lf 16040648847)) (node (lf 141303419363561) (lf 107763145932836) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 44531361882121) (lf 900815593925050414) (lf 44531361882121) (lf 44531361882121)) (node (lf 62126769446953) (lf 8855446047466539712540) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287332425) (lf 11007123492) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227907) (lf 17181802604) (lf 3227907) (lf 3227907))) (node (node (lf 1253401) (lf 7084234350616960499728) (lf 1253401) (lf 1253401)) (node (lf 1548459) (lf 105564391079976) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 1107994370387132486) (lf 1876131) (lf 1876131)) (node (lf 3391797) (lf 1044953867785797680) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (node (lf 10847144904496058220550) (lf 6420178589958019465240) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 7896071253637961613364) (lf 1646665) (lf 1646665)) (node (lf 1639371844329750572) (lf 6125057700878335901710) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 9731940491) (lf 783715955963707422) (lf 9731940491) (lf 9731940491)) (node (lf 90673421184014633310388236) (lf 711654508668895260) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7718215763) (lf 747682759690207244) (lf 7718215763) (lf 7718215763)) (node (lf 64328208916533) (lf 134151559610406) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 14161191059) (lf 1080962877555081268) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412517) (lf 8855211861385427648542) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311374549144) (lf 747687708499165220) (lf 119311374549144) (lf 119311374549144)) (node (lf 3244303) (lf 1098968476816900132) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462601) (lf 6420178585559972954128) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559221) (lf 6641611587432091074604) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 9076428662987640897544) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 8560181070686570725444) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478164998020038606868) (lf 774698306382430224) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105565935485086) (lf 864785692092792876) (lf 105565935485086) (lf 105565935485086)) (node (lf 7449927751) (lf 828737101985349640) (lf 7449927751) (lf 7449927751))) (node (node (lf 40134926016521) (lf 1080953530431176720) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339370061861) (lf 8264916047727113371672) (lf 31339370061861) (lf 31339370061861)) (node (lf 57730333745161) (lf 15033172052) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960495) (lf 127553281785876) (lf 7449960495) (lf 7449960495))) (node (node (lf 9961376916589078724614) (lf 783718705078321192) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 96218744414351) (lf 6641611578635998052380) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151174) (lf 972862741193359374) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852597337) (lf 108864805060676) (lf 7852597337) (lf 7852597337))) (node (node (lf 99516071190661) (lf 105558753935395) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 123155906297886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778271) (lf 140748629696550) (lf 778271) (lf 778271)) (node (lf 3408159) (lf 828753594659766310) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 8855247882485865283600) (lf 303139) (lf 303139)) (node (lf 581699) (lf 7896017207143898185774) (lf 581699) (lf 581699)) (node (lf 7584161895) (lf 140746615816200) (lf 7584161895) (lf 7584161895))) (node (node (lf 110511187370117) (lf 83568521404440) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716168319113) (lf 105563317338136) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044945627757707400) (lf 8855401035659521736776) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856716849) (lf 6789140491931134230550) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671480967) (lf 900827139401121836) (lf 10671480967) (lf 10671480967)) (node (lf 26941189333009) (lf 10469670940) (lf 26941189333009) (lf 26941189333009)) (node (lf 9076798002144061472918) (lf 10403102742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014640652350) (lf 2097232) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118207768879251) (lf 123151745450051) (lf 118207768879251) (lf 118207768879251)) (node (lf 105565532881048) (lf 6641602578033813061672) (lf 105565532881048) (lf 105565532881048)) (node (lf 140752589668568) (lf 107762542051396) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391789) (lf 1062950674377408560) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552453) (lf 5829873772398985314328) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736550504451858498) (lf 963865983540953134) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1080992019110232232) (lf 6051198666989325418510) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11476787339) (lf 864780749122306076) (lf 11476787339) (lf 11476787339)) (node (lf 15772016811) (lf 1008889885857841176) (lf 15772016811) (lf 15772016811)) (node (lf 15973531790) (lf 85221278613512) (lf 15973531790) (lf 15973531790)) (node (lf 140753663541480) (lf 127554355527716) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10035389090457605750792) (lf 1080959579020197934) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 91882494649641645491159056) (lf 7084306415907579953182) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48933972287513) (lf 13153894427) (lf 48933972287513) (lf 48933972287513)) (node (lf 3482023) (lf 17181868148) (lf 3482023) (lf 3482023))) (node (node (lf 31337759301641) (lf 8855121781696298680336) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564827) (lf 131952670539816) (lf 1564827) (lf 1564827)) (node (lf 1892515) (lf 130852286480464) (lf 1892515) (lf 1892515)) (node (lf 3473723) (lf 140751984590896) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4765048839) (lf 734173610343907344) (lf 4765048839) (lf 4765048839)) (node (lf 783718705347707014) (lf 7379409281792660979736) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 40136939708425) (lf 8265042163909842763828) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941739) (lf 7969732108252646506510) (lf 1941739) (lf 1941739))) (node (node (lf 86321394720901) (lf 864780749256523806) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125925) (lf 6420223628153316507676) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309182611) (lf 891797947766325260) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 13153894448) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 7379481342685233922078) (lf 64324987297813) (lf 64324987297813)) (node (lf 761939) (lf 891802896575283236) (lf 761939) (lf 761939)) (node (lf 3522833) (lf 7969822192339821985828) (lf 3522833) (lf 3522833))) (node (node (lf 119309428007061) (lf 7379409277394614468624) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685058221) (lf 7895990184446622285868) (lf 12685058221) (lf 12685058221)) (node (lf 15906709733) (lf 9127198728) (lf 15906709733) (lf 15906709733)) (node (lf 3211591) (lf 140750642348100) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 103364630364308) (lf 6641611572038928285712) (lf 103364630364308) (lf 103364630364308)) (node (lf 1441187619047702584) (lf 900814489111822380) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6912794663) (lf 828737103596027912) (lf 6912794663) (lf 6912794663))) (node (node (lf 79791760605869319544422404) (lf 878287699444989976) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 7084333434206809341976) (lf 57728185999397) (lf 57728185999397)) (node (lf 119310502125765) (lf 131956428636256) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507192090799) (lf 17181081620) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96216999387275) (lf 963877533915988008) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458745999) (lf 7895990175650529263644) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311441748119) (lf 1107970730014720014) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693418338862825560) (lf 134153572876356) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 810733705035423890) (lf 1008911880586788928) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4362543157) (lf 7896071241543333707806) (lf 4362543157) (lf 4362543157)) (node (lf 1827031) (lf 10402529328) (lf 1827031) (lf 1827031)) (node (lf 3522847) (lf 140748628820006) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 117657408552976) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 109962840309806) (lf 1630403) (lf 1630403)) (node (lf 7047028777) (lf 6051207673089068548108) (lf 7047028777) (lf 7047028777))) (node (node (lf 110512261177481) (lf 1008889885857701912) (lf 110512261177481) (lf 110512261177481)) (node (lf 828755251310133384) (lf 123155503644696) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15906414733) (lf 8855446079352376918102) (lf 15906414733) (lf 15906414733)) (node (lf 62129454063665) (lf 8560027923010472411158) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 1008900885470511148) (lf 1187857) (lf 1187857)) (node (lf 62125695688721) (lf 864776895999770652) (lf 62125695688721) (lf 62125695688721)) (node (lf 5973401685) (lf 882790749182656534) (lf 5973401685) (lf 5973401685)) (node (lf 17248952545) (lf 134154915053656) (lf 17248952545) (lf 17248952545))) (node (node (lf 118208171532435) (lf 1080981571400237142) (lf 118208171532435) (lf 118208171532435)) (node (lf 499755) (lf 95668786282536) (lf 499755) (lf 499755)) (node (lf 843877) (lf 1098986071620747332) (lf 843877) (lf 843877)) (node (lf 3408175) (lf 107757508788272) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 85772107743256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430052551) (lf 8855401021365870575662) (lf 14430052551) (lf 14430052551)) (node (lf 7449960491) (lf 9529851918) (lf 7449960491) (lf 7449960491))) (node (node (lf 24740957888523) (lf 85767544659996) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941055131661) (lf 8855446045267516456984) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 1098963530357309448) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 135250937036836) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724123619464) (lf 864790095440904244) (lf 79724123619464) (lf 79724123619464)) (node (lf 12148170899) (lf 6420241643651337650206) (lf 12148170899) (lf 12148170899)) (node (lf 6510288921) (lf 1269840) (lf 6510288921) (lf 6510288921)) (node (lf 3211529) (lf 7305658340891777351716) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 6641530507245635469328) (lf 48929945329673) (lf 48929945329673)) (node (lf 855787295240175770) (lf 7896107275837910876200) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1990851) (lf 1071975468972752984) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 8560172056890246201400) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355786375) (lf 774708755769425936) (lf 13355786375) (lf 13355786375)) (node (lf 1035923583015338118) (lf 8855148807692109463576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 1080962874132299828) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175177957) (lf 972855590743572494) (lf 16175177957) (lf 16175177957))) (node (node (lf 11611021453) (lf 900827138461597726) (lf 11611021453) (lf 11611021453)) (node (lf 846771849111306380) (lf 7895963154052764991516) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327403610133) (lf 1071941932861472780) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896983) (lf 15838576688) (lf 7986896983) (lf 7986896983))) (node (node (lf 29139004497941) (lf 688195) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 8855220868584682405918) (lf 101716973740197) (lf 101716973740197)) (node (lf 1826971) (lf 1098968479434702884) (lf 1826971) (lf 1826971)) (node (lf 3211543) (lf 8560172045895129923620) (lf 3211543) (lf 3211543))) (node (node (lf 972878684850667668) (lf 6420223621556246741008) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548461) (lf 7084360466799689891884) (lf 1548461) (lf 1548461)) (node (lf 16443613413) (lf 9127460872) (lf 16443613413) (lf 16443613413)) (node (lf 3457353) (lf 1153040265016705092) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 10551960982613777399830) (lf 783705505637187600) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197744825) (lf 1008900880974118956) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257831) (lf 882780299124572168) (lf 15638257831) (lf 15638257831))) (node (node (lf 92918464454791) (lf 878297595049787416) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128457) (lf 8264925054926368129048) (lf 57727649128457) (lf 57727649128457)) (node (lf 119310502125705) (lf 1080969471202066496) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943791) (lf 10066722838) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 878297596391964716) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260750) (lf 7084360458003596869660) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441649815) (lf 738675560972320788) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248985325) (lf 127556637229126) (lf 17248985325) (lf 17248985325))) (node (node (lf 1237015) (lf 109964249694280) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 7896107270340352737310) (lf 4362543145) (lf 4362543145)) (node (lf 53332555800657) (lf 17181138992) (lf 53332555800657) (lf 53332555800657)) (node (lf 3309861) (lf 8560262118987189125158) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 8855301925681393827856) (lf 1351717) (lf 1351717)) (node (lf 11953868501719538221060) (lf 131953073193006) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108608430249) (lf 9395896332) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7379454313395251101828) (lf 1080971123154092056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044936279962468488) (lf 7896071238244798824472) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1933452) (lf 698140414741495816) (lf 1933452) (lf 1933452)) (node (lf 13577312605488242360368) (lf 1153040261929697302) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 26939175854089) (lf 11677319203) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605713) (lf 900805693018800156) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287348761) (lf 1044920335768289302) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 134155988795496) (lf 3162371) (lf 3162371))) (node (node (lf 963857191877664914) (lf 6346364587667236257808) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 417835) (lf 8855220874082240544808) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 972886381565771846) (lf 1892581) (lf 1892581)) (node (lf 3211569) (lf 1044943972181000240) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 7895909108658213191704) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 12080283700) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 127552879132686) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 1008895937198424092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59927477723173) (lf 6641539521041959993372) (lf 59927477723173) (lf 59927477723173)) (node (lf 1513271052884049936) (lf 698139315498287116) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1108019665060905138) (lf 11140726822) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 9731932296) (lf 963869282075574307) (lf 9731932296) (lf 9731932296)) (node (lf 1482805) (lf 7379472335485979164702) (lf 1482805) (lf 1482805)) (node (lf 119311441666201) (lf 15838961772) (lf 119311441666201) (lf 119311441666201)) (node (lf 3195149) (lf 891802890870849572) (lf 3195149) (lf 3195149))) (node (node (lf 10330573028832560971784) (lf 702640712344371216) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362575901) (lf 1080956277062533160) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 140753461534830) (lf 7852597349) (lf 7852597349)) (node (lf 3522881) (lf 140749837041720) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 11208417415) (lf 11208417415)) (node (lf 22542605918217) (lf 7895963151853741735960) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 117660629778496) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175177901) (lf 90169885884436) (lf 16175177901) (lf 16175177901))) (node (node (lf 11611119757) (lf 963859941058854942) (lf 11611119757) (lf 11611119757)) (node (lf 1062952877763625100) (lf 6641602571436743295004) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400632852) (lf 698140415144149006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577872086) (lf 2097200) (lf 16577872086) (lf 16577872086))) (node (node (lf 46731190509573) (lf 14362894422) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025317) (lf 810734799982854174) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510321693) (lf 882796796832153638) (lf 6510321693) (lf 6510321693)) (node (lf 3490073) (lf 7969885242734605287460) (lf 3490073) (lf 3490073))) (node (node (lf 253979) (lf 756683907872915472) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 8264952087519248678956) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 135249057988616) (lf 16443547813) (lf 16443547813)) (node (lf 3244369) (lf 140750776565830) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90117) (lf 3539285) (lf 1108004263508508752) (lf 90117)) (node (lf 1286173) (lf 6641602564839673528336) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 117659287601196) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 747672308155727880) (lf 7047274567) (lf 7047274567))) (node (node (lf 40133315338247) (lf 107212048072720) (lf 40133315338247) (lf 40133315338247)) (node (lf 31338833174537) (lf 7084324427007554584600) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333810761) (lf 123158724870216) (lf 57730333810761) (lf 57730333810761)) (node (lf 1957999) (lf 108861583835156) (lf 1957999) (lf 1957999))) (node (node (lf 25840603766799) (lf 1080971123556745246) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049777679) (lf 7895981168451274506268) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106488855) (lf 882790748645785614) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986815065) (lf 134152767569976) (lf 7986815065) (lf 7986815065))) (node (node (lf 99516339626131) (lf 16107462768) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 109961766567966) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510338079) (lf 1071947981182058534) (lf 6510338079) (lf 6510338079)) (node (lf 3490077) (lf 8560262117887677497380) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3195235) (lf 1335443) (lf 1335443)) (node (lf 999903581552459926) (lf 7379508356586416799760) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922744) (lf 98967723868206) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577781927) (lf 1153030365385375752) (lf 16577781927) (lf 16577781927))) (node (node (lf 84122371432581) (lf 900803493190197272) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716168335497) (lf 810731501447970840) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906121) (lf 1008916274136907848) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129856946225) (lf 17181098006) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671480971) (lf 864785697394393132) (lf 10671480971) (lf 10671480971)) (node (lf 26941189365777) (lf 8855247889082935050268) (lf 26941189365777) (lf 26941189365777)) (node (lf 8191327264458147414166) (lf 85222083919892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17181802684) (lf 15838576720) (lf 17181802684) (lf 17181802684))) (node (node (lf 10256777027746147745798) (lf 117653516222531) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973658265) (lf 8265105202209998159902) (lf 101716973658265) (lf 101716973658265)) (node (lf 1585320401457315920) (lf 1044936279022436408) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309863) (lf 101160438923312) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 963849490866536464) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907571875973) (lf 900815588623450158) (lf 125907571875973) (lf 125907571875973)) (node (lf 1080992019110461608) (lf 738667307924226060) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1006739467) (lf 810737553593761820) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 8265042148516679974936) (lf 11611234443) (lf 11611234443)) (node (lf 16040845455) (lf 828747552714588168) (lf 16040845455) (lf 16040845455)) (node (lf 141303419347177) (lf 108862657576996) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 44533509398541) (lf 963877534318641198) (lf 44533509398541) (lf 44533509398541)) (node (lf 62125695639569) (lf 6346436652957855711262) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510288981) (lf 11141341222) (lf 6510288981) (lf 6510288981)) (node (lf 3260675) (lf 135255903092846) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 7379382255796850196496) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 109962437656616) (lf 1548443) (lf 1548443)) (node (lf 1925351) (lf 140750777180230) (lf 1925351) (lf 1925351)) (node (lf 3522869) (lf 1071975465952673840) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764852231) (lf 3539327) (lf 4764852231) (lf 4764852231)) (node (lf 10847144907794593103878) (lf 6641539518842936737816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 8265006135112823734324) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639371844329701420) (lf 6789140487533087719438) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 95118293049483) (lf 10940039198) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238059478307651596) (lf 7895918118056491204636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5704933395) (lf 85221546786828) (lf 5704933395) (lf 5704933395)) (node (lf 16443662517) (lf 135251071254566) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013723795) (lf 1080962874132160564) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 6641611579735509680158) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008925627905540248) (lf 90170355744804) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293455) (lf 1107975676205858852) (lf 3293455) (lf 3293455))) (node (node (lf 119307280507017) (lf 6641539514444890226704) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559213) (lf 95669054717996) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 78074452492296) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 1153030369411907652) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 1106053) (lf 1106053)) (node (lf 10478164998020038606860) (lf 7895981161854204739600) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581121) (lf 7896071249239915102252) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 972852292208689160) (lf 7449927719) (lf 7449927719))) (node (node (lf 79790579942186610048679940) (lf 1080943082922860560) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 8855211858086892765208) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485877828) (lf 16107044948) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927727) (lf 129752305074196) (lf 7449927727) (lf 7449927727))) (node (node (lf 9961448974183116652550) (lf 11275624488) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384971407) (lf 95667980976156) (lf 131403384971407) (lf 131403384971407)) (node (lf 103366625961301253300994070) (lf 1044920335231418382) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852597305) (lf 13153992772) (lf 7852597305) (lf 7852597305))) (node (node (lf 99516339626117) (lf 105564055699520) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 131951999451166) (lf 1515577) (lf 1515577)) (node (lf 15101321431) (lf 101165472088112) (lf 15101321431) (lf 15101321431)) (node (lf 3440927) (lf 972868784883105830) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 105562780467216) (lf 319523) (lf 319523)) (node (lf 614467) (lf 8264952088618760306734) (lf 614467) (lf 614467)) (node (lf 7584161865) (lf 8560262102494514708488) (lf 7584161865) (lf 7584161865))) (node (node (lf 110512261111941) (lf 107212584943640) (lf 110512261111941) (lf 110512261111941)) (node (lf 128105521160357) (lf 109961363914776) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044953874296258696) (lf 1008923970718318676) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129722695761) (lf 7231862349700968775702) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222791) (lf 94568939421740) (lf 11745222791) (lf 11745222791)) (node (lf 62125695688745) (lf 117658213859356) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798001593970114710) (lf 738675561106538518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014640521278) (lf 127557845188696) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 87421443301511) (lf 131948912214051) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716906541208) (lf 774711500521963560) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101313240) (lf 972885282054144068) (lf 15101313240) (lf 15101313240)) (node (lf 3457325) (lf 1071957873766367280) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 6346382606463792283672) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027664485213765386246) (lf 1008901980485746734) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1080992018976014504) (lf 6051207674188580175886) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 765696608578928779) (lf 900805692213452828) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 15771984011) (lf 1080947480969510936) (lf 15771984011) (lf 15771984011)) (node (lf 15973728398) (lf 972862740790706184) (lf 15973728398) (lf 15973728398)) (node (lf 7986913395) (lf 129753378816036) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035389090457605734408) (lf 12080930868) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1466419) (lf 7379454321087469649950) (lf 1466419) (lf 1466419)) (node (lf 5973385241) (lf 13154607172) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 17181884534) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 5829873768000938803216) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466539) (lf 864783493069537320) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 134150821412944) (lf 1990891) (lf 1990891)) (node (lf 3522875) (lf 140753058463792) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9597689991) (lf 711647910458277904) (lf 9597689991) (lf 9597689991)) (node (lf 1035923583082487970) (lf 711652309645639704) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 48933703852103) (lf 8855337974269622157364) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726061) (lf 8560027918612425900046) (lf 15906726061) (lf 15906726061))) (node (node (lf 95117487743109) (lf 864777994370547742) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 92369446043676) (lf 130303739125901) (lf 130303739125901)) (node (lf 1089988771729391762) (lf 85221547048972) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 974963) (lf 655408) (lf 974963) (lf 974963))) (node (node (lf 29139004465171) (lf 13423108168) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 783713202218582046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778323) (lf 972867689868099620) (lf 778323) (lf 778323)) (node (lf 3178773) (lf 8560118002699601379364) (lf 3178773) (lf 3178773))) (node (node (lf 119309428007049) (lf 711647911599128592) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058205) (lf 8264925065921484406828) (lf 12685058205) (lf 12685058205)) (node (lf 16443580645) (lf 101164197019656) (lf 16443580645) (lf 16443580645)) (node (lf 3227975) (lf 8560262135479863541828) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 103364630364300) (lf 95667175669776) (lf 103364630364300) (lf 103364630364300)) (node (lf 1441187619047702576) (lf 7896107278036934131756) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040927463) (lf 7969822176946659196936) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760605869320014209030) (lf 734173610880778264) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 7379481339386699038744) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 900825484228100160) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194343) (lf 972858889278455828) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 1008898686447255592) (lf 9731956875) (lf 9731956875)) (node (lf 855780147877691534) (lf 8264925057125391384604) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122610110881991) (lf 140747891392526) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693418338862694456) (lf 135253084520516) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 810731505810817156) (lf 1080969471201902627) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639465) (lf 8265006123018195828766) (lf 3825639465) (lf 3825639465)) (node (lf 14967038111) (lf 118757658394672) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 8560118003799113007142) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 123154966773776) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 11677630510) (lf 1728707) (lf 1728707)) (node (lf 108807456308923179341512744) (lf 90169349013516) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110512261243017) (lf 1008913529116033048) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044936279962468516) (lf 131951596797976) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1933508) (lf 698134917183275016) (lf 1933508) (lf 1933508)) (node (lf 13577312605488510992464) (lf 8781388851895389683734) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9346855575561) (lf 1080958476085461027) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605737) (lf 7896071240443822080028) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106603545) (lf 891797948437413910) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248952513) (lf 135254426697816) (lf 17248952513) (lf 17248952513))) (node (node (lf 118208171532423) (lf 5756068777307456864272) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 7379481348182792060968) (lf 516147) (lf 516147)) (node (lf 876645) (lf 1107993270875504708) (lf 876645) (lf 876645)) (node (lf 3457327) (lf 972885277557686320) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113757855906) (lf 7084252369413516525592) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503794375) (lf 8855446057362144362542) (lf 15503794375) (lf 15503794375)) (node (lf 16040960235) (lf 101164599672846) (lf 16040960235) (lf 16040960235))) (node (node (lf 24740152582149) (lf 107212853379100) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941055082509) (lf 6198817663272125448220) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843385361) (lf 1107970729612066824) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880275) (lf 17181212708) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724123619464) (lf 900818886352863267) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308936883) (lf 6641602572536254922782) (lf 16308936883) (lf 16308936883)) (node (lf 5973286937) (lf 14496235547) (lf 5973286937) (lf 5973286937)) (node (lf 3227913) (lf 7969741127546529169444) (lf 3227913) (lf 3227913))) (node (node (lf 48932092846101) (lf 85771570872336) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 8855337967672552390696) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 1071984265065775208) (lf 1990819) (lf 1990819)) (node (lf 3440961) (lf 891813886658396216) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134610055) (lf 774698305241579536) (lf 10134610055) (lf 10134610055)) (node (lf 1384489) (lf 92369177608216) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 8855401024664405458996) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057823917) (lf 1098956382188994574) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95118293049477) (lf 89620801552414) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763674276) (lf 8264898035527627112476) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135043605) (lf 1098963530625744908) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798679) (lf 15972810800) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 1597524) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740181) (lf 98966650126366) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728667) (lf 1107975678689460260) (lf 1728667) (lf 1728667)) (node (lf 3277079) (lf 8707745998485074772004) (lf 3277079) (lf 3277079))) (node (node (lf 972878684850667656) (lf 92368640737296) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548445) (lf 7379508371979579588652) (lf 1548445) (lf 1548445)) (node (lf 15906676933) (lf 118756383326216) (lf 15906676933) (lf 15906676933)) (node (lf 3293515) (lf 9003056050843736145988) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777399822) (lf 7895990169053459496976) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624304824) (lf 1080958476085788716) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577847527) (lf 7969876220142187741192) (lf 16577847527) (lf 16577847527))) (node (node (lf 110510650499207) (lf 810737553325326360) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999369) (lf 8855220865286147522584) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 8265105220901695832128) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911023) (lf 101165136543766) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938927759) (lf 810742501865848876) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176664227982) (lf 7379508363183486566428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 747682760227078164) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248919741) (lf 135253218738246) (lf 17248919741) (lf 17248919741))) (node (node (lf 17044108140563) (lf 963880277192015939) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362543129) (lf 8855337962174994251806) (lf 4362543129) (lf 4362543129)) (node (lf 12986944728738600517712) (lf 882806692436803640) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326245) (lf 8781623047872106397734) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 900799095949033488) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940559313576148996) (lf 864786791604420654) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789388457) (lf 129751768203276) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379454317793297612932) (lf 878288799225069596) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044936279962452104) (lf 8265006119719660945432) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15839297676) (lf 10402988040) (lf 15839297676) (lf 15839297676)) (node (lf 13577312604388730732592) (lf 91270471270436) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 44531361898505) (lf 11678277678) (lf 44531361898505) (lf 44531361898505)) (node (lf 62126769446957) (lf 963856087936303132) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973401673) (lf 1071941933532561430) (lf 5973401673) (lf 5973401673)) (node (lf 3187075) (lf 135255500439656) (lf 3187075) (lf 3187075))) (node (node (lf 963853893275631750) (lf 6420151563962208682000) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11584834534455200006170) (lf 7379508369780556333096) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1925349) (lf 1044943975603830854) (lf 1925349) (lf 1925349)) (node (lf 3244337) (lf 118753162035248) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 8264843990133075312664) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 123157382692916) (lf 14430036103) (lf 14430036103)) (node (lf 62129722662957) (lf 130851414065166) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9887652990688889487364) (lf 1080971123422527516) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 86871887822876) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396716473473078722576) (lf 698140415009931276) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2007157) (lf 118758396592166) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 1008905283517022260) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579237) (lf 774706002963824670) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709622395033) (lf 15973179502) (lf 123709622395033) (lf 123709622395033)) (node (lf 3244301) (lf 972867685371478052) (lf 3244301) (lf 3244301))) (node (node (lf 84122774184073) (lf 8855139796094808195088) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074925) (lf 8265105207707556298792) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 140753998405750) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 8560262128882793775160) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 13087408144) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241189) (lf 8264898033328603856920) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 123158187999296) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941733) (lf 91269397528596) (lf 1941733) (lf 1941733))) (node (node (lf 6346382602072256233604) (lf 963877533244899358) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 94568469331996) (lf 1433647) (lf 1433647)) (node (lf 102762974708232082422267924) (lf 10403037198) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 135805928259798) (lf 108863999754296) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 46732801187861) (lf 15033172003) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 7896017198347805163550) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820701) (lf 891803996086911014) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 8560181053094384680996) (lf 3375389) (lf 3375389))) (node (node (lf 1286299) (lf 7895963147455695224848) (lf 1286299) (lf 1286299)) (node (lf 532543) (lf 8855247897879028072492) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 17180983304) (lf 15369543845) (lf 15369543845)) (node (lf 3375445) (lf 1153040265150922822) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 140751984590928) (lf 90119)) (node (lf 10478020865789331144716) (lf 94567664025616) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575583) (lf 123156845821996) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 6789149491433807593480) (lf 7047274535) (lf 7047274535))) (node (node (lf 22541666230281) (lf 963877532305375248) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999399) (lf 774702704428941336) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933703852041) (lf 131954818023496) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584211051) (lf 9932767252) (lf 7584211051) (lf 7584211051))) (node (node (lf 25840603750411) (lf 774711505823563816) (lf 25840603750411) (lf 25840603750411)) (node (lf 91277957943850287122169894) (lf 8264916049926136627228) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 65426915254295) (lf 891797947900542990) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986815033) (lf 135252279214136) (lf 7986815033) (lf 7986815033))) (node (node (lf 86321931657349) (lf 16107724912) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 10603888670) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778327) (lf 1098969578946330662) (lf 778327) (lf 778327)) (node (lf 3522845) (lf 8707836070477622345764) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (node (lf 999903581552459918) (lf 810727103401459728) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441906360) (lf 7084360467899201519662) (lf 140750441906360) (lf 140750441906360)) (node (lf 15503777959) (lf 972852292208951304) (lf 15503777959) (lf 15503777959))) (node (node (lf 92918464454789) (lf 900827138058944536) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160359) (lf 7896017195049270280216) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044953874296258756) (lf 1080973869248577608) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129856913489) (lf 6125057705276382412822) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745222795) (lf 900814494413422636) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688749) (lf 105563585773596) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571222) (lf 1044920335634071572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16376496316) (lf 15972810832) (lf 16376496316) (lf 16376496316))) (node (node (lf 10256777031044682629126) (lf 117660831105108) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115288604825) (lf 8855401012569777553438) (lf 106115288604825) (lf 106115288604825)) (node (lf 1585320401323098192) (lf 1071957876786708536) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326247) (lf 972878680487821360) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3539313) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 1008885487811330064) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 7896107279136445759534) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8855486620552901755048) (lf 738667310071709708) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9597722763) (lf 10940022812) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 8855337958876459368472) (lf 15772000427) (lf 15772000427)) (node (lf 15973728454) (lf 882790748243132424) (lf 15973728454) (lf 15973728454)) (node (lf 132507124990184) (lf 11006509092) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 44533509398537) (lf 1008901984982138926) (lf 44533509398537) (lf 44533509398537)) (node (lf 62126769446929) (lf 6420223629252828135454) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287332377) (lf 1269808) (lf 53332287332377) (lf 53332287332377)) (node (lf 3350935) (lf 17181818990) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301653) (lf 684626313834856464) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 117659019165736) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 118757658394704) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 1098997064119550000) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617434119) (lf 878285499884830736) (lf 2617434119) (lf 2617434119)) (node (lf 96218610196615) (lf 86871619387416) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166964805) (lf 8855301945472603127860) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177963) (lf 7231862345302922264590) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537246859) (lf 10603749406) (lf 10537246859) (lf 10537246859)) (node (lf 90673421238059478307602444) (lf 8264852999531353325596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16309215443) (lf 828747552983023628) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 17181229094) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161207443) (lf 12886237248) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 95668115193886) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159866572952) (lf 828752501791981604) (lf 123159866572952) (lf 123159866572952)) (node (lf 3408145) (lf 140748494602276) (lf 3408145) (lf 3408145))) (node (node (lf 101715094446217) (lf 86871082516496) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559197) (lf 7084333445201925619756) (lf 12953559197) (lf 12953559197)) (node (lf 7852564517) (lf 90169080578056) (lf 7852564517) (lf 7852564517)) (node (lf 3342661) (lf 972885277557784644) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 85837127663780156267462668) (lf 8264916043329066860560) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806208975238779568176) (lf 8265006130714777223212) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798663) (lf 140746615554056) (lf 7986798663) (lf 7986798663))) (node (node (lf 79791760533807327459983364) (lf 1080971122617221136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 6641611576436974796824) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877768) (lf 123159664394326) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13503521126143666995246) (lf 134150351650836) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9961448981879765196806) (lf 13087604776) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 105015105872015) (lf 7084333436405832597532) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038939215151126) (lf 1071941932995690510) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852466233) (lf 118760409858116) (lf 7852466233) (lf 7852466233))) (node (node (lf 6641530511650192507012) (lf 105558753960000) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542185) (lf 7379562407478526738462) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843423) (lf 107762541953072) (lf 1843423) (lf 1843423)) (node (lf 3473695) (lf 1044926379994775590) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 352291) (lf 109960827043856) (lf 352291) (lf 352291)) (node (lf 680003) (lf 8855247898978539700270) (lf 680003) (lf 680003)) (node (lf 7584161833) (lf 1153040260990173192) (lf 7584161833) (lf 7584161833))) (node (node (lf 92919001391241) (lf 963877532842246168) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447385737) (lf 10201235480) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044953874296242312) (lf 1080981565829988436) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129722695729) (lf 7305649325995941199894) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745353871) (lf 94563637682220) (lf 11745353871) (lf 11745353871)) (node (lf 35737416622097) (lf 123155772080156) (lf 35737416622097) (lf 35737416622097)) (node (lf 1777753) (lf 747682760361295894) (lf 1777753) (lf 1777753)) (node (lf 210014103650366) (lf 129756868477016) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 118208171548823) (lf 131948912214083) (lf 118208171548823) (lf 118208171548823)) (node (lf 105565532782744) (lf 7895981175048344272936) (lf 105565532782744) (lf 105565532782744)) (node (lf 140752589668568) (lf 1044942876092203076) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522861) (lf 140749836845104) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 6420169582758764707864) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 1080959575597416494) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449976939) (lf 90169483231246) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 900827138327379996) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 8265105198911463276568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130856783495310) (lf 1044920334828765192) (lf 130856783495310) (lf 130856783495310)) (node (lf 16577896691) (lf 130852890460196) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 13087703092) (lf 79724190736521) (lf 79724190736521)) (node (lf 3557187603) (lf 756691604454309918) (lf 3557187603) (lf 3557187603)) (node (lf 6510288969) (lf 13288128539) (lf 6510288969) (lf 6510288969)) (node (lf 3547567) (lf 747687701318516772) (lf 3547567) (lf 3547567))) (node (node (lf 48932092846103) (lf 6346382602065745772560) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466523) (lf 8265006128515753967656) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 17181139024) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 140753461166128) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 878288798419763216) (lf 10134560903) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 7895918115857467949080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874311) (lf 963869282075836468) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726061) (lf 9002749776382260445198) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731940485) (lf 900806791724818462) (lf 9731940485) (lf 9731940485)) (node (lf 130303739076749) (lf 7084306414808068325404) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610181) (lf 972862741059141644) (lf 64327403610181) (lf 64327403610181)) (node (lf 974951) (lf 14496235568) (lf 974951) (lf 974951))) (node (node (lf 46731190509587) (lf 13423370312) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568025198314593337364) (lf 7895990176750040891422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765570287955020955674) (lf 1044925283906158628) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3277077) (lf 7305793448880598712356) (lf 3277077) (lf 3277077))) (node (node (lf 828746454143238280) (lf 8855148803294062952464) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548469) (lf 8855220876281263800364) (lf 1548469) (lf 1548469)) (node (lf 15638241477) (lf 107761266884616) (lf 15638241477) (lf 15638241477)) (node (lf 3293511) (lf 8707836088069808390212) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 846763051944411276) (lf 7084333429808762830864) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1441187619047669808) (lf 8855337969871575646252) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16577798375) (lf 8560117987306438590472) (lf 16577798375) (lf 16577798375))) (node (node (lf 79791760605869320014209028) (lf 756694357796782104) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31339370061833) (lf 783709903683698712) (lf 31339370061833) (lf 31339370061833)) (node (lf 110514274869385) (lf 963875879145603136) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192058031) (lf 972858889278717972) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87420906365063) (lf 1080956280485314600) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664260774) (lf 8855220867485170778140) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 122610110881943) (lf 698140415546802196) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693418338057388088) (lf 13288210502) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 810733704834072708) (lf 1080969474624847936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825639449) (lf 8855301933377975222302) (lf 3825639449) (lf 3825639449)) (node (lf 1826975) (lf 127553751547952) (lf 1826975) (lf 1826975)) (node (lf 3195173) (lf 7969876236634862157862) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 2483134469) (lf 2483134469)) (node (lf 1400995) (lf 131951059927056) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 117659421818926) (lf 1613893) (lf 1613893)) (node (lf 132506789404873) (lf 9395634188) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6198790635083801870468) (lf 1080953530968047640) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044928033423917192) (lf 7379562404179991855128) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1605772) (lf 698136016694919176) (lf 1605772) (lf 1605772)) (node (lf 13577312605488510992432) (lf 972859988790083606) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 26939175854093) (lf 1080958479508570156) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941055115281) (lf 8265006121918684200988) (lf 26941055115281) (lf 26941055115281)) (node (lf 53332287348809) (lf 85222218137622) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248821441) (lf 17181638744) (lf 17248821441) (lf 17248821441))) (node (node (lf 711652314142883974) (lf 5829855753602429288464) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 516139) (lf 783718699776720936) (lf 516139) (lf 516139)) (node (lf 876647) (lf 140750642962500) (lf 876647) (lf 876647)) (node (lf 3506479) (lf 1044942872669356080) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 7379400274593406222360) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 105565196386356) (lf 13490512007) (lf 13490512007)) (node (lf 16040943787) (lf 9530114062) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957921293) (lf 963859940924637212) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416805) (lf 6346391615862070296604) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192721) (lf 140747891343368) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 11140464678) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731948684) (lf 900818886352986164) (lf 9731948684) (lf 9731948684)) (node (lf 16308920467) (lf 94568603549726) (lf 16308920467) (lf 16308920467)) (node (lf 123709622509769) (lf 14496784472) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293449) (lf 8560036937906308562980) (lf 3293449) (lf 3293449))) (node (node (lf 48932092846089) (lf 7084252365015470014480) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575925) (lf 963862685006069800) (lf 4362575925) (lf 4362575925)) (node (lf 8929278100447367282850) (lf 1099009161364930670) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473729) (lf 8560181064089500958776) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208351879) (lf 783715955024183312) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663461) (lf 7379454317788934766616) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259986953) (lf 109964048269376) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974509) (lf 8781623034677966864398) (lf 1974509) (lf 1974509))) (node (node (lf 10537246853) (lf 86867056287774) (lf 10537246853) (lf 10537246853)) (node (lf 1062944631225090188) (lf 8855193845887406506012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632900) (lf 1107970729880502284) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805928259798) (lf 16375513136) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 46732801155093) (lf 14362632278) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573477) (lf 7084360459103108497438) (lf 134702322573477) (lf 134702322573477)) (node (lf 14899888282) (lf 140748495478820) (lf 14899888282) (lf 14899888282)) (node (lf 3408153) (lf 9002893903664964468772) (lf 3408153) (lf 3408153))) (node (node (lf 972878684850651272) (lf 7084306408210998558736) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564735) (lf 810742496564248620) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 127552476479496) (lf 15906676901) (lf 15906676901)) (node (lf 3178833) (lf 9076843027138708570180) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 105014031999119) (lf 8855220860888101011472) (lf 105014031999119) (lf 105014031999119)) (node (lf 1153027620231151800) (lf 8265105209906579554348) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 8560172030501967134728) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001325703) (lf 10939990040) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168335525) (lf 98966247473176) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906181) (lf 8855401031261475225664) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080995317913796782) (lf 108861718052886) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10671497359) (lf 11543085091) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959233624260750) (lf 810733700471226396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609976533143) (lf 85222083657748) (lf 122609976533143) (lf 122609976533143)) (node (lf 17181868268) (lf 17181491270) (lf 17181868268) (lf 17181868268))) (node (node (lf 47830433718291) (lf 1080973874818842696) (lf 47830433718291) (lf 47830433718291)) (node (lf 3825541145) (lf 963857187447930910) (lf 3825541145) (lf 3825541145)) (node (lf 12986944728738600517712) (lf 891813891691561016) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162407) (lf 1153040263003439142) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 7896107262643771342864) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 7896071250339426730030) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474212521) (lf 134149814779916) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379454317793767399558) (lf 756694358065217564) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3154485291) (lf 8855301930079440338968) (lf 3154485291) (lf 3154485291)) (node (lf 16040845511) (lf 738675560167014408) (lf 16040845511) (lf 16040845511)) (node (lf 132507192107241) (lf 11006246948) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44533509398543) (lf 864786796906020910) (lf 44533509398543) (lf 44533509398543)) (node (lf 62125695672337) (lf 1080949679992766492) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106505241) (lf 1098963531296833558) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195139) (lf 17181769832) (lf 3195139) (lf 3195139))) (node (node (lf 963857191877664902) (lf 6641512492847125954576) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1564861) (lf 8264952085320225423400) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 1071965573368102982) (lf 1990885) (lf 1990885)) (node (lf 3195187) (lf 127550328799280) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (node (lf 10846892702916925472774) (lf 8855139800492854706200) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15503777927) (lf 131953475846196) (lf 15503777927) (lf 15503777927)) (node (lf 1639371844329750628) (lf 135249460641806) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 86321394720907) (lf 756694358199435294) (lf 86321394720907) (lf 86321394720907)) (node (lf 90671650296583557193433100) (lf 7084261378811794538524) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1728595) (lf 10403020812) (lf 1728595) (lf 1728595)) (node (lf 64329148440629) (lf 127554489745446) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3422740499) (lf 1008905279020490804) (lf 3422740499) (lf 3422740499)) (node (lf 31339638579221) (lf 7895981169550786134046) (lf 31339638579221) (lf 31339638579221)) (node (lf 123159866687688) (lf 16510050422) (lf 123159866687688) (lf 123159866687688)) (node (lf 3162383) (lf 1044925280483147812) (lf 3162383) (lf 3162383))) (node (node (lf 101715094462613) (lf 6198817656675055681552) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074909) (lf 8855401018067335692328) (lf 4094074909) (lf 4094074909)) (node (lf 7047258149) (lf 76974940848136) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 891820483728162884) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 864780748316999696) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061863) (lf 8855193843688383250456) (lf 31339370061863) (lf 31339370061863)) (node (lf 57730333745221) (lf 131954281152576) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676909) (lf 9932505108) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 1008895937332641822) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 7084324429206577840156) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400518164) (lf 738675560569667598) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577773782) (lf 12348686392) (lf 16577773782) (lf 16577773782))) (node (node (lf 83418980840614172431630340) (lf 15033720928) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 8264952079822667284510) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826911) (lf 91269867634726) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 8707755005684329529380) (lf 3391773) (lf 3391773))) (node (node (lf 1302683) (lf 8264898028930557345808) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 105564659515436) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 738665108900970504) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 1044953867785797712) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155659) (lf 3424599) (lf 1153056759033544792) (lf 155659)) (node (lf 10478164980977407000588) (lf 7084324422609508073488) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819226783) (lf 131952938975276) (lf 12819226783) (lf 12819226783)) (node (lf 7986864231) (lf 7969741112153366380552) (lf 7986864231) (lf 7986864231))) (node (node (lf 40133852274697) (lf 1080943082922598416) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 7895981166252251250712) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 14362001492) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584210991) (lf 118757188632596) (lf 7584210991) (lf 7584210991))) (node (node (lf 25840603750407) (lf 878296496611885096) (lf 25840603750407) (lf 25840603750407)) (node (lf 91277957943850287122169870) (lf 8855211860285916020764) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426780905495) (lf 85221681266702) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986683961) (lf 17181376568) (lf 7986683961) (lf 7986683961))) (node (node (lf 99516339658901) (lf 900827140743299136) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 117658348077086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376054815) (lf 1107976778201088038) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 9076770951952484466724) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 8264952072126085890064) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 810743596075876398) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 1044909887320621064) (lf 1908841) (lf 1908841))) (node (node (lf 92919001325701) (lf 89620398899224) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402121) (lf 8855247886883911794712) (lf 128104447402121) (lf 128104447402121)) (node (lf 972888033719779464) (lf 8265105225299742343240) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856913457) (lf 738672805482364950) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 96217938911367) (lf 900814488306475052) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622121) (lf 109961632350236) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076770979996205891734) (lf 1071941933398343700) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640652382) (lf 16509747280) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 87421443301523) (lf 123156241842260) (lf 87421443301523) (lf 87421443301523)) (node (lf 105565532881064) (lf 6420241649148895789096) (lf 105565532881064) (lf 105565532881064)) (node (lf 141302345490649) (lf 891820488761327684) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244331) (lf 1044936275599491120) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 99517413531813) (lf 1080943082922999824) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 8855337970971087274030) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 747674507178983436) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476770955) (lf 10469531676) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 963853888913047576) (lf 11745452171) (lf 11745452171)) (node (lf 14899789966) (lf 891797947497889800) (lf 14899789966) (lf 14899789966)) (node (lf 140753663541484) (lf 118758262374436) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10035389090457605750796) (lf 1008913530592428078) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 91882494582086001678942224) (lf 92369580261406) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5973385289) (lf 12349300792) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 135256305746036) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346069) (lf 7895891089861657165840) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564843) (lf 123156577386536) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 127553751547984) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 1108004263508508720) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764917767) (lf 878287698908119056) (lf 4764917767) (lf 4764917767)) (node (lf 127005338443943) (lf 7084261376612771282968) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 900818887158333492) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057873069) (lf 7305649321597894688782) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11610988683) (lf 13087522846) (lf 11610988683) (lf 11610988683)) (node (lf 95119232770189) (lf 8855148809891132719132) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 882790748511567884) (lf 14430134419) (lf 14430134419)) (node (lf 134706416615604) (lf 12348489776) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7748434236364146507923) (lf 12885450816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 7084333437505344225310) (lf 64325255864341) (lf 64325255864341)) (node (lf 778333) (lf 882795697320525860) (lf 778333) (lf 778333)) (node (lf 3457297) (lf 7305739405685070168100) (lf 3457297) (lf 3457297))) (node (node (lf 119307280490633) (lf 7084261372214724771856) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581245) (lf 783720898799976492) (lf 1581245) (lf 1581245)) (node (lf 6778560549) (lf 91268592222216) (lf 6778560549) (lf 6778560549)) (node (lf 3162439) (lf 1044942872669454404) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 86321998758028) (lf 8855211853688846254096) (lf 86321998758028) (lf 86321998758028)) (node (lf 11806208975238779568176) (lf 8855301941074556616748) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798631) (lf 7305739390291907379208) (lf 7986798631) (lf 7986798631))) (node (node (lf 79791760605864921497911300) (lf 734172511369134104) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 95667712540696) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485861384) (lf 131955757547606) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175194347) (lf 135249863294996) (lf 16175194347) (lf 16175194347))) (node (node (lf 87420906365067) (lf 92369916166184) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384938639) (lf 783712102706954268) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748167) (lf 1098963530759962638) (lf 119311441748167) (lf 119311441748167)) (node (lf 7047159865) (lf 127556503011396) (lf 7047159865) (lf 7047159865))) (node (node (lf 702645114753925252) (lf 963875884313002048) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35737953542169) (lf 864777995511398430) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101321375) (lf 108862053597232) (lf 15101321375) (lf 15101321375)) (node (lf 3490079) (lf 1107976775717486630) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3195245) (lf 2483101701) (lf 2483101701)) (node (lf 417827) (lf 9664364560) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 105564793733166) (lf 1614019) (lf 1614019)) (node (lf 62129453998121) (lf 78074720927756) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110511187435657) (lf 1008895936929988632) (lf 110511187435657) (lf 110511187435657)) (node (lf 128105521160329) (lf 117657945423896) (lf 128105521160329) (lf 128105521160329)) (node (lf 1486246156182241290) (lf 1080987063388209236) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 62129722499121) (lf 7969732112650693017622) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6420178585566483398790) (lf 963877534184423468) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62126769446959) (lf 131951865233436) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287348821) (lf 85222217875478) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720439936224313406) (lf 130856380121176) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 118207768879239) (lf 131954482479188) (lf 118207768879239) (lf 118207768879239)) (node (lf 516157) (lf 8264916056523206393896) (lf 516157) (lf 516157)) (node (lf 17181712606) (lf 1071964473856475204) (lf 17181712606) (lf 17181712606)) (node (lf 3359023) (lf 891820483057057840) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 6641530511643681980440) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 8265105211006091182126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960523) (lf 91268994875406) (lf 7449960523) (lf 7449960523))) (node (node (lf 15944059559947) (lf 89620667334684) (lf 15944059559947) (lf 15944059559947)) (node (lf 1417261) (lf 8855401009271242670104) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 1071941932593037320) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662547) (lf 134151425392676) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724123619464) (lf 864790088797028387) (lf 79724123619464) (lf 79724123619464)) (node (lf 11289920812058490978322) (lf 8855193846986918133790) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 53332287234073) (lf 13288824902) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178761) (lf 6789149506826970382372) (lf 3178761) (lf 3178761))) (node (node (lf 31337759285257) (lf 6420169578360718196752) (lf 31337759285257) (lf 31337759285257)) (node (lf 1400987) (lf 900812290088566824) (lf 1400987) (lf 1400987)) (node (lf 1925283) (lf 1044953871208480856) (lf 1925283) (lf 1925283)) (node (lf 3375425) (lf 140753998102576) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208302727) (lf 878294295977984016) (lf 11208302727) (lf 11208302727)) (node (lf 1035920284480454790) (lf 8264852997332330070040) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535120453641) (lf 1008905279020630068) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177957) (lf 7969741115451901263886) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537279629) (lf 900806791725080606) (lf 10537279629) (lf 10537279629)) (node (lf 130304812884109) (lf 756690504942682140) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933972254741) (lf 1044920335097200652) (lf 48933972254741) (lf 48933972254741)) (node (lf 974935) (lf 15570108464) (lf 974935) (lf 974935))) (node (node (lf 46732801122323) (lf 1335380) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025198314593222676) (lf 8264925058224903012382) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1827027) (lf 1071946881670430756) (lf 1827027) (lf 1827027)) (node (lf 3162391) (lf 7969876235535350530084) (lf 3162391) (lf 3162391))) (node (node (lf 972861642219094152) (lf 6346436645261274316816) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12684992669) (lf 98967589650476) (lf 12684992669) (lf 12684992669)) (node (lf 15638241445) (lf 108860778528776) (lf 15638241445) (lf 15638241445)) (node (lf 3342663) (lf 8781623064364780814404) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 1302559) (lf 7379481334988652527632) (lf 1302559) (lf 1302559)) (node (lf 1441187618913452080) (lf 963864884029325356) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638257863) (lf 7305793433487435923464) (lf 15638257863) (lf 15638257863))) (node (node (lf 84122371432583) (lf 774708756306296856) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728186064937) (lf 7895990173451506008088) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668906183) (lf 1008911876090396736) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175194287) (lf 90170020102166) (lf 16175194287) (lf 16175194287))) (node (node (lf 96216999387271) (lf 783720904101576748) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071952929991475342) (lf 98966515908636) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415303) (lf 10403086356) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693417238545760312) (lf 118760544075846) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 810733705035423876) (lf 109956800512067) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 35737953443865) (lf 900806792530427934) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843297) (lf 130852286480432) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 972868784883367974) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 864770298930003984) (lf 1466531) (lf 1466531)) (node (lf 46734143692805) (lf 123156980039726) (lf 46734143692805) (lf 46734143692805)) (node (lf 132506789404841) (lf 101164465455116) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379382255801213173892) (lf 1080947480969371672) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 864774696976515096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15839297676) (lf 698139315229851656) (lf 15839297676) (lf 15839297676)) (node (lf 13577312605488510795824) (lf 1107967979624464406) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 44531361898509) (lf 1080958476085649452) (lf 44531361898509) (lf 44531361898509)) (node (lf 62125695672361) (lf 8855301932278463594524) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510288983) (lf 972862741730230294) (lf 6510288983) (lf 6510288983)) (node (lf 141303352131776) (lf 130857453863016) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 7895918115861830975622) (lf 6198790635077291409424) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516123) (lf 8264925063722461151272) (lf 516123) (lf 516123)) (node (lf 106994141370981130044981282) (lf 108862053679174) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178801) (lf 108857020432432) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 702645110390882328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118210990497927) (lf 109963242962996) (lf 118210990497927) (lf 118210990497927)) (node (lf 130857723322538) (lf 118756785979406) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 24740957888517) (lf 963877533110681628) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926672416781) (lf 6420178592157042720796) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513262256791027728) (lf 698136016963354636) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16309182643) (lf 101166210285606) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731948680) (lf 98966985932852) (lf 9731948680) (lf 9731948680)) (node (lf 1089970077883973778) (lf 7084324430306089467934) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 123709622509721) (lf 15570526312) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326217) (lf 828752495148138532) (lf 3326217) (lf 3326217))) (node (node (lf 10330573028832560988180) (lf 7379400270195359711248) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575917) (lf 1008898681950863400) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 1108016360619688046) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 1044936275599687736) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 878297594512916496) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174565) (lf 756688305919426584) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852101) (lf 12885590080) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177901) (lf 82473304375316) (lf 16175177901) (lf 16175177901))) (node (node (lf 11610988677) (lf 107212987596830) (lf 11610988677) (lf 11610988677)) (node (lf 1062952877763674252) (lf 6420241642551826022428) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762089264516544363790356) (lf 140747891376140) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577872102) (lf 16509747248) (lf 16577872102) (lf 16577872102))) (node (node (lf 29139004465157) (lf 14362001475) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973625493) (lf 7379508364282998194206) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321749) (lf 91269867372582) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 1153029267752779812) (lf 3424537) (lf 3424537))) (node (node (lf 237595) (lf 7379454313390888255504) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 7896017206044386557996) (lf 4362592303) (lf 4362592303)) (node (lf 16443547845) (lf 134149546344456) (lf 16443547845) (lf 16443547845)) (node (lf 3211601) (lf 972886377069412422) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 855771350710796430) (lf 98965710602256) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 8855401020266358947884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 891787498379329544) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187370119) (lf 10201096216) (lf 110511187370119) (lf 110511187370119)) (node (lf 92919941079177) (lf 7084360455804573614104) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502109321) (lf 8855446067257749012544) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974385) (lf 118757322850326) (lf 1974385) (lf 1974385))) (node (node (lf 11745239183) (lf 11544059948) (lf 11745239183) (lf 11745239183)) (node (lf 26941189365801) (lf 7896017197248293535772) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804116066455) (lf 882790749048438804) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753864851644) (lf 14496235600) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 47830836387863) (lf 117653516222499) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288703145) (lf 1008893184392724510) (lf 106115288703145) (lf 106115288703145)) (node (lf 1585320401457348696) (lf 101165472284728) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211559) (lf 1153049059096592422) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 9463472261) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 8265042144118633463824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369576645) (lf 8265006131814288850990) (lf 15369576645) (lf 15369576645)) (node (lf 132506789159081) (lf 135249326424076) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454317793767399556) (lf 774708756574732316) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 90068884478223274941366282) (lf 900803493995544600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966907023) (lf 747682759421771784) (lf 14966907023) (lf 14966907023)) (node (lf 141303419363565) (lf 101166076067876) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 26939175837705) (lf 900815587817930787) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416572945) (lf 8855401011470265925660) (lf 35737416572945) (lf 35737416572945)) (node (lf 5973401625) (lf 140747891458070) (lf 5973401625) (lf 5973401625)) (node (lf 3219847) (lf 135255768875116) (lf 3219847) (lf 3219847))) (node (node (lf 963857191810515078) (lf 83572547584016) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548467) (lf 8855247895680004816936) (lf 1548467) (lf 1548467)) (node (lf 1876163) (lf 1098987171132375110) (lf 1876163) (lf 1876163)) (node (lf 3277107) (lf 17180524592) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1543626759) (lf 3473791) (lf 1543626759) (lf 1543626759)) (node (lf 88859811084653856798556166) (lf 6346391613663047041048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 864790090139303988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429734148749317144620) (lf 17181032462) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95117487743115) (lf 878296495940796446) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307651620) (lf 7379409283991684235292) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839167571) (lf 738675560435449868) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 130853024677926) (lf 7852433461) (lf 7852433461))) (node (node (lf 10134659219) (lf 1080962874132037667) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 8264916051025648255006) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159866687640) (lf 2097307) (lf 123159866687640) (lf 123159866687640)) (node (lf 3211535) (lf 1071946878650023972) (lf 3211535) (lf 3211535))) (node (node (lf 119307280507029) (lf 6346391609265000529936) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094009373) (lf 8855446054063609479208) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 630578717843881992) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 7969885260326791331908) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 900827137522073616) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 6420241640352802766872) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933166948361) (lf 13422461000) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 101165002326036) (lf 15906676909) (lf 15906676909))) (node (node (lf 17043571204107) (lf 1080953531370700830) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026184060967) (lf 7379472334386467536924) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761367) (lf 747682759824424974) (lf 1761367) (lf 1761367)) (node (lf 7986913385) (lf 118759604551736) (lf 7986913385) (lf 7986913385))) (node (node (lf 86321931657363) (lf 15033172035) (lf 86321931657363) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 8855247890182446678046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510338135) (lf 972868789379727398) (lf 6510338135) (lf 6510338135)) (node (lf 3440925) (lf 9002902910864219226148) (lf 3440925) (lf 3440925))) (node (node (lf 1269907) (lf 8855193839290336739344) (lf 1269907) (lf 1269907)) (node (lf 516143) (lf 109962706092076) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 6789140484234552836104) (lf 7449944167) (lf 7449944167)) (node (lf 3424597) (lf 1062968266563715152) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p34645 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17b4323516186f61b9a04ac60f04c1024e04980010129457e2498640a2ab10bc8aa515d8c22437228ec51d0ae9456e3be8788a1cb13040ab47dfa1ca1f7a8acc031228545560279154a2af08ac3088260a13f186484f5155893a1112879c22b039243cc049515385fa097a8a8c757229f1f343f790fca29b41cc3f450d5a1aa1e928a5c8130f451cee39d87dca293186c82e85158b961a72288c5150a2215d28a3d0cb104d451617f825ea287109c2f184ed087943563e687ef089914a6218849521a9149e293856f0a51450636685f70ba944fe277843ca27b1594228855ea06b17dc86b4e45885e40d2306c02f005639121b9c60d0a0e113a063c047003a031c1b983d0a27702443aac8130ea944e60f1806d017544de310807108bd44d62f58646a16b08a485a477384561dca899c7a10ec3211c3b051318a32117a897c00f001606d23b9c60500ca09821c4c8370ee50e161c483bf070944b62c884510a4141c603e9070837b16342d741b9837a005c0dc512ba25644b4764828f1e0144b6149829b1d7d44ae6fa8deb05223792894c23100920942893c3f90b0642a274dce9b1d0e3bfc0e28e9e9d373a6c73f81cd1ced3a6e0e981c71d3540de00e80e5206d449639885ae8f57210c3d547ad8fb61eb2891c2bd060d44862fd8258a23f194c34e511d818a03ea112c3c3077a163c112511b8246009a88cc3870751445e34184c484e3101c13851158ba6009a889c15f036d44462dc910f8b761a72815d02b060d44362a18a56905b1f34416510b82be064a884c0c5025d1bf62c885748df31be42e286fca08f07f48238574a20f08cc3118270a0ff100c83f510590c61f2e1dd87db0f9541ee203907a842707ec10951038b1e16aa1b9c37303190b0e11a82c3004d437602e90dca203406c1d2818c8fcf100c20d473b8e761f9c22650ff8032175287ec611089b10a422650fb885201a422750f987860f3c17850f7809e063a87ac2330c3e1752879c26121e31e743a750ef89421902876c58d098d43ae151861f00de09b2874c06b216537860a181451bc1439e04787958f2a439642987508f77211c3dd50e38c66097c870c79d104d437e86587f4a1bb10a4226808f21b71f9c428874e90af215c42c87faa1b30b0418947ff909a1ffa86bc42f093e43560228444a1a717543698574a1a3127432050cf8c26190a866c39b18e9212e40b859e8e8f1d1c425443b884e10ea224c4290891432e42887e6a19343248658edd04ea3b22865c28d05023aea864cebd1dde09ec76a4005800a036a121c2290485431e03680b6a18b01ac03884c6a187135435950c18c26190285fc2330c3e175400d826ea17b35746aa87031aad42ee21385db08f210ea85cc75b0f2d42de2c685aa8d9f1b3c2ba50b586c6177401c8244a1670b04064812ea16342c40a181351ca942c6717813d1c7142be0af818ea15342a42cf50ad8dde1c9a855c5a12153104c853c81d103e1f5a111c1fd04451096286906d0f15065e39087230d9a17c42ea41918322003c0cb44238462010c2fc83790552095a05fc425077a108a05ec0bf001602f239fc7510e7b002439f873ca14b1684851c72d2143407440a4777909a1dda84fc233054a09ba84ec5dd0485426e09f81411dd5426628b845ea12f18848475095885e08c402880269067214441950938a3615d2686cd0d0ae91f8e40987e2a123214c3ca508f8d9a1bea3cdc35907511d163a2879a8197080406550818492009a3a6c7910b421d344104787a1021e1a846c6830631422e311826ea11308cc138508782c606d2842c15f0369420e0968318a103216440a507f85820c6283ec4c11e2941ee2ca81fd025a089283cc2330c4a09c23adc8470eb541de1f38420a0d707ec835476d906e1db2418c847106141d633a868118411f0e3a687c2a0e7214c3ef50718c4a09ba402c859100941be3be88168f5321543d44809903e2022836c747100d418e0fd9062a0d70f9410950698fc6204c3cc506787c64142832c7df10a620a2831c3f304254186316823b1eb9417e82d86b68cff0b0418a424b858219fc12582f29e7316e437b464b8c961c243858efe8c973c043868f2a8c9319242dc864a9e633c0c798870f1e71417630d86f6a0b7215c42c883c908302146f447498e92210282cc3e30835415e1d2841aa0330e8480c505581ea084a829c235046e0f42828c2c105ed413e1f886810e49413631686b8a0971d243b38146a0931f443bec8550ef9411e0b282228f8321543e05045886615d2821c53109be13e2820c4df0a1940fe1b8903d85820fa41e8503b89ba15d281cc3eb030e084281bc213041e0fac0c950358bee1112819c7930f3b21443ce5031865a104a817c863081e1f663a687d8a05740ac396502d860e40ae42f87b390861eca3d7c8590f5d40a60af8026a04f07f4112502583f20d141fc84130436408e3e7902190b21e1a80fc8610f1f207c3c7501d90b2215a80dc39f20330f8420d501787d20bca80ac4132027215c42c87cea02307ec07c900f87de084a3c1c3f707b207dc190841301aa1f5c105874b8e961e0a3b2c1f701aa082c0a3877d10aa1d9220bc5cb0b760fcc1088725030e1b9a108c1fb0421105620b83af082940360fb857907b20822805c1f90b060fe410c45a5816607d22d1c5a50ace168a804c3cf0ae9) (ReplayFast.packedGroup 6 0x1b41b3800f03753d467bd8f5105023d621c2cec506ce003c022803f070a21460f180a310a2393409b8e3290a328f485b8a3f147614bc763438580da3dc41c2851f10aa06ec0f081e31ed221447c14f7da0ca475a7b6d0e123ad0e161c28f7b08f23db27b8c48308ee3dc2731cf7b1cce3d447ac90ad0c0a47643ce88270c66475c2eb8f6d09623df21b3c36700da46ac036919510a60d9c7628273054e0abc7a78e631eae3d9c030915308d63da40f184c70b1a158a8ecc06105fa181412f51d78bb618ca8d4c61d08bd46568d49194a3a3117c2dc917ea32b0d9c036919523a246aa86fc6030d62113486f84daa3a33b1479882731d7e0a8c8ea51ab8176078475f51958a3e45f67648ec70e063b42899c06105fa043612f91330219452e8a59156a2730b441ae87a6870b11b42318f7086cf01b4762917d017644e40ed91ab10a613248ca861306ce19143608ed286cf39e4763838b0bda17ac76083851d9e13bc1b38c66a2fb01b4139917d23a20a9c42991d4a39b47347348f5b22a63d4a8eace4d1d863aec75e91d380c6454a7aecf5d21f947468be806d1d8a46ac0f180b702624744871ce4d1d923b0c75e80630c061ac487151d18a3e473e76487051da146ae763870f1d9145f68be91a983c615828cfc56f098d45f61c5806d1d8a45f442991959d8e11ac761517d85662154798516d81ba009a8a9d0fd0c220bf47ae51418b1e409a736d17f0bee39b2798cf311ef211b47c1513fa1fa184417e827d1ebb1fbc3d2825e9eab44fc7ae827d1ea944fe14282971e9943ce30f826c9edf43cc7bc84631edd43ce23b846b1ed921467a9828510a1438e22687eb0f7e434626d85970ac542b67ac86b11ef521467348f831ea63e1c0308851012942762ca902690a3181403087a30f9221447bc846d08993cc6241846b1ef52156312845e90a7185c22f48518a3e1c147c34847a08a46aa063c201018d188e31186f690870a0c879476587be1d9241bc60521c520962eb9194903f186c8d4481d80d245f2325c64b1e61204e02b919e9023016c8a9480d885e4502400c06922d90dce21483728ff308a484e47f38b0a42b23f8c5ed21a108260fb8208843707e410d42418452090211fc229047d09161148244841707dc105420d83ee0832102c1f70409081e0fb82068873109c21c421983f20862131c22b04c50976115825c889f10a4227425f8456097a3edc47d227d1e463ed87908f0b1f6c3c247698fb61da23f6c81f10391f3640f88008ef3207c3bc47578f9a1d5a257c813095d1f2640987ec8ec7204c3b147c790861fc23b3c8430ecd1ef642a87bc8f4f21543d34743906e1d0a15fc847057d1efe42387f8869f214c1a7475990a61d6239cc8510e7116de41285b68adb20442b647bd901a15b2257c7f3095d0eee3e483ba8f4f1f1c1dd434f8f7a0d3a3a1c7bf069d0afe3d382be80131d0c00447418e82002239cc739001145ae031916aa2af01a48ab5137886244da138c23304e144861189120a1d708cc87550fd80d243f285ac291216941662019058a01f07ec807416783fe059a166c235059909b6119826c84d708cc135420f83f6083a10ac1fb04290966118825884af08c412b42538462094a12ac23104a909a6119826888bf10c422f4357846e0d5a275c43309d509461188250844307f4110422783fa089a10fc1fd043d147e310851ea13f01e484f507980fa41e28e6c06300d239828e5c1a7004d0be62d9868c85eb0bd41e082f8a39317dc29451c78d2e1b120f8c16903e144fe01d913ea1c70a048715119878a0ef488c51c58546470e037826f8466187c13751c186b2064a8dfc06f0546422a3d2c7cd0f49465614b9194a37b03bc25c51bb8b22131a8dcc61b0de9438e11582ff0d4e438a8dbd0e10c6542962c090a4a36b451c31951b38466188c13551b18b2a1312845c233211546be40b87fd90aa1ff289fc4270bb644fa426c429109946b6311908ea3571b3c2ba816509d546a628a86f4887b109c21e4261845609828d3c133011d4696301844ca34716cc31951a1805a07440485145824a009a426c503089d203e1159144900f14242b68807109a203a8cfc60522a546762ed85ff0d4e18ca8cdc13f011d466636691618bee4582416c757105a18ca8cbc82d0ead46563568632a327056c0e381a2a31707948c55191a1e2022a898c07b2261463e25f85748a3f10c403d851f08bd001e003810a905f214c417475d90a21d7241ac847106920ee308806904560bfc41d518d83ce462e02080ba9077193412f868d0f4a1f3441d51558bda4552222c42f0096111242cc0c102151f1642c87c50775457e30b915ea2a708ac13f91528b5316342d4518981f2063a8bec50322f9461e2d8844ca30b1d5c3e687ef089710a4225517d88520a0c308917d22ad453e034914f22ad41c61199070a307076c05d514fa29e1e928c0c5eb0d82433a8bfc42f088945f68a5844ea2f711348bcc10b0ec21faa8bbc6150c854356308806921a9458e30c82a70942458a3b7c8510edd45468a88090812b08ac04a51758c9a197a8b9c37b032145c636a86f6a263185c2188497226145be2e385c9004d45b6214837322ae452e8a587eca2bf17b48af50998862185424b9098a2d7182422651698b624372411c853104616da8b3c23304dd459630b849322c7)) (q (ReplayFast.packedGroup 6 0x4536226914d0875476e01a82d30485475601d91d186c609128e7c06504c147362fc8256a3830fa482851bf8bde126c8dac6170c8d468e07884b6a32b06a40b3517d80da078405d517980de398a8a9c5ef04a944fe201901aa26f42444148632a1e717b429450e3807a179c86883630fca1d1412250d189de10f284bc1e30f253e06146847d1f01147628d851c9f07184c8e84f818bce090c834843c8337066c39c4f7f947a270c0cf89e89efb0c844dc4f7b87c6106c1e382f69ef317ec12a4f7780da078405a4f758b22132a7b9c071093602e27b8c59504453db602284a101713dae1f582109ed300f42ee8f678c6620a47b0d07308753d7e01e91c1048939ae3028e6a994f329c83c4f518c0a0a1c12f4f318b2e1cda757c61100d20bfc7ae4439807610e2756c6790d8939b6187861f2111393618790f2994f04b40dc484d9efa392a033c067109904260848e4c87771eac1dd47f78b3e1ef440b436789b21fdc3fa907321960d9a382c06322d60c048bc422b8ade132a084c22b00de04247628e6d0e0a0a8c6538e638c32459a653c06308c23b247578ec703d6398c75e8ead21bd1c1673684470456042475f870509463b1c3868707194d1c1675f8ec90e0a1c2c76891ad1d9d3b362b884c69d8745348b54ec1888e1322736c22b02123b047988e6d1d8647142644ec39ece1c143858f81235a3dfa760cec11d9a3b0a798cf311ef6128c7bc4f318932126c7c14e6d9cda0422757ceaf1d913b36084849b1d913b0611586271d5f465438191bf1da13aae20284209583154429b8ace8457393475d8ac1021211841154ac19d760424757810915823aaa736c4991d8d2b06762810908c214b473684a521923b243028ac09d67101484e4eb18c2617a435e8642948714dc2a18a429d5f126c7614ead8b2e157a755cec709323b0a754d1e309b1329e65384c89cdb042424a8f7b0e061c247368f80887313bc21c4ea78efa4032653ced1194e3b3a752c403083d3a5e36991b89cdb3dfc65384c895831c0c3848ac11cda47643ce882723ae18cc7ba8f770bae1c647b94e6d9ec6425c7b049c78aa214dc4e34e6ba3b21ac47b64ac18d4a1ac47af8f63194e3d8239dc44d0d4a46d2137c82703c7432c87e41099c9a0424037826f03c60a9c39d41e3821201bc13781e30e7702f405d803f02a9078e76281e304de3aac084873b00de21541518ec31d8a398c56090e31d7e07347634ac19cc62b0428190e31d8d392e01b90ba994f1b348dc473b80de215465380bb008a00fc39d4ca79d6201bc42a8ead0c06018c22687eb0f7e0a8c6538ea7027a1ac486841099c9a3aec0848eab045743f43f787a50c22018c11548ed8bc610f2115c26305fa3af2084c10921c23b0a0cec79d04c104267268eab021243245e1410982123aac13991d482133aac13781e31d8a01c48d48e4b017a02ec0988029008a00fc02083851d2e017c735822b173223bc0ce8109018638ca115c05f1d923aec0cd819f1c663b04115899b018623b2735c05f11463aec7198ecd23c2030c181875f0215399e53a8bd1033e2d2a725cec503c63aac03891a908be17f41398e671c963aec02f8ebd1d923b3476085db106d392e725917c9cd30bf412f4e679d623a94759806106061a9412f87a10f3a20d441391a30d1938c6718810a9ccb1a5c2644e63827a3af2730c5ed21ad392e038845f0b72435a30ac6150c8d09be726826f03d644dc7558f71007e398c73280ad012e398475f8ebb1c964752732c1eb1ed63b0c75f8ebb1c96453a731cec300c63b147648ebd0c0604f4358844d0fd639263df84d8988b0f94108426f9c9a09bc89b8eab03c6311405680971c92398630c826d1e621322724c1e31d5644dc62280ad04de39240f28ec31d2e3b1c28184c90c26328489a8e7909e23b3a724cec31c923da47a98f5b04fa4732724cec31c92140c5e88ebb1d7e392e13e8ebc9c93018c7548ea5227e3a9a137c26f1c99329e7578ea90e1e3ac2137cca703c63aac89b806f188a02b413784c8994f44dc7558f71007e078c8ed81e5194e392c7248e6b1cc239a4733860500d2140c22787e920e61f6c7368e64994f44dc7558f7103c63b1462280ad1cc63aec6538f511f063d6c14091cc9ea3140c8648bd09cc73d447314ca780c23ab47588ea70502454a622cec5099242dc1c291df239e040c8ee8c45194e1a5c26a8ca8a3b744dc75591daa39f47745cc513780e244dc42991e503d6473c75f51e786a2059a8f2c07110a645f689b917c9e631a5c3244eab9d8a3cc475551d18d8219027b5c2a700de02e2798cf31230e131c2c6855c9e63461c7b8803f1d8a3d647984f559eaa3dac7a782811ead3dc68e884b491db3dc485d4109821223b47184eab9d563b0c2318ec09d5701c44298ec108f23b22718c7610e811cee7188eb11d5a3aac3018063006e1cec85d51e38f7e1f82736c7091cd94786030822b1cf238cc74b815b0066030c39e51df947a47767618ec70a063a5a8edcebb1d7e476c1428ec8a3b7453c76151d1808a45fc8d5c5f309714656764870f1d7d461e022807123a13e1e29b8f86a1c301c442950ad808a3d662f6917e90a335a42ba43858b2a08821b3d1870875078e7ac81e306ce00fc4288ec483c701b41c2885306ce01140078ec51ede078c0dd4f718e721f721c2c3851eb3) (q (ReplayFast.packedGroup 6 0x7ec0fe8d3ca6fb07ec66c8cf306f606440e081dd0122016466d537b83f607f409f909b011e07040e5805d26f634f6842819106f634f29bdd0711a414de62188026a2b3024c84d814519d5372e8ac8dcb26ef4dd438c8ddaa6eb17c436687191bb236249b9c65321e94dc66e187191b7d4dbe13d8d62a6db07fc1008d8d26d6347427781c71156229c013536b83fe07ec0c753698396426a9b3c1ff03fa14640db53658bb617746c680511ac54d8e02e805b1b1e41c46bb536184e60a6c1498d8b23f6358a88ac1ff0402174488a535f88c245fa9adc05d051e4d6a9aec28326b70754048516f83fe08048b74d999b32190a9acc57126af184c30b84c4a6ab17a49a9c6bd0c8136663618d98a6a317b424e91e2a69f0a6498c534d80b2070c045534b818604d406d5349890e13046dd534788761f7c0475345a1221ee29a1d34300a2011465e5343998a010c6b35341828a04fc675533fa25e34c299ecdaf08f63722002c00501154cee0ff81fd0382070c0da8d2aa673013c68c5337a32e023a99ac58307614cce1808135068d4cc630c826ca65f121c6d44d0d9a1a0c0417e8d829a1b15c42b98cff05fe3432996cd7905fa340a995c431098d4c9e0ff8201264d4ca6878808ea64f095411885bf004d4c961fc8410a6474c7c2509321a64209d41458cbea643358413f8cbca63f4c7c14682811ac14c7e6b682751b014c7624a849305694c6e83988eca633180c86e5317851a44dc3fc491983fe080448c8917004d094e1bc8252a62b150c5235313846a08cc18953118af2495a987d063008e4b1a0d9c1b10366009a986c58103ee15e43de530b8aca149a96bc37d25ad4c2616383188cdf10bc25946658cde19942ea53078dc61b942ea53058b8a16e4373530383fa16540949045004e1b3c2e086e6a603164c0d68220a5ff164c0d68222a5fb15e497352fba5de12ca97cc57925ce4bde837859ea5eb15e4973906f0b414bce3c385a2828f168c0a387698ed22082978c3350112052a977c5f7240e45fc976c0f504290ec610d82e58f0e167a170c2e507620b82975d01d20421004958821b0d0603f426652e98b221332973c3df01aa082a972c4050e6d4b8e08c831aa5c302640ab52df8a26131a96ec3f30e414b6e26f853309f14b4e1eb832125a54b660568158a5af17e412c52d58db613e218dc59108b6133218bc31b078e0c5a0b3c17f02cd4b4e15e82e2a5a319d425952cf8d9e13aa966c1af03e54b2e377850ca59303bc83152c787e60842962d0130e554b0e077820ea583139c0b352bf8806415a95ec45b098d4aee1f38722a5730f841d0841ea56f01d413452b5a0e21322959c687256310042c4872ca55f1f0c38b52ad87b608ec1c9836ea557100c80c52a98e6a1c8a28ac5c50a29418619b9060a54f09941d552a58a862afa842c07921094a8e39a81bca11b03f484652a18bea094a3dac78f0f694a7e39980bea53b15dc2a1859aa537094c94cc5f90bea1c9294bc0ef20d54a562a184f8a5270af419282e2a5230fcc391528f8f521f04947445d88ba1322286c4df0a621432947c2e307720db2427c73103791f0e3e1884e8ccf19cc33385d4a4fb161493e528d8dde4a2e1fd872aa513047c189528790121432942c24706a20dfa933c4df0a621bbc27c88570e5503ae1f8926681bf03ac06f4341871a0d0420752838d0e1cb206fc0df004d4a0608980caa4ff17cc8bf480381e20562135c61f04d51e163c28802a4cf1cc4933527d8dde1caa93dc543167149e62fa8256a4ef18b41a186baa4eb0e9404e81f2a4e7091c939871905e549ce1238380a4a30f8c92852718b16155c2d6526f8aae42da936c075004d49ae343905ea4d3027415d52678cee1c8a932c67924c703c417b505fa0be1cb2930c3e724a14936203924ca4bf14dc2d1525d88021cac92dd01f0435496636786e6a4af05c410452558d0630e407e907ea4a71d1c42e525188061082927c17b0419493608d9140a4970e9405f4809901221823bac77d0ee909460268250a49317bc12952478ece1e32922c05b08e6184404890db089d490e2f391daa227076c889524180860952870c49b21c148fe02b8139011548f60e791d50f2a024a814c073205148ee0a28092a473184412f5237a3b604fc87352358b62097a919c755012548c612c80f9032148be03a8e6ca45b00bc09f90e7242d426e84d8092a457181402d8260a45318142ee86b10c6523b627988ec9c9b01d472650d1805a11fc868522780920952912c363047d488e14585e506d2022c3ca8244a3fb01348fe4f5f8bce3d7a910c593204d487e3688356a43b01e48b3521b809a17e41be8256a43312448bf52178bba476a90ac60308ea00bc2ee882c8cab195416652138b9616ec37352118bba17fc353913723b5469e0158057234d483e14e9070a41b14642488854905b20b4047520b8bf601448bf45138a26143c2ba473b8bfe1cea904c5e721a1481e0278e44a40b00c486e52038bca476a900c49322fd398e1508e62901f182c40751ff85a6036a8fec2ab0bde47ee1bb8256a3ef0d948fb51f98bd619028fbc5e5048947d62f3843aa3e71824015814121b947c60af8222a3df012c7ac51ed8bda127432351eb811e43c412f51e98c2e479624b8646a3c7186432351e180f2398a8efc62504d94776358846d0c65) (ReplayFast.packedGroup 6 0x12e410081ff033a35141e783c30ae2425424982f109960be49a087b9199e41e284cc2a520e1185630a8524999f047c51647b99a8a12e40ce83c3079e08040ff909505e20be49a0849310aa13fc2188233004e013c01487b919d6337c66c8485051633b48988cdb00b2056c0e1934d10e71d3c419c76f03451ee62b884cb20f2047c249820103fe42542f48625140a0b4c6ba86c30c810be610081ff086208cc013804f212a10d46598cc9199e4d0c35482d322ca32dc1e183cd054a330c1bf836317f61b0c66a419d9a8a07fc100819d1966332465f814310e6426466782ff0c161aa425a9095197a00d416983470f721edc848883305f2090a84cd3790969374668884b490e735140ff820110e506766a281ff04020674439d3372641067625a8873033a338402d8d45268207fc100909526f239b46788d3b811e43c44074873833a33846758d45268221cc0ff820108f612146738ced212a4de48aa91311cda33c466c8cdb038646420cecd45268221cc30b84b903fe0804015937108c212d484a819d1afa35842428d7f22aa44c468d8d2d00b2070c9118d850cea47e20cecd4526824dc443984b526f200ac02d91591b9212146e88d3b2132022c6eb874f0c1e06729bcc8731a2212e269dcdd122aa44c469381c31a7545661e782010ae20f240fe8683062a456426553779afa11ec6bc519180b646444075371a6e212d29bad06923e94dc66a2934110e6185c25c83cf03fe0f0c100909509260bc4688937100b64dd29b8c20103fe42542f4937126eb35f46c18d610d520b4c60a86c31b114dc6015808f0ea61efc3a7879d101e190434f84d91b91344635e915e90e7066c6a283cf03fe0f0c1008cef199a371c6c0813f04fe4dc46e988731b5a42541788d6d056a0b4c68889ee90e74dc46e9805b04fe04fc015847b011e1d443a790730f3a10ec2d8881110e54dc602d827f027e00ac0ff82010d520bfc40787a10f461eec3aa8347011e0b4c23d8d6d212a36b20a7c14f13e14da60ff81fb009a0ddc0f4818c9b470a546d1533399c2360c6bd870519fd4cbe015803119cd42e630c90b8943b287498a8a07064a28e298ac321065e283a50eca01143a0cec50a52d78c12437290bc28b052a359285cc2a50c85036e85c80daa35b40cc4074e6d805e00ac66f4cb58516490a439c4c11a15183602692d6889f22142978882833739b42278d4503fe08048bd9095033632cc65e8cc905a600d4146921708da1e5c663875b09824d2c65a419b87860f3c10081ff089e45ec84a82f11cda11846a281fd09120a64243847526823714675860d1d8a36dc11482d3242e13048d487930f32054c68385190eaa21cc4ef80c300ae34d40cd923e9cdb113c0ff82011cda42548bdd17b09024cba8bdccc908f23312736c44f1a8a08040fe8e6d1966333c65e8cc90d4e0b4c146921702861e5c3dd9333068e32d417d915982b204ba736c1ff0402122414c8481090e11d49a08da91b8a33ac3068dc91d8a36dc21786a705a6485c3cb87990f761d541a382ff1afa08cc90680271a6a013c9a68d229bb737448ce8daa889f351465d8299089e12e49a08e6d19da33ac3588ddb22f6337c01791591c921d4a736c20103fe4cdc7365143a6ce34c2736cd4519764d0422791431cda35048d69314a4230c3c6b04e6d853215c42b98851245a484402d80571b7a35ec7368d04a69f07fc1009337a12a12d298ac299245a484402b8dd10982342239cc0d10e71485638c84b8a35b0a6490b922d24221e6402b80590eaa426c0e093671a76130467c5159a2b2023c0e08059235945ee14c8ddb086207fc10082310bea42540138ce70052013466c917b22b24d340e091ada6ce336a8bdc7510eaa41cc41588ed233a475c6798cf10c0218143298cf519c21b3487a4ddb83fe08046748ddb0c06017484a8ce7006245ce99b91d6a28700ac9a74ddb99be33a46e5c05d242936d6047805d1a9d34fe2b884c49a7b01a441b4705818604d43824d118982054a687c06322f533de14692168a2f145c8d6444f8972113c67b87090a3d33de6a28299097207fc10087090e0618a484a8d1119ee33cc6b8922d2422016c02b8dd51b0a39b46874d11853233d46b9922d2422017402b8dd71b8213046884cf7840207fc84a842f05321c6467b8d75245a484402d93748c5336c438c8db4889f351425c87090a3e0a64227451f99a21c6466a444f8972351438187090e1e00c46e58d3d0fba41cc3ce90cb1052467428f91d70d6218a48a18d3f00ba113c29f80909a7f34fc6df462980b6097c198808e8a3f351425c870f1b9634f48398829233a1f843df87030e1210d431386030c52147a69fcdc11af61b34311451f9a8a12e49b493710a3e450c260814502a64c5426d451f8a5a1afc2568ddb0a3e34fa6e5c0310e061c242ed87510eaa41cc415843d233a14c48b986030c0a4dc42188dcb26ee392c67951738eaa20ac8ce93690e9e432c8eb844f0d3e1ac48b99370a6d3376438c8dd4a2e7187432984310eaa20ac8ce874f0f3a1d448398dcb00b6097c17d869c889f0174227514399d637248d384c11a0d34fe69f936919ed34f614c8031086a1f6c8a18d4726fa04fc84d808f038234f402d81fb1b0a45cc68d4d3da6fa04fc047805d2136072c0e081ff040208cc9bd829d1a7a348402993789a7b)))) (q (q (ReplayFast.packedGroup 6 0x9748d35343855647a29a0c27f05fa072491f825da1e20972819d03304854ce602380faa65b07fc100823300fa009a873d0e704854cae0fd820101f64c9e02584b2a4bb00c4505524585360724049524384f2023a483c1ff0402241a90bc79d04b9477e2c4821aa2e711bc9a45169a2f645cc6d4515d828233728accd911b92203c6be51379b2a11d46c7511f80fa477a69bc7ab0fa914f629e819f1a6d437e23690dea22f35146ab82811a8543be8778d7705323602877c27f050e3652860c6bf1abd37462b884ca9ae70bf44f84d6999ee34ae9a28346904b465c4124d1388de47ca40ec4731039339e0e585032489337e0528d4519ba04d409f8cfb00d632ea669c03d0bce33149214ccf99a6333c233847d1b71334e6d38dad08e236aa667cccf1b7533462df85c1004d333e2328dce998b41a421d4cb999ee177489b4ba788da11e46d3419ba656009a052c19b014a08cc5d3491988621312460c043264d1d8e361864286cf35041448d46814b066c6a284b9079e0f0c1e4820103fa4d3c1788763199e0d9c18a8d3f025e0294139931f0bd24d6424d8646814b04c40528cc519b90296052891886cf1d8c25c8d45033635449a783c3079e0bc41b38cb91181333e3b1836707860f3c9a782f11aa2066c6a284b9199e32e465b8d44999f230465bcd4305fe356a460c5710ae6130467488511b760b4c67b86b10f321f8c7258da71b86331c35f89348ec70f3c9a78d510336351425c83c9062632dc3b18d0d1182332401a82d3199633dc3cb87990eb61f8c6678e4b2659333e9a5804522de447c35f8d129997342c17e8d809993358417e8cfc918315c435e84b522be131a3b1cd511a8a32dc0a183c9079e0c4c1b383c3269e0bc425c81fb0ae2332448b88c105a603446b48d6119fa018425a84cb02161d8c3d18d111ac24c7c8ec8d6c9993066c5d3ccc70969029650080a5174d331e0ff8201085e01140134cb786ce066c0ff820119d210c465b80271987011425a4cb79aa20f241e783131a8a338466b813d05fa055443a4367925e111c1e183cf269e0bc46a8819b1a8a12e465b8d3f19720d9c25a492588c636b21b3d31f028607fc1008045004e330c4928d4105a60d9c0588870924b2494662c2d31a81330e230927e997312e40cd85e926b21af487784b4996f111c2b88ce119be12d465b8cef09420dcc2624cb784ea11b4659c26f245124be21784b4920f08c402180268a3f0f3c1e4820103fa04bc260831486cf07fc1008905120e009a0cec4471a7d066e1b38cc9033a36dc02e851f1a8a4d04675819b22b215c426284c71966282c6be8e4d125e09cc6e88ec4996706746a2819b22b212e42308372941709fc8ae451f83fe08047369095265d0d9e25c8d45033606748ac81ff0ae208041b38cb3198e147c65e9095198a00dc2318d3f098e335438c8cd10bc610ec3ee90cb21fa32fc497c2a11c99147e6a283671966050c0ce8cc7033645641e783c30ae215cc11c82d305e2147c13982892642330c30c826d213e422c65c852b19a6141c505811f02a5147e1e183cf04720bc41b38cb31a8a0b4c25c819b033a45642f481ff03f6080428f8cb71a7e1af425a925d085e013c0138905031e06541d182b08a3f06742b884c507860f3c11c82f11966351416984b9033606748ac85e903fe080435e8613096a10bc320849d0882332c013892b09e2147a1b9c5e9125d0d9e25c8d45033606748ac85e906ce118423783731b7a24be35e90c086e715c488b43679a8a4d0425c819b033a45642f481ff04020dcc674805d125e09cc13f828b19c2337c84a8d9d265e339c34f8366925f01740ff8201125e337c84a932f19ce023c3a8907322d210ea497c05d097217a46a2802f011e1d443a7875320e6432c3df91f519ce4cdc67886bd24ba43f46704373896a333c1b9842f07860f3c11c82f11a8a4d040ff8201125e009c0ac8870925f0f0c1e7823905e23514145802b268206740fd804f08822bfc608892f1a4205cc0bd80930f2a08fa497c28b005601746e84373999e00ac6a29341033606748ac84b9079e07fc1e185710ae608049a782f110a201749a18273052a4c8490b83730466427c84587ef1a5614ac6b987570a0e0234497933b004e4ce425a534380ba00ac9a085e923e6023c6b7874f0d7a432c9a1537584e615c49b8ceb10989367630c8642999f35140cd819d22b20b4c667874f219636749a78372a66f1aa426c43738ae215cc4288d6500ba4cdc152909f211634ac1b98d729b3b333c3a790cb1a8a0b4c25c819b033a45642f482951b3a47cc9a78d6f0d7a4d0e25a925d266f43f46b0525d885e184c0ff82010466009c22086409b3b0b4c0ff8201266e35a2667cd4505a60b3c9a0819b033a4564667805d00b601646bd8d691a660a84993909f009a36746908295039e024a667cd4505a600ac9a0819b033a4564047808d04fe0a546678d7b1ad2367484f91fd1a66070c6904ccf9a8a0cdc14a827f05a64d040cd819d22b212e40ff820109b21fd4865844d0c1212d484a8d611ade333c6b2515999de33346e38dbb268207fc1009159266e35b28acc05d08de00ac1458dd1a2d248da0cec19b033a355a65ac47b26ea32d20cec4b91ba20672667c2a51d611ee63dc8dab08f637123dcc47f090a36a20cec19d09690be62c4925c833b) (ReplayFast.packedGroup 6 0x1d3c3ce922a8ee727bc39c8431029e0d9c6ac81ff04024cb425887f919c633bc04787510e9e41cc3ce8cdd2176359c6bc82311026009c03b877299df07fc100805500b6009c1188d6099c7053c4f787f90e7210c4996836719de338a3fccd5903f60804098814501f61fe48348cdc99df356425883670ea21d54839882b19ba42ec9148d7899c7023c66dc05b1a8527be39c8431029e01fc6ac8029006200bc016932d0962359c68f85f50c2a0bb412c837705711ce60a78d591a7e1ce44f78cd7806212c46a549ef86ce35640fd820119ae338c4f7813101f633ac16782ed0fca336c76249ef99c627bc6db4ceb9a72221a671c367028a338c3a88db499c741cc67190bb1a95338e2588d5899af35641b3800b009601240768cd720e634e46d388871ace05143588dca99af335c3f491a51a9d335e10081fd00ba016c02b8d7b1a0a0c3c097473986ce35646c7805d19ae1ce4047875119c341cc66ec4b11b2242ec6c647f986ce356416782ed0ff2358a66bc05d1ab21ce409883671ab207ec1008cd701f612c46c882cf05da363485d8d630fca336e3a287f899af012c6c693650c0645324f7c3672631221e2588da88ee712c46814739806212c46c6414f86ce02940a789ef00ea1ce466b877319c235ec6c191f31af91dce1b380a513de01d439c814f19ae1dcc039805519be1814443932f005600b46718ce919b633d46788cd91a7a210c2ec8ce5233233ca443c605014a015466f8367011e1d3c3ce8f51110e0bfc86e8d8e910f0d9c3028cdf21ba36f23b9c0a500aa337c6ca8cef1b02374c0158d3a8e7302944f78075029e337c6a387391b2a36ec6778d810056282a39cc14f13de351c05280550016337c1b387390f461d540478093005600b40e0936b19b11ce61b3814f13de342c6a387391ab2194c052807300ea006400d8cdf07861dcc30190dd005633d430d8d1d032d1dce1b3814f13de029403980751af61dcc6994739814a01cc03a805505f6045c39c8dbb1af633747a84739814a015466f84290e7233bc6c0802b0c2247aa39cc0a500aa337c03f81fb19d633747a88d7719c234b491686b1005635844ff888713b6290404782b909561d3c3a993690f76346c1a3815b0e713376052805519be1e8c3aa8cdd011d33ae6758d7d00564ca47a84d47a2e6371c23a8db699eb33bc66d8ce119ea11d44004d0b9a1633760158cdc9a17337c052814f13de01d46ac86bf1b86351c6ca8d0b141636026a3c60308ea337c1b390dc9a73176c21d4d258c22204268ec6530d7e1a7266bccd708ea342e2378dc699af36ec2438db699ab33f48b58d6e93df3b340a7ccdf014a01fc1b38d59079e0f2403e80770626053c87c82b502a633546e889f1218227bc19289fe999b36046c1919d1af1053e03f80a500fa053c15c807700f601540058cdf19aa3334230807f06ce356466b927f22f5335e6778d391b02332c6e3802b090a485c6e7874f26d24d346924ccd80ee01f402a8367199a33bc6858d8119964d1212ecd071afa347417e825c999b01dc03d807d00aa0d9c6a38cff19f2335c0158ccd011d351e03e83671a3a1d3c3ce91d91a8534768d38cdc99ab029403b807d00f60d9c6bb8d011b2a338c6978d91090e469c666c74f0f3a1dca0a7c0a519be01fc1b3814f1b2a36442438cd4829f029403b807d19be01fc1b3814f1996333466ac07708aa054c4fb4ccd890e331e6be82fd1a0d053e1e480a500ee0f3c03e831319be01fc0a743679ab209cc1b38d4721de331c30a80a500fa09cc1b38d47198e185405290ef00ea351c2b884cd0ca60d9c13983cd0ae643bc30f8ccd243a335414c828b1b76342c6b6805d027217d430a80a519de006c005802b018643d412b825506f20b3c36c91b305f6042c3af8759269533561b38273226e34bc6c78d9526c60a4c3018d63089a17d430a87ef014a337c6718757001600ac046936103863472666cccd05360a646c54ccd9b463652660d3331aed0d9e2b8935706ce09cc30a80a50016454c2f486790c851856024861486cf0d9c1398cbf0c3233043b18cd499830d9c65f8273198218646ba87638bd21d8a660c6190bd209cc1458d98997f4c846bb8d6304f23302003c007034532f665f8cbd1999351e1b38cba998f35041498d56997f32fc6c082791ad932fe14382931ac132f665f827b197924964928dc69183076c05a46158bea0bb412a4367998e350c037861504e6351405288c106cd331e30a8d4704fa351230ac273198e07ac9918615211642f40f5857103c215cc845852521c24dc230accc703c207ac13985710ae64d6488b85e9093618548705359a6ea445a9a7c14d01494c8e139806b00de01c488b85712645331e1398571198e4d64035806f00e201b46968d2f05024d3a9acccc703fe07f40da8d2891830bb4460534f9a724c8e75884cc924b24946dd4cc7998e4316005803f014933460ff820119a1331e8628cc6a63f01ac7664cc7998e4d640cc82730ae215cc05d80b5014a0534991931f0936128c291936b269e042413a936d1b254c8e0ff8571040208cc0cd4cc7a6b209cc86280bb198e08cc99150c58ae2431298fd31f26dd4c8e250932326df36549b78d76a6b309cc2b885f504aa0bb486280a4a69f15cc2b881990a4635fc6bd8d791a36140c27781c7158d4d263ef91a0a68b)) (q (ReplayFast.packedGroup 6 0x1dc12e419d896a029400d8cdf1a8a00a46ac814f00fe0f3c1e48349033a4cb403b831302a6285c6888d0c833b029402a8cdf032a35140a783671ab233a41b9802b011e1d4c3df819c869312d4052805519be06546a2814f06ce35642498ce90056023c3a987bf033a184c3148dc2833b4cdc6de41958052053c0ff81fb033a00ac0168349265e39b466c915523fa33b4672819506fa1c3467943499ab2335c0cec3490339221e10081fd061e01d4097479b828a1e6a1a4c029069235640a786bd0c2621cc6ac8653088e15c434e811f098d21ce0fd82010d0203ea419c01b21fd0d262238d59029e029441986530d7a184c1a4483380ba0d9c66f808f0e9e432c3ce8d451ab2053c2f4883310e6186486e85b10c1233c491b8cd50542190c3618dd890e7111c6608d0d247120ce02e8cdf011e1d3c3ce80a500ea356c4078d42869315c41a4869c8ff30d9c6ac81fb040203ec16782ed1ac6179c39cc43b20d2090a314c5711a3a0d2609584c6805300a46a240838ff2073c89d87988053020c69f814f005218640418d590ae218a418784c680530d24041800b014a0124025802906ce35e46b08d7b00ba11a44198d7c8693016c04180291ab2053c1b383491a7e184c31482fb0e721ee46e08db70c1e05148f547b98c223d7239ccd5906ce020c0a783491a7e184c00885e90026194c2ea800b014a011c02580290d9a1ce40a28d508e73016c0478a0b0ea2369c690931b1b7d0d2600580a500960d24234847b1b6d0d266d3846f1b51020e00580a50096053c6ac83cf0792185c041825b0692125c9aa83150e72354423d8d4a8e73096c65b8c308693016c30b8049008e012c01480110016004c6ac85e906ce1ee41a487391a32348c419c1450ee7023c3a8907323e91ce602587b900b600a41b387390ea21d3c839879d101e10ec02483671ab216c42f3825f1ade0bec3144739811e46840a28dc48c53194c28bc6bd0d390d263dc805b06ce356468f8d671b5236ac28b814523424644911874f1b5e36c43ce86530baa1b346d9860f1022130468140839a86020c0a78617001602940248047009603341b38d59069218a40a28739054a1d8c6e646299ab2053c00580a5019a011c02480831a860d24025802906ce1dcc84c883303a2024c3a89073212218a46cd92091ac918a600580a5009601240148d590c52359c4768d710e3235d2314c3671ab21fe48fb8628906736ac6b58da11027179c91e47f98bce47523edc7db137a05cc4e847db82f605d44d94773801602940238d168e7336a46918ec51b3e438c6e243498c2e17a41e18571079a125c9aa873909960dfc07e9079023e0d240a28d231d8a367c1b18c56869307f40fd89d713d2288c2c4840107ba086c3c4877d041615ec51d4083829e002c0528049008e012c1a4808326ee053c00580a50092011c02580291ab217a41b3847b0f72348c76291310e72179c69a8d9f269a1e548ea408388f635642f483671afa348c041808708f6118442984ff0f723b1489885e71a6a056c39c8d9f23aa20cc3c94739854a47a21a4c00b014a011c0258d1f0a2e0d240a28da88a2f074428b8daa8693002c052804b008e347c0a7846100520d9c3dc885309fe44c46988059269a056c439414f80fe35640a78349096245ec6ab45178382070c8a143698462012401343499aae053c6ac834906d200c4443436986921ce40a783690a2e333421887728a2f053c39c834906d210c428b8773a65a012c6d445178e720d241b487db06ce07fc1008517212a3b146e48d911afa17743b945179b1a35e428b805b1b1a340c09c808f1b1a34343fc47db86ce015403e881286d30d2439c836706d21f6c02a881380ee36444098d7c8fb70da41a487390fb633366be805b1b220d9c26088139a0e04e499488128fb70da42ed843506921ce41b38d910a2e34343ed80570ff227be09c808e8ff31d3c3aa879d10563d4466647db99fe37243b9c05b106d145e03f851f1b9204c42ff86a71afa016c8b4436986921ce40a783690fb60d9c6ac85170ee620a23edc4c11b221e6e09c8d0686d30d9c39c814f069235641b487510ee741cc675436988624cb402380490bb633bc04783690982145e6e4919d1a890da602b8d0686931ce40a7836713de1dcc005804b008e01243fc8cdd1a8a1ac41b484c119c2176c677919d23ae35bc6938601247a375c6d2910705f6145c3f087e50f761d5c3a283490126091420581c10f35145e8ce88ed0fb6375428b8dda99df002c0fe8829105641cc8488755087a023c0498059038233bc8978d1499df338c99d4ce183fa359c68f85dd1b5e17fc319882b0eaa024c9a681c1267d0da6358804b19ba0124023843106ce35646778d671a3e340c2ee8057011e1d443aa90911056091431983690c0217fc6d88db319c236ba677c04b19ba0d9c85d81fd0fca1d5c047809300ae01640e0912f19f1338e0ba824499c3194c36685f121e933761b38d59028a04ec6c68d010982365c2ff86a523ae338441447f98ee6002c39c87f90262051409d851f1a011fe60a78773008e002c4f7873906ce1fe4047809300b601640e08d1b1a5a4d9c0e88d7e8ff3053c3b98047009600444f787390ff21d54415875120e610c41b38d591aee35e46668d1b0d62194c30e88ed23ae361430085f11b0e1b342ea47f986ce) (q (ReplayFast.packedGroup 6 0x10ac2574cd18b12334267dc58d099533e601e91f499eb186c68e42538bf2094a476c03b11d933ce0ee908499e301b48894cef809e4862676c07b241933ae14091d899d310148a046a38d461824180864d0d1933960fd90549993165466443698bea0da2670c4312659337e0288f7899bb0f9c954485580fa215266dc051224133660fd83f30e4a19ec334857509ca175266bc40525fd33562bc83dd0aa2167c837931099a310043954ccf8b0a0fec37792c5147933361eb83390819332e2bd92e69993101c0968226998f16042cf4cb7a35612d262bc8150b3d2ece2bf85790b3d28f61cd8414884b109410c4a1b877a0bca0a4c21b248e05224fdc587033e08624a0c11d02a1241e29c85a28ecb0cf43b248878b06168485288150d06408483f80fd043521de34084b890eb1ccc83b48738b2a21be08e902690a3167c850872a908714bc82047f98ad2159c1fd86ef250e1caa1dfc3cb077e091c179479b862a0c64062926c86e70dcc2654773809e49fa39cc6810e4514f63a6821a8a3f150c6494373a21201dc262436980920bb412c43498be24dca12ec05b1ea106768488f5e833717b4900414f83fe08041b44055a36e097a014c02900aa32ea04cc3a50561015602a809900d64d3a04ccd59033a02640a780711d99053e86281ff0ae2080405284b10b56053c218932d004e132c6a88d4b07920f3c189847908ee373c6c98d091afe1af417e8945099e25220a7cd4b1aaa11946a7409980aa43140ce836703fe15c41008099029e066c6a28cfb079208cc989894105fa350a0a7d0c503fe15c410080b103360f2411993131212350c67d82fd1a8902661e78571079215cc0fe8071013601bc0368099012e0c4c2918bb31cce0dca02ad0c506ce35640ff81fb0402053c230853d014a03ec65b84b1059e1e6c02a8233004e10c439c8887054e09744374055a18a08040fd853d014a03ec1678d59096232dc0a7846106ce07f402a91090a3e0bec3fc86291085015629e80a5218a356465b814f08c212c43cd820103f603ec1678367079e07fc1e4831304ba0154664887510ee009a02ac367029e11846ac90c50a7a029465b84b1040207ec07d82cf0f36097402a81ff10e618a4218849b1b5a36a401386b1111109761a4862904b914f60a78461218a06741b38d590ae215cc038806f0142027c035806d0a4614f466f8cb7096221cc084453d87920f3c18981fd13e226dc4ee89fb033e0dce3b98d2e829f06741b383cf0ae20f242b98851014a337c038806f00d601b41898523029e0dcc4838d951b1e34bc6c9853d0a0628f2483c367033a21440528cdf079201bc1e7806b06260dcc0a780710ae215cc036852303fa332c29e877313ee02747bf47739a5a0bf467c453d8ee611b42418db886e701c42b8857300da148c0fe8a1713e2286c4f0809d0a7a26ea0a7c851014a35641b98071029d21ce10081fb01f60b3c6ac8cb706ce1e6c3148c5690a3356486288728e73356410081fb01f60b3c65b8055033a0d9c667879b10a235b46d686298bce1ce20cecd590c5210c40ce90c500e212649968cd122de02944838cc700aa19046604cc7833a18a403884990862431410081ff004e02946ac84b1198e15c40a684cb06e6355a663cd4b1aa211e44b54cc1816e02e40f582b28c5300a465d86291ab2431498f80a5096235146608ba7014a0d9c6ac8571098a131c08f8697196e2142660c1fd0ae20804263934f025d2e9e5d38db708ce36a2314c6291aad221e2b8934f110e131265bc1fb04020bb407d4c579b4e35e48e98d0290a307ec10080fb059e07fc2b8857303fa315c0138cb70bb61ce44288ec50c0647743588827111a097488481e32422131265bc57103fa369c6d48d670c061ac42ee8633111a209c1a481e3221235e418784c498af07f41198ecd22120bec3fc85dd0e72210e6d387b91af11fe62b8857310a235843dcc0690f711ce601e87388f37358c6c6803d0ff11dce6638d908c5300a431484a3197518a66ac83731a7d0d266d4813d1a050976762813d19f906760148cba832b00f42f38242829f15c403584cc80ab07ec100867901f500a66ac814f00aa11841b98d3f029e35642b88029014a01dc3b984ca805301546ac84b1086200a49968d45079e07fc1e48201032a01dc2609377267a009c18a82ff1275065602a84611ab2053c30b85e926a6374202ac055032a353a02ac19d1a8a00a41b38d5908624cb425880550c52147c0988cdb1a9610c4996820103fe009c11883490062023c3a7879d101e130412e4629886200a4996862900b6015c67f4629879210c4014932d079e0c4c6a2879b040207fc02a8027046244540ce8d5909620d9c31488431a0635e46b382fd005e250404784510e9e1e748dc8e690c1e36ca421c2311ab212c42188029265a35141b38031011e1d443a790730f3a0d248fa843b199248d202ac19d029e3564258843100524cb46a2836700aa01ec03b879b0ee6343431486150556210c018808f0ea21d3c839879d0876315c2d8871904be3622421cd311af236bc6cd860b1085315e018843b0b62178c12f8d848ee7185c2f486bd08aa1902314c79b04ba18a46d4915900624ca212ecd6f04ba36ba314c6a90692203c72487a0869335846bc825d805e1dca0cec1951a8a00a41b380a5033a015400d8db7265a) (ReplayFast.packedGroup 6 0x41a60b98c96a07b06ac1c24e0d8af60f646d0c173041136368118d749acf01ac037831295e71a6c8b383128cfb19ac33e8da11dce0cfc5e3467d849a31ea335c24d06eb198463d424f87960dd4179424d87d209341cf824f08350d9e15982b10c7202da127c39f07d20f141e39273017d09365e38d8d049a100c16089470cd619f432c92510e660d9c81e82e906a6093c86790bf2191093e6c6824d08060b044a3865906ce359c9288733074204c418a907f049e01d48b79191010a2ac24a3c3e915e509365e391c3235636347068d45128e0e841f48841049a42c438c82e9008241a48e0424d9b1a470c8d5894707422104858824d007e0bd2420cde91082021454c50b19b1a0e840988f77016a3dc48a64e0d928e42c21b8ce0d1f2209e47b242e987d20dc417451c3928e21d28dbc17325b5251e6c683c70832251c33b91ab1df1251e1f489470e3d363682c91b6849f0b0430c824f1b1947061f4824d2179093e1f490cf1d62093c17951b787d2426494f90eea3671ccc6e951ab86520d0c62951a79b660e128ccc6ef05f11d0622984c88d8f19e436346678cce195c2ea42bf857e1d026e3c4010b12371c95851919bd237d481e828d06e237928c4c6ef1919407e200901e85d30ba41e8514d986e45348c4806b1ca2040c5c45189978e21061948841156145ee1118073204d45ce76a8e5106063bca8b7c03f016945a6198832917bd456631b85d4a16742cc88482f6a29b0ca45e3514588a2446a8a1c1451ca944ee1f4841b18f544de01f80b6a2434074394511b8b221312889c06b0172441e006812ea1ff134c31586b8a1df43bc61b50f989d615d2877cc9121822e2286fd0df051e0a0c75d50df9bce09dc6f24285a1be0a141418df4a1bf3b7414d8de6a18b0ffc93e4f5f8b2a088c7af9026a1830ff484650bd807e0bc2858c3e908411cbe374872ea03f0b04189867f01fa1a0c80f91dea133101420d43198632470c189509580de459a846c6871aea407e80f92b0a1170e6c7734e698b0a341a2a4c54903b134ce1608e688ce719cc6994e69880e39a2842c0f305e109ae1359079256e4ba2841d19f0a4541de8d9907904d201e4293506987960e1a330d0390cc1251e1bc82f28cc319844a3905586723012734c697210536b607e8f749adb1ba46684d638fa21df46eb49478cc20fec7ae87d10efa375c596466187da19844a383a31ada356c160867715e70bcc1bc904e928f19844a386811ac5251e33083ed0e7219dc19683ed209e2bcc12383bf1ef20bcc1bf8e6901ee039c11a82c50302251c98380270c6e49a2579c677067e0fec6b68af317ae47041ec857b019a082c3be87d11b5a1042825cdb3204d19861f686610cc71cdc39c46618cee198c8278379071610543e8877d0cc20bd406690371659373e3418dce8cc7198c7c0c7371df1198e7c0867702d20fec3318f79019a2cb41ec8da70409198e6d68169082a1f443be8661165a32242bd82088cc30f6459645b38cc616cc33050418e6e3c1a7c0c3ed1f02091c1bf83bf207f1cdc1f68738877f19dc1df4f819f0236b420a87d10efa2cb41ec9037841615ec6444f819b5a3e0439b8fac9f0319dc6b04f7f8b2221527bcc24705e93d7e0d38db288bb1a6c013812708b93d7620983d718093d4616486569a6f34dc9694e6d88a2129a735cda7199539a61608e6787da49ca724d045260d376e06a8e349bb330846658cae9baf30146658c889bab332c6254dd38cea1c8a6e8c57b0415373e07e84ca9b9b0b1c1e84d599ab2218a6e5c4510991372626490710639371e80f82189b83165434b8dc09b8b1df419c8dc38fa2104a6e0c12d099536fe11b8d949b7b4ac484691de9b7706b46644d758b1235d26dcc1ab239536de07c82149b6b412c3c64db38252446a6d8c3fd0435049e09591448243049c090418b83164bb26d7c7ab0f0136b61cc8bc684db01e41364dab8306062c0134da987362ac26d3d0490825369681184129b47408c10d4da187320e6c53d4d9f8366088a6cdc0472311048609080269b332ac4646819f1711365e1c08383009a09523bcc7790fad36561a880269b27060c0134d91867e0ce45d74d8f80920e1a6c6c3151afe0c626c5d32b097136261fc8b889b0f0cb419c8bea9b0b012488e4d8387ee30da6c0c075211535fe03a91669afb412420a4d7ba16238d477581371ca135e60a08e349aef0d4c1e84d758206086a37dc5bd0b721bea6b8c3d120a60b142ea4d6587d235926b7c0b5095135b619f832d176d35ae03782689acf0b041f48029207e0bc26b2c2f306e20f426b1c3e9065a0d146ad8c53048e34c26b0c0cd0971356e19f834517bd35663ec84109a9f0fbc07c82f69a9703f48134d4787de03e48284d438fb2104a69fc2c50cad34f61cb84149a771a3c34985d49a6b091c15d4d3387d2093c698c2c105e534be22885268d231a4434a85d49a5b011c9184d2784fe4642691c05b2681348609e90de9a3f016c9ae4d1d88e64d6a68dc57725293466146922c9a2b00f47c0473b88da1cea688c60323b9343615091e0909b11e44264d0b88f239aa684c00d206d341e1ff9282908715fc4214ba7865a4c52492cba7124932d60178cb49a0b00b49a64d0387ba495a680c039244933fe1498dca99fb00d48fa4743845e1d0a1a7c22f069d0afe11682be895f))))) (q (q (q (ReplayFast.packedGroup 6 0x363e1ff8c3695e7101415e88b30f6232443438f8d060d22ce1ef81f70efa1ea43d3820506be0b721dcc3910821031e063933881930c2c064435b8ef61e043e287ab07720d6c16e4841a04244ba1b5c23906d51d161ee857b02f6082233ec4011b7917963be8208877f316c1c68c7a86cf0bdc17983538092473218ad16923562eda100c36720f60802126c5111dd9080618a820120c609341a987371c82301406a8b2c86a72d04100c31504020d4c6d483bf0e6e195478343bf84020c546d48353049a0dd496383ed10823b9a1bdc13b1bd10dd682a8c7a86a7033410083151b520d4c6c483be86a731ec18ac20106ce093418e831520c6488c1cf8baf1bb6301218ac367063a100c10083ed049a0d64911839f175e0c540fd92c7261e414c1bd818306ee1c9477a8ebd0bca324477584b109a63ba401e8cf90fca1d14122836702620d4c6f4813b010a3944459812686a745bc035806f23b23ac48644315849a488c1cf8367063a2ebc201820107da0d6409891eb23ea0dd439286590c2a19ec0148d8f1bd23af482983cb06a6484433e8cc5062a18b46ce8eee86eb09341b3840324460e7c09883750e324c9c579437586ce100c1f68420863b100c43a420186ea0c741d08201207209346028b2d1712375c06a8e3c863b0d9c20192b9242a08061ba903907da0d9c126813107424afc18e8201079a489218ec36708060e841f692bf026240e41268dcd06a2372418e800b031200fc0fa81ed0a2206fa6e4c131049a0d9c1f6903908060e8495f8dcd06a6414c8f58dc90e4a19ec6624dc9849a04c48f583670dca331218ec131049a0d9c1f6903908060e8495f8dcd06a60f2c82980fb002a447418e91670b7237226e6cdcd2449489e1eb82dea44b4ce48ee51eb8042004c07d51df8b12100410c512f8802477a6e4d11d01f637240108cc49eef3ddc021837e95872b0c2a9854b19452b0e56485471585376e8f58de902622cb48fa8ddaa18f44bc8634da99b5231ea911c36724330f843f352178d2e132a908cad1010a2f7a906c4512107164484152098d0603f418b51d9a56a0c5a6c7caf3008e363a6accd590e59470616380caa29b08d41198314a1634ac4200858924b53dde1bf91c104a9360e7a885d49a6f099c18b48458e961cb23d6c7ad1089331634c869b0ba9330e34192b0975f330c5d7833d17bd330e19a834318412bce88e80fb002a0b1c57993088cfb00bc3928ef5096217947748eeb08f63314122466b9bea379c13d8de486cf19ac33e873706ce2d0633a84b886cf0d9c33583750cfa1cdc1f6824d1a6e2d0406683ed0716472c8588d83077d2d06963884186f6472a33ec24d06ce34dc77c466b849a0d9c69b813107420e7c33584190e66210433e90ef1ee2330c7bb484190822f1a33ec36708320e7c1d0813122de47648a6466b86ce0e7c1d083ed049a19541c5867d1ba610842028b408cab19ac96e40c9819219528fad16f007e005407d51eb956202145e351d99ee201b48b74d3786520e7c6c34cab8a9632aa3bacd3723e519f65898beb15322edc625808502e6332c3ba867c83170fac0c5508b8efa4b9a537cabb0a7e326a1b3c367207229bc1268d8718f636a4773480990121422825c4e70ae929be8ec8a6e9d131654822904a94df30dc744824d1b0e0dd48f58b93211629ba8f9c3d7082547ae1ff8d871aea40843e78f5d18f547a62898df29d133a2439990eea3c31e2c3bb81d69b270fac0fd903919ca34246c98f6aa3b347641b351dda382489c1bf51d987d642628eac59106e547061bf85f907053a2612680bf1b0e3be20ddc07b0375366e265868f1d11365e3c48d749b0f361c8ea8c3e9b1b36348e04a5b870217d46cb466182060be21b3c24d06ce2c1458983231b362cd4330908b14b5475619683231819472e33a8724a38721843c789fa9c7b38f471b877b0e0240746684daf9b5e0b8a8e0c3fb082544ee03981b4a1eb0e7404281d8a0930ac415d8619211139ae25c84b3009644721b3cd9b049a41241ba8e6b18f60fdc06a8da906cd41261268e6b181a306433083d91b0e0fdc544841320923682735cc3f17d6312c1ec8d8707f639aa84ed10900164472816c68707fe40b4683506987fe1a1c183503789a6052a6cdc3e12132366a7c6c0fd2139376632c87229b3730dc1f0824d23662d061ff8b891682366c3bd90c11bb11d2e3a588608e7f1cfc0484b41a1822d027bcc40520313a2e1488f8c9d13132c34985d50cca3a162fb84b29b3740846ba4285850a37ac76b82871e010ca66cd832306522eba6cdcbb7066a2faa33eca991896152c0ec424da0220932335c37b258d0936126904e8b670d1477c424d8d020fa433e82471a6216cc1268d8307163de406683bf965a0d9e1ec84110fa21df481b424d87d219f439c8131049a19ac39b86e50dc6091c1f483bf1ef20dfc17980f71b3608d41628025002e4c1c1b3863721ea3ab22d9c67d048e09343358273059e0d6455d8c9720d2152c89d837b1d1639e474385e10aca090423087970c5220c474085b3093a3a143558e88a2770fa433e8247227546468248410884b161c212513b85e60f1c89d5069957641a459a4dd18e6e1c8a6d0c57b1b41356e1ec8dd0993f356c5e68343193d42c655d90b1166942fe963837b0e4919f6126867d0cd60eb2858c37b1cfa) (ReplayFast.packedGroup 6 0x35e69188d78a4e749cc7a9527b8af215dc4ec52738d8645942594f538cea1b12700cf531c0e09d47004f53851609fc7a9526d83f649849678724a4d3100499a526183f615d292dc19905c9495e1188233056d491e1189246a48303b401351958bea49021a8c3512329494e1bd8139027a37c2928c9df06662d2286fc00d001604ba6b8c3e91ae137ae86f8deb1d7e0a2c77341bf83ea07cc0c081bea49f153493d524784660ac271cceed1e5e3b6c7638f1704ea3aba717cb8107322d1a6eece2f1bba491c71c4eb58aa23ad2923c1331be1377609b813b1bb948f60388043017138be72a8e2f0282378a1bdce5106f63baa172c58305ca086291cc3f91b453ad629b8eb4a46f2ff451592f9164922562a88894a46b15442a68a74a3b346ac8ec5231a46238e409f8df0a463050c0a28ddc9af33bac6bc8de8a45b14dc2a18c94a457117c2e284eaa45306b42ac852296870ce45a1522584ee3af2911c3231879485631f88529b2b414c6ca83d09dbf0c0417e8edea4231fb42d04a43948611448fac5430a9a28ea8eccb5716ce0c8c4f34f9b86020bf47cd51d586063f0a8e6c5510a8629aa8e1c0ef042546ae8d58b51065a277a8d5c321067227828b4c58307f214f28acc54313d52d265a48b57066a279a883c551220d44ee1fe9334a2532d642a38b5a8a3f153428f510f8a862822883c543156d43be29b8a86968b43bc5a28321168543be193833316a10ec62c183f907613ad62a18ac69d273ad470581c31d25434e2bf90a8a1330474980502f87f640bc93e5085815a055a83ac3fd13f5415e66f92a1225212da82ad0cf0c26443a81ec4c72063132c80fc6690c3a1a72437c595080a21ba128d12904a20852041c03101053dc60488795048500865f580210ba93d760359107016d3bd666d82590bea12ca774cdd522750efe1df8bc69d5709248424e4187523c1a38fd1cd04ae17d438f4e3d808602d26eac01d002e04ba419d04521a500864198021025d36de26084a49b3f0acc15880b30c81327e0b186d506ad2ebe1ee8bae979b08ec5e64baf8af6493a38ac1851ba90eee929871486b7164c6cf420d83ee0d6c1dd820c862b0fbc6db40c7862a031c64f8ef8862b2ebc0638ef924a20c526edc079210d375e2028f709aeb0ffc6ba4baf818e2ebc77c45b384763af2063c273018e16cc648436d87aa0db26eac0f5041d1076305860f0e51031e063841d1b9b0fcc6e94dc99b6640f401346218c42434a6dec17525b5361e1d2929e9a9f19e46a7441d9b0e107463d4d9d81fa132220ec0c725ba4a441f990ef080610741d282010be207ec5c486e71562365c64685910d9d365e20091c324f9363e963930f0325361e0638d8718f5363628a86e686c31ea43d3836105bd361e1f28eaa9b0716540fd905319ca411c744473987e21ce2590c2491641358e2fb86e69ab318ec8ac4c218c563c825f5c01f003204ba590c0f705e1092e36b84e706ad031e0638b2105820804125836787e21a041b3904e849708041258b1318f6316c1fd83d517d61042589cc5b072231ea36cc3fb1ab119f627486d884972c840638b1307c6100c1254267a042407433e424b8582092c34090511a6203dc0738b89203e099413389810462053c01383d106aa33146c14b2196422cb25bec3d515312c8661b8b21018e08041ff8b7d1aea40843e78c210cc6358c631832d07b2104a6b1c3dd0cee35d43c7886120421f3c09892b10d0640c486284b923aa326a331c3f10cc530861f88d8721dd2df6590820116fa0f746b18b9315321f443be8c209ac7031c1f88d631b0f1ccc39c4d63964243ba610c745173d2c86590820118f6308462d4d4b9ac2082a610cd8f186e0f54196841317d71f443be8b2d0e8a32225dbc45109552dbe3be874496bf0e3c8c88d02966b08c411982b296432c4c5e341a58ede0692589c0c7040216542028681209e409c82381232606092407b82f495cb101482b442187c61082420c8410f9d2a661fd83b88e3b19d438e48b38f9e103680e927c818f301459680c718f60ce463d83fb1ac63d72194c3a92081031e5968bc7065210341008c5b0e66031c19e8c90818f035420183e7026238d445983a5018e2a6473e48b388060f9c20d440da4c20ca6194840d160a2d7c5f583fd04022fe41ee8d7520421f3c8608c2120ea22cc6c38733257522ce572873311652b9695d88b388263032206c40d16262edc194840d16de352c61f83f91b0e2c4c1ef8412881b352c6c38329081a2b9459a820116420f6c1fe8d8c881b0ca46a58d8707be08041ff840d1166363463148b387fe0af44598d96881b0ffc1008b7d081a2e4a6a5c3e723660ca48774bdf8ace341a194c32918090dae36d836a86530ca45964bbd8cea39aa194c329177a30fc1008c2b07222f7a629c4df09ed2f7e1fd8bb719992ef65de820118b52ef61948d8707fe2ef4206c2bd11661f441ef840c977b0ca463d4bb78fa21df46ea440d87221032459c0d511652bce1de902687770d8c1ae83bb05b90d6e1ed835a953305c40bd8ac886530ca460247b18d9a4c1437b43298652101443a4329965a101410080d515322ef45db832917be0af41ff87b095330f9c1008af31856314c19e9099074a2a640b881911cf92bce6c780d504020c8c5798c5a8f6322cc42d87b10d0e341c183857d1a95)) (q (ReplayFast.packedGroup 6 0x4bae39a8720a5bf456c10c484190821052967c33b23e54a3e35b92838e92206a933c33b081d46ce1f391b2a4af08ec76252318c6e1b1290ec5a3214e2a628f7d2b123bb42842d151d58cd2195a8e0c40124f90ee61ea83b8a20b0af48828d06a22f15fc29b859ea1df0f741044fc19f82132285cc3ff10a1428e3ec84149a43018c6904d1d805e3472685c2811a1534260fd8d089f3717ac85c467d87ba4c42092c12523810d561aa867c9ea31a647a84e0b805e3b12443c401110d1e6e8a6879a9b63164496f4af18b124baa574c58524cd2ad61ed928e90070fac6d58dbf070d192e89e88028c7718ec6498545156918ee2a78541156d08761ec8e0a837f1ccc0df821d02b2192c1d68ae90d8618fc31d8db095d31ccc10e81bf02ae192c1d683ed0cea1b1491782b506f2472a44ac817198d200e25485648d7f04740ab464b8c96200c10e464b837e087432586830d7e1b04349868f07da2ba40fd815709862bc4119924720a60a141fa890f112a39d62bb8e3895d3192c35f83ed0d1e1a4c0df821d15d204640898159096603b421792311b7e008c923818f23b938e62c090a30b3d384e28c92529b63384c259464b843a192c0ac86750d8a12cc076819a8c9736c40df821d1c721b0c38c864a9c7305642648119023e1b1498a85eb096603b4262917f0b2218fc75a933104aa38e2715ce1b08f238aa738c55121dd39be7cd8e6f1cea0bfc7384f9b9f3647547c54fa5803a063a742c1b5261536561ef820a837f06fc3608d9515d213047d24e498e9640326cac1bf0d1e1a4c36086bf1b2a0e8c92b8e569b2b06fc57484c3043a044c08c811d0d1e1a4c35f8e85074207a40ac83ed1b2a42fc4a383cb079e0b9c72483869b2b1afc1f686970812393434786930d82032494184b3239610bc9838d95222e242a7acc0f110ed3a160df8ae91c9a1b04142868f0d261afc1f684b3239610bc48593069caf12cc21792309c2703b48bf4ae982ae08720dfc21d02ae046408f811d01fa1ccc81c81591b6219d425980f101da1b142f6917f0c7e124c8a292b719be06fc1c58ae91c71382e8c8820a95d348b42b88401225e40843c787cf10c2104420a83d91c160c9c5744e0ba45a2ec4199854317cd0d460c083509b6319d425984b90d8a47bc362849d096510ce248855c843b10cc10e85971b6244f48dd855e9b6340e470586bf1b61381e2c1859f102a40749584db18d1e1a4c1f684b31d0a10bc22084b92462007c85f80fa9ae7040c89d4d3587f227ea521d13d0991199e0818db08ac712442b144338e6610cc709821d1c0e1b0434b86931a6a199c0f9837b1ae647d452184aa9ae748746b946678866384c70386c11a6a08741bd92ed06f63bfc33389f49c0f384c10e8ead07d21b0c98f92ce88670874703843326363d62703c21d099210ce9918f592646384c35f868f0d264c8421984ac9ae7395c7768edb1c0e35ca991d3211d5a384a990ce1307d21b0c98fd0bf0d82185c36184311a7e48c298dc4ab259f1b0426452c58b22148a929c07b08bd005600a800b01f5450e2c1877b0efa408440b821b027a16827e0cf7508bd27d64fa839b136d378e4fc8545136d0dee1bd92532286378a709ce0b0d82384c7d2c4ab1eb31afc7424e139c1612f434786930d7e3a141f684511b16472c2ba92c50dc64b3a705c21d099219d470586c5096612e40258f589c171b1424984b285970b2c32b46679c263f04705829b1f490b162ea82c50ccd3e661ec90aa9c0f3e6471582811c0d4c661ef8208a62b0fb439253138b024a2a981c58107f60f5c85552c587da4b12742c3ed0d1e1a4c8e584b31d0a4a0c8bf52cf804613aa962ce490e4949ce2c083fb215549b62d19261a14e1052127c161031d0876127821d0d7e0fa485f84c30d1e1a4c34b92610dca1b8c72481fd004149861f491caa17f08c4967443387d210bc8e58379259e4c1a10ed0bf049e130c347869309821a5c36086bf043a37545f58e6b07da4984936927309ca4b1210ec4c3245e0ae41428e6b07da4984963930f1b0610cc0b0821d1216469a962c4a9085e10fc2ea4af1a4c210cc57850bf849e1afc1f690bf1779380670092c4a5db271c5db854d0aa2270a96dcde91dde0a1c76a52b589023f92222cdab0421093e95a83e9049e19dc8e584b309721b9422252d387b2082a967c23505e549463be87d116930fec2084b4396922d0c19f9250a58b3e94705828f1eb52d0e5a189dca56b093c93951d78cb200a2832d1d720ca34e21a8c4e706a14a1e1eb83fb0642104a7edcfdb15fa0cb457b4fdb86720c8c5864e139c260a5414b8e2a9c27384c14c8fdaa4e70fb45de91cb0cea4bea8a9c5810b413e6613f82991f313d663618f59096538e678f8df31e2e11bc71c4f5387da42fa6b8cd71156e14e464a4d718a8a14bc55c47cd8f9a1f5a127c24f0c7e3d4a2b8c5370a862e72127d15324e619dc36283e90cee1c9437186e50c6a093c25983e9085e13142b88d71078e0bcc1188666849f0fa41275153a50e454c88e8b40a2a749cc2cb9153095640e4954d1450abd454e943927308c2165c31a9153207245142af8eb51afe38e24d0c5370a862682943d273250e4a5622084a8a50f49cc3618635250e3d449415287a362437a941c011002648c61f68af1a60e1c92574cae9218a2bc2428c58110a1) (q (ReplayFast.packedGroup 6 0x173434e844f00d214b434182e313010ed694785a285c71354098858126c247bc21784b5019a12cc32c84a50d6e237c41f833d0f52417c1da83af05c51ade21784b3094a196446f833d0d6d21fe2e385cd0d3a01a4341844f0a5a171c2df8431085e223445c886d2562162443087ed11a626042c6855b0c8221fc492904491a7167c441c577110522e62278431085e047c26384b50b22163407789810a5a24a420088d31c712236227852d086210bc446811f098e12d42c8858d01de26044948401117238e42bc8890925322ec47d87f321422eca45cc4011b2e38e42bc88d6911b10bc436886509661a048f58f230b22365c4424727920622e46cb89b08d67190c6b7457d87be0b5c1054501886210bc99444a5885e03e425a444f8862165409684c680d31a0c2e685c70d3a2234034907b216e2604218842f094e129425984b50c4e19640778f23258e15f42c88cf1089e140439392b10dd2240c47d84f109aa3c7a227c85f0e92113c48190c310d9113e20086b3089e21ee2bb89ae8d6721843c7912f10be1d2435a86b3027a21ea034c06912d922362e685c70d3a41ec85b898100d21a0c217934f11e2233420092b10af2429442d888d0efa12d47d980cd1b2a24a29a7c5c70b7e10c421784a7094a4d3c9b0c42f23d64d7634084b2a3d710bc8f584b4889f42942278e38a6b30f9420d5329894e171c2df8431085e12940598642a04734d48119324a4a34d84218842f1e163c542338f20933b15e41ec8fe891a715e42bb88d2911b494444684d11339494626a84cf10fd3fb62308feca453429c208455d8aba01a2910c55f1e69468e3be8da0915715442a188aa8f0f1e1c2ce50d98aa214dc4565003855a191a800c57b1fff1b7c8214ff7a4a208227f7c23b06663d5a3c2c7450f0a13e27f6c56500d13f9621780ef09693f863998677257534c633b8d309fbf0e7c05f421581de0852459c3fb1165109637784249fbb09fc77b4a9988d237d2459c3d511662a627ddc737018d3ece217868123453e5e1d080be9f2b164c9144f6f815e07d2791c1fb20893c3683785a29c430ffc71c4e1f87f6214270dc431085e4d7241dc42f25a11406958886c88d71014910409588064362034c069107611ac2808f23012920ee217850108623c22232c5e126510256218842f012a3f842418fdc812b11c42358fe680d31194218842f1f7609cc7ef8e21054e3ecc0348f951c3e3f8c34f8e210d821b0c70d883b1fd901a62178fdf1c4211842e385bf0c823f7c23180691ffe10bc71084310d863f8a034cfdf08ca3eec2178e21054e118c7cb8069055a3dbc7d982730b8e174478687930f3a025437b90029e1b0b540ca4e1f9e1a387c7954f0d9fbe119c2178f0c9fbf10c478b4fbb88623f7c78b4fb39f76118c7d94fdf88c2171c2df86471fbd3dbe218842f1ede3b127efc42f1c4338847f284671ff9388623684631fd5386e80084631fdd11962328431085e3f7c70d8e2108c638927efc431085e3fdc237847b1fbd3fde218842f1fca11a47fb534b880e409a48cc58d123146b62c685748a0310c49b185011e4710c478a8f2926b211a423085c70b7e191c3208f8304e61b0c7928df11dd63c8c15782ad054e177c77e8ec51db200f403491ad26954d8e23b84631e2d4d86218842f26c23c242368f0ea6c3118c23c8f18a67b05cc7434e1f88c2385e2e385bf0c81119699e8431085e119470b846b1c31119623b84651c3d4cf623f933c8f4f08b411787a6a6bb02bc253535b8aa222e29acc42f1e154d5e3bf87ff09ed4d3e0588642889f4d3c4d289b10a8a135422788aca69f14bc29c89af11561354227c0af089d4cf6218842f090a11cc7ee4021a3620082716c5e11c5910ee24385db006210ec3ef933ca31701bc8c541338266022a99ec0570276121c0474e8d80b23a32873c05d005e439a74ec5dd0c653a3601781c9051e0242740c05b23361f7c281c5df267914069a78f2b1e3e11b478b44f189e23a742828f1a89e3140c2808ea089db13c474084ed1d1913c627884ef1e214d4e2f0934a99bf03c466f534fa69e3c842388f14a69f120c2358f18a69b17741468d10887b00f421e534b85aa0a241215345893a482a8a5c2870c0a0514358914aa68307ac05d48c180da230212ec2ff04b94cfe03191a4a67b00dc21d533b80ba00b40e78090a3f701348fd5339828a136299bc82f0cb946168c28090a32f1f248d2514b8c66465c87d50cda19a2aaa308d14b0c2118862188620a6671244905414180560504047533188c2482a997c6ef186925e63778978a65b17ec29452eb87ce4baa995c06f054602e2994c2d504850156030828105fa0152993c06f00860a7c05c51838c26187c15a500588c6177c22680010875015630280549d7719ac14982871d753fe62a18577198d3fc634390a49fd30fe42c190aa9ee3163c20282229c5b0b541458f7086a70de41a94e2980da01048c14e239c4638a47fd846f200938a623984851ff1388e7168e2908d6388a7f1cfe91ff23f8c23b8ffa9fd33fa47f8846320093fa6223846b1fd14c8e07784b6a64301ac05b519b805609fc8cd5243805e490a87dc05b04fe023a308c61121f53fa67f484651ff14c7e6d3900ca637160c2d090a119a14c465658ad10a822b12985cbd314fa021c4ff52ed8aa2168a1adc40506b5) (ReplayFast.packedGroup 6 0x844109930f2282088c06280128c37186c3918653032d19fe1608a1b0cfd10f601c90732122338c21e49ef80ae27ba6accceb21e248fa30ec6530c3a1752099c057005604ca69dcf271cba04ec6fc4d0f82ba0d3c3b881a299e312dc66d8ec499b315dc2cf4bdb8b122f6a662c44101ea12d25edc40120424074897872d17af03f43418cfa94f711bc91d4013802640a21adc01306b5111600984449007004c40142c580260b12537c0131b7d26c60098daa935f004c6e449a5802636e24ccc013234d261e0098cc4930b004c6cd49818026364a4bcc0131a7525ce0098f5e824f004c093496d802636ca22ec01308b9048600981208f37004c3cd496980264dca1a4c013069125360098cd88d23004c34841b3802606ca332c0130cc9250e009930681bf004c06f42c380260b0a0cbc013032d175600985d4804f004c013492f88f633e2122c60500b60a3c130805b0bba0a3c017879f0f4642443aa8245072a0242494c13b21b924869a490d0923304f408547df8026491c6ac414199fa1f7c0a0491180b6490a486c46f21cd240e0a28cfe91f71ab42ef803d05aa4c5a47bc135110923c6020806d03b602da473c161208e0ef410848db87f20f642bc820b0efa450c6e148ad871e408a455c173040d1dce25c8773096922661a284d521550bde00982f705e60314840489188b24ba2442c28d05a635a241dc23b05c119be00980e1248103a600980e922d915762588d630e4914ce2ae853317ae14e45ea45338a8a14cc5ed455d94ee29ec2978a788a0335c4537414f8026053c05240039a1e000c86e44a5a5b612946fa827f1db9129614c82811bcd10c61c683330829004e4488013094a260421889730b223fe4171caf1102901a61ea921c8027004c252889900d21574478406992f219bc17c401380d210c426480fd002646640098069228a240c1fd84a5130220ec455853710a1004e21880690a02132407e914500260b8c481889911f624441cc8841067e0c9c442811f12851406456878f10c2140425289810aee16044818069228a4a344d248ad8a0222ac03484311b3a44ba455c4a5130215dc44c88f69123226447348838b024a3241dc8991075140648183fb094a260444c80130a0214b42ac88510cde0ec441dc6ef11f519be03484311b390d061ea83408b8f0ce48f940138026171a217c3450d75004e455801312d22464217866f11220e6c41d88db10cf13541a2926c8cdf10bc3378ff90b46135441d89ae8cdf0fec40a901d24fa0fcc791866f0b2222b2337c815203a0fec93e88210fb20e6c51e8867199a0d14196833f0cde261449089291219219e1fd88210fb210441ea894c885f246421788671e46220c2c8888491070fec377888310a124a61238d30924b0e6c2bc8cc7214e16fa48cc5791156240c66388170efa0f6410580cd125d240e0098968919b13542d148a59d4e205a41fc3d5071e1042364c3b1224e0c0471c46b78b261ada217c42f0b8f12944c0442f8b2e3fb4009842f130e16044528551259223342bc83d90b3e205c3be8da1133116fe1ec8b48885f1294009842f10761cda217c9810b7e10bc0349145107e1b242518f348b7f260421780b100d2171c2df86431e8a3cf4481935b25523cd2481c6a71df1020e1478082885f01a48a2842f0862129c03489190abd1f9607e87e48cdf16444a140138cde004a46fc40113f614e497948d7902a168a45dc33107fe49aa44cc069086246c244ac5811a0d21fe26a886d87fe3fc2432c4030cfd1f9676f91728f5705a4104475787be3682393c40113f5182684588168ba33d542e88289051a09d47c945d190fe09dc74545cd8a6e4be2010c3ff2209006e2c192f8802746cc46f8013004202bc2178431094e171c2df84a90c8615640988461003617441f392bf0dea25e48448431085e37e478d8ef71e26497477140218026237c03485cd0b8e16fc21885d1085e46cc8f583e5042214040f384a90c864afc01042e3886210bc31f80b30951004e4908013236601a421891b111be45143934013894a26040348431085e24bc066801305c647ac448857907be36543c084b30f5619649498899023e1322171c013125e033446f84a513023f9443284d5067a01a421891450992436407e81468027237c252898100d210c400984d505c63f948a291b1110a365c43642e3925e237c8f580cd00d210c421782e311a6129a171c4a5130201a4218852d228a46c426480fd05c615e446b8d9711750b8e0128d9524d222ea012c77d1129004e34f88df00d217342e385bf0862174400991eb05c60094010c0210991009601284032036363a009c131125e237c23080690b7e10c4009842f1e163c5479286090eae3b1412a8273016248146f84757826233e401e87dd0fca432c3ab916b1caa05346f88eeb00ba0cdc04748df92da46cc70b925091a7053426448b98b024be2446cf4f1eae09fc6ff487f9f1209ec7d3487b87f60e6c10e483f8a5a386c86c462985aa18a2034c83b00d11ade08d934a8d6703340aa44c387f24b3a227c3f708250cae195904c85c7171c2df84310036004c21786b280d317342e384310cde130c263858d13020b8c34e844f12061004034852d0d0621ec71c44c38b8e173434e84c3023e3c8c8f5466f885e4d72171c2e3094b1634337865900524112171c87f0b8e)))) (q (q (ReplayFast.packedGroup 6 0x22221b8c87d132a0cf44914361929625941c7889c84ef09dc48b893d0676252213bc27712460cbc49a427786420c944ca4099813222f4201891f127609dc485839f11ba0d841b88325253e260a1b8c96f248e22742a5929f1276173c2e485c10d3a260c320868709463f0a13bc40312760c7c1de823704620dc413b838108323be21b8c5d30b921bdc13985c1046608c47a68f631eca10642e88f570c8e0a0c3838dfd09463d6a13bc5d30b921bdc201893b063e09cc20282330032008c118890f04f609dc48983711f5a3f3c7e583a10dde44d40da89750936128c293491388323792487c5d30b921bdc13985c1046608c47c88f8f083217447c48647051e1c1c70184a31f15026645e84050132238a1b0c3a50b92170411982311225026604c890f117a100c00c801f080a04bc1b085c10ba6247c43c832302061b9c739490f921e22f2489d29f1b3d026645e8403013224ea487c403127502662c480230132252c44e92a312fa33546c788c4813302644a5890f122502660568098922708c448f890b04760c7c7b2490f917a10647a7891f12161ccc1c9831f1f250d861b0891b0dbe24aa1b0c6db117a0ef439288bd0cb21b6c1de8721080a100c36d92eb12fa0fd439985811306252c471893b064a341c1ed81f9057a0d8442d48dd873e2cd245ec011046a006411b83e71dae0f44014904d0cb2337439291b31c8e417c45e841b11ba0e7c1d080ba91bb0064052814d0052196425984951d9922f600c80a5019a07f41198231197e0ad445e88dd121e244c48285830a8615ec2cf906f1b29417e2e485c10c8647e41cf80b1248d391e11a823707ce0f4401486590e4a17042e986e69a83350416a8d449b4b08cc1188da49c8717242e086429bbf08cc1188e471bbe09e47214e01846608c4700431382360c4a704ce0904f23e2204cc23304620262826c0110032007c0fd80fb0149411611a823707c642fc8eb83d0a0671a04814c3f1217d404e2029012a047151499e501387ce414a7f8c89b02f6223a76ec3e31d9319e485f4ebb82e2233a335cebb0cd63b7413c8ec89f670ce41a289349f2717242e08233046217447ab8f890c8a09e40578e089e9f02b49234f4982e605d44614d9d8b0e067c6ce4549810e15225afc3dd16bd3b7e2bc895a9c6b0b5471a4ed783f608d411b83f307a13a2e7a78414912f246c44b8171117d37966f28e8a9d9748e420a42db85ae3b2c1698ef085af0b6c16b8ebc9d1708cc1188ebf1dae09d47734de5846608c49128ed4947f080451f4da5856617444824d7587f20cb46d2866685930b248ea4ce986024ac2042c08520c530e60cf853905c92f2608e8384810b02140778a34810b094464880851d1631f238fc4d125d9094612890b68c03420c26481990d06371a128d2c9146a021463e8983258e05a43008b8b1436101c61c832d0a5a4b2451a808518fa0944559839b199e28f464787d30aaa1ddc7d94601a59228d40428c7d07f24b1c0b4852d04a22acc1cd8d97191e3b7c3bc901107ae301a128c08518fa40e42ab8c5d1166323a042c6010e3e021439a8c90810b33a45c58c8b0b120214084c54319b102166748b8b0b1202141f2881520424074333912f1aea4ac461c80fd180e1a0c95f8bc920723d2462e8251027608ec7ba81091bc93d265e48c07010a0f9481c8c5d04a2495a042c0850c034a5c51a408599d22e2c5598f4919223e4c6748b8b15663d24648858307ca08440b492ed102a205c40c90210ffa1ddc3a386671872100c2a890f5179244fc9ac8c5d0716021404381d8810b3d246488c8b0aee2acc2a883e5042205a436f83950e2e13f438981d90c0200c42ed80851ecd3d2639a871f817e0f947f88ab307420e946458c5d17921b7c7a4930525224b1c987871f0be2079476986431bf60a4c79e4ff19fe206f46484ff19fe23ca27fbc5651e693fc66748b8b252e28d47c9c4010b0613446428f93043627ec07e8c8f1fdb164422884c69f27160c810878f102a21849588683228a323c7c98fe58a72167a7d9c1d9010e32127c9c577191533a64c18ce9192241ec61c8f93102a407498790c5191e11ac091835a99d30f941098ce904213e4e6458f9315660f944c1854519ca34241ad8c8f1f4f15fc66c4f9399ae322c6478f930a5e15fc40b8cd89f271ff46458cd7191e14bc2bb8c8b19ae323c26f9039258e31740b48f718dbe13e27afc4e7036214927aac53917653d3e853859e9e470fec1cd927d202616fa76fc55524de32140438ab299d33dc40098ce89d4f160c3334daf81aa36bc97e4dc587b203546e28d949d173a2c0fd8983191615dc8088c0707ae3a9c2a187d7224e1fb45c58cd90b4616542bf84d10aea323c64284e708a233144b684c69d4f3a2c20a85771d4e0e6c5594ea79d160f5c4c18543224e2e2c963871520c605fc07289ae9d170cb419c8c39180e351e3408d469b0710146c14e1b88a24b1270bc52f09be16746ffd1af09f1379e1fd883e9b9320546dfd01d238136e61ec8ff68ef307643bc84109b67102c7c04daba042402a6bad12f1aea49549584d9d87f2478410c4d9b87b20e6c6c9d1911b411e162bd817b0f0935c623d814084c300bc13c805b206609826b7c0a9013e009a6b4c27f101d358e018847b00b64d1a009c0c5008e004a671d027077a084a50dc58f07e6) (ReplayFast.packedGroup 6 0x15be02d919a8a6715bc299494980b635a2460c0411181246e2c98f5e922b3b5c50d49098546462a47fc46d267d22fe0428b2e8cdb19b469f420d87be0832409c1fd1d111dd61fb8774888b0fac22242c592f20b1222ec5c908b90a3e14788128a6715cc423414991fe22fc0e08597029215dc5e58bd50a66067c3fc48ff829215dc47f8bca829324248d9857717b213542bc8aef03f622fc0978567202216445d58575067a139c200908d176a245407e81270292021c6628bce922b15dc484859123662f642bc8aef09aa07ec45f81c102623fb491a8bcf017a168c043881523d22bc2484d1b30aee2f6426a88bf0382165c5ea8533033e168c40a902123bd241626884d517a523f6268854d00d122fe45f812f0af215dc2b38a7715de2f5447e8bd909aa23fc5e59011188a41ac38a8bab02fe033407280270c1e2ed42c8845b024e131a47fc5770ace15e457788fd17b213541fc834511fe2eac8f983d70fae40943f680fd0b4615347f68bce91ff413c34080f9062a486c17a48fda3662f2c47e9011175523f61fc833923e60f5c3e78d7520422ed489780fd11c3164490b48bf880215dc2bc8aef0dde470445382f910c6135409e87d917b240448d98bab23e62f2a453cdc924bd224e1fc85c68fcb0b046a7460f8646377a2e7d2290b3d0f261f8868124c50bbe48f9029123e173c1778659005208d411b86770791173e48f823504620bc41f8891e883b04bc43e43c981160f421b8cce9225d036e01a80db048509de1eb83d9117d04362c782770b55022e045896f04a2173c2e4810d06261a7408e8cfb0e6d04364b7810d12c909de2e485c1046608c4056855b114d04364ce8251021a0dc4485410d84ee0f241198ed5133a0fd4128812f082a1f3c80e860f11c2047c20e8e5100c20432307c277082a1f3c80e90211dce0f244ce82510c1e3bac4a48909225e4ac407e86a502ae0abc777460f8466246a1e4c2fb04ee267412885cf0b9208cc34e87e51de61a1c47f891510820dc61c588fc84ef25bc4b2808b133a0f244b7825104660064819827706e2047c18b81570e6e02c485b858d1b6246a42634371922a0cec482408b933a09440978ef9011608cc77285c90ba6085c08e86f71cbe3d2c3079132811709444b7899d1df22ad447e838b01160ef41b8889312c9022e4ce8251025e07042e485c1046608c47728ed31df22ad405682b51bf6190402d802f01161184693874f1e8a078c8728f1c956b17242e089150c863cf43588f28934326847c8827b1f95268613a828d1f3d2676118823304e6390c8644995846608c44468275051638124b7c3e701321a0485f48fd8b92170459a924701621902204d04501310dc68e1825190f204be128812f12c909461b8825112f90dc61b8840911fa40447d948fd86720dc41f98ec9123d10261b88ed712de085c47e92c707e604bc33a91cb08121a5c8e384b322aa481c7769145134125be47e837107e625bc6e986752396404476b83f5258e174c2c089950d061b0439684b310c645843ec91f31b4926561b88ed7025e102433a81fb0b82004401185d30b2a12cc8d8857522fe1144275496f86e23b5c20388e291fb3be409782510e6d04de1ec83f90b06267420981371b451d362c18ea709aa1d321b8c131025e23f41b88ef904a204bc47e873692770fc469848fd8262004400f88fd168104be0978edd013104be097809908064112097ce3504a204c42e785c90d3a04bc71a893b0b9e172434e813117d608cc0818e4f1cb60bfc72848bb8b0222ea4b5c3d9263d21a62bc821c86c30f5444c430387ae35d2130c5790f0509461b083f310d238dc1b08ed704c20c0c1288407004600640da85d30b921bdc68a83f5068a10543e7901d113a26544b788e3068a10543ea87c70f9e407495888410d0603f44b592e909a618ac2a98087088e12324cac8f91b2e25d24b7c5551a5d0c0e1b083031275252e2aa90b684c30d8481c894b12de38dc1b090390ba60fcc70187250cb24b1c83180cd0aba3b5c1fa86df07aa40e44ca85d30b921bdc0b4823304623c0c7888f471d9e3b8420881e50bce094430787d11bee0d1455a82609c6f06f439a89649c0717042e990390dcd23561cd839111350dc6819837086c3231472a81bd0e6a380c11a823111aa391c0118011031a0ea41b08e371cfe035444b48d587da00440118237046212e438c818f070d230e46488c31166235272ace03109e42dc09885c90b8208cc00880190462156c3208cc11af1391e1f882f09c6b07f48094e03826237f6008801f11fb40cc07d430385f6173c2e483f310d21a74181825106623bca434c7311ba50c0e3438250825f006400f812f0466238447f886911fa135472a8ed906063c926efcea7020636d26c9c6871b8d34561cd889c997f033425a49958722252a4abc0d51bbd251626f8784926b08cc11a827725120dc247cd27d11f10b5e16b8e351c6524c61698d1492270f6448748f387b2364a449c9130466102446283d908221f3c3e89021203a1df448d88931c1a23ca48dd12f24124ac248bc93106422512467c5790aee233a487c5830af2104410e87cf019a4084487821a92270fe4471490f81fa054a189c233046a101c18948dd8b021cb245ec54519b1229e32082b4911322247f888a691133d2475d895686e30dc47d988710676)) (q (ReplayFast.packedGroup 6 0x38fc6fc819b01fa0a7c03790710c2a459c78d8f3f0c3e3d0c351823f107211848cb400381fa001479d80031bf2074414f806f20e2459c78d861f00c63d0c11f8461234a1c143f58e3f106a18543518f3e847f0a7c9938cdf02a907460018df9000a3cec0cdcee319d61e8c3e4932d1e3604f647f8f26800717ec02880051e763a3c09c829901b2073c0e18f051d42000c7718ceb0f461d549af90fa80070a74907807904d2459c78d82fb0bfa11d400140d985323564771920b01b23c6c8388491053a04ce0a08f3281b3482c2308299247e1d3c86580572349001674780051cba3bdc09e8f1b01b23b8c01a850f1da103668798df9027200b402b819b0a1e012c7688e3f05160b4c06180d902160bec88f82a51e0a097c6808795247d0366061802d0ebe1d843ac90910ea6036411f8171026504f679380051cba018c77b85ed1d1e04f43578613089607442268ee3006a400c768444d8bda182a0e8ce8f1dee001472e8063027a112c35786131bf2055c016846f14163b8c0e8844d1e0a0a5412f933b06c6270c3a885b103da424435e444d854a47b20e8c00502ae37e477b8e5d027a3a3c79981d10bc2270c7688d0d03dd112e2238461094212746fc8f33005a282c0e88ee3011a1d443a790912196113422585b109e21af603c909f1cc63c14768828923a11abe0028ec08c170a9c8f1436388de24a2002ce8f000a01cc035807700ea3a846fc8f1b1dc607847688ef7005a09fc673860a800b001476883630c174d1479945a5a6823c121b1c0051da2143c78d83631ded143e249920a86c7001476883631bf2398c771827f1d1e0744016805b08e645421b1c4a1241500167938e8f03c23b8c77b80390bda143c799849d22c637e4145814526a20a94782825f06c645fc0258e3f05a608fc3cb87990eb61d54002450f9d1e0784771850f1dee16942f08df9054e011405c45e18a5a01fc1458145090a07444fb89c3054a07d22d2c52d1d1e143c77b803908c212842498df91e360a2c0a281d100ba29ec96b8e2d0ea23d0c79f90911c9a0c3c35e82a50b4a3c144dd89c9064a3402287c1311dee458c6fc81590516012c258819b1e7e3c6c2f082d51219097e0ea81cf1e66455474741e1806a3bda0edcf33206a01863858f46806b00d478d825f1bf2018478990f31e763c9c35881db1cba13047a182ff03c204c40a688851c7d07860308f1304be37e401a8f1b03b639742608f431e4e43cc79d8045092a01c411c825b198207842418f3283b7097c6fc80351e36018478990f31e763c9c358827505fa33ac47b813d0f4238fc3dd84b1068e0b5479f40619e4e018472e80351e3606540308e5d04be37e401a8f1b04ea182c354850f19a638fc0a68f691e76126c0ed450f80c2397401a8f1b04be37e46ae847908ee3cec79990e10a1e463a30ec4c11e3506562608f4280c3018409e8f2680c3097c6fc879f1c7e00fc03082fd006a3c6c03882751e4e342c79d86170936203c69881950f261e5c3ae87bb12320d1c060869f0d5e3cfc17785e923f218741aa80269a6300d478d825f1bf2126c30b82d526aa3cfa407c0351e36097c6fc849b00e2185c07e8fc08f3f179c13a80db85a604d406180da84bf097c78985e704ea3c9c0a28d6284bf016c01a8f1b04ea097c79d879f101e33ac7a18d27898239723cfc02f0f3e4244677ccf708ca20b671f84b11e7d097e017805b04ea33bc4168e5d05fa27bc3a8874f21221e74232825f1e7e16c425891db1c7d20b601a8f1b09823c9c4168f4299df00d478d84930bda185c02d82751a4e39742608f271e860514242880f1e661e8c6778e130eaa3a3c6828ea09a4f349c79984851e4d349e09c80351e36124c2f68617005e09d46778e131d1e3a8468281c30ea2349c8488f4322be119435e8f3e855f11ec7934035806a0abc6fc846f1e4d0abe01a82af19673c4c2318f26855f00d423090ad055d00d665980351bf132ce793802f17ab051450542af9e7617741578bd51bf200bc653d14b1e4d2f561578035806a3c9a157cf3b08da3c9a137c7191e8d00d613a803519663cea120c26f1a2100d613a91d31cba01ac01a8e3f03c605343c987dd19f23c4c25084b11eda3cfc15785e108ca0b54782803904823a3c1b292071e8d00d613a8eaf1e86334c78984a1212e00d4309846524063cfc7a386bd23f124463588bd483b7076c4888f1a97a3149c2788bd0922309d48a741db945a076c7a184c11e4e04f472e41db9e4e09d47578f1b105a37e403886a90c1604c40a18e3f007e07847898f691e76126c7b980b7055e3c140ed8ea1239e1e7c8398cf883b744c40ed8f3321c63a3a0f0c0710472096c87984951e7602e405b85dd106e0acc0f080651d4120b60a2891121e225223f0c6a70bfe08cc0a2848725ae20b43198f1b00b220ac75087550026024c74781c103a2329c28c8f328cbb1c2c782464d8c9a1a942ff85db0cba401499b87e88cbb19343f088310cb934be3878f3282831c3c78240838282020c71f80131d1d33a624e84a31e2637e42ef803100ba05149a34cb98af605ec27c4beb87e61c925eac28d19712cd633e906f1ea92cbe1ec90a895df0e442e741c787b21f3c3e890210efa402c0e38208956b1a0c7ba4a778cea4c8a3bac3210ee9286e6a08028915b0f5445648ab8af622aa4cec17b2001) (q (ReplayFast.packedGroup 6 0x33e43508ea880573c9c09d80fd00063c4c23d807f02ae27da001c02b1bf200e479d800322c63b8a001cef7005e000c01c8f3b22aa3ccc0158df90942048471484f10a4e00d476891fd1e0a09f45e2412180723cec0158df900cf0ab4030403982423b440158df900723c9c24f8f3308c200bc78d8603000604e441390cb00ce23fc7508e5d03c23b8c11980131dee244471f413982423b44793802f1e364d3477b4121807200ac6fc800302423d1c306837d243640440598190824300e40158df9093e09a2017c02b1bf243cc24a80391e7500ae0158f3b005e3b44090850f1e350486001802b1e7600bc76891fd1e0a04847508d0d1dc60a0c8aa8f3303aa08c423981391cba004c71f909b0e9e1e748ab4139805e3b440158f3b000604847508d0d1dc64554799847323fa3c1414181d51dee349409c92330f450486001802b1e764554799802f1da247f478281d500fe06640f981211e36149c278881d1dc60a8453c813d852a3bda090c00300563cec8aa802f1da247f47998f050926481c06cc70d1e8d00be001802b1e7617b4027802f24023c6a017c02d000600ac79d91551e6611cc02e8447005e036475084f10396461206cc1e11dc608cc001802b1e764554799847300ba00bc03f804f02be427c03c8f05004e347406087510e9e1d4c3ac90910eba1efc79380d91cba34ec1b1810b09b216c477b83250485036611980131dee38fc6f091fe805b0a2c77b402b80563b8c0168f1b0072118403f8003087e3c9c06c8ed1027e04f403a80791e0a397469d8ea111fe436c92240d980563b8c0168f1b1dee1ac4481402b807200ac3a987bf08c23c9c77b86b1267100ae015806183c23b42015c02b050e00e423080030bf60ddc77b856f1c7e34b479381c1247500ae77b803908c23c14313807f0006048471f8061005600e4230802d1e36017468c8ed1027e01d403c8e5d1d42072406c41218072118400181d1024200b603e802c83a3189c03f8f0500c33b8c15c82451da2486c03041219e363c14090813f00f20972090cf1b1e0a04847a186030536189c03f8ed1057600bc7268e5d06c63c9a09fcef7053200b478d8603046600e423080030bf604f478281d11c7e00ac09f90dc83a33c6c0e8825d9d42072414c8603007211842588f271e7e209453d41d18006013c0af802703a23ccc0ef826e83a301fc01c86270a5a12aa090c299024104f614e91fa82430174793873b1a26175c416402d9dee00e4793802d1e861a942ff84911e6618942308299028a048404987090eaa3d1c7a5882b0c661c642eb8f3e824308cc001804f03aa072c7828ea102be33cc013827121120484984402d805a018e14c8ef6805b00e42488f33005a07447828ef700723c9c23080031aba17dc09e80631e7d04f60a285d70d5604f414e8ed1005e0b5413d8464827b486c88f8ed105f600bc09e41d180721244697406392d212f436740398006481c7a3870b00723c140318003240e3d1c2ec804f04ba07440f08ee305463bdc6fc802f24fe3cfc23286ad05aa09ee3cb9091106220a432f85b50c6509be68490ae83a3097409982a303a237e212ec25d1bf207440f08ee30466018c00192071e8e013c8bf927f179e16e42dd86df1cae2eea134c7091e6509760018909026707847714063800609cc0318f0502663b44149827b1bf2242477141338bf647ea031c2910073482c768400380063bda002c273052e1692001c0391da217ec00190d7000a3cec0018f3300723b4403184230059018e0998f3a805b1c247a3400380723b440018e5d000a3a3c6fc802d00c609a478d93311bf23b8c02d8f3b05323c9c0a2808f0e9e1e7412e819484d337e40318ee3000a3cec747802d08ea2f5479340db8e12076a031c0051e76036c0318f4281b7036c79f80051e7600e476880031cba3a3c726829d1e0a187414c84750c06209499d40db80723b440018e5d000a3cec06d8f431c9a0a7412fcf05047f1c2c0edc26f1e95036e0028f3b00c70a64747802d00723b447938487028a4b5c78d9071053a3c1438793331e6500e60018e5d000a3cec747803900c6076c79f80db1052424467b84b11c7d036e79d823f1bf23cec14681d10982036a0edcdf9006a3b8c79d828d00721ab423290911052074474e85ff245e3d0a0e8c4871e4d018e79d85dd00c61e5c84888311052074479f86ad05aa076c11fcf1b269a3c9a0edcf3f098245d47a141d1851a17742f98f271a2214a478d4063851a33ba001c0051e76000c76885dd051a018c0e88df9092a3c6c79388ff228e34420e8c06308c2000c76880051e76015c09c8d1903a220b206dcf430bfe1a9c74e406380063b4401a8ee3000a3cec1468e8f0072018c17d83011e86036c79f86ad08ca424441481db1bf204e40e841db800a3cec8758f0503b63c6c8e4806083b7180c74e847103b507460028f3b00063b441468e8f007211943cc87550d5a00d477189ef1a0a33fc2448ea11e3633b479940db80063b440028f3b051a177425880db1c7d018e0318df9027204f479f84b11c7e23dc0cdc6b11e4d04f614686ad08ca0b546954063806a3b8c1468045027a38fc25880631e7e3c6c356846505aa1e5c8e487bb1e8e0d1c098932b0cb904f614685dd01b5018e14684b11e7e11943c990cb0279000e0028f3b1d1e000c0008033005a) (ReplayFast.packedGroup 6 0xe46858e3f1e3639740a680c506d20bb40388445223900060158f3b005a3b8c3028ef700b2000c78985db0d5a18cc02a8829104e397483981e31e363c9c85d8001106e0652016cef700b2000c789806f005a17f401b8f3f0c523b4414f9166806f00ac79d8005005a180c78d84991e6600ac06d8f3a805b3bdc0158f3b033600b402c80031e2600ac8328f3a805b00ac79d80031e2600dc01d803d1c7e3a3c768829f243618547a38f3f005a197202cc05b00b237e202dc02b00c63cea02cc02b1e76018402d8f3f00b23b8c037805d1e8609cc0158f3b1aba18542fa8043232a3bdc71f825722ce0a5c3128f051e360ba43828d6b061a397202cc02b00b23cea02ecef700563cec14c8281052e37e477191c51e09016e0158f3b1dee0a64140828d052e37e47718ed11e0a00b62118f47000a00ac79d91c51e8600b478d849904d100b6793802b1e76000c3268f12800b00146fc80031e2600ac79d8031005a41cc69c402d9dee20a43a880031e2600146fc803100563cec2ed8299233a27bc7a18e5d0982016c78d400580063c4c0158f3b0bb6017478d80051dee00b4414805b9a223c9a016c0031e26016c0168ee300de019c8c68e8f1dee00140158f3b0bb620bc839909111da3d1c03c8f0503d6108c53a843d1da101e603780031e2600ac79d85db216a3b447a580430bf209548b382cf0c3e3d0c38c86a722ea3cfa033c02d1dc6017478d8ef700563cec30180031e260a7c76888fb1e7e0a8c12f405b80563cec0168ee31e66016c151814080b73bdc799805b000a00ac79d805d17a245f40a0400580563cec00280619da20a3477b400584e601740168ee300de00ac79d800300863bdc14b80051e0a3ccc211917d121213c427685271941017602e802d1dc621546ae851280bb3ccc02e802d1dc60a8c782802b0e1e3cea02ec02d20e23b8a02dc02b1e76000c789803f0082010c71f8e8f1da213bc498402d80563cec016805985023bda016cef7005a3c6c793803980563cec0018f130bb60902016cef7007200b472e403980063c4c0158f3b1a163c9a016cef700563cec30280031e26176c2608f43106e1a9c0008f66805700ac7718061005a016c01c8df900063c4c2f78043237e3c6c02e8f330946019c747805903d6108c05d86471e8e01ac30988ed1cba3b0c7a14059807237e402e8f33094600b402d802b00b23b8a033c0391bf2017479984a3005a016c0158ee323fa01667828059178501760338e8f23fa0172033c0391bf2016c8df8f1b005a00ac77180031e2643f43f4907308710176782805b24360362016c02d00b700e46fc802b00ce3b8a016c461005a3b442f7805b236a3c6a02dc0031965016613e8ef6807300ac77180031e2600e4782805908d211fc78d8f331dee00d476885ef268501660158ee31fba00e478280031e2600ac771805901063a3c0468ed10556017402d89210bbe01e2046c05b0bce09e4490408380723c140158ee323fa018203cceb11e7d01760158ee31fba3d0c02c80391e0a00ac771805b005a3b448fe8e8f23421d3c3ce805c80b300ac771806100b23a8401c8f0500563b8c02d80031e2600c48fe82ab1d1e070c77b827f01221d443a790730f3a23b44a48f471e860d4c7588e3f1d023cfa02cc0391e0a3ccc0158ee322623c6c02c802d1da217bc1558ef704fe25247a186131d62191c79f8ce91e4d016679991311e3600ac86a8ee2807300ac771805b00063c4c018828300f201643d187550f92347c0488f3303923a84898803880f3000c1578f1280b300ac77180031e2600c403c8e5d00b23a846918ef680b300ac771805b0506000c789803100f201fc02c8f1b1a76023c3a7875d1e4e39740168ed1226201ec79980831d1e24842d888111ded020e118802b1dc601340af802701823bdc17e891880f3016478d802b1dc613047a1805d92923bda02cc02b1dc60a0c8ab4039a1fa3c6a016c1330057000c789802b054e37e415780031e2600ac1538df900620a947828ef705423b44139802d0ea242449a991f703b63cfa016c02d1d1e000c789802b054e37e401882a51e0a3bdc1508ed104e608cc4f78e8d1cba3a840098cd31c7d00b60018f1300560a9c6fc82a51e0a0a847688f2700b211ec147402ba2f237e40018f1300563a3c793847b00b200e4782828f1da200b403a8e62805b3c9c8bc805900723c146fc8ef7052a00ac74780031e2611ec1478ed1005a055c4db8d0d03d901667938df9028a3bda01cd1791bf2427c750805900063c4c23d802d00563a3c01d808d0ea241cc4768f471f3600e471f8353125e3b4201cc0031e2633f42818ed11e7e19dc129402da2f237e40158e8f039e070c782909f1d4100ae30c802b212a37e2015cf2700063c4c03f803108f600ac7508059005a3b448fe8e6324363c1403a8f47039234ec2f1808d1ec21d42016c02d1e4e00ac75080590c3200e40018f1308f600c409d808f0ea241cc497402b9e4e186411980031e26057c84f807904da3c1473182fb027a3b440158f1b22623ccc0ea805d1cba004c77b8cb51c7d01760018f1308f600c402b813b1ae2024471f874f008e1d7442c8026805701e47318ed1213e3c1409e815f00063c4c793847b006201fc119844700ba35c40418e3f1cba34ec023802b011e129c3a881df033900e66bf8e5c805f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c65ed87ce83c710b4214819f0a15078627d856909f9077e810901d06e1076e215842d0f79075611682d1057d07462b485670dde14220e7c6690031072e35c905b2561072603b885283670f5c933419d81de2d020cdcda70415065e2ca8059032b07ec4738574831f07ec2ca857507e637040968cc90e6e1c8c96e867b0cd21b3c0458019099a1164299418d87ca360a0afca3f18d105162c684c48283135497a413f827e050452a817b157d05060b88175167104fe58d8aa102e6319a009c14d22dd00160028012827b00146b74139800a186a099c00505ed03a600280e8825f00143374127800a0d6a090c00508890436002880281bf001416240db800a395a06cc0051065030600289b0813300143104091800a26ba047c005134902360028998811700144c34083800a261203cc005130101be002897880cf00144b94063800a204a02ec005024d0166002896c808700144a64037800a1a4201ac005036500be0028664805700144a14027800a037a011c0051019007e0028196803300142ea4011804e00160028083003e018a002c0430466016411885d10c4e007c01b82730b92170400c80230c86191c01786c30d82453433f83f50806101c01a81b5123e00ac00883330936128c2938004808717242e986f6805f08cc02c82310ba200dc2e482730b82190c361801f046a00bc008839907260e7444d8043114100be177808b059e0262008c01f0022006402c8273005602d40988233046217442e485c10c8e128423080370c861b043618f571f523e8c7d5802f1f41010e80b8098803f010c037801f1bca0162021c96f00f20234033813104660164118801f0ba200dc13985c90b8208dc1bf838102d2061c36d86430c8e1ccc39880af1192262c4c8805d00862ba42a1898f0ab23802046c3ed077a102403cc95100ce08cc02c8231003e174413985c90b82191c05783930055019e4b7841c803f00dc02c82730b92170400882350462007c033808d0ec6191c80b808f012203ec03c84a1096d01e60478067046208d42e4805904e600dc0468763202e024404180790022007c07d8059124621f4464833512ad01e60378078812301642e485c104e6023432380af010601e40378964811701bc045893c811f40e4033408d80b208cc11890c88117016418f82ee80cf019c041c0370832102203cc059046608c475e8ed504f237a2033c05904e60e9a01bc06700b209cc01b406f80b20ccc177406380b209cc1d6403580b200d44b2406187aa49ca02dc3ff205500164508005131d016602c805b01163b5a02dc90b00b2016c11980230462363c03082b1056a3d4c361865480c3008c02d8d8f258e0fcc1198011003208dc118806105660e0431f920714ee02da030c6751ea5016e1f985c10ba640e437391ca80b325bc031805b00c2259402c88d9206609dc447839b08221f5c3f68551119e331a02cc96500c6016c0308d1500b23be46a290330022008c118806f031a39f444b808305b6087403c8ede810719d438d808b20a501be02c83d908261f443be8d4507da414c0458675206600440118231031e010c73e92d3113a05cc16d892a80b308c41778a1b00b20fb4829808b1a2a19d416d80430439016646a801100460634177805907b208c420887d10efa01bc4ad89610af219d416d8d9480df0bbc02c823100f20b4c16d8e790cea01ba03cc3d908221f443be821d040a15e40b888ae80df05c445a40618022008c8198079011624d46a2905307da06344448e7c80b7018c485806f00c2016c96c825080f31cc4033405ba06609dc008801f019a03ec7a780ad07160e8c9378157118603f402d821d0822159c3e79021203a086c47c406f92ca01bc031890b0b921704119823100f20acc7a78d9f046204bc8198dfd10e20b5c03380830d8638ea03cc38b118a238c4be812f10f202b4489406f80c601bc4b28079118a25f44c1897507b215e402c853721a501e604592fe80df018c4858965118a40cc48f83d9010601bc20987d10efa010c6ca406f810640cc03c806e810708c433a82da80df0044118801f00de38ca03cd0330022007c16982d50cea38ec037c0fb1e9e0c4c1c58869122d019e1188ef91da60bbc16a86751e810186819806080b7016c0864063a0660fec030c09912c901761fd887d08020ffc47483131279016e2c7912480b30cec177405587d6470a021c5790af6269a01ec2bd20d100ee0778595023a338a01cc543266900de11982311c8626847694035872e2272018c6ef000100b62ad90b6805708cc118888d132a3822002c6ef24fa14fc1dd400380be030c718400180563cec0018f13000211e479340019dee01640008df900063c4c018803510561d544f78e5d105241cc0168ee3000a00ac79d85db1e4e12a472584c11c7e1f847a1403580563cec0cd80371e7e00d4799802d1dc601640158f3b00063c4c8ce8f43000237e401885db1aba18cc3018f1b1e4e051401c808f0ea21d4c83987bf097a136c2cb864b047e3c140f48e8f11da3d1c36783488073015c693403780b200ac79d80031e2646747a180011bf2176c35686330c063c6c793843b1a4d00d601580030002001429684ac805b000c78980011bf200c40158f3b0bb6329a000cf2700023cfc77b802d1dc600d47688043046200ac79d860500b2000c78986b1109a) (ReplayFast.packedGroup 6 0x2239c55b0b5511c61f18ae488cb15d436b84ea88af0e4420a444d81ea41aa225c3a5056d1116257842288870ff40819335087b150c656443b8cce456c97e422781fa089a21ccbdb173910b61db87ce885710fc25944298cb21dd2174c56705650756174917e822b04540ea4003822a000a213c1150e7d002608a8008884704542db441d822a208a204c1150e790eee3be87d104a50ede5ed8b5c872f2f6c5b68ba517320cc434390fe8703152c65c437782e205cc6364371810e40da1b4cdb5225d065e21a84f480f3163c0c580790ac2065c1b1c455098d0d6e29481be86a71a0c36c434986724c0a0a1c58105f904d646d8137026a050c8b4431f8a8a3122189c33924450c3619a85b286033ad417b42fd8aa24be217bc55f1dd90bbe45e8cac85db18b49568393255d0246071809085d3003c27542db82ea3dc2159c3fb065e405468342a38736173a150c6770b2a07f48278b4109661b3c2fb80f700de037c8bf845323610a6e3a2877d102e04220a9c0ad02a5045617482db0536160408a8579085a10ac98681f70fee1e2442d82a119ae0acc15142e9913e0a6c2c081150af210b421581f70aa21fda16dc29b0b0204542bc842d08564c340fb87f70fa2216c4b383d907f64c4c383841085af0de480b42d3819a196425c42cf8b2a047426542c587220afe10e8251819a2d0208ac1150535078e0fd85911fda33142ba81130232139c00841db8b2607ec7f68575198a139c02c4005880a164c002846a822b076c08a854311a1076e08a81db03c504e609c852683b70454150811503b616641288429258e418c0bf80f508ae3c52128c42708520a7c96390631e1205fc22d80f483b70454128829f084e10a49639063261e05fc0ed9301018a004403b8f0883b7160415181f903b60aee42d878905674ac4087912e84a304541f9852d084e10a4831903908a209441518f9509ca157478442518b0207e4200825103b6066442d8d6d0a4d0aae1528642853f0fcc15592ef053e083a157c1af055d027e04f82af81ea418a0c3c1fb0aea139c27283f308a2116422d804325de03d410784bb030e17c437340f581ca03d400842a781d2418a152c5eb0bd22faa0f1c55103c50a8e2a188f4854314dc2a189a285171cb4341914484430af402d41e38a8622a2087c6831b5903762c9810f044203746714115822a078c14d88c70b020a82137c3392151078e14d88c705160a6447281e304dd0a2e14d8581118e0fcc1528169054e0a2c8e1888120220a8a155c04f240e49fc5f542a7854a05a414d858105162632152d2c7118d0a8e49683d707f6160419c84130f9e1f5c80e87ed0e5a168c34184d1228a265a145c427085a0a2a150c427085a4b1c0b4828b13450a7e2588bea851f0f5436f828f08210a662c9846b080a418c9638005800a088a06ec0dd006909be216842b03f2160c3fb425f81fa3fb20e8c4e70362060c8f3411583a2231a087c115021e0042033c40500cd07461379039258e05a412f81d0851715dc14c84f684bf097c0f1c57712e107460f18427085226a44ae86df03a20a2a13bd2c720c64c3c072809084df09bc0f188b104be15dc454426f853e09bc150827712cd0a860cf81991bae23d214fc26f053e234415082a3085210b42bf850b20da20642d182a5031a2632152c8eb252e46cc43584d512010a8e14f857f085210b4285906d10321fe42cf42a1885210b42bf850b10161e448ef429f84de078c4d4426f84de0a6e0f1897e84df09bc27f829a84df15dc137429d80e246a214dc1e3084e10a46a98d4d0ac6352214cc7fd109507460f087fb100a074214bc7fd03c10a2e298825f84de0edc12f42878c561c42137c42d085210ac2c286ef100d078e95181e312cd095639a85ac83c7078c85b82550ac20a2c85b41e392e2078c2a38287052e09bc4634297a16e155c44f428784aa0a1c0f1862b0d3e07ec21390110b1a42dc2ba92c920c64b1c987816101ca004414b856109d607a42de85c50d9e1b4c8bf86411fa23fcc3808ff4852f1a7c2058db10a2604ac14b834514390a5e21384291f7245547d7428f8f9a0782143c27b051e0a1c4d6428f87360e4445b903912c50a1e0f18547202209ec49b92c911160ce4963816907ae0fec2138287081e22dc3e890390ffa258c36f81e084f71cc46e641e384aa09ec46581e30b5614b4808892707ae07ec213842907f609dc4cd85571146265c1cd9063258e10440b487d10ffa078436d8beb0962144c78441e384aa163c2c588ef1336078c459828e84f7095485b852d04f6228c2ab827713350a4e2828cd0852307f42c68cc9025a33ec263869b2126494a147c8a320722552146c6f900010a2e296855704ee25da143c0870ef10a0e0228071016d09ee296825504de265a048c17f012109e6315848a84ab095485b427787f6097a138c6df0f0909be213842d04db15ec0b993571c19095612a83fb0aaa14b44bb825f885a10a412f42698dde202493e425f8dde49f42c2880884bb1144962911b2106139427386c11b6e01bc221805884af163c2d74255a546259a129c39b0b7d09460fc842d085615b43c88218848b08dc121c0fd04361e3c4308cc32289078e2c38d350a7e1e2c83681e2848340843c787cf10c24c94383928a847f02bc0a8423788a2180211ac1d120da21748e042338986)) (q (ReplayFast.packedGroup 6 0x66e39c816381021cd464681630102038c51887331656323c2c084d525ea300a0b1c0810e6a32340d282c101024164201873301c60f9c51881630d02251a0b1c2c1033607f40b183d0834b020439a80e31462323439981a4830b225426a8184834b1be459585790002323c43f932e833716041608b2b0af206942d084d5191d058e827921f02c633220c2d0a125d905961fe81030071038e04091b3010228c40b281cb01c6061496380bf0b1a07a412a4185a5ba4aec2f89039260a4b1c1f3906b0962031c0c28403257e107c32181e503d212b40cd8f28830b03340c240e381c602040e5816514621ccc1f3906b019a1cd40c292bf066a4b1c64681d503d23bb40ebc543190d0756201935881c702040e5930f258e05fc83580e300221ccc39a80cd02ca28c40c284030582359c02e837a830b1be40c2800109de07520e5c0812366075c8088a31039606f406341cb8b2e157c79a81cb1df1075e0408735202228c46468c8f18060cf418041d58df200045c3932f191e13546ef41cb95820cf473841a5902a099c5c3419b89aa134465441859962313c8608ba282cb063404041379d6a32ac56640638b2a47c40314081826e213c0408c8e824b0e6c6be8e0c8103020463c8a31026e04940c28165068a066c581823315c5066e1fd83d901aa10b420941858d0212e40668165868a2cac1fd83d908261f3c3e884390efa356a092d07b146231e40408137068a04941fd8165030a4b3c3e787d1203a1df459592e71996159c6838c48830b2a1c0168eeb09a6304a0b2c3fb068a28f41cd87d10efa05941eb8b2b11e64b9c1748c4882cb2c0c4798c16824b16340fe857509ba413c34088770db61b3c25980cd086a17dc0ea884719920fec0b2802d14b204945634165947a1f3c3e8901d0efa1ff40b28b3b18922f7c43d41659c1a152c5888bdf09e904961ec857b033504362a386df0e2d020663c8a31068a04dc808807907f60204092802d021904962c7823114d904368088345053e12d425980cd0cb2043496787cf0faa2f6c3a48b9909a618ac217410d96ba072c609408198f204dc808807914620d1451e87cf076e0f5c3e987770faa1d9c3e887c10f522f6c1cd83fb0872152c0b282db08c204345bd836d030a05d436f836f069a33e43bc81d70fba02040d2410d868604347a880da821b049407280cd068633140fd858d0aea196433d866905c200ac00c823909d20d8c08642db97320a7c65f837082cb04dc63c901100f228c41a28a3d0f9e10e42a583b707ae1f543a487d10ffa2f6c3d781fb0b1a15d426e839716da0acc01e856701fa0b6c2638cfb16f6114c28a869d09d616ec33484b30306059424885291d2504960c5858d041e04940c180c106c701741b140798b1a09dc88192c7261e065403c81928397134c315836917ae072a1a1c4530d360512189c40712290b6600b845e826f04dc6464185871e152c0ba828e82cf1b3c0414137830a28c463c834302ce0b642c083fb062619d451884b909660054025911d0d2e132409b8339067e471c90a8bac826f0fec09b91f30fa21f5c3be87ed25fa3fe459d4313862604dc1eb91f30fa21df497e8b111aea2b8a16cc1670686061463c858107f619d451884b90b2a370425983130096447426586830d261a3c39680db10c612dc6a1418f9d6a48820b3c18f1462061463c83430ac619d47a882d902ce0ce419f91c7175a18fc31b80db0add059e33a8f510d2e059a2b7cbf711fa304a0b3c67517d612cc2fb84b907f60fcc97d856f23e61f3c3eb90210fda3fe45ce912f02ce402a2b7cb5d182e15dc2a182e50762059e0cc80fd099208ac3a08455003203d4368816685b3063c63c8a31030a0d0c1fd85810cea2fac2cc92c702d218342af8eb50b4633647968ec7173a305c56382d905aa0e6c3bc813b1081063e0c78563946231e41a181850b020d6c1fd83130ade15dc2b18b9c8adf16042c385ad17d215bc62445ad9aea040c1eb858b0761161e5ae83d70ae242a22b7c3d70a8642a21adc67517d637341f981fb0972165425986cf0bee01bc2ae835b23610d0e0c28c79146240442b783fb202219d425c82a1019a0d0c2d685790b0d0d0e196834311b62db22d6c5ad07b2066a2d6c581162216b457145b18cda00622b7c3f10cea414406682a10add16b608182f907621c1c76545a587ae42a22ccc3fb10421f642c783391805163e8f9841507362a1a2b7cb2b11b62e1a287c551124913ee91692f8894f0494008418589f628c40c284a7193a198c28744b787b20f5458f41859462061425b84a7193a307c2c083fb0add140e0848cac894f28c426a8502847b196c11e82e0830b351c51884a71f01024696381850122418a2c5c543182d161e2bb8b3a8adf0f5c20987d7195a15b63f681088ac7305c1eb8d75189114ce0d183898712002216dc54b05b5143e60f8b3f0a170fec2bc8dc48a071cdc794413796ba04dc58141bb82ca06ea27ec6df02ea346a27dcfbb146113c675a84ed8abe3f2226dc0f710ed0db636f817506d912de26d84b686270c4c27644efa65e0cc4647434396660cb45884335866a2eb419e8bdc866b0d0c19a8c1e89db2fa41968c0a89b70ce419e8c9c896f302c1a28c1e894f129c61e834518a1129e19683311939128631581ca89370f741054137826e236a245c6f9265e) (q (ReplayFast.packedGroup 6 0x164420d83c7164208cc161846b016d08ce28b8591056208cc2664517804601cc1d2841f873e404420f448987de00047418e77100239ea23ec3f51c710eae1528640816f431c05b43879aee0eaa039c0730e7102ae055929485730ae429342f1835e11f213ec6530c26145a039c02300e609f404ac09525560b041f18367164209962c885d8812b025495582c10b22136c1b381ef04ca0b8213ec02300e6165c82c907b0497100c34082c1070e35941f183d104fa092c22882f0870f1a0483380f707c60b041798f51080607fc0a7879b00ba1a6c04a80db254d09f61e88d6504f90bc62c883870256421c29586d520ba0bc4432427d8aca09f21c3c59120fe025434d8ddb22e214aa178d0870c4614aa13ec5910912092c36a8c9f0dee116429141279db63bb413e8efe815338f4864407380461ccc03985eb0b32008c093838700d611442c883e319ae02a42ac90e9221242cc26282f124f233d41d090190a4e0f14460871907050e1e2f5812700d601cc01183e3002602d471e90df00820bd417885ad07961c641c3412780e617ac95b80230b32118422880fd1af203142f08127094a148424e935c8a4335e473685db0a4217b48bb45e188a2156425585e11cd9049e6bc84ff0bde13545dc8a7d202203dc2a88af5024e15e489d8b4e8bdf3c543088ed88bd73fb42cc42b588a20ad22f0c5ed219e45122ccc6810b3116b62028cd70756106a2b9c5bd1e710bae3538f24827f444c66b80bc80e704fc039929f004501ce039802307c604fc20d8405078e0f1473382eb085e1a047bd442fa212178431e91451b1a413a175cfed00e50b9e88592c680e7008c09f8073253e008c1f1841b080a0aa403581338d0242ca039c023027e4a7c039859100460f8c09f841b078e0dec09980b7058702740f782e0816f02dc03882b48267092485e407380460f8c09f841b080a0b0c86f8dd500e61a0409942c3804604fc1f1841b080a0dec03690c7014e06a417042b989ca1bda154c59105620aa403a823309890aa615882a9098a187c11942b1a0f20ac215ac5910992467c8a4852a8553422415442b18552185c15c42a9857216b4158423385720ac42f78f8282670b0c099413f80461ccc2178023074a165c09f856508320f8c15a80a1814202ac1548233221243a417842b580460e942cb813f0aca11442c8842f08320e7c1f18d790bd63ba4884914500ea4524295857304960bac17384b323061fc415a45eb9af2106407b8232885f008c1d28597027e3fb42b2413f80461ccc09f42338b22088c0d88058827f40440118419073e0e9409f8233085e008c1d2839f20223fb409f423387c6164c2358223036208cc2edc46b1af20314093804b1cd910be774842f0bd508ce05582a9046600d406282f0827f165c09f85510bb64c4426a8eea8bd73ba470d45db8aa2176a2f3ca5d0a8a2cf2140cf2b1db60a0477645e180ea01ac15c45df8bde19122eec5451949176e2cb858f06624c422eac5830f0e3a9a2c7ca950a822a4a292d27f09691486884807303a912262c8848907a1092e12583d08913092c290852508b6421a23ec5591c35091e244847d1c31008e0118738826b150c64c4023826a008c7988673209e1b8c2c7413580463cc40df813506a219dc5a0904f096603dc073813d1c8904d679881350046441c2ea82468bb307bc02e45d780d638f209ac439026a008c39c85d58cf206fc8279035096504d609a8023209e1b8c372858f8b22037c156c06f08b2131209ac597026a1cdc1a68f34848f355482786e50dc6164415081bf00de059c8a28f5c8327039c09e41358baa008c1f4858f08720ab42bc81351276064c12380cd07f638bc10e45d58b1e0ab42bc813507b217542278b648ad715ac08445d588720ab42bc85d38fa21df412892d28b930d1493945c189aa22ea156c5c10046164421c86790b920b0434b8673228a131475686c7202e116432382ad037d17268278b410dca1b8c2e2c06f06e517061508597202241ec7c08345065a2c52227c32d089d16fe2a185ce8b6f15e409a45b58af215dc59845ad8bde190219ace23008a3f8a011c4390b2219e42c785ad08a245147f686970d1e1a4c1f88b41209e12cc884855d004601cc19a45ad887219e42ccc4db209e3914259458f854210e22c3cf0d0e89107e2cb841e8adf0ea41b18f068acf06441f78e908ac7408480e853da25e373c95844ef972e1514534413f83223a1c78f84d1027d12de4ea8745144112b625684b708ce2a6225bcf19090237ba256cf091e1e11d46f644399e621ce20f7c1ff2095013e022804f03dd10be27284510a4e417488d442d94e215145d0441f8aca107a213c59707520d8c820441f832247d41f78e8685c30b84073801087df1f6c4ec89c502e228921dbc3f907710e5e1cd8a2a8453160c29e40579d8a08a402b8e0b084d0db6196834515350d8e1b6836286df156431f80b3176d0db61cd839115390d8e554839518a90d362a18a2e8687150c2a889c485c30b84008433589ca14aa174c5431899052e2d1876902950b8616180ca85b70fbc755425589ca44b20e5c8210fb20ee20d7c1af0395064e33b905081e70fbc273900f042203cc0c94239871e15142e74233878e45ec161408d811a0f1496042318a862e3a0eac45b0a4d072e0d48010834b1564008813d2599) (ReplayFast.packedGroup 6 0x14c4284415d82ba10042c491c10e56068c375834f0ee10fae0dd91b318b631ec9648b2d16fa1f445b78c88872b16441c1c1ef025d06ee0dd8c90843f047c2c88706837706ec437838283770e0c83d83830e020e0c0dd907b0a360e0a0ddc38310de0e5208dc407023607f42ca8cc9043e06ea1cac3a90da22aec631839520810e0e6028b890e761af41c192ab0e5d0e0e39d83ed0d7a1c3c1d083eb0cfe0d4420d80bf078a0e0c350866309710fae35e873b015a19fc1a8815907d604ba387c6d1187e0c943878c9b0e6e1a1c3778fcd103e3f3a39dc6bd0e761cbc1f392bf18b62f1c19b862d0b664924777473b8e5e0f9c39d929b18b616cc5e3473b8d7a1cbc1d280ad07d605640768ef520911af66028b890e5e1af42009297156216246cb8c8d165a047c7ba8c890d0621143ab46bd9562162461b8d97064a0af434386bd19191cbe3688c7a8e1f30fc2c881ef0d4203f489787b500791c360f182148e170b443e246d18da23242384c59103dd1b463688c048e0f3dd4382c57509ca022a380c2dd0def047436ac59520791b4619d8db28cc7046409742dd87da3742169d22705a60b7228dc1fd023a165484c8bc9099615d40d38662843f15d428d84c6837716540fe811d043e15d40dd919e8d8f056c0bc80028d7b016c357c0fd0d4716440f786a18b223dd4263901f08b61a5234ec16d0a651a5609784b883c703bc0f187728d2319ec06d404987e64a64024467f8df246240004677965a40e462d467383f240743e28cd10dd6343a337c11900210e0e38c8a5a830306040c4801080a70fb41e283c707061c64029442f8ab24832117c4df0a6209c20c9c19302f908b6116822f0f89103e200842e80131d0c004433386660e6420746638a2a13aa29dd27d10ae198a143d1c10dde14ec42e8747050d05563378155157919be1978325150519b631384a88153164c05443eb82324b820d9c7cf036507260e484ca83bf0fec3bd877d03be370a074c3eb1ed6060c07482128ccb0cf493b87ad1075198e2988c528cbf49f4071465d8d523cda23fcfe71ffa11fc71346558caa2a441b689ba8cab0cbc19889c083d7477c0f5912e8c9b15441cd8e8a8c9706e474d46478f9e1ebc89146458afe3f92321c04d143918fe5b8833b16a118ce1978b06831f165c0c7437786ee2c7c0ba8b3a8c531cdc9104063a61e018c96346238c3e038a310c085112a284a173d30f05cd187e37c80308137046404d461d880230e230dd0c516c914fe29f86118dde42e2306c3fd1871071e26785a2838b0f642bc858307f2071c2cf85cf038a0b922d9c3370b65182630485a28c1710d4254460587ae0f5450146038b020fec13a45ff8162056204dc09b02ad17e60f78d8e8beb1a5469b45ef87f64b3a2f5c3fb0b8d177e89e846a8bbb20542edd01d25621a0c8108dad225d07362618afa838f0f642ed81c7264a1dec0e68daa8bb740341ec81c703a64c922ecc3ad1c5e3c1a2d6c3d715a9169694e8a568b1f41bc3ab4567850a1dea293c5510a862a12290c28b08410f8e2a883e28a2f114423544ef8a9a13ba266c5971fed12262cb93110a9e177223ec5510b1d11ae2c88af0885f0ffc53044218aa2153495243e38a862a520e2c1c511490e0636f8380838f15e40e340a18afe0f8a026c04d014102561968094809b04c4026441f87d24a1201ec32500790abe2978fa6835306a4157419b8046066a20cc495230d0a0e24a8282802701ac00943e38aee385a16dc3df1b5d0b0e34385451ce90ad61ec82b2856303f402d42a98aee1692124c68704910a8e80e8894850b40741454281902a20840ef90a284ff41bc45e42758aa20a8a12cc57907b2173a125c40108a21644810901d0436086407e81991b96467c341872f0a5509262a88e3884670fb4015872083d7056c00141938eda00220aac321151504fe1938d3c815300d41114027804e0552050c09518820cf45f2409586620c8c607404d868a2e9c19c8bec809309640268049041d01ce2c8925880a7195c01540238046014c04a80530046165c039824b20b101ce83d805380a63f84011406d81521292029c7390b2201b4029807308a21564340904f228a46040f784b9032612aa039c05300e647d41358073202249ec02980a10c921644011806d07c607ac14285d1027e48f4266841b0d0611f2050c233014107ae14081eb094901b6029826b00d908ce808927a80db014c0398597068608cc124856504ea128c036427580e6014c1198597068609242b284a520aa4512124cedb1dda0a0413f82750c9237cc76384511c7a01ac8dd423393f215dc119406da19238f4035806d056908ce4ff89f11bc604ce3438e2081e71a1c70340b7850a177c6f540a193ee27fc4f884cf10d9014e01180532496008c02980731fbe159c05084510b2202dc1e382db0046014c7ef80f325ba4b1c3d8910b0a5502de029842100450286029802300e602fc925841e80a704cc05b802307c608cc20c80a100a508ce1f1841b078a0f1c20286811ef6399c2174053804602dc099901108c209cc0398419074a0e7c02990df1baa3ba48a28451220248bc8a4848880a7008c1cf83a52022164c11181b100b203dc12484410322014a099c0b700460f8c119806b0a2e106c2028132846702dc28b82a8816f3fb405b9079237502de28b802307c6)))) (q (q (ReplayFast.packedGroup 6 0x1692199c1d123661014199844513b6154444a885f10c21ecc3f685a3099e275c2ca9027208e03f402c803d08824d744e64445a36611142bb81851679111643f88be866706340e8c1d1011f2754241808f166d07462cb910703a2157c2cb835b20221cdc3218fc883a3008c1ad81d08427190c2c08a39140e1a1c15e805b01fa1b52002cc45000a084a153c2a7064f165c43783ed03fa04742ca82850e010a9e0d382a70af20ffc1938eb51c7242e434386ef0336307a193c3ff0b0215e475a8326854f16540fe80cf8aea1374011857903ee16041ff82a70666149c71c90b90b3e1fdc344868b0d0e205c5078a8b12661df43fe8173115613e427b80cf0d96178c22242a787fe16042bc83df054e38e497c859f0d0e205c52391a313910a9e15383428667306c43f8a08864f167c97c8e39102e1a1c3be8a470eae2722153c3ff0b0215e443f92fd0ace12220d3c203011f16540fe82a10cdd018e29b85790c21009e031823f004e1214031808f00762c22047c3d900c6009c2428a8d07f6023c34182ce804f018c11f8027090a018c319840b0b2e1cdc9648739149e2c8c57c839b0b021a1c1eb86d8804f121403182a7034e15e401342a7890a018c31981fd2592293c1cd8581023a165426582850d060f4c36c41ab8a6e18420d3cbc9034e06ac1538b16804f0f641fb811d179242140d381ab004e0ccc06692d30efa1f442099287064e2ea2199c873078e2f244a09281066518ce1fb8633090a018c08e859509961a0c1ec8579011e38e433bcaa30a5e2a92319c0630c07164c08e84c703de116c350812f16810c7e3018539063d180e54a852f152d121624280628af7154488644db8a6e150c59d448589b60fb4242452b8a82071a28dc54f038d13b6190863289b7102c2cb8700890b472c0fe811d0b2a059a142c16723950986341805a847f426408e85951792069c0d584c7025e132c11f91a883a714bc71c408f8af2160471c86d911ba074c724406380c6023c50883fb04c2171c5f0819b0a6e1bbc70f857920222c22130c063011e1f5c3f68ff9184d023e031808f142509762bb8a18811f018c04742278a6e15ec5d9408f8e0e023a09cc5770c05023e205808f2072089c53f813906b6190a113c08f20720ce409c83fb23e61f5c3f68ff9152904e60479039081614ac6678080811f102c0478af71fb60f5c1fd84130fae1fb47fc8b0e811f16540fe850b0b020fec242866f17d9018e0478063143d023e031808f04ee018c205832d011e04e404085370b2e0d6c39b84ec8273165c0ed835b0842159439b8fc8811f0cb41fb813904ba066c2bf853708ee023a0a3c57b222d023e2ca859705421ce443b84db16464b9406680e709aa023c113814684bb098457c928704ba1f5a130c57907b21e0c28d844f0fae1fb4466854317e904e619683f70272066c2bf853708ee293c1cd82a110ce2c8a09cc32d02720e6c2a8841510ce1f5c28d825d8fda3fe458e4139949e09845404063850a018c09c840b004602042bf903924f609742cf857b8af6205212ec40b049904e620581390c8619da09cc3f702720c845024139a072102c09c858124f611dc85483d7139904e609c824d8a6e020209cc52d07da06b48fa8451228a097409c4063849a40441ad840b0b2e190c0e8806325ca13c20e8c64303a10936142840b0b2e1cbc35e840b0b2e16540fe86431df24b94111830106860932397d27b0b2a0fdc0fe866f0046066c4e386ef10a10a1614287078b2e0a84383470f87ee1032383c40b207d1b4639b818e8d7b1a0415082dc850b0a140fe90390b2a19bc19686778816165c7c0466f87da374c5a091cb037e059c01f911c881b445c2068814850b0a14196840b0b2e0d6c295873709e114ae1ad81d18316165c0e887370a550a162cb832d06020a142bc864d8aee2ca2142c32d0b020a1432683d907ae292a142c581065a0fdc22790a90f9e0a1421045c1882a1f3c2bdd01d110514ae2cb80591fda15942108fc88a3715e41ec8783089e174c5fd42db857a0b6a242c57907b22262241c69f0b2e170432c82dc862b05a418a44778af22cba1f5c32d1ef90e7e76292a119e10546940866f02a106de0db8247873e091c23f439f88ee120c2428e1c836f38ac712407b80f606da0ddcf5903750afe1cf8e67078e406a0d7c591035e14aa06fc0df00de48c2086c7c3021906ee0dd91b318f606ec8d982bf038236a41fd92c9165a23cc64442bf857e06ec1f583ed23961b9437186750db62a2481c8b05183246cc60683fb0af6065c35e8c1c8667028c04742bf837646cc19982bf0a362aea15fc33325922cb428d83fb037646cc564857b1b520afa199c3eb03760fb48e586e30dca1b6c33a91b30cee0ccc5c98c97157610042bd819719361af61a88b4100de4b8c09743338cee2ac435e8b8909fe32240dd83eb07da0fec33a897b0e0e0f7c8e586e30dca1b4461b8333082200dc5e3838b05921b1405687de8e0f4a1c368c57b07be1f3c3e890210efa44bc8ef92d30412017c06b80d10d391af61fd867703760fac1f691cb0db619d435e91890df2334479f885b10c61df43ec91f3191215ec2be46bd973e2e8c2bd81978a62137c93e885b0ffa065c259467787d60d6433b45db8bb61f3a33bc6771561198e3998f968a37426433f440783da02b47bb434f89be) (ReplayFast.packedGroup 6 0x196433480fd0232044c119812f0022116425a911b08821a0c13f91290c8e4a1a13fc3b5099e2b7c135c58108ed08c600280bf001a01545ca85b5046204ca092c597207e092413582190f9e407444a8a71024a2e82135ca6716ae2b741ef826b1b422e3a135cb9505461dea131c59125790926124832f06422d82124cb95064a2d5a10cc3f723e610541cd8a5e83cf042464c4125824a2b9a006c5970102008c00641898212205440b90210efa477c897805f0429049e2bc80c39b92445a05fc027184502de2a084d10b3901960b4824880a715e41fc8583102a205c810877d2016086c80686c725a5009e013800500ca2d9402986630a6e150c6248583207202dc2a1854d0a5a0e841a88c431ede062422881a50226180205bc2e90a6e150c0cd8b0f143205045f340538cc6122c81c808f0b06167c40a902107422c2c0619019017e0f141fa82bf0432086c0cc80fd1c722ec43418891085e09ac02980b703ce049a061c5830b3e205c3be8815204213fc0e0912f23be017c061424987420f8410c821b033203f40f68407012e028c1e580cb14dd030e6198939042a2f8a032c0650a8630ca032c00516ca30bc0139039011e160c2cf8821102e1df440a901d07620fe4172805f03f2070471c815d04920f6423b900d25a61f2c0ad803301860192124d0391615023e2bc808e842b0f7c6ca80d1041200cc34e41e38aee226208ac4d5114d01963288114804f009c0328c29004e2a340028d9716c501960138a8d0aa201940028b630802078c94b8b090af2043a0f1c027151a00145b185510b06008c5088be125f22c240cbc5910bf1062e1f9870c80cb009c546800516c630940e28b0907360fcc03286752396365c614819d004e2a340028b63038a2c241fc8583004628445f08ccd0f9e092c97d4065804e2a340028b63184a071458483f30aa20e6c6168867142208540b48d9d03c630a2013c005004e062c5308065081e4a5c5268579081a2a5c1f1810f9c0e043c99a418b80ca062c7ac92970b06154458585790b3e2f8c2c78c3283174a5c56b85790aa216042cf88170efa2dac94b8ad711561d5c066887716a101965b280650316008c245418b8b060f8c124818b117a167c2bc8b0e8317205c3be8b0b17c64bf4509406580ca2a3a09cc4d5189901960328577186501965b283e31b2e1004071933501fa062c71c86830b22224418d81ef008600ac00886690595009e002802700ca098c1f68f5907f60f8c09c8a61152a160c2bb819719b2177454b413987f6067413f81c515ee2c3c1eb813884ff2dac6cd8ad684c70194548855116ce160c1f68f5923961b6c61d827f19b2085453b881702d210d414b406587da165c39b82dd0e420f8c33d86690dc600ac2fe8d5f031e3cd427f84590aca3c7488d84610a2211244b48ea30fde3b9403287a504c50c9e1eb833b0aee449a18fc33b14fd0b3657b833b162909fe5b38a9118760b342c1827e859b2a445f28c3b0eae2c32013c005059a009a17ec3ed1ba50b3624583ed23961b943718b410b221712013c0270b2e066c16680230c510b3627f831e804f165c006c6431f0100160068027000a0b346128cd709150b367bc8c2e811f15dc5874005804e00340478005059a21bc61242cd90de2a442a88055161a15e42cb903f0b022f9461d858f0b3d00160068005151a28440478c2d09aa4bb440b877d102a40742a88581059a2c242bc92f917c2066c340927d075e352a166c18d05990016166808f001a00144dd8a9b0b0213540c68a4d0af24bd42d08a7f102e066c3be840d075e082c0668876800b122c1f080050046154417e8a01139e49ec2c083df0b3e205c3be8da114310bf62a8802305fa160497c8be285fb0f840028b0a811f023c43782cd801a009c617408fa366023a124c9bb149a4be453f408f801a009c2cb8a15184a2a4404786bd17c9023e2a8858125f20d6c586400d801a08fc006886f001a023c0138a9f0492318486288610fda3d549648b188493180c006c00d0427066c0a1c0230c3d00360478213001a28a41938143004e288466b8a310afe101450182bd0d0e3e3402d4213801a023c013848280cf15e4109400d828609241f38cd7080a023c0fe80670b2a0034007857505fa0f4416685cb09d50bf636b83568493050c04780270b0209dc124854318bd09265f892f91631050e0478027028640440cd824924f606aa124d011033609241ff82fd09aa225443f88610af21fb49768a4e85fb0ccc5914249a022066c1ff91b303a30ccc58c4143811e050c0e883ff05fa26f493d824914510bf62c082fd154e2a040a08a4e85fb16040c28bfb05fa2c8a0e8c08f004e07440c68a2083a306340478143004e165c632873703a111161ff82488287023c013835b088a050c241d1b3144111168d98a9e828746cc5f8814316310c9e193832514050c9e198832317f5084e26a876483a313541988fbe811f009c0e8808f10de42645e48199034e0ffc2c0872b10ba41b463c884318ed069e3778c78832f19d48e586db032d023e0e88027011e069c20292b919ae018c0b141a78b2e069c19386bd0b2e084c16e4327834e0c9c04743338af210320d3c1a7011d0c9e2bc887f18f9023e7bc808e854f150c598408fa072023a0e8c327054e009c19981d1031a26cc2c091b314ba225426a88610fda)) (q (ReplayFast.packedGroup 6 0x1d42c8914503de3a12036c359004244fc12180db00da4514210406d8b2e45140958565017a19240368eed1e563cbc6f986a72615036e1ac8021061644fc90c840307c21a6c34c80db0cb219ec01483870115090e1ac8021227e090c18b907125d1090e1ac802107c2090c39286590cf600a42c8870484870d6401086e50dc6022a10cc5e5102d061627f861e806f0fb433a91cb0dca1b8c01b82c90d8a18dc06d418387be15e4104413f8c7218f400c4135a5962ca2076c2b90a4500ae1f6867523961b94371803705920c5c3628619005503a61ac907b004303b4010800d017e001407484ff0df206e42cb87330abe3ad455684f11d72401c1578507102a3fec80e90791f3a0bfc3f940e989fe1be40dc8597026a04fc2af8eb51d3e00042838f1720f207ec96380e9030601dc7378515097a43e209fca510af214dc2bf859f102a40747348ab2826b04fc09a9021102a0abc556413f94e226d426a853723ba39a209acea7137d03b60068021017e00146cb91b301da03cc29f40eda52e06fc0c24021817e003409a802101da001409f870f0af215dc52b819d0dde19844e2413f87ee10342bb8a6a81db02fc010800514ce00341fe8ab701bf15dc2064021826a003405f80050a720fb48e586750db61b94371821907ee008480880df033e18342b4842481bf037c09f402184320fdc121821907ee14e414b802101e603b48d54297843213fc2cb855f0cea14e47a9839b1dfd086610c83fd048727ec3c78861218908665c781bf8aee06aa09fc0f30c8a205c410877d0ffa1f640df813f15a638345a641bf95ba46dc5c741379cd2326209ac00d014713fc2cb86d0804315fc27f8eb501e600842cf881710421df43ec821900cb2d5c5c7875715b900865338a5f14d60fdc154400d801a46cc0108f590335008600280bf001a028c09a813702ca008460f8b030af2162c099402182ca0ff42c18021167e15e40df80650a0506fe2bc8443146100861d083e1037e15e43a68a3107be15e42c181f90d0e22540108dc710b60d2c0cc877d0f56101a0dfc16509b60a8a09bc0bf001a028c09b4165a52e038a09bc165191e15e42cb8137026505960b29297165505960b1818e826b2e941f0857102ca4a5c09a8ae282cb038c518816315c60cc40cd8b5d1bb20b6a067d29d17420cac5a640a3801a033c331800d019e0ccc051415d8a9a3042032c8170efa205481083df1b2a082406680648147028c06780bf207207040ae85790aee49ec8608b3c82bb008c2c1815d037e059452382431679059601185830e9a0ac4504415d80460ff42c181f9066a0a5c0b28a0f0a86042415e83df266a0b9440a87c5020e40740ae4297852e35cc4ed42b1a3ea1a1c15e832505623fb219ac5430265090e21d8c1a819f028c067800d236602fc1fe83350b06090c2104335a52e1abc197c3fd0b06086c99a878f0af215dc43092b31679033e00680bf2366033a191c02f097109861919122819f16441fe859704c206fc2bb8d73266a0cbc07e8fed0aca355406789d2837f008c1fe81be865f16440f7906b01ea116c2c182e30b3d0afe12191f484c3008c2c183430842149c0819145057a0c8c13041bf837e0afc5238a0914760c9434384cf09410afe2c18667204220542d184d109aa32920dfc5830485028e00680bf000a0afc19783a106a20f841998f9708360f1c0df80a3012e0044097928086670e841f083510d460464089812f0022060425a80a300a207b40fa837f079a1442197d1b3004640e407982e922b221fc17ec54317410ba62c0813313da2d8497c8ae6857f003405f800523660afc17482fd1eb22d8217ec2e9252e164435181ef023204bc25c8681239a04d456a42e9a52e0ba45388ae70aa216042bc859f102e1df43ab8ba085d30af419286a301fa160481642bf830a15dc15f4185974227ac0c28a6a857f47340998b8a801b0afc006808107da0bf433a91cb0dca1b8c5a081bf096601bc20c88d285bb46f40778524859713442ea42bf81060032121c2431fd9020e2c883ed05fa19d45a084b3239606fc0f7804b0dc6020c03582b5818a0042119cb5b0a822d62076c3ed05fa19d45a084b3239606fc8de80f101da160472280b1168a04920c9c54316b5049685484770b5903ce2bc857715c1015670689ca801b003405f8055024a03cc1198193167e10f41ec8579054f0ff43644193817e003402a812501e608cc19783fd0b060a9c26d8579038a0f644b584130f9e1f44810877d0436402c9698105020e056c0198543133e064a153c233065e0ff42c1847705472cec13fc577026508ce599922d0af204cc64e41358af204ca079c1250b0602fc00680550b2e03cc09a827f0a5a16441fe86a3207e03f408c81130e6e0b740f7821b025e00443349021096a08cc3e7844108b24a1c19a8c14852f150c59e427f8d4603f41d8826b8af215dc59e4135817e0ff42c186a301fa086c3c78861112903ce09280bf001a01540798b37026a09aa079c0bf024a003402a859701e609ac29682dd220e147c8a28451015e09f4255426b8af20ff4357933481e70a9c2da80f2824b001405f800d00aa04945718ba504d62e42118c0af0bc1049600280bf001a0154092823084d7160415a41259eb20fdc124812517422b9c2a1826a824b09241fb812506a2165c39b82dd0d42) (q (ReplayFast.packedGroup 6 0x92c2bc859f102e1df414d424b8b0614b40e6857704d62c0426784c316721f3c12582ff91662cea0e6c5830b3e20843ec81cc842714b409a80f307f638e410986a917150bf656a82a315cd074601581350a5a0bf45ba85b5080238e43418f7503a2318217ec52d026a0b5c2bc82db0b060b462cf88170efa0b4216dc02b16fe0a8c5a942d780562c8c58e8af9064e2b6214ac52d0056168c40b877d05ae0a542da82db0e8a126c066815318122f2c11d839e85b700ac8428afd20ae495c576429b8d66126a14ac52d0b4620843ec83b70a5a168c41087d9102e04d40798295210a0a6a16bc52d0056168c40b877d05ae16d458c8bf10d66365216bc52d0b46205c3be82cd0af20b4635992d2859b00ac58b42c980562dca163cadd0e8a2e3a0e6c1cd117d0a563be81f70e8a126c877829516b50a6e56a843115a50a5e4418bf0852b0f6c1fd930322722d2213bc9d11166275213ac4d50af20f642e4424187ee0c8423b413584ee04d2113c7450efa205c2a1856b04e106861c89260826b04d40d0822719ae41ec00283dd0482160413a8c0918764bf497a83ff0ef6134480e828b192509d62c0857907f6142c5f3844f065a1f3c7cc901d09a20a2c6084227834204d41138241052a160414b8c1725f246cc13a4297980216042e642959812160427d4241826a08fc5174227847e102c040822703432ca409ac1350b020a6c0d04135848204d466b8b24826b165412085770b022c9420284db0446167c0cc8815100a04d459542418b0241ec00283fb07aa102c11f89d31fb6087e209856d0fad085639b87210e46081e2f8807283db05ec42d877d0ffa2ebc27b80cd086a12d20f5c4ed059906ae97c8ada834341ec002410583564a72004c3fd05ca068499a8105001242e20dfc1ed160106ae94186ba80570d64015800d000a07ac0d5802700ca40e40df8ae083eb040c8cc41ed8aee16d418189d883d70d64015802707fa06ac00680652072193420640098de200220d5c57906b200ac00681ab004d063e2bc817d87fa103208bcf51003100de0fa81ed0a5a496a015c065207241ec015803716a9044629b858a806f00ac10f80368183030c6054037806e00ac57d4037805600dc2c185790b3e205c3be900d25a600cc40a90212016056c2db82fb123a0a2201bc02b031e2ff2015c0c1005641ec56d402b82fa41ec06080f303d600dc83d81eb00ca15c41a883fb1b8a456433a802b022e1a5201bd07b0b02019408883fb04b200dc71741eb80ca04445c041a78a822e842c0833b099e42aa0bed07b018205f40d382fd0bde1f5c3f68206834f05f483d80c101e60a8c5c5417d818241ec03292ab170103060d380c10a862ca2060c1a7165205f40d381eb0aee03041d841eb80ca044459241a7834e05f41ef82950b060904060912e80a716dc1fc83df0af2160c0fc859f102e1e9c02941a782fa069c032811118ed069e0be8543080215e40328111038221440d384ff042904461f683a1022105f60f5817d05622ca20bec1eb05f60d6403281c1052e322c085c5b70af20fe42c1833b259e25ac3e787d120421df4805821b1b2a017c0ad80d701a205f4085875d0ed50a5e0f58543052b15e414b41eb83d601949558b2483d70b1c03281eb052a160c0328141069a4aac28f80db245907ae2bc858305f6019497c859f102a205c810877d1b2a4c6406b92ab131207aa163c5430af201940e08401081a08562c185790b3e205c3be83df03f24cd4172805f0f4e085215cd1c114610ac62bb854305530f5c893833b117d0a8e19d82138b02084a004c5830b3e205c40a81f905ca4cd43d387c500be002214bc5830b3e205c3be8d9507be2054810835900ca07041fc91270762402c168805f203a49f43394295a5563262144d1df000644ba13ac5370a86136c60b81411959090e2d1859f09aa09aa0aec54302b9087e2a18c0084270fec09242079ff22e120c7d2ab00c904463998ea481d3150c604406580ca0d64010808301970b041e4408384260192036c06507d20d6401082c101d2165c036926500460b0433c901707d2472c1bc837d0abe192a036c06506b200842cb82c1207e413c34082d72431019603280bd010601b2032c55100ca01b41ac8021019615dc6cb8083190d032e2009335018303f4015406581d201942bb8b8480cb1604032811100da03a41ac80210b3e20843ec8f6b031e032c01581170181063e4f28b810bd62d52032c11101d21604079859f102e1df403283fb0b0209d428785ac822346cc03640bd830a2aba036c06d084202f4266806d817a01b41ac802101b6063a070c57925ee081a065c2c70222038406540bd817a165c1ac80210e6e44fc0c28301178a300c19b8c8e817b165c036835900421cdc201913f017a087c08f83cf0632055a06dc11f1fd902f62dc85bb0d2101d61328fec80db165c03687371df201d41a191070672149a03ac59700da1cdc1ac802105f63cd42b28461017a09cc03a824301b63b92121c59700da1cdc0c7835900420c3c8a240dba27a1ee478e40758b2e01d42b240bd8b2e01b439b80e91e6a159477c85d9075a3c1c05e80fd01b60a541448dfb0bae3b4a06dc9f5029249a205ec59700eb01b439b8fed031d01b60368eb50b2e157c79a806d030a058a036c59704860d6401080e9227e01b41878d8120e2) (ReplayFast.packedGroup 6 0x2d4c2bc81a10b41000e120824b0012070401581070d3e000c50180071411000e2bc802b143e000c19081f702161d1450c410b8b061dec3be9021203a205c15d900b2626042c2cf41f78d2e485c26483171efe19d42598493238d042e2828a30820f09041258009140a0704015810b00060cec51a400387f2160c1ec857903ee449c4b58413020e05dc0b587cf0fa24084116877d2016086c00192d28217160c1ec8a290566054c085852f0a820ac2120c24b00120902125c2890b06092c004802b05260a5457c83d51aea2bdc4708276852b0a4c1448583049600241eb88931aea1f3c80e82950ac6164413b4295817e2384441808085270a24125802b05262c1c57c834509aa0f547f4857716010a4e14485830496002444987d70fda0a4c45980811fda493c12142938fae1fb40158b2305462332144c13515aa00ac56c824b001216041fd85c70f9e407439686831eea09de4598080849704d400489cb0b0600ac30289d104ee02041c883531ee9090609a802b03bf278c11389ea83a30e442df415b883a1dc20a9c5830af2167c099803280a708ac80f919e8067205481091df102e1df42bc83df0306365406b815b204207e4012c401045a0a22004c025001200cc29b8c9500a63fb4649405388c2147a019c54300130094029816d0b0616d4019802b0b3e205c3be800918be2cc4604849b019a054c5e59057047607442be8f5a83a319d47c24009804a05b42c185b50b3e205c3be81d10e8a00940b685830b6a167c40b877d102a04d400441d18b0616d42cf8815203a10049588683049505b609a802b03a1014e0298025026a05b4351922c82db16d401581d102da32640998c3a82db160c2cf88170efa00ac0b6874518ca05e609980be82db0a5459b4053804a16d409a805302da2e3c64c840102f2324c7f6922c839b408480e81a78526477a0bcc535099e325455a90a482db150c029c2fb004a16d409881350056014c0e885830b3e205440b90210efa05b462f89891812126c87780d702d60a220b6c0250b6a00ac09a81d10b06167c40b877d102a408402982fb02621d145f8894f030636540b681790511014e01285b5026a2b74200829a804b00940e681a700a607c41ec857907f2160c1c885cf121e02bc0ae400787b215e41fc85830e8a05ec3bd877d03be25ac6dc9021102e0e34805821b055e0d1c02f80070f6d07c60158bee80a7069c02982410af21a7c1fc85830262070408388b3077215340f887ce820f0f642bc83f90b0607e4943832103be1f3c4b5820b20424074116817702d60344805821b0e5614140838389232507c63eb81f1242109661c68fee84830f642bc83f90b0607e423b82590b3e205440b877d0412082c1ae870a80a7069c0158c590a86014a0f8d021058d014e2c1824100a5069e1fc82cd03e215dc168901d07f2160c0d341f183e20b341fc85830b3e0b2416883f90b06408480e900b0e5614f4282859116750b262c181f102110b1e1fc858320160b2410d41f1859a0fe40e541cd804a00cc0e681f1058e0b4c1138c1b07b215e41fc82d70ef61f3c1058341019a054c5d542d787f2160c810901d20164c4c39685050d063dd460b42d3838200940e6803303e20b1c1698c8b004a073401982c707b215e41fc858303f204c4261833b0f9e1f444b590210efa05dc0b5900b0436082c3d382b300050b4e2bc83f90b0604c43a2817b0a5e15043bd877d12d6408440b83210676402c10d85a10593017c26c87f5000f1d743b78006858f07c401582c717ea14bc2a08bf71fda2fca163c3d90b06070401582c718e20acc08542c78b0607c41ec8131005614bc2a082c705660ac2163c5410a5e00ac6358fed18e50ac61ec857907f2160c261833b0f9e1f444b590210efa05b40bc900b0436082c00189531fda25620f8c3d90af20fe42c1825905ca167c1c58199102e1df40f88208839b00940e682b1160214bc2a08b031fda2bfa158c025039a0fe42c182b1167a130c3e79021203a402c989872d0a0a1a0c7ba8b3a85630ac401242a380562c742978541163e3fb458d41cd87f2160c09a82d7039a15dc1358b0109861f3c80e81a78e5a1a0c7ba82fe804b04d40158025034e0a8c0fb83d9058e0fec1138b5b05922dac9438321057a1f3c3e8896b0f8a1ea41af82d28593485c2c88570834f04d410982c8804b009409a82fd07aa03cc151822716b60fec0d38b971fda15c2151cae10a5e150415142fd80560b1e5bc852f0a822dec7f68b76804b04d401282c685b7092431f42a395be3fb45714025826a03cc17e82a316b600943a242a381e60bf411382a317410b1e07982da852b04cc58641d195ba2dd41138b8e806714b409a803303a216d42c0859f102a205c80e877d00120b1c95884010d06092c128849a849716d47ba824a8013407481085b5026200ac5ba8c5f16322fc44a792b1225e477c0c18d9507be1a0c0ad817900063dd415e800918c10746296803303a2084c1fc8597052a0b463e783b8852b19d480e92b10d063dd426484330965084e09a80f307aa16041fd8aee83a314b409a82c90b060b342bc82d080670a542968131026a074410985b50b02167c40a881720421df416381f908020c041ee874521de126c1168c99006605ac0998288860310042da852d0537043c125c40d1665084e29682130b06))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc0eb41518b0608642cf40d784ce315a068c0032366000c94b816f0b06054427f81c103120f6c0c9826b117e167c1138815102e26ac810877d23be44bc105820900be034406b816b0a65064e0a8816f031204c40a98b290aee04c40a980030056064c0998b0a83270f9c95f929b15d608ec19b90611eb61564324418982de054427f81c10056064c2c1826b1646257c0c48c70832704c40a98b1682df000c94b802b026a2dcc5c2822715b505b65b592bf169905460019297000646cc098815102da160c0b785790b3e089c40a901d2382054c656416f82da05445948b2b0dbe15dc2c184df117e4704377828710b6217459387fd20da1d1c05784f50a121c4421a84470cd905b60a8813501e62b6c09a8b85000604d45c386df07ce137c4ce87fd0dde07b442487130c360e2c3f34151826a00ac5b98b17026200ac2bc85830b3e205480e91c102a631ca09ec0ff020214ca086c6df09c605bc68d40e98dbe0e4c318810d2559019e2bb83f90b060742003c64f0d1a12bc41c4003805604d4001800700ce03a409e815102da01cc04082af222e1bbc29b823505f2111c07e81031cca30ea0b6c151000e05b2039c3f3239619d40fd807308564bea09ec581027a279c0b6c401102a408480e912f256249f407e86831eea0202074c5970e6e03a40338581000e000c015929125ba05b40f3867b03f613542d181a109fe48b20b6c151102a000c2cb8737252219ec96e802b000e07ec6df81a082a304d40338b8081d304d40338581000e000c0fd802b0b2e279c39b929125ba19ec07488610fda04f60848a3681d347040d0406780ce054409a8007027a05b41fc8583000607ec1f980e903261f3c810901d043603f41428591238202020c9c583076e0302074c02b034e07ec2cb873703264a4496e87cf0cf603a20d3c3d51ff22fd20c9c3f90772064a074c02b2042407407481a180e60202074c2af01d2306a0c9c3f90b0600ac5fd81e317e905b65ad85770326331a0a8c13d00ce04d440a88210fb22d54810858307f2086c07e901d00ce001c00181fb07e60544142859101020fe480e802b07720a5a0a8c02b0b2e0854040829707aa0fe42098345180d04f60338007026a277c504858307f204f48878cd8827b00ac0e58a0280cf001c033813d02a2160c1fc88930f9e408410d80fd203a2ad446e41518102224c6df87ce827b019c0038003005604f40b685db02a105b640a846b0b22061a0a8c583005604245be8a24827b02046df8815055e22cc51240e9834e2332033c007000604d40158067067203a41f981fb0b2e04f433a91cb096617dc03980810722170209ec21504ed03a6033833907ae2de42c083fb043d019e4f1915913d60e441eb85770073160401c405b81ea129a01cc3fb0b9d00262bb8348800f000c8e183c1258605fc38a80ef2502054409e82dc800700e400480070006019c07e805a80cf001c0b6405b8cea15e4200912f266a1e24074877d1ac2365201cc009000e00ac01c8c65044e326201cc009000e00ac01c8bf1044e302201cc0090af2001c00180fd026a00ac0338039034204d40018007001203f408f858100b6100410d87890f1a1df43d9803d03bd016e5b3868700b500e607e8a2116ea317c08f80bf07fa00e20efc0bf0e8a30ea02dc249044100260018009177a001c09a8add0012275459b84d5000603f420085b50451002609a800715ba160c00180fd023e2c341fe821b204220540848b30800f077c004805b0b06000c07e83f9043640843e785b7000e00ac1dc8a0283bf016c00380090af2160c00180fd07f2086c81087cf0f121df496980cd0b6e130c5a0802b14521d14523405b80b6041e09a8b5480b7001c0048579026a00ac1fd8dc503bd001e00180070b0603f41fc821b20421f3c08f805b0772408440a8583018300ac0848bf480b70fe494383b9017d001e06080090af204d401583fb000e0b145a9400780b603040048003020e046409a82130ae2164400341078af202fc2e992868183002400181350056047c16d80c116a62d441fb81068183047c2bc80fd026a030422b87cf0fa21f543eb87af0efa1f1c3f692d30e8a03345d0857901fa12d421a8b6b222e0fdc15e8307173a1a0c8a2911b172e111c267854d04f103062bc813500562dfc05f83f7057a4a1c3e787d70f5e1fb488b830716f61a0c8a28b790a562dda02dc11f0005002600180fd0056002402d858307f2086c81087cf01820f5c44993250722274202dc13515aa00244e583fb0b8e1f5c3f68ff915c1002600180090b0603f41fc821b20421f3c015811f00b603061dc8af880b74a1c5be80be8013000c2c0813500562b6456a80fd023e2b5c19082bd15c2084c02d852f0a821a0c571914515bd001e1c18b408007001c0018135005600245ab8bf1018208cc15d40c18af20302004c135000616040038579001207dc12092e725f21df415d824c848304d40048003000e07dc015812701020aec51b877d096d07de2c089e725f24bd426881f7171908ce3be8745181107de7f6824c8343089c51b4007964a000e12580030b6e04d400480070a16042c8d58b431af60dec34b85f5002a02cc7e0410b87f616dc0158b53020f25ac0bd8b5a800f16dc09a802b0a162d845a984d5000e15fc0408fed16b608cc2c340078b6e2d8426a83450056) (ReplayFast.packedGroup 6 0x91a056c4211585027e08c8262813b02fc615406d838201b2010c359004100361ac800c804f0d64013408987220a3a042c59709e100de7ac800280371bbc7c340038036300400191b30036301c2a18085013a027c01b85770dbe1004963816915d2038c0bf9063261e160c07a80e50212214440b86e90ffa3dc426e8192810b027c001809d07ca00dc2c18577003600ac501854309aa1d3406080bf102a206c95f931b114e1f1c5d4808517ee022428b8bf2813f027494b8002813b006c01b81f1013a0f743a2817b0ef6057428b8110813b006c57d4085a042477c223850708d62fda03fc3dd02f500de083801b803646cc001401b810a006c01b805f89aa322a01bc09d010a01fc02f800320c60334015804907ca006c3078037189a4afc1868bd8806f000c02f807f006e229c071809f0b224b1c0bf906301ea06a40c3927508d614b446b409f80be00dc042802b00924b1c0bf807f013a229c071906301ea16cc0a491530b22116c171409d810a01fc001805f003600dc0158c71067a135483180cd06d2229c07e80e3013a168c7f680ac813b31c426a88a701c6418c066860f102a206c28b8767034e319a03fc05f00064b1c0bf906300560124042801b026a2e8426a807f16d60af45d0833d09aa16041ff8d070d0e217c43087b30e921fb407a83050d72033c04e825b0c4e112a03fcba116f2418c06683e505f64afc0b686650cb22fac982807e810b006c01b8a2e80ff0aac830405f800646cc09a8003006e006c042809f0b06034c59e92fd25f2017c03f877a81a7160c0a08b28813f04d40018037003602144ec927b013e46cc523409f8b0610042068153057e28c2042c9eb01e62b8497e877d102e02148d98ba0810b13548a9407f839a145c656405f82824bd42688ca480af0cf4776401b800646cc00d8085005604d401b805700fe006c04f85770382135402f807f09aa00ac09a8003006e015c00d809f258e05a41f385430dbe0bb42c0929d102a40746838b47257e2d9204fc57701a62dfc2a185830802167c206809f1029034e2bb84d516e6454c40a901d2382027e28b80e2803701fc02b81350056006c04f80d30b06089c0848815203a470428b8b3e81a7089c573409f805604d403f801b0aee070426a809f00bf160c2d08815102e1ea43fe8543021a407481081f9067a13541ed84012636381c8ef912f238208b437586ed0d0a017c07f81a30ee2102420e80d30479027e03f81350a86068200dc09f16462dfc2a1801a813f135404f858302822c5a04fc57715b2150c304407f806e28d40158003006e015c03f8135258e05a483180e9013e05fc987857702020e9436f840115d228c407281a4820300ac001803700ae01fc09a92c702d203a404f86df0a860bb44f9409f8aee28a42a18179258e05fc0b49063261e0f9c95f80e501ea027c2bb840100ba11547f6845d01c60aac305853a81d30f9c2bb915913c627b436f82ed13ba4afc4f08581057a0c941ff80e880ff00dc08080570b06042440a901d00fe0ae2080c037026a00ac0c440e995d240b412f8a3080ff145c40a4057826a03a40b78003020a00ac02491b320c60334963816907ca15dc2a1813d0b0635cc0848815102e1ea43e087fd00fe1b7c7ff8f71021a4ab4270805709aa241495f8c4680af40846b980cd07ca070402b92bf188e24fc703931b225e477c19e823d0c0e1a14080815b0345015e81080cd03822f4c19e912f029603fc02b407f98d602fc26a833d257e052c3248bbb00fe44ac31681e91e5504f62a192c702d20f942bb8b7717361b7c26a85a3102e1f040c192ad257e2d2a074c16f0006041401580e9236613442bb85410b06166c40d8767102e1ff440a9021059607e4963816920c603340e081a707b61b7c821810d03c210dc200912f23be08b409e41a789a24bc41f280bf257e19246108bbe81d3000c8d98003020a00ac09a8b730aee1504963816901d20f945a392bf010a04cc5b2416f800604141f28577006e04d4015854302de27a451185830dbe167c40b87c1258e05a495689f71b0e4afc5208133142d064e22d81ae82df000c0828037026a00ac8d992c702d20f940b78a1f0326133c04241938a86160c96381690aee166c40a901d01d218841f292bf13e505be2a1857713c627b407489dd257e04cc4f041058a8600dc0018105236600ac09a816f044e2c9a082c003236604120bdc57702f60542082c1930aee13443048135005606840d381ab117e13442bb85830b36205480e92b119a2181c810912f02020f6c40b81f908021e9c8ef84ff03820cf434285770b36205c3fe810d0dd618ac0d181050ee2196c20e41ab89a215dc2c1859b102a407430491c11655069e2688609162d06862c081aa81a3034456c4193806e04d401585770b0206242cf88170efa064c3a289d2832728a40a989d08313278c11389ca83072da443f8b9a82df2c6c6358a2316ee160c0a040d19172278a044c0890c5e123201bc0032366000c94b8036815b15346334037831205bc0688003006e0e94118854d18fd00de0d0819301a214b405680af080200da056c00307ce1f9c0c981a1031205bc068852d0056100401b80ad034d00de2bc8583006e07cc0b4819925be060a0d3c52d20ee192494d85d10a9a2f3a0d0c1891651064e09a8b850313150c068416f81a2)) (q (ReplayFast.packedGroup 6 0x3401b8063149a02fc01b8a95034601fc3a28a9702da11f2031c037152a02fc01b929700c62a42044c00d0142022408380370042044c0e280370322061401b8597236605a464a855f2045044e0c2803702d22b1c1138aa4820f063c2bc80370042049408382bb013e1644351877d03de03f40898d03025e004419784b50a8a153c2208c66820f15e41bb813718da041c63941378af20f7433e81510ef6151480e92b31959049601b80210b2e049404f85910d4607bc07e8113025e0044197912f096a1e3c220886125664c42092cacf158e2a9444a874b0e890226050800d006e00840928037030a04dc1fe8675236606140b484b306ee2cec58f8b330aa210d4044413782d22962092c0a1001a0ff401b8125026e05f42c8809f0d4607bc07e8113025e0cbc00884b50a8a153c2208b3882fb2cfc1618b3a826f00dc52e8a59112a3d64351885f149603f43d9803c824b0ff4092861d033e364c135412594ba295c343857703a5042e1ea82388143028400640c3833a0032050c19d252e00dc01080a10186042c0c5812518da31cc2bb8106824b160c1ea838f05660a04177410b8b0600dc0c58acf02022a92061d297014200dc0c580c2820f151409940c38b2e327464a850104fd028601b80a101861874456819f0aee371c3438c70818700dc06183d507ae3d6454040c38b060acc56585770a5e0a9a050c4ff0b2e1404033861d20ea15dc3c78861026d019e55e827f156d018e1ea8066801b028403189e1001a030c5a891b316ce0fec2e387d70fda3fe45b540c38142018c05f800d033622cc8d98b6680c700348d9800d0142030c0be802107fe06942c0806323b2041c040810b239a15e497c812516ad042e56e8a4915b22b540ad83d7071e0d4a083c1a5020e15e40d38dc50215069e5338b3516e9018e0cd8063020f29240838ad8834b49ec4e589b513c646cc5af89e682fb000c0cd80c301420ffc079840c82cf071c0cd415b977a3dd208ad145157d03fe29080e28143003406180a1022a000c8d984010b06056c0478bbd01fe02042c88fed0ac611f462b415b8006160c75381f520421e3c040881510c214846b98cd90af206fa08ac401033607d407fc08f081902862cb80c3080249ec050802b00060fbc0c88343266a38e474380fd0d06290a050d27b0141030e006867503f606945f593052022000c6c78dd5018613fc84780308187038c2c881668143030c0cd402787fe03fc001400d801a009c5d0857716e20ffc0508115000610b41744115974215dc07fc40d033502860068027174215dc5b883ff0b0207ec808802b00062dfc53888bd102e1ff42068ba50b2206a2013c027001a02840cd8b650006135443f889507fe1a1c2bb885f10c22e745ad87b30fda09842d180fd1fda13ba050c00d004e028400180ff017e29840868b6a81ff135443f88950aee218453587ed120d028626a904f0db603fc05f8b6b02b6028418a8ad681ff21fc80880f281bf0f5422740278b0200344f689e11a0e21843f680270336000c4da88bd13d5009e006858113da278468388610fda0abc4f5400d81fe009c00683fd01be3a9c3c7886124f9037e08a80ff004e003452383fd01bd045607f8027001a069c006817d004d03fe0e68115035e03fc0cd80031536314405f8c4d0a8a01fc0cb8b1481ff3134003c4010b0607e42bb852f09be214499a8e390fee1bcc07f8006822b04540cd8003035e07340eb8577011e065c62441d78336000c26a8401017e160c2d090a5102e1a0c3be81d70322077c33e814114fd077e05f859716222c3c52691450a8a05d42b28e8683af066c00181d1832e038a021c1fb0b224514448831b03de0a7c02180f5040e12ea08ac115035d07360d790c1039a15dc753878f10c24ac43419021102a0ff4135901100062b2c38f8ca5228a197a0e6c1af1ae63a9c3c788612182408440a83fd0b06073424481d103ae22f41458cac83af0a2c56741d1855e14e456541cd8006072e29b819a835f06bc12e81cb0336000c4dd8a311432164420080bf0b0615140ba88bd00fe38e499a8817139e1a0c07e87fd03f622442ba804309ba4b520e5c25d018506be2c183fd035e28a468388610f1e1fb410d80fd039628c40cd8fed0006288c28d89bc839721843f682af1449071e93d840c835f06bc0cd8003038e2724523854500fe22fa0e3c3fd0b06341c430878f0fda086c07e81cb0aee28c47f691f5038e28ea0e5c58307fa341c430878f043604cc29680fd146208dc8fa41af87fa05f4206927b030e365c4e4417d8d0e371c0cf817d24f606ae0c389be835315d426e84fc834f3a9c26a9021102a497a0d2d0110055068e297807e834315dc15784df0a5e37fa0c9c339068a2d82048c091000506262bb8a56830f404400141838336000a041c083137906062ca817b977a059a0bcc015226d05be3be849a82db145c3bd41699682027c1ca415d823e23820adc52f1289052e26f853704e105260ef8b0c827b0f541c7881710421f043ec883f082a0ecc0f580f10d020bd41b5904e823729741598a4c8223365c56c410d8afe22f42bb86df235e36f2083cd9711662b72082ca5d044e2b2a080c3d50565007600e810081af16042bc80d682030e8c0c0841e81d31b3c1aa40e589ce0bc2069c23f023502de2bb80b6819f1a7c32a40c18a5a) (q (ReplayFast.packedGroup 6 0x10e021800902620134071800900da07ec2cb873725ba081c948404d8382028a021d2c914550026026818700ca022400281311a8e010c00484d10fae1fb43e7901d07f6018444180e280c3160439686830a42336408a404387f6171c5be8a80801300140268d470112061c0328043150200245514043800a01346a38089030e010c19c852700d1010e0c38065000a01340988d4701120fec205858100c601843e787d70aee40743f6804301fe168a031d1f300c6104a044c08906b602540c380892366299c963858100ca07ec0028ab71b1e04240b0881511c2463c2354095830e02248d9804d0262299c0328a9f000a1a7c17d80e3000e010a048c31d00090226044818715650226044804d09aa061c0328091053202f2048c5970e6e0d8c1d48fd881130134098818501c6061c532804d080213540c38065155a15dc044408fa0f6298a044c229004e4292033d07b0009018e1ea8a80809b4b240d5404391662ada01dc5911eea04ac05b40278d0603f4021400d800600dc0cd4005800a46cc01d400581c2019c026803b004e00340028063010b05a405f4067807603848d9804d004e003404881310336037a026c00d06b600ee00685950b02019c01d804d004e003400281fd011e022440b877d0cfa40ec0424089804e22f409c85a0810b009c047800d000a2c3c2a28175117a021440b404d801a0134437803b00ce16040138005139e19f43be88170129018e61e8b1107f60222026c03b00ce1604013800d000a023c02680c3189a31041fd810a809b00ec013808f00ce00342ca800503fa0134031811d0dee15d426e80210966312461e8b11086a15141364063942a273c1fd8b5e809b009c047800d000a2cd432289cf027a2c3201dc00d03fa00141ac8067031a00ec808804d00c500ee0068067031a00ec2c08027000a28546f387d70fda025645e8a1880cf1604006802700ce025443780a101de03840cd40ef826a29fc54d81411499038601384ff09150286006886f004e284a04ac0670142025206fc13514fe29342858a90814304c401380c3153602840c140c3804e023c2c0800d000a13542d088170efa05242c083fb06c10286013800d000a31340a58b14812b0614048c027001a024401b811d00422a5a048c027030626ea033c027001a024454d818d004e0034048803b137613540028a91019e01842bb8a94804f019c8d9800d004e019c0c680a10b0202542a88242812b00340138067031a16540e0800503fa205440b901d0efa1ff444a867d0bce09ac59e81750aea13747b84067814204c404a800d017e019a04ac00d06b6009c05081310382003400280950a72038c0ed85810c7604042444095804e160404a88bd01420034002835903fa168c26a8c99065a018a04ac00d06b6025205bc4c503de11642ba80f509ca0c8a04ac58107fe205480e872d0d121a2c0068005004e20843ec8de7112a20643bb88170ffa1ea42ca80a103fa264c64c85770a8a05d48088575012a303c26e82bd07b613e427b86db0dba1b845f584230cb21f8c16f83650a9233e2050c0a12366009c1ff8581001a001405b80c3059e1a0c46e885b10c2218c3be87ed0fb219f445e8de71661030e05b80a1017e003205bc0a106b60032050c0270b0200340028cd5004e0034033818d10de49ec22289da80cf165c39b80270382003400283590add009e05091b3016e009c033800d000a041443f8579031102de00680a10006009c098819b19ae187a013c0a100ce0034002886f004e26cc1ee927b06b20fbc104877b203a22548d989c8804f019c050800d10de49ec01340a1814202dc061800d000a037c3e8877d0b020f54159813100ce03bc3a280e081df02fc08d40e1817e2b2a061c067014204c405b800d14a615e443f8abd017f16540fe82a1177a2bcc14240b78006003415084390005028603380a10b02003400280b707aa02fc167868307221b6205fc581001a00141ea82b300ce0ffc4d9927b13920a845a089b907d6033415e820d043902de4e08185023a008455c40a187fe00dc0b3800280cf00340c6800d0122028409883ff0b02001403380e3017e0f54159844f0f9e1f5c80e87ed0e5a1a0c8a2835b159602dc56240bf81222adc1ad857710fe2af2033c4ff001a02440508581000a019c1ea82b3089e1f5c3f682af06b62b2a033c0910b2e14041ad8066814300340c6800d00760d6c2c0800d000a061c4e08101139102262bc8b5e810b1ff47b8407f82ea0682031c1c10b2e1cdc96e9291040e0212010c1690d4500360318b6500fe1604031800d006e008404480f3014202fc5bc854502e604cc070825116fd02fe1ff85810cfa2d7c3bd877d203a205c44a88bd174246cc5c740a181e60ffc2c08ad915c21514085813315ba46cc573408980fe018c0068037004202245bc85770a8a04cc0618b7e811303bc94b80a103160222050c5810aee2e3c5a083d505662e82044c3ff0b0206145ce810b172101fe031800d006e008401b8a6b14c601fc52487450ef61df480e8817112a0abc538816914d901fe01b8a630b024a5c53383d5056606745384063811202fc2c1806319aa00340448063080201fc0508577011e062c62440a1880201fc2c180a1161e2c442a2810e81434a5c0c580bf1892042c61e407f817e30e44568577011e4a5c61d40638112) (ReplayFast.packedGroup 6 0x6ea01cc003216e06ea00fc18501c649bc002c005003e00e496e93051b9a0eaa01cc00500722fac36187368073001400f82a50e324c3c8bf84b2803f001415283f3030a038c2ac803925ba4c14909801e807306140718559000a0a9439b86c30c6a105c5f5801909ca1b348964005a58e00e40f281e9000a0a7c02b80628073013480880391dcd007e00f82550dcd00160c280e30ab24b1c02f9011009206140718065016600cc00280431d7d01962ac81fb03e61474255405f83ca2eda002c00500be3b9a002c003144e001450640638006320a030c00318f5017e0018d9080af06dc060805708fe11ec7f54057890e4ad2026c0031625010e0018c0d179a318a01cc00306ea00de0018a328067000c1df402b80062f1a013c0030cfd009622981168047000c100401b80062912006c00318dd00260018fba800f000c8c4400584b227f2001c00520f6000c03280052556003400385790012051c5c0400980060194093800c800f002400d8adb0006001434f8065001a00dc00482fb13a6001c594401b800600ac03280052556165c81f4003803646cc00180050046009c01280330d6e06142878c608067009400180371539008e002801b0006009401b8027030a05745bd8aa5038a318200dc01b0006034c002401b804a006c5bf80230066009c0018037004a00240028597023e036c2c88b7903222ddc27784c702e6133c89e8e948067009c01280050006032c5a983df16f63d5440b877d1b422de200dc0330046000c0128005007215142a7801a807300cc0138579009900ce0138579004618740018131004a001463980cb17ee15440a94023800600dc0128aa714c6000c01b8025004e15e42c08131000a0bec0658a810066054c2d084cf1542036c33b40038046024400140238006008c02b8043004a01a402f80610102002401c800480c3160401285391eaa4be440a901d052d017e54f850b1501015e011857900d2000c01280050336051c2bc8a9f0c3a34cc0d34043804601a401280830a1e2882011c02500122c642c083fb004a00240348a4f13a2008c57c85c70fae1fb445e8b1c804700940048069149e000c002819b1a660442001c581004a009c0018023144a31c40a081cb17e9008e01285450a5e00340cd8aa7010605045404003804e009400480030086015c03381910b2e03445bc8b532046008c2af4057808600240018191004e15e42c0859f102a009430e819b00ae4be45fa8bf72046165c2ef4057804a001417d80331405010e00180270af216040128005154e020c26a814104ea2a0454f8887011d000e0138025000a000c16080430806035c5b9847106cd010e012802718aa287c13a8c5c804f002458b8025804a018c0308027000a100c012887500ae160429b819b008614b40028597015a16442288075228a3fb40f7800b0d3604b40da80ec808728c456081411ce1009e02183fb004e00dc012836300da19d402f85791ac20872036c027006e109a021c027004a00dc883402780120094036802707aa16041b186d900861a0c0c2819b02b60202036c025220e01a600181430019018e01b80050b2e3ad406d80ac80c3009c012405f806e015e004857a804f14dc006402580ae15e42c0859f102e1df433e8025004e00dc0028a650d6e02f202bc027004a00140048adb0d6e00ee30f8b2a804b009c098803b0b0607e400282fb0af20f740a8859f02ee05ac40a8817004a05ba01dc027007600246cb8b2b009a15dc0048b28807700dc01d4025a0420092026c401021d010e2cb832880731a5c0ad4027801216040c2800d0336009c021840b07aa02040268b4900721b643eb927b0d061fb40ad8242809b0e3c5284043801206140068581004e066c01d8043165246cc2c08009030a00340c880270336274c0048afb117e05d419e8e7c8087002491b403b80122942013c19b001a00242bc859f102e1df433e90ef0e8a0fbc97c8a848037036c6334009a592019c02180050012009c3f2801b00da013401d8b7916a616041fd85770a8a0f5c137404d8012009c00d806d007646cc5ba403b804e00240028d970075010e004801b00da287a013c00900da070401390110b020fec02181d1003600240368539009a205441090210fb234d42e38b5280870024036801b2022080c4f18a25140615dc2a282a8804f0024013806d0382065c00280091a8e16040e0859701c614e4026855f0085013600d800900da22f42d184d518e1010e004853900da006c40a90210e4e2d4c02b8b7e804f006c004806d1442278c51284010aee151461c9335004e381a00dd2c90012013400d88b301c500ee01d80e28037006c8d98042807707ec34b803a808700242a8800520f6018402f801b00864a5c0718009021a2e82021c05f00364a5c071901100c6010c19e80090b2e070417b4063801204345ad405f8086006c004805f02ca1604004800500d2205445e871f0b4613540318ca480d31644235845b03de113202fc61d11be15dc02f4043800a41ec0214027804e0592021c00900364a5c021804d02c9018e6628074808704346cb89ea8037010c00280090fca01b41f986752396012400d80690262018a034c19d1455018e071800900da01ca00dc1c1220e01b498286db0b2e13fc03f908f0abe302400d86ef1e7e0b547e340618012013603681c1032d)))) (q (q (ReplayFast.packedGroup 6 0x44446c64089a1820222068c733026207ec311867b0dfa139402940278e6a009a04fc58d013e0e0a067c6cf08aa4452066c04b02b1032e39a801e818f15542d4400589e60012062c0a11f05020e7858df101063c52061cded010e3c22050c5e90bda12ca034c069014237b40478df4814301b47878091014103065b3822116ad02b60468df080d302846f84037818200dc78780791e3100de04780851e11001e056901117d6030c00d8beb0f62017c0fd8037258e363c173816100d20cf437e800701963ada061c4030036188c9ac92c70f6207a40ee817f03aa1132060cf151e1601fc7904073a54601ca00cc15500322a4205fc0cf146a0db455e40b7896a32dc86b8158814701748d6814509d2022a050cf2101423c2a049c0930ea61efc05140b39cd612cc24890ec8153061493880e281471184059409388c2024a002c48f000902862408004813b154c002409589a60012048c47b0009023e23c8004811b11d4002408788de0012042c46d0009020e234800480ff119c002407988c60012036c4870009019e315800480430fec06e401d84f60082006c5910019005e00b801c80cb092416d8b6680c737d4790813b1cb10186063803680a3021c002401982aa0c7a008c019002217ec294805102ae00da028d20b0b1a12442d54019a0f217ec0288ce100220c3c03083090cae189400c805d023e13a48d6803680c312c4838920b0bfe482c00884bf092216ac01b40118bf614a46bc813100a23384312807d0bf60184062801100c636148c784e9098216c2031c06100fa031407c812119b501862fd852906f50126289845e80470124030802280a7014c045822a80c31ac417540598d561ab4775404f9e023bec7298efd01823b9a024ceef0cba3c82021c5f321ad00f601e839d07322aa201ec10714e500d61cb89be806712a4256800480473bac3528ef2802b1a7c00a402181d619d46c587310e3a16340bd4009a20616340fd8915009201e2002c02318ea00140108b8300120fe45558c7f1b364b245934005800a31d4011d2a300c50016002859917fd001651683391df228b4031840b0e6232142f787d10efa0014866801f164e332c63f400580c61cc464285ef0f9e00145ed8b82800b018c1fd8731190a17bc3e7901d24fa32043e8877d000a2aac07a8a2d0672018c20583131862418c77380cd075210a47a9400980c649bc14686ef1901000e00180a3011200dc01180a1002a1a7c8608009015a100c01980bf006a03f4897878916de024201ac591006e008c0508015218202b47f6806301221d1436f85470ef61e1413384dd201100ce01180a1045e0242015c20f042244dc0358224802b00d4039801500be46cc026802300660e9c01e802b067e3b9a01ed1b300c10056026805f0086370401e81fd0cea04c41508595000a2d04259810b177a131c265801500964c548d490791dea4c72021c05f009a2d0433a84b3009646cc01180270b2201841b780f307a6034c04485630f9d00f60988d87003d00d601a80890007000c013403580be46cc021803500c2070401b802301420e3c7204035842e00d40218061006e030c01180a1004e176c41f40358e66017a017c1450007000c0ed8003031a01340048675053e12ca006c671055a00ba001c0a30006006c006800501ee039c054803503220232006c8770007013400d800503fa000c06a8083016e1bf403384dd009e1d12001c01b000a07f40018083016e0f740b886fd040a0164033400380ca01b40fe86fd09ba013419e8131003601fc0068ccb0ef61e043d7876706e2000c7f680fd025a00f404e407f809a0cf41ef8171040a1dec3c0877f0f5e1d9c3ff8371070202547f680fd025a00f4047406d800a01ca032c00500ca0214036406587be006c0fe808518ba05c437e8065040a016626e804f8efe1ffc1c0404d808600da00dc04301ad001666b90990036155c97f83bd009a00148e5404d801200da002c01b0aae426466b804d20720012026d09903fa042a00dc01b0b2616aa00dccd700c201646dd804d003602740268dbb16fa1f443be8745011e006c026ccd72132016400280a280370fdc1ec805919ae4264026804f08221f443be80d100fe1d1400d40d1a5a2002202cd09901ad013e0d6804f2602048c02c80e501a2246a085c2a10301042633d81ce820f0e6c5e04105929645fa080c49d0c9103fe289922a81e749fc722872481df0eec70640dd8a62137c134402181ba010c01080ef07ee2f240cc8c8124fa1bbc2c2885d20da143463f40dd979206b45558bc90362037407780f30fa21df407acb271c1a31fa06ed30f01b903ce1298b2681df21bc63a402181de03cc08e924d004103ce9268c3481df13fc926848a80af155402b40ed8b1a40c487640e19a2e32ec0e18d2881bf04ac06dc14f079e0f0c014865905e6362a026c04d01af008c01b40d38186013420840d18ae645fa001c00302bd032e0018d98818f000c06340c380063622060c0031a4102fe0018c8c816f000c54440b38006135a056c003186d028e0018b2c8143000c62d40958006328a048c0031911023e0018c4a8113000c5c4408380062fe203fc003144d01ce0018ab080db000c568406980063012033c003183101960018cae80bf000c64840578b12091200fd039003d01260ca8db1077a339402c40438006) (ReplayFast.packedGroup 6 0x27c518800b00b2102c83d8065017e001c00589b307b2102c01a902e80cb001c001805907f6366c4e94059800e0414515405781121192027c0a301c9012e06e807880431614010401983fe006201fc007019602a201ec401000e0fec4f34037800e01c489b400f801e435c01b4033809a027c041400d813e039c0198613001900566eb809f00161c6403f82b700d500362598033001a005201cc007146e271479189d8804f07ec37d80d88047012c15a4005873610543ea87d30f8e1ddc3a3854b00a2025403381d9000a1c5a009c40100ad001e00380890136016401180b7025e004c24884530966042400cc4e901f1004e0448007004600f40ab811f013602dc097802700b2039c027843f00261a4c347806f01b203a2009c089000e008c05b802701e2026c097803d02ae047c073804f0962006400980730d0603f496480590072034407c8041007e42c4032404f896612a438c8cf50ca63ac41aa813e807b02840034013800e00e406680e30d7e2f2408e8873016212642518013009e00f475981b880e7001c04f808680330064003c04d0072001a023c011009900be0238fa501f500ae07981fb0092002c015829f0066031401740498a320122030c107011e01da022c04500c101ae01e83ad011900fe0898de8802702441d6401180161582004c2730112004c01f916500121244011400980d2004c01f80110112008c13980090ac2482c65e8512801301c4004403f8026022413984b500d601c401f80730932008a039c0bb007202e2035c073002209cc035866a80e709cc25980130112185c2f491e50045004e13980e700d2004c2598eb100d9004e13980d501ce013400986c10201004e02680e504e601a400980110949004e0098043097101b607284b5002600ca02cc1ff014a04bc06d40118112009c02c827301120044011800b07590046139806d00224594139801100da189425985e923ca0132008c273002201b403e912b001212d401f8073016a00b405c407380da01f400484b5007e00e40268499017500260048495008a00e405d401180da0044035406d81ca3934073406b8966185425a40698016013201cc039001701cc005801f81ba042c08680e6801701ac039801f0182003c0348089001635440368cba80d701cc00f80c11aae003c056806880bf03940738e97103e037c07c401f80be035403980c1012e007c022841924160394073806b245e330204bc07301820314061401f80e600dc03980c100be035403891a9012e029c082801f018e034c25a80f52239025e038807300be02e401f84b480bf013405780970182017a07ac0f50b3101e603c810d00d102b6044800a8133185c06e80148083058412790f7008e12d2015c02b008223c49908384810f07040dc40858132039a041c085001f0394073800f1e4202b483e407980f2020a042c0d5018a039a007c085010e01b478c400b821e15d493f800f001603fa061c0890392039a030c061226e12d2048c40503710236048808d1fa601b47ea408d811a021c7eb40859bea02146f740919c22383c0428e1480f3030c03c8090811f01e40478fb8812302446f74007800e1582089ce99038639f200cc07301ba0062088c4b30a26043e25c80f9009645fc2de85b905b213aa03bc0771f79043630b80148217184c00a41079f623ed40428fae80930e1422c804880ff446411140779f6e01fc7d8404980ee0122004c04500e2125405c40038012000a065c0cb000502a605480028147028c00140b38166000a082d2a3000503e68d68002805700ac001405780ae000a076c0ed000500b6016800281eb11cc00140f384ae000a075c2910005039e0a2800281cb43b400140e39296000a06ec84f0005035e5ed800281ab06f400140d399f6000a068ccdd000503368818002818f169c00140c18aae000a04fc555000502262c6800280e7156c00140598e6a000a013c5af0005008e2d5800280332acc01380230006163404484b3097200640a685ab013e43b424f829c803302240138059011212e40ab811f00e6006202ccef100b23bba044c089196e12d40ac80030b1a011429490ed023216ac082849f00bd022600184b1011203040308071013e017a060c02709620302044c0270962013404480c1a1ca00ca003c003013e001a02fc003216e017c25a8061029a46a467d40078006252c25a84b9000e49fa050c49f01131264030c003096a0534876405f80061064876814d016d009e013804d02b2398425a8027800642dc0138157023e000c04f8561093a125c259827d0289013685b8002804f000c013858d0b5616bc25180c4804f000c0a68cfa80331a7c0788018803b19ec215401b8006279c00e8b9506620bec1ff86870036020401386590d0203b45ab80fd04c21ecc3d7885f107a1ca435a86ff00ce1c0c06385550e323f12013c0030036020400e82fb0b1a12e4259837300964444082401b800600745ca868713ce0cc417d858d0b0a006c25c83730a2a13fc8dc80308037000c34080ed01fa030200ac0a10c81000e001804c800f01140664003802a04c403087370006006c987800704ca009a003c7350e66017c098818d01a21c64044800681a30f94392818d0262006c8319109096201dc035803304fa446c013401b82621cd4399818d01a2001c02f82fb17d61a1c1988ef30036)) (q (ReplayFast.packedGroup 5 0x340e0800f0006001c028809d03fa37cc0248032801b000c0718007802e00ea001c007001a00240018071202201e46674007800600240fd800716ce004c00e8cc500a601d40278019006e009200bc0170c3e01c200bc0e3004600c4077802e802700340234009802e00246cb810500e1002600980230011005e00480170026008e00f8010802f013400580bc8013002401a401180ce01f479040098012080c00b8047009a1c2400580290096020c04c845b0a26004465d8d5100460152014c07f0972010c25a40178012080c00b804d005a127c2518499096a039403680ab0079005e00b8217040600a403d805f00d500a606a80170e36196400e8039009a027c24b80e501ce0324188808b0052006402b83d08073035400b801d0072034c8a280fd233201ca01cc08b003200e425484c100c900e622084b100ba016200bc203010e0132004c00901a90046072804d0096016403184b100ce011408840098012162434083f1209e12cc25c85f701ee166400980730dde365c8e0919910ba03f401c906d01ca034c008844708aa01041a782e10aba2ed400b8a94808b32ec028808c801f0114037800e808b039409480450101014e66281fb009e115402d4037803a03e4029810908a613ac0278060801f00dc25a4005800a003a00dc0890109001e003801a811b03745594087800e02ca029c0dd00a50206003932080ff001c0bc407d812a003a031c063001d0146028800e80f70374076407981ba064c00740778b8e003a039c00702c501c6003808080df001c141406b9af2003a032c37b001d01860038dd480bf001c84e40599bba003a02ad15d001d010606e8514807b001c88e40398206003a01ac0dd117d00c606e8c7c805f0374645402b81ba2e2a013c0dd15cd00561a2800e801b038c0fd800d0099003e007804c8023022426584c7019e022a007c007001600540078011013e28c44e28d971709004606e800700b2102c007803d002a002c51a89c5170a16641cd80d703662822007c0070006005400580590816003c04f80391461003e00880dd01d607f428980e7021644440074015800e022406e800b00b2102c0138011005e07f401580eb0dfa14442898db10082039c08580d50b3248bc3218e6b00c2482c0218014805f009c008802f03f6003637e85131b621394003801100160a7c9879321001900be06e800700b2102c0138599140a00bc01e8a35259e1f3c3e880d70efa0152017c007001626fa013c007013e28c4018803501ba0224003809f0df60024005805f08a6126424886f5211e12d42e58019209e009c06c807b005e354465d80e1012500d606e80070006) (q (ReplayFast.packedGroup 2 0x2c341806901ce001c223914514da00845c2400b8012002c015800300120fec03b801508260f640068a5f20222922006c00907f6005420983d9007e2b6a005c3fb22421f3a003c04d0006007c00580110119000e0828002800b1bbc0384003800e0024001801715ba2e140138015000a333c0718070800f) (ReplayFast.packedGroup 1 0xc00280008007000c003801d01f2038c3698e970dea170c00d400383fa000c002c105000e038c002400380060024082800b00d2299a005c0090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34645 : (runProg 6 (evenMask 217) (s34645,get4 s34645 0) p34645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h27 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s34645 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3713,(R Z7799 u104 104),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4799,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z5447 u27 27) u91 91) u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2577 49),Z6799,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z146,(R Z4023 u106 106),Z146,Z146⟩,⟨Z996,Z4953,Z996,Z996⟩,⟨Z1834,(R (R Z5666 u27 27) u91 91),Z1834,Z1834⟩,⟨(R u126 (R u102 Z2780 102) 126),(R (R Z7192 u16 16) u80 80),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨Z305,Z4239,Z305,Z305⟩,⟨Z1158,(R Z5095 u106 106),Z1158,Z1158⟩,⟨Z2197,(R Z6122 u88 88),Z2197,Z2197⟩,⟨(R u60 Z3056 60),(R (R Z7438 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z488,(R (R Z4496 u27 27) u91 91),Z488,Z488⟩,⟨Z1355,(R (R Z5247 u27 27) u91 91),Z1355,Z1355⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6426,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3455,Z7537,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z772 u80 80),Z4827,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5499,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),Z6849,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z177,Z4078,Z177,Z177⟩,⟨Z1019,Z4981,Z1019,Z1019⟩,⟨Z1860,(R Z5768 u106 106),Z1860,Z1860⟩,⟨Z2843,(R (R Z7305 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z340,(R (R Z4324 u27 27) u91 91),Z340,Z340⟩,⟨Z1203,Z5122,Z1203,Z1203⟩,⟨Z2236,Z6198,Z2236,Z2236⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩,⟨⟨Z525,(R Z4650 u106 106),Z525,Z525⟩,⟨Z1451,(R Z5294 u106 106),Z1451,Z1451⟩,⟨(R (R Z2459 u16 16) u64 64),Z6506,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3501,(R Z7633 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z905,Z4864,Z905,Z905⟩,⟨(R u102 Z1751 102),Z5538,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2675 u124 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z194,Z4134,Z194,Z194⟩,⟨(R u93 Z1070 93),Z5015,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2022 103),(R Z5982 u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2871,(R (R Z7401 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z366,Z4382,Z366,Z366⟩,⟨Z1219,Z5183,Z1219,Z1219⟩,⟨Z2253,(R (R Z6294 u16 16) u80 80),Z2253,Z2253⟩,⟨Z3321,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z565,Z4740,Z565,Z565⟩,⟨(R u93 Z1486 93),(R (R Z5352 u27 27) u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),Z6594,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3564,(R Z7667 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z960 u27 27),Z4923,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1818,Z5602,Z1818,Z1818⟩,⟨(R (R Z2758 u38 38) u62 62),Z7082,(R (R Z2758 u38 38) u62 62),(R (R Z2758 u38 38) u62 62)⟩⟩,⟨⟨(R u102 Z277 102),Z4198,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1118,(R Z5066 u106 106),Z1118,Z1118⟩,⟨(R u45 Z2089 45),Z6050,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2966,(R (R Z7420 u16 16) u80 80),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z441 65),Z4454,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1316,Z5218,Z1316,Z1316⟩,⟨(R (R Z2292 u106 106) u124 124),Z6350,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3385,(R Z7509 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z599,Z4770,Z599,Z599⟩,⟨(R u93 Z1527 93),Z5418,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),Z6729,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3635,Z7735,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z694 u16 16),(R Z4806 u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5457 u106 106),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2587 49),(R Z6818 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z160,Z4034,Z160,Z160⟩,⟨Z1000,Z4961,Z1000,Z1000⟩,⟨Z1838,(R (R (R Z5688 u27 27) u91 91) u106 106),Z1838,Z1838⟩,⟨(R u63 Z2802 63),(R (R Z7196 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z322 u39 39),Z4258,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1186,Z5102,Z1186,Z1186⟩,⟨Z2210,Z6142,Z2210,Z2210⟩,⟨(R u60 Z3066 60),(R (R Z7444 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z499,(R Z4525 u106 106),Z499,Z499⟩,⟨Z1359,(R (R Z5253 u27 27) u91 91),Z1359,Z1359⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6446 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3462,(R Z7567 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),Z4834,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5515,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 Z2633 60),(R (R Z6862 u64 64) u104 104),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z182,(R Z4095 u106 106),Z182,Z182⟩,⟨Z1029,(R (R Z4991 u27 27) u91 91),Z1029,Z1029⟩,⟨(R Z1867 u104 104),Z5775,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2850,Z7309,Z2850,Z2850⟩⟩,⟨⟨(R u103 Z344 103),Z4332,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1207,(R (R (R Z5131 u27 27) u91 91) u106 106),Z1207,Z1207⟩,⟨Z2240,(R (R Z6234 u16 16) u80 80),Z2240,Z2240⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z542,(R Z4655 u106 106),Z542,Z542⟩,⟨(R (R Z1462 u91 91) u124 124),Z5314,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R (R Z2482 u104 104) u110 110),(R Z6538 u104 104),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3528,(R Z7638 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z921,Z4904,Z921,Z921⟩,⟨(R Z1786 u39 39),(R Z5566 u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2679 u124 124),Z7039,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4146,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),(R Z5037 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R Z5998 u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7405 u16 16) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z378 u16 16),Z4406,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1226,Z5197,Z1226,Z1226⟩,⟨Z2257,(R (R Z6309 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3335,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z573,Z4747,Z573,Z573⟩,⟨(R u93 Z1491 93),(R (R Z5359 u27 27) u91 91),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2514 113),(R Z6614 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3594,(R (R Z7672 u64 64) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3982,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z983 u91 91),Z4927,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1822,Z5612,Z1822,Z1822⟩,⟨(R u126 (R u102 Z2768 102) 126),Z7088,(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z284,Z4210,Z284,Z284⟩,⟨Z1128,Z5074,Z1128,Z1128⟩,⟨(R u109 Z2128 109),Z6066,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z459,(R (R Z4472 u27 27) u91 91),Z459,Z459⟩,⟨Z1327,Z5225,Z1327,Z1327⟩,⟨(R u45 Z2298 45),Z6366,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3399,Z7515,Z3399,Z3399⟩⟩,⟨⟨Z607,Z4774,Z607,Z607⟩,⟨(R u93 Z1531 93),Z5425,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3644,(R (R Z7747 u64 64) u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4813,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5466 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2591 49),(R Z6831 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z165,Z4052,Z165,Z165⟩,⟨Z1004,Z4968,Z1004,Z1004⟩,⟨Z1846,(R (R Z5698 u27 27) u91 91),Z1846,Z1846⟩,⟨Z2817,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z329,Z4292,Z329,Z329⟩,⟨Z1194,Z5109,Z1194,Z1194⟩,⟨Z2219,Z6162,Z2219,Z2219⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7450 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z508 u106 106),Z4534,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u60 Z1426 60),Z5262,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6462 u88 88) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3467,(R (R Z7577 u64 64) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4843 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5522 u27 27) u91 91),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2648 60),Z6918,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z186,Z4103,Z186,Z186⟩,⟨(R Z1036 u88 88),(R (R Z4997 u27 27) u91 91),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u102 Z1969 102),Z5853,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2859,Z7314,Z2859,Z2859⟩⟩,⟨⟨Z353,Z4350,Z353,Z353⟩,⟨Z1211,(R Z5141 u106 106),Z1211,Z1211⟩,⟨(R u60 Z2245 60),Z6254,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u126 Z3304 126),(R (R Z7471 u16 16) u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z551,Z4680,Z551,Z551⟩,⟨(R u29 Z1470 29),(R (R Z5328 u27 27) u91 91),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2490 49),Z6558,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3538,(R (R Z7644 u88 88) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z930,(R (R Z4909 u27 27) u91 91),Z930,Z930⟩,⟨(R u103 Z1796 103),Z5573,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2694 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z255,(R Z4163 u106 106),Z255,Z255⟩,⟨Z1098,Z5047,Z1098,Z1098⟩,⟨Z2048,Z6018,Z2048,Z2048⟩,⟨(R u113 Z2928 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4426,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1286 93),Z5208,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2261 60),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3352,Z7492,Z3352,Z3352⟩⟩,⟨⟨Z580,Z4755,Z580,Z580⟩,⟨(R (R u93 Z1499 93) u125 125),Z5376,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2518 113),Z6638,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3615,Z7691,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3990,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z988 u91 91),Z4933,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1826,(R Z5634 u106 106),Z1826,Z1826⟩,⟨(R u102 Z2772 102),(R Z7111 u88 88),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u102 Z289 102),Z4216,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1142 u88 88),Z5082,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2152,Z6086,Z2152,Z2152⟩,⟨(R u63 Z3011 63),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z471,(R (R (R Z4487 u27 27) u91 91) u106 106),Z471,Z471⟩,⟨Z1335,Z5231,Z1335,Z1335⟩,⟨(R u109 Z2321 109),Z6390,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3424,Z7525,Z3424,Z3424⟩⟩,⟨⟨(R Z614 u80 80),Z4785,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5432,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2553 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3656,(R Z7753 u64 64),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z747 u16 16),(R Z4819 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1639,(R Z5489 u106 106),Z1639,Z1639⟩,⟨(R u113 Z2605 113),(R Z6840 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z173,Z4068,Z173,Z173⟩,⟨Z1008,Z4974,Z1008,Z1008⟩,⟨Z1853,(R Z5734 u106 106),Z1853,Z1853⟩,⟨(R u103 Z2829 103),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z333 103),Z4316,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1198 u88 88),Z5116,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2224,Z6178,Z2224,Z2224⟩,⟨(R u126 Z3195 126),(R (R Z7455 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z512,(R Z4564 u106 106),Z512,Z512⟩,⟨(R u60 Z1431 60),Z5271,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2446,(R (R Z6490 u64 64) u88 88),Z2446,Z2446⟩,⟨Z3495,Z7612,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,Z4855,Z883,Z883⟩,⟨(R Z1734 u38 38),(R (R Z5528 u27 27) u91 91),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2664,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2664,Z2664⟩⟩,⟨⟨Z190,Z4108,Z190,Z190⟩,⟨(R Z1040 u88 88),Z5006,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),Z5966,(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,⟨(R Z2865 u64 64),(R Z7382 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z359,(R (R Z4373 u27 27) u91 91),Z359,Z359⟩,⟨Z1215,(R Z5150 u106 106),Z1215,Z1215⟩,⟨Z2249,Z6270,Z2249,Z2249⟩,⟨Z3317,(R (R Z7476 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z561 u91 91),Z4736,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1477 29),Z5336,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),Z6574,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3546,(R Z7654 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z934,Z4915,Z934,Z934⟩,⟨(R u103 Z1808 103),(R (R (R Z5591 u27 27) u91 91) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2734,(R (R Z7076 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z268,Z4170,Z268,Z268⟩,⟨Z1113,Z5060,Z1113,Z1113⟩,⟨(R (R Z2053 u38 38) u39 39),Z6034,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R Z2942 u125 125),(R (R (R Z7415 u16 16) u80 80) u104 104),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4445,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1307,Z5212,Z1307,Z1307⟩,⟨Z2277,(R (R Z6330 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3373,(R Z7503 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z591 u16 16),(R Z4761 u106 106),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5399 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2524 49),(R Z6698 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3619,(R (R Z7711 u64 64) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4002 u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z992,Z4946,Z992,Z992⟩,⟨Z1830,(R (R Z5657 u27 27) u91 91),Z1830,Z1830⟩,⟨(R u102 Z2776 102),(R (R Z7188 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u102 Z293 102),Z4230,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1147 u88 88),Z5089,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2159,Z6106,Z2159,Z2159⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z477,(R (R Z4492 u27 27) u91 91),Z477,Z477⟩,⟨Z1348,(R Z5240 u106 106),Z1348,Z1348⟩,⟨(R u45 Z2333 45),Z6410,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3437,Z7532,Z3437,Z3437⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4792 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z5438,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2557 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3691,(R (R Z7775 u64 64) u104 104),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R Z7801 u104 104),(R u1 Z4 1)⟩,⟨Z671,Z4800,Z671,Z671⟩,⟨(R u93 Z1581 93),(R (R Z5448 u27 27) u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),(R Z6806 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z148,(R Z4024 u106 106),Z148,Z148⟩,⟨Z997,Z4955,Z997,Z997⟩,⟨Z1835,(R (R Z5667 u27 27) u91 91),Z1835,Z1835⟩,⟨Z2787,(R (R Z7193 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z308,Z4240,Z308,Z308⟩,⟨Z1167,Z5096,Z1167,Z1167⟩,⟨Z2198,Z6130,Z2198,Z2198⟩,⟨(R u60 Z3060 60),(R (R Z7441 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z491,(R (R Z4498 u27 27) u91 91),Z491,Z491⟩,⟨Z1356,(R (R Z5248 u27 27) u91 91),Z1356,Z1356⟩,⟨(R u45 Z2386 45),Z6434,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3456,Z7546,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z773 u80 80),Z4828,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5509 u27 27) u91 91),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R Z6855 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z178,Z4083,Z178,Z178⟩,⟨Z1023,(R Z4984 u106 106),Z1023,Z1023⟩,⟨Z1864,(R Z5769 u106 106),Z1864,Z1864⟩,⟨Z2844,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u103 Z341 103),Z4326,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1204,Z5123,Z1204,Z1204⟩,⟨Z2237,(R Z6202 u104 104),Z2237,Z2237⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z536 u27 27),(R Z4651 u106 106),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1453,Z5298,Z1453,Z1453⟩,⟨(R (R Z2460 u16 16) u64 64),Z6510,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3505,(R (R Z7635 u88 88) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z906,(R Z4883 u106 106),Z906,Z906⟩,⟨Z1754,(R Z5544 u106 106),Z1754,Z1754⟩,⟨(R Z2676 u124 124),(R Z6947 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4138,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),Z5016,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2023 103),Z5986,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2877,(R (R Z7402 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z369,Z4400,Z369,Z369⟩,⟨Z1220,Z5193,Z1220,Z1220⟩,⟨(R u60 Z2254 60),(R (R Z6298 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3323,(R (R Z7484 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z567,Z4741,Z567,Z567⟩,⟨(R u93 Z1487 93),(R (R Z5353 u27 27) u91 91),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2511 113),(R Z6598 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3570,(R Z7669 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z962 u27 27),Z4924,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1819,Z5603,Z1819,Z1819⟩,⟨(R (R Z2760 u38 38) u62 62),Z7084,(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩⟩,⟨⟨Z281,(R (R Z4206 u27 27) u91 91),Z281,Z281⟩,⟨Z1119,Z5067,Z1119,Z1119⟩,⟨(R u45 Z2090 45),(R Z6054 u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u126 Z2979 126),(R (R Z7421 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4455,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,Z5222,Z1321,Z1321⟩,⟨(R Z2293 u124 124),(R Z6354 u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3388,(R Z7510 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z600,Z4771,Z600,Z600⟩,⟨(R u93 Z1528 93),(R (R Z5419 u27 27) u91 91),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2530 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3639,(R Z7740 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z695 u16 16),Z4807,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R u49 Z2588 49),(R Z6822 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z162,Z4035,Z162,Z162⟩,⟨Z1001,Z4962,Z1001,Z1001⟩,⟨Z1839,(R (R (R Z5689 u27 27) u91 91) u106 106),Z1839,Z1839⟩,⟨(R u63 Z2805 63),(R (R Z7197 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4266 u27 27) u91 91),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1190,(R (R Z5103 u27 27) u91 91),Z1190,Z1190⟩,⟨Z2211,Z6146,Z2211,Z2211⟩,⟨(R u60 Z3067 60),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z502,(R Z4526 u106 106),Z502,Z502⟩,⟨Z1413,(R (R Z5254 u27 27) u91 91),Z1413,Z1413⟩,⟨(R u109 Z2409 109),(R Z6450 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3463,(R Z7571 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4838 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5516,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 Z2645 60),Z6863,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z183,(R Z4096 u106 106),Z183,Z183⟩,⟨Z1030,(R (R Z4992 u27 27) u91 91),Z1030,Z1030⟩,⟨(R Z1869 u104 104),(R Z5838 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2852,Z7310,Z2852,Z2852⟩⟩,⟨⟨(R u103 Z345 103),(R Z4342 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1208,(R (R Z5132 u27 27) u91 91),Z1208,Z1208⟩,⟨Z2241,Z6238,Z2241,Z2241⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7468 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z543,(R Z4657 u106 106),Z543,Z543⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5320 u106 106),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),Z6542,(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,⟨Z3531,(R Z7639 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z922,Z4906,Z922,Z922⟩,⟨(R Z1787 u39 39),(R Z5567 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2680 u124 124),Z7054,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z244 u101 101),Z4151,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u93 Z1088 93),(R Z5038 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z6002,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R u49 Z2895 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4422 u27 27) u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1254,Z5198,Z1254,Z1254⟩,⟨(R u60 Z2258 60),(R (R Z6310 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3337,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z574,Z4751,Z574,Z574⟩,⟨(R u93 Z1493 93),(R Z5366 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),(R Z6618 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3596,(R (R Z7677 u64 64) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3983,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z984 u91 91),(R Z4930 u106 106),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1823,Z5613,Z1823,Z1823⟩,⟨(R u126 Z2769 126),Z7089,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z285,Z4211,Z285,Z285⟩,⟨Z1131,(R (R Z5076 u27 27) u91 91),Z1131,Z1131⟩,⟨(R Z2133 u106 106),(R Z6070 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z465,(R (R Z4474 u27 27) u91 91),Z465,Z465⟩,⟨Z1329,(R Z5228 u106 106),Z1329,Z1329⟩,⟨(R u45 Z2302 45),Z6374,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3412,Z7516,Z3412,Z3412⟩⟩,⟨⟨Z611,(R Z4777 u106 106),Z611,Z611⟩,⟨(R u93 Z1532 93),Z5426,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2550 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3645,Z7748,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z721 u80 80) u110 110),(R (R Z4814 u27 27) u91 91),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5467,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),Z6832,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z166,Z4054,Z166,Z166⟩,⟨Z1005,Z4969,Z1005,Z1005⟩,⟨Z1847,(R Z5710 u106 106),Z1847,Z1847⟩,⟨(R u103 Z2819 103),(R Z7231 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z330 103),Z4294,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1195 u88 88),Z5110,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2220,(R Z6166 u64 64),Z2220,Z2220⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7451 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z509 u106 106),Z4537,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u60 Z1428 60),Z5263,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2421 109),(R Z6466 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3488,Z7582,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4844 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5525 u27 27) u91 91) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2651,(R (R Z6932 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z187,Z4104,Z187,Z187⟩,⟨(R Z1037 u88 88),(R (R Z4998 u27 27) u91 91),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),Z5954,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,⟨(R Z2861 u64 64),Z7316,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z354,Z4353,Z354,Z354⟩,⟨Z1212,Z5142,Z1212,Z1212⟩,⟨Z2246,Z6258,Z2246,Z2246⟩,⟨(R u126 Z3305 126),(R (R Z7472 u16 16) u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z556,Z4733,Z556,Z556⟩,⟨(R u29 Z1473 29),Z5330,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2491 49),Z6562,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3540,(R Z7645 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,⟨Z931,Z4910,Z931,Z931⟩,⟨(R u103 Z1797 103),Z5577,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2708 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z259,(R Z4164 u106 106),Z259,Z259⟩,⟨Z1107,Z5057,Z1107,Z1107⟩,⟨Z2049,Z6022,Z2049,Z2049⟩,⟨(R u113 Z2933 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4429,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1287 93),Z5209,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 Z2262 60),(R (R Z6321 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3353,Z7494,Z3353,Z3353⟩⟩,⟨⟨Z581,(R (R Z4756 u27 27) u91 91),Z581,Z581⟩,⟨Z1500,Z5378,Z1500,Z1500⟩,⟨(R u113 Z2519 113),Z6658,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3616,(R Z7697 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3991,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z989,(R (R Z4940 u27 27) u91 91),Z989,Z989⟩,⟨Z1827,Z5639,Z1827,Z1827⟩,⟨Z2773,(R Z7115 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z290,(R Z4226 u106 106),Z290,Z290⟩,⟨(R Z1143 u88 88),Z5083,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2156,Z6090,Z2156,Z2156⟩,⟨(R u63 Z3016 63),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z472,(R (R (R Z4488 u27 27) u91 91) u106 106),Z472,Z472⟩,⟨Z1336,(R (R Z5235 u27 27) u91 91),Z1336,Z1336⟩,⟨(R u109 Z2324 109),Z6394,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3427,Z7526,Z3427,Z3427⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4787 u27 27) u91 91),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5433,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2554 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3668,Z7756,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z748 u16 16),Z4820,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5490 u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),Z6841,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z174,Z4070,Z174,Z174⟩,⟨Z1009,Z4975,Z1009,Z1009⟩,⟨Z1854,Z5738,Z1854,Z1854⟩,⟨(R u103 Z2832 103),(R (R Z7296 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z334,Z4318,Z334,Z334⟩,⟨(R Z1199 u88 88),Z5117,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2230,Z6182,Z2230,Z2230⟩,⟨(R u126 Z3199 126),(R (R Z7459 u16 16) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z513,Z4567,Z513,Z513⟩,⟨(R u60 Z1432 60),Z5273,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2456 u64 64),Z6494,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3496,Z7614,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z894,(R Z4861 u106 106),Z894,Z894⟩,⟨(R Z1735 u38 38),(R Z5535 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2667,(R (R Z6941 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z191,Z4124,Z191,Z191⟩,⟨(R Z1041 u88 88),Z5007,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R Z5970 u16 16) u80 80),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R Z2866 u64 64),(R (R Z7398 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z360,(R (R Z4374 u27 27) u91 91),Z360,Z360⟩,⟨Z1216,(R Z5172 u106 106),Z1216,Z1216⟩,⟨(R u60 Z2250 60),Z6278,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3318,(R (R Z7477 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z562 u91 91),Z4737,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5342,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2507 113),Z6578,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3547,(R (R Z7660 u88 88) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,Z4916,Z936,Z936⟩,⟨(R u103 Z1809 103),(R (R Z5593 u27 27) u91 91),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2747,(R (R Z7078 u16 16) u80 80),Z2747,Z2747⟩⟩,⟨⟨(R Z270 u38 38),Z4176,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1114,(R (R Z5061 u27 27) u91 91),Z1114,Z1114⟩,⟨(R Z2055 u39 39),Z6038,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2946,(R (R Z7416 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),Z4450,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1309,(R Z5215 u106 106),Z1309,Z1309⟩,⟨Z2286,(R (R Z6334 u16 16) u80 80),Z2286,Z2286⟩,⟨Z3375,(R Z7505 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z593,Z4764,Z593,Z593⟩,⟨(R u29 Z1505 29),Z5403,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),(R Z6710 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3620,Z7712,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4004 u27 27) u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z993,Z4947,Z993,Z993⟩,⟨Z1831,(R (R Z5658 u27 27) u91 91),Z1831,Z1831⟩,⟨(R u126 (R u102 Z2777 102) 126),(R (R Z7189 u16 16) u80 80),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z294,Z4232,Z294,Z294⟩,⟨Z1148,(R (R Z5090 u27 27) u91 91),Z1148,Z1148⟩,⟨Z2160,(R (R Z6110 u16 16) u80 80),Z2160,Z2160⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z7435 u16 16) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z478,(R (R Z4493 u27 27) u91 91),Z478,Z478⟩,⟨Z1349,Z5241,Z1349,Z1349⟩,⟨(R u45 Z2336 45),Z6414,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3451,Z7533,Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4793,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5439,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2558 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3707,(R Z7781 u64 64),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R (R Z7802 u64 64) u104 104),(R u1 Z8 1)⟩,⟨(R Z692 u16 16),(R (R Z4801 u27 27) u91 91),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5449 u27 27) u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2579 49),Z6807,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z158,Z4028,Z158,Z158⟩,⟨Z998,(R Z4959 u106 106),Z998,Z998⟩,⟨Z1836,(R (R Z5668 u27 27) u91 91),Z1836,Z1836⟩,⟨(R u63 Z2789 63),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z314,Z4254,Z314,Z314⟩,⟨Z1170,Z5097,Z1170,Z1170⟩,⟨Z2199,Z6134,Z2199,Z2199⟩,⟨(R u60 Z3061 60),(R (R Z7442 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z496,(R (R Z4500 u27 27) u91 91),Z496,Z496⟩,⟨Z1357,(R (R (R Z5251 u27 27) u91 91) u106 106),Z1357,Z1357⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6438,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3458,Z7547,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z774 u80 80),(R Z4831 u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5510,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),(R Z6856 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z179,Z4084,Z179,Z179⟩,⟨Z1024,Z4985,Z1024,Z1024⟩,⟨(R Z1865 u104 104),(R Z5770 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2846,Z7307,Z2846,Z2846⟩⟩,⟨⟨(R u103 Z342 103),Z4330,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1205,(R (R Z5127 u27 27) u91 91),Z1205,Z1205⟩,⟨Z2238,Z6210,Z2238,Z2238⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z538 u27 27),(R Z4652 u106 106),(R Z538 u27 27),(R Z538 u27 27)⟩,⟨Z1456,Z5299,Z1456,Z1456⟩,⟨(R (R Z2461 u16 16) u64 64),Z6518,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3506,(R Z7636 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,(R Z4884 u106 106),Z907,Z907⟩,⟨(R Z1762 u106 106),Z5545,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2677,(R Z6951 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4142 u27 27) u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),Z5017,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z5990,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z372,Z4402,Z372,Z372⟩,⟨Z1221,Z5194,Z1221,Z1221⟩,⟨Z2255,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2255,Z2255⟩,⟨Z3328,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z568,(R Z4744 u106 106),Z568,Z568⟩,⟨(R u93 Z1489 93),(R (R Z5357 u27 27) u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),(R Z6602 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,(R Z7670 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3976,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z968,(R (R Z4925 u27 27) u91 91),Z968,Z968⟩,⟨Z1820,Z5604,Z1820,Z1820⟩,⟨(R u126 Z2762 126),Z7085,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4207 u27 27) u91 91),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1121,Z5068,Z1121,Z1121⟩,⟨(R u109 Z2121 109),Z6058,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 Z2990 126),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4470 u27 27) u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,(R (R Z5223 u27 27) u91 91),Z1322,Z1322⟩,⟨(R (R Z2294 u106 106) u124 124),Z6358,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3393,(R (R Z7511 u64 64) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z605,(R (R Z4772 u27 27) u91 91),Z605,Z605⟩,⟨(R u93 Z1529 93),Z5420,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2531 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3641,(R Z7741 u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z696,Z4808,Z696,Z696⟩,⟨(R Z1627 u16 16),Z5459,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2589 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z163,Z4036,Z163,Z163⟩,⟨Z1002,Z4966,Z1002,Z1002⟩,⟨Z1843,(R (R Z5693 u27 27) u91 91),Z1843,Z1843⟩,⟨(R Z2810 u39 39),(R (R Z7199 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4268 u27 27) u91 91),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1191,Z5104,Z1191,Z1191⟩,⟨Z2212,Z6154,Z2212,Z2212⟩,⟨(R u60 Z3068 60),(R (R Z7446 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z506,(R Z4527 u106 106),Z506,Z506⟩,⟨Z1424,Z5258,Z1424,Z1424⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6454 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3464,(R Z7572 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4839 u27 27) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5517,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z2646 60),(R Z6868 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z184,Z4100,Z184,Z184⟩,⟨Z1031,(R (R (R Z4995 u27 27) u91 91) u106 106),Z1031,Z1031⟩,⟨(R Z1870 u104 104),(R Z5839 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2853,Z7311,Z2853,Z2853⟩⟩,⟨⟨(R u103 Z346 103),(R Z4343 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1209,(R (R Z5133 u27 27) u91 91),Z1209,Z1209⟩,⟨Z2242,Z6242,Z2242,Z2242⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7469 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z545,(R Z4659 u106 106),Z545,Z545⟩,⟨(R (R Z1464 u91 91) u124 124),Z5321,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6546,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3534,(R (R Z7642 u64 64) u88 88),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,Z4907,Z926,Z926⟩,⟨(R Z1788 u39 39),(R Z5568 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2682 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z247,Z4152,Z247,Z247⟩,⟨Z1091,Z5042,Z1091,Z1091⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6006,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u113 Z2921 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z380,(R (R Z4424 u27 27) u91 91),Z380,Z380⟩,⟨(R u29 Z1260 29),(R Z5201 u106 106),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u60 Z2259 60),(R (R Z6313 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3339,(R Z7489 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z575,Z4753,Z575,Z575⟩,⟨(R u93 Z1494 93),Z5368,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2516 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3613,(R (R Z7684 u64 64) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3984,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,Z4931,Z985,Z985⟩,⟨Z1824,(R Z5632 u106 106),Z1824,Z1824⟩,⟨(R u102 Z2770 102),Z7092,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u102 Z286 102),Z4213,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1140,Z5077,Z1140,Z1140⟩,⟨Z2150,Z6074,Z2150,Z2150⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z466,(R (R Z4476 u27 27) u91 91),Z466,Z466⟩,⟨Z1330,Z5229,Z1330,Z1330⟩,⟨(R (R u45 Z2312 45) u61 61),Z6378,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3417,Z7522,Z3417,Z3417⟩⟩,⟨⟨(R Z612 u80 80),Z4780,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5427,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2551 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3649,Z7749,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z722 u110 110),Z4815,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5469,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),Z6833,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z167,Z4058,Z167,Z167⟩,⟨Z1006,(R Z4972 u106 106),Z1006,Z1006⟩,⟨Z1848,(R Z5732 u106 106),Z1848,Z1848⟩,⟨Z2820,(R Z7265 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z331,Z4298,Z331,Z331⟩,⟨(R Z1196 u88 88),Z5111,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2222,Z6170,Z2222,Z2222⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7453 u16 16) u80 80) u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z510 u106 106),Z4538,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 Z1429 60),Z5264,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6470 u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3489,Z7590,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4845 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R (R Z5526 u27 27) u91 91),Z1712,Z1712⟩,⟨Z2660,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2660,Z2660⟩⟩,⟨⟨Z188,Z4106,Z188,Z188⟩,⟨(R Z1038 u88 88),Z5002,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),Z5958,(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,⟨(R Z2862 u64 64),(R Z7336 u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z356,Z4354,Z356,Z356⟩,⟨Z1213,Z5143,Z1213,Z1213⟩,⟨Z2247,(R Z6262 u104 104),Z2247,Z2247⟩,⟨(R u126 Z3306 126),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z559 u91 91),Z4734,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1474 29),(R Z5333 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2495 49),(R Z6566 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3542,(R Z7646 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z932,Z4911,Z932,Z932⟩,⟨(R u103 Z1798 103),(R (R Z5587 u27 27) u91 91),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2720 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z261,Z4166,Z261,Z261⟩,⟨Z1108,Z5058,Z1108,Z1108⟩,⟨Z2050,(R Z6026 u64 64),Z2050,Z2050⟩,⟨(R u113 Z2934 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4431,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1299 93),(R (R Z5210 u27 27) u91 91),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2273,(R (R Z6322 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3357,Z7495,Z3357,Z3357⟩⟩,⟨⟨Z585,Z4757,Z585,Z585⟩,⟨(R u29 Z1501 29),(R Z5397 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2521 113),Z6690,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3617,Z7699,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3994,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z990,Z4942,Z990,Z990⟩,⟨Z1828,(R (R Z5653 u27 27) u91 91),Z1828,Z1828⟩,⟨(R u126 (R u102 Z2774 102) 126),Z7154,(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4227 u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1144 u88 88),Z5084,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2157,Z6094,Z2157,Z2157⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7431 u16 16) u80 80) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z475,(R (R Z4490 u27 27) u91 91),Z475,Z475⟩,⟨Z1342,Z5236,Z1342,Z1342⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R Z6398 u64 64),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩,⟨Z3433,Z7528,Z3433,Z3433⟩⟩,⟨⟨(R Z617 u80 80),Z4788,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1553,(R Z5436 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2555 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3689,Z7757,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z767,Z4822,Z767,Z767⟩,⟨(R Z1654 u88 88),Z5494,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2613 113),Z6842,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z175,(R (R Z4074 u27 27) u91 91),Z175,Z175⟩,⟨Z1017,(R (R Z4979 u27 27) u91 91),Z1017,Z1017⟩,⟨Z1858,Z5739,Z1858,Z1858⟩,⟨(R Z2835 u127 127),(R (R Z7298 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4321 u27 27) u91 91),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1200,(R Z5120 u106 106),Z1200,Z1200⟩,⟨Z2233,(R Z6186 u88 88),Z2233,Z2233⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨Z516,Z4576,Z516,Z516⟩,⟨(R u60 Z1433 60),(R Z5292 u106 106),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2457 u16 16),Z6498,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3498,(R Z7617 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z901,Z4862,Z901,Z901⟩,⟨Z1736,Z5536,Z1736,Z1736⟩,⟨Z2670,(R (R Z6943 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z192,Z4126,Z192,Z192⟩,⟨(R u29 Z1044 29),Z5008,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2020 103),Z5974,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2867,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z363,Z4378,Z363,Z363⟩,⟨Z1217,(R Z5174 u106 106),Z1217,Z1217⟩,⟨Z2251,Z6282,Z2251,Z2251⟩,⟨Z3319,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z563 u91 91),Z4738,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1484 93),Z5347,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),Z6586,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3555,(R (R Z7661 u88 88) u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z957 u27 27),Z4917,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u103 Z1810 103),(R (R Z5594 u27 27) u91 91),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z2755 u38 38) u62 62),(R (R Z7080 u16 16) u80 80),(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩⟩,⟨⟨Z275,Z4190,Z275,Z275⟩,⟨Z1116,Z5062,Z1116,Z1116⟩,⟨Z2083,(R (R Z6042 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2956,(R (R Z7417 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨(R u1 Z420 1),Z4451,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1310,Z5216,Z1310,Z1310⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6342 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3382,(R Z7506 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z594,Z4768,Z594,Z594⟩,⟨(R u29 Z1506 29),Z5404,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2526 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3632,(R Z7733 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z994,Z4948,Z994,Z994⟩,⟨Z1832,(R (R Z5659 u27 27) u91 91),Z1832,Z1832⟩,⟨(R u126 Z2778 126),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z300,Z4234,Z300,Z300⟩,⟨Z1154,Z5091,Z1154,Z1154⟩,⟨Z2162,Z6114,Z2162,Z2162⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z7436 u16 16) u80 80) u104 104),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z483,(R (R Z4494 u27 27) u91 91),Z483,Z483⟩,⟨Z1353,Z5242,Z1353,Z1353⟩,⟨Z2382,(R Z6418 u104 104),Z2382,Z2382⟩,⟨Z3452,Z7534,Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4794,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z5443 u27 27) u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2575,(R Z6794 u88 88),Z2575,Z2575⟩,⟨Z3708,(R Z7797 u104 104),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R Z7832 u64 64),(R u1 Z12 1)⟩,⟨(R Z693 u16 16),Z4802,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5450 u27 27) u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2586 49),Z6811,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z159,Z4033,Z159,Z159⟩,⟨Z999,Z4960,Z999,Z999⟩,⟨Z1837,(R (R (R Z5687 u27 27) u91 91) u106 106),Z1837,Z1837⟩,⟨(R u63 Z2796 63),(R (R Z7195 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z317,Z4256,Z317,Z317⟩,⟨Z1172,Z5098,Z1172,Z1172⟩,⟨Z2209,(R Z6138 u104 104),Z2209,Z2209⟩,⟨(R u60 Z3062 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z497,Z4516,Z497,Z497⟩,⟨Z1358,(R (R Z5252 u27 27) u91 91),Z1358,Z1358⟩,⟨(R u45 Z2395 45),Z6442,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3460,Z7550,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z776,Z4833,Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5514 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,(R Z6857 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z181,(R Z4094 u106 106),Z181,Z181⟩,⟨Z1025,Z4987,Z1025,Z1025⟩,⟨(R Z1866 u104 104),Z5774,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2847,(R Z7308 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z343,Z4331,Z343,Z343⟩,⟨Z1206,(R (R Z5128 u27 27) u91 91),Z1206,Z1206⟩,⟨Z2239,Z6218,Z2239,Z2239⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7466 u16 16) u80 80) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z539,(R Z4654 u106 106),Z539,Z539⟩,⟨(R (R Z1461 u91 91) u124 124),Z5313,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨Z2467,Z6534,Z2467,Z2467⟩,⟨Z3521,(R Z7637 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z920,(R Z4885 u106 106),Z920,Z920⟩,⟨Z1765,Z5547,Z1765,Z1765⟩,⟨(R Z2678 u124 124),(R Z6959 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4143 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),(R Z5036 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z5994,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7404 u16 16) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z377 u16 16),Z4404,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1224,(R (R Z5196 u27 27) u91 91),Z1224,Z1224⟩,⟨(R u60 Z2256 60),(R (R Z6306 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3333,(R (R Z7486 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z569,Z4745,Z569,Z569⟩,⟨(R u93 Z1490 93),(R (R Z5358 u27 27) u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),(R Z6606 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,(R Z7671 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3980,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z969,Z4926,Z969,Z969⟩,⟨Z1821,(R Z5610 u106 106),Z1821,Z1821⟩,⟨Z2764,Z7086,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4208 u27 27) u91 91),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1127,Z5069,Z1127,Z1127⟩,⟨(R u109 Z2122 109),Z6062,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z455,(R (R Z4471 u27 27) u91 91),Z455,Z455⟩,⟨Z1323,Z5224,Z1323,Z1323⟩,⟨(R u45 Z2297 45),Z6362,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3395,Z7513,Z3395,Z3395⟩⟩,⟨⟨Z606,Z4773,Z606,Z606⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5424 u106 106),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2532 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3642,(R Z7742 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4809,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R Z1628 u64 64),Z5460,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2590 49),Z6830,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z164,Z4050,Z164,Z164⟩,⟨Z1003,(R (R Z4967 u27 27) u91 91),Z1003,Z1003⟩,⟨Z1844,(R (R Z5694 u27 27) u91 91),Z1844,Z1844⟩,⟨(R u103 Z2816 103),(R (R Z7200 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z328,(R Z4286 u106 106),Z328,Z328⟩,⟨Z1193,(R Z5108 u106 106),Z1193,Z1193⟩,⟨Z2217,Z6158,Z2217,Z2217⟩,⟨(R u60 Z3072 60),(R (R Z7447 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z507 u106 106),Z4530,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1425,(R Z5261 u106 106),Z1425,Z1425⟩,⟨(R u109 Z2412 109),(R Z6458 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3465,(R Z7576 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4842 u27 27) u91 91) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5521 u27 27) u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,(R (R Z6886 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z185,Z4102,Z185,Z185⟩,⟨Z1035,(R (R Z4996 u27 27) u91 91),Z1035,Z1035⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z5843 u106 106),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2856,Z7313,Z2856,Z2856⟩⟩,⟨⟨Z347,Z4348,Z347,Z347⟩,⟨Z1210,(R (R Z5134 u27 27) u91 91),Z1210,Z1210⟩,⟨Z2243,(R Z6246 u88 88),Z2243,Z2243⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7470 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z547,(R Z4660 u106 106),Z547,Z547⟩,⟨(R u29 Z1468 29),Z5322,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),Z6554,(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,⟨Z3536,(R Z7643 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z927,Z4908,Z927,Z927⟩,⟨Z1789,Z5572,Z1789,Z1789⟩,⟨(R u49 Z2693 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z249,(R Z4162 u106 106),Z249,Z249⟩,⟨Z1095,Z5043,Z1095,Z1095⟩,⟨Z2047,Z6014,Z2047,Z2047⟩,⟨(R u113 Z2927 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4425,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1278 u27 27),Z5204,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2260,(R (R Z6314 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3351,Z7490,Z3351,Z3351⟩⟩,⟨⟨Z579,Z4754,Z579,Z579⟩,⟨(R u93 Z1496 93),(R Z5375 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2517 113),Z6630,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3614,(R (R Z7687 u64 64) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3988,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z986 u91 91),Z4932,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1825,(R Z5633 u106 106),Z1825,Z1825⟩,⟨(R u126 Z2771 126),Z7100,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u102 Z288 102),Z4215,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1141,(R Z5081 u106 106),Z1141,Z1141⟩,⟨Z2151,Z6078,Z2151,Z2151⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z469,(R (R (R Z4486 u27 27) u91 91) u106 106),Z469,Z469⟩,⟨Z1333,Z5230,Z1333,Z1333⟩,⟨(R u109 Z2318 109),Z6386,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3422,Z7524,Z3422,Z3422⟩⟩,⟨⟨(R Z613 u80 80),Z4784,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5431 u27 27) u91 91),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2552 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3651,Z7750,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z724,Z4816,Z724,Z724⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5488 u106 106),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),Z6839,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z172,Z4062,Z172,Z172⟩,⟨Z1007,Z4973,Z1007,Z1007⟩,⟨Z1852,(R Z5733 u106 106),Z1852,Z1852⟩,⟨(R u103 Z2823 103),(R (R Z7293 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z332,Z4314,Z332,Z332⟩,⟨(R Z1197 u88 88),(R (R Z5115 u27 27) u91 91),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2223,(R (R Z6174 u16 16) u80 80),Z2223,Z2223⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7454 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4563 u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1430,(R Z5270 u106 106),Z1430,Z1430⟩,⟨Z2435,(R Z6478 u88 88),Z2435,Z2435⟩,⟨Z3491,(R Z7605 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4852 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1727,(R (R Z5527 u27 27) u91 91),Z1727,Z1727⟩,⟨Z2661,(R (R Z6935 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z189,Z4107,Z189,Z189⟩,⟨Z1039,(R Z5005 u106 106),Z1039,Z1039⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z5962,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R Z2864 u64 64),(R Z7341 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z357,Z4355,Z357,Z357⟩,⟨Z1214,Z5144,Z1214,Z1214⟩,⟨(R u60 Z2248 60),Z6266,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7475 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z560,Z4735,Z560,Z560⟩,⟨(R u29 Z1475 29),Z5335,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2505 49),(R Z6570 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3545,(R (R Z7652 u88 88) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z933,(R Z4914 u106 106),Z933,Z933⟩,⟨Z1800,(R (R Z5588 u27 27) u91 91),Z1800,Z1800⟩,⟨(R (R Z2731 u101 101) u125 125),(R (R Z7075 u16 16) u80 80),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨Z264,Z4168,Z264,Z264⟩,⟨Z1111,Z5059,Z1111,Z1111⟩,⟨(R (R Z2052 u38 38) u39 39),Z6030,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u113 Z2939 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4442 u106 106),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R Z1304 u91 91),Z5211,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2275,(R (R Z6326 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3359,(R Z7501 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z588 u16 16),Z4758,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5398 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),Z6694,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3618,(R Z7706 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3996,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z991,(R Z4945 u106 106),Z991,Z991⟩,⟨Z1829,(R (R (R Z5656 u27 27) u91 91) u106 106),Z1829,Z1829⟩,⟨(R u126 Z2775 126),(R (R Z7173 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4228 u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1145 u88 88),Z5088,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2158,(R Z6098 u64 64),Z2158,Z2158⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z476,(R (R Z4491 u27 27) u91 91),Z476,Z476⟩,⟨Z1347,Z5237,Z1347,Z1347⟩,⟨(R u45 Z2330 45),(R Z6402 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,(R Z7530 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4789,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),Z5437,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2556 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3690,(R Z7769 u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z771 u80 80),(R (R Z4826 u27 27) u91 91),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1655 u80 80),Z5495,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2614 113),(R Z6848 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z176,(R (R Z4075 u27 27) u91 91),Z176,Z176⟩,⟨Z1018,Z4980,Z1018,Z1018⟩,⟨Z1859,Z5743,Z1859,Z1859⟩,⟨Z2840,(R (R Z7300 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4322 u27 27) u91 91),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1202,Z5121,Z1202,Z1202⟩,⟨Z2235,Z6194,Z2235,Z2235⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z519,(R Z4649 u106 106),Z519,Z519⟩,⟨Z1450,(R Z5293 u106 106),Z1450,Z1450⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6502 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3500,(R Z7622 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z904,Z4863,Z904,Z904⟩,⟨(R u102 Z1750 102),Z5537,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2673,(R (R Z6944 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z193,Z4130,Z193,Z193⟩,⟨Z1065,(R Z5014 u106 106),Z1065,Z1065⟩,⟨(R u103 Z2021 103),Z5978,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2868,(R (R Z7400 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z365,Z4381,Z365,Z365⟩,⟨Z1218,Z5179,Z1218,Z1218⟩,⟨(R u60 Z2252 60),(R Z6290 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3320,(R (R Z7481 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4739 u27 27) u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1485 93),Z5348,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2509 113),Z6590,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3559,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3884,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z959,Z4922,Z959,Z959⟩,⟨Z1815,(R Z5601 u106 106),Z1815,Z1815⟩,⟨(R Z2757 u38 38),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z276,Z4196,Z276,Z276⟩,⟨Z1117,Z5063,Z1117,Z1117⟩,⟨(R u45 Z2084 45),Z6046,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2962 60),(R (R Z7419 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4453,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,Z5217,Z1315,Z1315⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3384,(R Z7508 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z595,Z4769,Z595,Z595⟩,⟨(R u29 Z1508 29),Z5408,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2528 49),(R Z6719 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3633,Z7734,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z4012,Z141,Z141⟩,⟨Z995,Z4952,Z995,Z995⟩,⟨Z1833,(R (R (R Z5665 u27 27) u91 91) u106 106),Z1833,Z1833⟩,⟨(R u102 Z2779 102),(R (R Z7191 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z302,Z4238,Z302,Z302⟩,⟨Z1155,Z5092,Z1155,Z1155⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨(R u60 Z3054 60),(R (R Z7437 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z486,(R (R Z4495 u27 27) u91 91),Z486,Z486⟩,⟨Z1354,Z5243,Z1354,Z1354⟩,⟨(R u45 Z2383 45),Z6422,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3454,Z7536,Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4795,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5444 u27 27) u91 91),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2576 49),Z6795,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3710,(R Z7798 u104 104),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34645 ok34645)
