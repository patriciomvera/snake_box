import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s24286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 9002857885867424759956) (lf 8265042157312772997160) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131955422757064) (lf 1130494775330652172) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192107241) (lf 891813892429758502) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79791760605864921497911300) (lf 900818892459933748) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8389140541) (lf 9150593962542034059310) (lf 8389140541) (lf 8389140541)) (node (lf 136904298930377) (lf 16845946950) (lf 136904298930377) (lf 136904298930377)) (node (lf 2039929) (lf 127556637229126) (lf 2039929) (lf 2039929))) (node (node (lf 1564823) (lf 136347495546947) (lf 1564823) (lf 1564823)) (node (lf 118210990497927) (lf 1008906378532208694) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 7969876220142187741192) (lf 1990851) (lf 1990851)) (lf 3293449)) (node (node (lf 1548453) (lf 1144014369366392848) (lf 1548453) (lf 1548453)) (node (lf 42336231399437) (lf 1135019264605536332) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803241) (lf 936831195797913622) (lf 136905372803241) (lf 136905372803241)) (lf 3457353))) (node (node (node (lf 1597587) (lf 100066497314832) (lf 1597587) (lf 1597587)) (node (lf 135802102669463) (lf 8265105207707556298792) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 1130537656418992142) (lf 1761367) (lf 1761367)) (node (lf 8389566579) (lf 13154844740) (lf 8389566579) (lf 8389566579))) (node (node (lf 13758472331) (lf 918839882200670272) (lf 13758472331) (lf 13758472331)) (node (lf 8523341871) (lf 9371810779537410097204) (lf 8523341871) (lf 8523341871)) (node (lf 2056415) (lf 16846258284) (lf 2056415) (lf 2056415)) (node (lf 136904835801273) (lf 9003074076237361938520) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12148056197) (lf 1135030262339436640) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745223) (lf 8855337980866691924032) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 8560262102494514708488) (lf 15638241477) (lf 15638241477)) (lf 3375389)) (node (node (lf 11745452175) (lf 1008918473160097808) (lf 11745452175) (lf 11745452175)) (node (lf 130306960629957) (lf 1117010363385823310) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 891820488291565636) (lf 68727060930637) (lf 68727060930637)) (lf 3359063))) (node (node (node (lf 11074183301) (lf 123151745310736) (lf 11074183301) (lf 11074183301)) (node (lf 136902151184567) (lf 7084369475098456277038) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116164807) (lf 1130533258909286422) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980596) (lf 15570763880) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10134659219) (lf 1144019866924638272) (lf 10134659219) (lf 10134659219)) (node (lf 21475369020) (lf 9298122882434240004148) (lf 21475369020) (lf 21475369020)) (node (lf 17114603743) (lf 9076437670186895654920) (lf 17114603743) (lf 17114603743)) (lf 1711436586065690684)) (node (node (lf 1384489) (lf 918826688060915728) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 9150548936441364922432) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798663) (lf 1107966881589805068) (lf 7986798663) (lf 7986798663)) (lf 3457321)) (node (node (lf 1974441) (lf 1135030259721961488) (lf 1974441) (lf 1974441)) (node (lf 100949364644900102929465358) (lf 9150666042126304673878) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676941) (lf 15570468968) (lf 15906676941) (lf 15906676941)) (lf 3473761))) (node (node (node (lf 13355786375) (lf 1008898686447255592) (lf 13355786375) (lf 13355786375)) (node (lf 417835) (lf 7896107279136445759534) (lf 417835) (lf 417835)) (node (lf 66526963769431) (lf 138004548485228) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204444672183) (lf 8707836088069808390212) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14429642899) (lf 1144024264971190339) (lf 14429642899) (lf 14429642899)) (node (lf 125907840344261) (lf 9371810780636921724982) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101272273) (lf 90169080578056) (lf 15101272273) (lf 15101272273)) (lf 1148555360443678942)) (node (node (lf 101716168319113) (lf 1144009971319816208) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 1144024264971239496) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 127552744914956) (lf 66528037642281) (lf 66528037642281)) (lf 3408193)) (node (node (lf 101716973740197) (lf 9297969753449839362088) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192781) (lf 137998642511880) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 130851950936086) (lf 140203773485231) (lf 140203773485231)) (lf 3162479)))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 1499191) (lf 9371846801737359360040) (lf 1499191) (lf 1499191)) (node (lf 712787) (lf 1130517865075179532) (lf 712787) (lf 712787)) (node (lf 16175177961) (lf 12349390886) (lf 16175177961) (lf 16175177961))) (node (node (lf 900812293645844612) (lf 1135006073083625524) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12953559221) (lf 7084369478396991160372) (lf 12953559221) (lf 12953559221)) (node (lf 1117015867454570696) (lf 1130534362850115672) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66528306077785) (lf 8707836094666878156880) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 303139) (lf 138551552344142) (lf 303139) (lf 303139)) (node (lf 963880284776317062) (lf 8855401025763917086774) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315726437) (lf 107761266884616) (lf 7315726437) (lf 7315726437)) (lf 3211535)) (node (node (lf 1941693) (lf 963875879145439248) (lf 1941693) (lf 1941693)) (node (lf 59928551661581) (lf 9150548943038434689100) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063144) (lf 11007066148) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359055))) (node (node (node (lf 2483101701) (lf 107215269134352) (lf 2483101701) (lf 2483101701)) (node (lf 105015642742935) (lf 9371909852132142661672) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003847) (lf 16845832340) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389566517) (lf 1062958376059502662) (lf 8389566517) (lf 8389566517))) (node (node (lf 43433863553039) (lf 107215269249088) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292335) (lf 7896125296833490157620) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967398977738) (lf 1130538762775740532) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9187586568371679461560) (lf 135254426697816) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 30239724216359) (lf 1144037463741677664) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 918839882334961728) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 8707908112678497615880) (lf 15906676901) (lf 15906676901)) (lf 3490077)) (node (node (lf 16040452263) (lf 123151745400848) (lf 16040452263) (lf 16040452263)) (node (lf 8117504253868195217548) (lf 1135030259721961550) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091627) (lf 13154549828) (lf 139104396091627) (lf 139104396091627)) (lf 3490135))) (node (node (node (lf 1006706695) (lf 136347495456784) (lf 1006706695) (lf 1006706695)) (node (lf 136901614280873) (lf 7896026214343152943150) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804116066455) (lf 138001058676774) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827109511223) (lf 16376070260) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14161207443) (lf 109964249645128) (lf 14161207443) (lf 14161207443)) (node (lf 1581241) (lf 9298167918430513791028) (lf 1581241) (lf 1581241)) (node (lf 2089183) (lf 891794099207192584) (lf 2089183) (lf 2089183)) (lf 1139548161054703804)) (node (node (lf 57727112224777) (lf 1116985074618007568) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 9371954901322555981888) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 7969741114352389636108) (lf 16577798375) (lf 16577798375)) (lf 3375413)) (node (node (lf 1466419) (lf 1144046255204073488) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 9372062999808240975958) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574823) (lf 90170020102166) (lf 69826572574823) (lf 69826572574823)) (lf 3162467))) (node (node (node (lf 11208417415) (lf 1134999476013858856) (lf 11208417415) (lf 11208417415)) (node (lf 1548459) (lf 7896125293534955274286) (lf 1548459) (lf 1548459)) (node (lf 8120901719) (lf 1130512371275055172) (lf 8120901719) (lf 8120901719)) (node (lf 140204310421719) (lf 127556503011396) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870385950048390) (lf 112163272900684) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 918844288368394372) (lf 8265042165009354391606) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892581) (lf 8707610875103090622472) (lf 1892581) (lf 1892581)) (lf 9408965512754617893054)) (node (node (lf 15637881001) (lf 1008905279020367888) (lf 15637881001) (lf 15637881001)) (node (lf 8560226109437932765320) (lf 9371909869724328706120) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 8560027918612425900046) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522881)) (node (node (lf 134702322573477) (lf 7896026211044618059816) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750363153) (lf 138001058430984) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080995317913796782) (lf 7969741127546529169444) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 11437512784544503578646) (lf 9150503887250951602216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1089988771729391762) (lf 1130537656284774412) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896691) (lf 8707836071577133973542) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722763) (lf 900819985864613942) (lf 9597722763) (lf 9597722763)) (node (lf 16980091061) (lf 8264961099116549947444) (lf 16980091061) (lf 16980091061)) (node (lf 680011) (lf 16846094424) (lf 680011) (lf 680011)) (node (lf 136905775554793) (lf 127557308317776) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1351843) (lf 1008923977362178134) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 8855446061760190873654) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 8707754990291166740488) (lf 7852630117) (lf 7852630117)) (lf 3490065)) (node (node (lf 1433647) (lf 1144019866924613648) (lf 1433647) (lf 1433647)) (node (lf 12249124496039062568972) (lf 9371954907919625748556) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9150666052578913616040) (lf 107764488765508) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211601))) (node (node (node (lf 4630814725) (lf 112161125400592) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651925158) (lf 9371954888128416448552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 138004279754856) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104933028069) (lf 1044949475108126800) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 95667109314694) (lf 1008913531800387648) (lf 95667109314694) (lf 95667109314694)) (node (lf 17114325167) (lf 9371864822732938641460) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 5534653800828964536328) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 134155988795496) (lf 1024123) (lf 1024123))) (node (node (lf 127005875314855) (lf 1144046255204073539) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 9298077853035035983936) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 130851011411976) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227941)) (node (node (lf 96218744414351) (lf 139646433083408) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 1144046255204073550) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726093) (lf 13288767558) (lf 15906726093) (lf 15906726093)) (lf 3440987))) (node (node (node (lf 2617368583) (lf 139648916504592) (lf 2617368583) (lf 2617368583)) (node (lf 1116998273120780456) (lf 7379562416274619760686) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9076770979996205891734) (lf 1130531060959739942) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975162423) (lf 8560181070686570725444) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12080816274) (lf 1008916280780783688) (lf 12080816274) (lf 12080816274)) (node (lf 680003) (lf 9372080995515052818484) (lf 680003) (lf 680003)) (node (lf 1585320401457315920) (lf 1062930885047582728) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 2089087)) (node (node (lf 12416524455) (lf 900815587817930768) (lf 12416524455) (lf 12416524455)) (node (lf 119311039013061) (lf 9298276011418640646208) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911047) (lf 107761535320076) (lf 16040911047) (lf 16040911047)) (lf 3359031)) (node (node (lf 12148170899) (lf 7084333443002902364200) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434569) (lf 9372026976508780085344) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438324303) (lf 107762206408726) (lf 69826438324303) (lf 69826438324303)) (lf 3342691))) (node (node (node (lf 1122313) (lf 95668451000366) (lf 1122313) (lf 1122313)) (node (lf 2056383) (lf 9298077843139431333934) (lf 2056383) (lf 2056383)) (node (lf 729161) (lf 1130534361507938372) (lf 729161) (lf 729161)) (node (lf 140204310192311) (lf 7969930297422576746566) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 18791202838) (lf 1117004870861127756) (lf 18791202838) (lf 18791202838)) (node (lf 1630279) (lf 9371846809433940754486) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 936849886690279432) (lf 1876131) (lf 1876131)) (lf 3416479)) (node (node (lf 1433771) (lf 900819985864507408) (lf 1433771) (lf 1433771)) (node (lf 1663051) (lf 9150666034429723279432) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 1071957875914293262) (lf 132506789404873) (lf 132506789404873)) (lf 3227973)) (node (node (lf 101716973625493) (lf 864783492666884136) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553310987325458780586000) (lf 1130522262853320712) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 1071957877390688292) (lf 1974385) (lf 1974385)) (lf 3277175)))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 105015777091751) (lf 1008898681950814248) (lf 105015777091751) (lf 105015777091751)) (node (lf 186922882973764) (lf 1130511268139532302) (lf 186922882973764) (lf 186922882973764)) (node (lf 9224480056519836713138) (lf 891820490707484740) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 909820592747806859) (lf 1116992771199623222) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 4362592303) (lf 7896071253637961613364) (lf 4362592303) (lf 4362592303)) (node (lf 1810635) (lf 1130538761970434152) (lf 1810635) (lf 1810635)) (node (lf 136905775325369) (lf 135253889826896) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10773348921001831055364) (lf 1135024764781297750) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 40136939708425) (lf 7527172407557188288576) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 8560226073697495678984) (lf 7852564517) (lf 7852564517)) (lf 3375385)) (node (node (lf 11142328842320922066958) (lf 1117002666804314128) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130305886871693) (lf 9298276018015710412876) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 127555698065512) (lf 16040943819) (lf 16040943819)) (lf 3391829))) (node (node (node (lf 13221568645) (lf 5235040272) (lf 13221568645) (lf 13221568645)) (node (lf 9076653868811560468630) (lf 7527082325669036064814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 2056340) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135043461982863588) (lf 1044953873154637912) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 44531361882121) (lf 1116998268757762112) (lf 44531361882121) (lf 44531361882121)) (node (lf 175926223028284) (lf 1135006070466002996) (lf 175926223028284) (lf 175926223028284)) (node (lf 6376054863) (lf 6051171642093026263048) (lf 6376054863) (lf 6376054863)) (node (lf 2056435) (lf 135255903092846) (lf 2056435) (lf 2056435))) (node (node (lf 8486322024707362447522) (lf 1144052852273938499) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745161) (lf 1116998268757852224) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 675621317361451020) (lf 7047274567) (lf 7047274567)) (lf 3227943)) (node (node (lf 1581231) (lf 1135024762163740688) (lf 1581231) (lf 1581231)) (node (lf 61028197523471) (lf 8855446079352376918102) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 1044953870738718808) (lf 139104396091597) (lf 139104396091597)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 900812295390167080) (lf 4765048839) (lf 4765048839)) (node (lf 499755) (lf 9150449847353957941294) (lf 499755) (lf 499755)) (node (lf 6510288983) (lf 138001864130628) (lf 6510288983) (lf 6510288983)) (node (lf 136905775538391) (lf 8560226106682844512324) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3691175955) (lf 1117002666804314179) (lf 3691175955) (lf 3691175955)) (node (lf 1728707) (lf 7896071254737473241142) (lf 1728707) (lf 1728707)) (node (lf 15101321433) (lf 82472499068936) (lf 15101321433) (lf 15101321433)) (lf 14093884496544902398014)) (node (node (lf 128105521160359) (lf 1008901980485435408) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502109321) (lf 8855355999663247949896) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 8707836057283482812428) (lf 15503777959) (lf 15503777959)) (lf 3391803)) (node (node (lf 1482805) (lf 9297942731852075089960) (lf 1482805) (lf 1482805)) (node (lf 62127843434513) (lf 9298276037806919712880) (lf 62127843434513) (lf 62127843434513)) (node (lf 110621361578709332567834670) (lf 118757322850326) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3309929))) (node (node (node (lf 2751602697) (lf 1135014320159031342) (lf 2751602697) (lf 2751602697)) (node (lf 1126004373065187498) (lf 9150548926545760272430) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8120901705) (lf 16845930564) (lf 8120901705) (lf 8120901705)) (node (lf 9372063017957968232630) (lf 8560262136579375169606) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 2326540) (lf 117653516173379) (lf 2326540) (lf 2326540)) (node (lf 98531217785703672605851654) (lf 8855355989767643299894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 1098979473275912200) (lf 1892515) (lf 1892515)) (lf 3547567)) (node (node (lf 1400973) (lf 1008906378532012048) (lf 1400973) (lf 1400973)) (node (lf 13758980235) (lf 963882476215320652) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899593) (lf 8707836058382994440206) (lf 136904835899593) (lf 136904835899593)) (lf 3260743)) (node (node (lf 134702859460757) (lf 9371810772940340330536) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709085556937) (lf 1130537656016338952) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 118758262374436) (lf 62129722695761) (lf 62129722695761)) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 9002839869819446395028) (lf 8855337967672552390696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131956429430988) (lf 138001058463756) (lf 131956429430988) (lf 131956429430988)) (node (lf 16175194349) (lf 936849888703545382) (lf 16175194349) (lf 16175194349))) (node (node (lf 110512261111941) (lf 918841538447507508) (lf 110512261111941) (lf 110512261111941)) (node (lf 499765) (lf 9298167915131978907694) (lf 499765) (lf 499765)) (node (lf 123159866687688) (lf 16846028880) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528440393833) (lf 129755660517446) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 122058542596238) (lf 136352529055822) (lf 122058542596238) (lf 122058542596238)) (node (lf 127007083520135) (lf 1080963973643878454) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990819) (lf 8560172030501967134728) (lf 1990819) (lf 1990819)) (lf 3326217)) (node (node (lf 1351821) (lf 900825483422728208) (lf 1351821) (lf 1351821)) (node (lf 59928820162629) (lf 1144026463994495052) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789159081) (lf 10067542038) (lf 132506789159081) (lf 132506789159081)) (lf 3391821))) (node (node (node (lf 7158066364012550996100) (lf 100060054863888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617327796375) (lf 8855401018067335692328) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 1130538755930636302) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389599349) (lf 936857586492899398) (lf 8389599349) (lf 8389599349))) (node (node (lf 13758472325) (lf 918841539252813888) (lf 13758472325) (lf 13758472325)) (node (lf 12953575607) (lf 7896107282434980642868) (lf 12953575607) (lf 12953575607)) (node (lf 1728715) (lf 1130537662861443182) (lf 1728715) (lf 1728715)) (node (lf 1121531563521933528) (lf 129756868477016) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15369412773) (lf 1135030259721961539) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964745) (lf 9150485886046581620800) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 8707836055084459556872) (lf 15638241445) (lf 15638241445)) (lf 3391773)) (node (node (lf 16040452267) (lf 1080976068271767568) (lf 16040452267) (lf 16040452267)) (node (lf 121509793800333) (lf 1135024762163740750) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630630988) (lf 936856484565352516) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3408215))) (node (node (node (lf 13221666949) (lf 123158389325840) (lf 13221666949) (lf 13221666949)) (node (lf 136901614297257) (lf 7379517380278345973806) (lf 136901614297257) (lf 136901614297257)) (node (lf 118211661586583) (lf 1130537656955863062) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982748852) (lf 15839199340) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12013707411) (lf 918844280247222339) (lf 12013707411) (lf 12013707411)) (node (lf 12953575609) (lf 9371909858729212428340) (lf 12953575609) (lf 12953575609)) (node (lf 1843423) (lf 78074452492296) (lf 1843423) (lf 1843423)) (lf 14020088513050675347516)) (node (node (lf 22542605918217) (lf 92364211552272) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 9298122889031309770816) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798631) (lf 9933258764) (lf 7986798631) (lf 7986798631)) (lf 3359023)) (node (node (lf 1974465) (lf 1144037459110920208) (lf 1974465) (lf 1974465)) (node (lf 100949364644900102929432590) (lf 9298239994716249522262) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484301) (lf 15838904428) (lf 16980484301) (lf 16980484301)) (lf 3490145))) (node (node (node (lf 10134610055) (lf 1008913530189774888) (lf 10134610055) (lf 10134610055)) (node (lf 11585104751533025017898) (lf 8855337970971087274030) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510288983) (lf 138004682702958) (lf 6510288983) (lf 6510288983)) (node (lf 136905775440087) (lf 8781623064364780814404) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12282159239) (lf 1144024269602144328) (lf 12282159239) (lf 12282159239)) (node (lf 112713432342661) (lf 7527172402059630149686) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714764496) (lf 828753600028393480) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1148555360443678910)) (node (node (lf 128105521160357) (lf 864790088797028368) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 8855401035659521736776) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129453998121) (lf 134149814779916) (lf 62129453998121) (lf 62129453998121)) (lf 3440961)) (node (node (lf 101716973740181) (lf 7379517376979811090472) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395921) (lf 1130485978969063432) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452463) (lf 134150485868566) (lf 140203773452463) (lf 140203773452463)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 65424633159703) (lf 918826688195428392) (lf 65424633159703) (lf 65424633159703)) (node (lf 679955) (lf 972854493581082636) (lf 679955) (lf 679955)) (node (lf 16175145169) (lf 8560226090190170095654) (lf 16175145169) (lf 16175145169))) (node (node (lf 109962438189190) (lf 1144013272338382900) (lf 109962438189190) (lf 109962438189190)) (node (lf 1581245) (lf 7379517383576880857140) (lf 1581245) (lf 1581245)) (node (lf 136354476007624) (lf 1130537661385048152) (lf 136354476007624) (lf 136354476007624)) (node (lf 1693419988264583256) (lf 8781623070961850581072) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 319523) (lf 139646433083459) (lf 319523) (lf 319523)) (node (lf 1035937878814244998) (lf 9150548930943806783542) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852597349) (lf 7674737322161552801800) (lf 7852597349) (lf 7852597349)) (lf 3244303)) (node (node (lf 1941645) (lf 1080969471201902608) (lf 1941645) (lf 1941645)) (node (lf 12249124497688531386436) (lf 9371909871923351961676) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8855486620552901755048) (lf 101166211039270) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408207))) (node (node (node (lf 4630585349) (lf 109962102112272) (lf 4630585349) (lf 4630585349)) (node (lf 135802505322663) (lf 8855446054063609479208) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907527) (lf 138001863835716) (lf 65427317907527) (lf 65427317907527)) (node (lf 139104933028083) (lf 1071965575314260038) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9961448974183116652550) (lf 963875884313002048) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1564855) (lf 8265060178308352278580) (lf 1564855) (lf 1564855)) (node (lf 15101305037) (lf 16846323828) (lf 15101305037) (lf 15101305037)) (node (lf 1121531562716496056) (lf 9003074085033454960744) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 88859811084653856798556166) (lf 1117024657037197347) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 7896125303430559924288) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 127552476479496) (lf 16443547845) (lf 16443547845)) (lf 3522845)) (node (node (lf 12819226767) (lf 131948912164880) (lf 12819226767) (lf 12819226767)) (node (lf 8707800064226900869260) (lf 1144037459110920270) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873101) (lf 936857584076980294) (lf 132507057873101) (lf 132507057873101)) (lf 3539287))) (node (node (node (lf 2617319431) (lf 136352529055760) (lf 2617319431) (lf 2617319431)) (node (lf 864792845495992488) (lf 8264961095818015064110) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9076798002144061571270) (lf 1130511269750145062) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440148023) (lf 16510287990) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 945853788350218387) (lf 963880282359513160) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 565315) (lf 9371954894725486215220) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 936830095480979464) (lf 1843297) (lf 1843297)) (lf 1139548161054572732)) (node (node (lf 1333122667058085896) (lf 1134999473395925008) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 128107668906183) (lf 9150666030031676768320) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 936849886958714892) (lf 15638257863) (lf 15638257863)) (lf 3391797)) (node (node (lf 3691421747) (lf 1135043453861691408) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 9372081014206750490710) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 91269531746326) (lf 69826572574799) (lf 69826572574799)) (lf 3195235))) (node (node (node (lf 13355901063) (lf 1135014319756378152) (lf 13355901063) (lf 13355901063)) (node (lf 2056381) (lf 8265060175009817395246) (lf 2056381) (lf 2056381)) (node (lf 6510288969) (lf 1130522266879852612) (lf 6510288969) (lf 6510288969)) (node (lf 140204310421687) (lf 129755526299716) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5972877321) (lf 1008918477656555596) (lf 5972877321) (lf 5972877321)) (node (lf 8412634141899923931268) (lf 8855337975369133785142) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 91268592222216) (lf 1925349) (lf 1925349)) (lf 3187075)) (node (node (lf 15637749897) (lf 1116991671687872528) (lf 15637749897) (lf 15637749897)) (node (lf 8560262138234951729288) (lf 8855446071655795523656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751456828358694338600) (lf 8560036925811680657422) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3547567)) (node (node (lf 134702322573461) (lf 8264961092519480180776) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843385361) (lf 1130511267736879112) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144046262788374702) (lf 8707610890496253411364) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 11437512780695877238806) (lf 9298077839840896450600) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973368901) (lf 1130538755796418572) (lf 5973368901) (lf 5973368901)) (node (lf 16443662515) (lf 118758396592166) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624254603) (lf 100060793167926) (lf 13624254603) (lf 13624254603)) (node (lf 2072765) (lf 7379562419573154644020) (lf 2072765) (lf 2072765)) (node (lf 1558312547588390986) (lf 1130533264412213352) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 136905775554745) (lf 129756331606096) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1368227) (lf 1080981571400237142) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 9150593966940080570422) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 8781541966586139164680) (lf 7315693637) (lf 7315693637)) (lf 3522833)) (node (node (lf 61026049777679) (lf 918844280247222288) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 9150666036628746534988) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 108864000393286) (lf 7449976939) (lf 7449976939)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 112155286855696) (lf 9463472261) (lf 9463472261)) (node (lf 9076653869361651925142) (lf 9372026945722454507560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 138004548190316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028021) (lf 1071971072872398928) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9346855575561) (lf 1080969474624847936) (lf 9346855575561) (lf 9346855575561)) (node (lf 2089151) (lf 1008905279020580916) (lf 2089151) (lf 2089151)) (node (lf 6510338135) (lf 828739306377019400) (lf 6510338135) (lf 6510338135)) (node (lf 1040507) (lf 135255500439656) (lf 1040507) (lf 1040507))) (node (node (lf 100617059360903) (lf 1144046259834699888) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333810761) (lf 9371864829330008408128) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 134149546344456) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 131403384938639) (lf 1008923970718318608) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806791) (lf 1135043453861691470) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091621) (lf 972891878654148688) (lf 139104396091621) (lf 139104396091621)) (lf 3473755))) (node (node (node (lf 4764852231) (lf 139646432993296) (lf 4764852231) (lf 4764852231)) (node (lf 1116998273120764072) (lf 7527136368864564609070) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 9076798002144061472918) (lf 1130533259983028262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975031351) (lf 8781541999571487998020) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 98966046916740) (lf 1080973869248479267) (lf 98966046916740) (lf 98966046916740)) (node (lf 1614019) (lf 7379562420672666271798) (lf 1614019) (lf 1614019)) (node (lf 193520556818520) (lf 9933225992) (lf 193520556818520) (lf 193520556818520)) (lf 69826975227999)) (node (node (lf 11342766217) (lf 918829986595848208) (lf 11342766217) (lf 11342766217)) (node (lf 128107132035269) (lf 9372062987713613070400) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 9076734909961325903884) (lf 16040911015) (lf 16040911015)) (lf 3424567)) (node (node (lf 16308936883) (lf 7527055300772736909352) (lf 16308936883) (lf 16308936883)) (node (lf 44535523123217) (lf 9298276029010826690656) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438324271) (lf 108861718052886) (lf 69826438324271) (lf 69826438324271)) (lf 3178857))) (node (node (node (lf 1140924423) (lf 1008913530592428078) (lf 1140924423) (lf 1140924423)) (node (lf 1466539) (lf 963865983540903982) (lf 1466539) (lf 1466539)) (node (lf 991321) (lf 1130537660042870852) (lf 991321) (lf 991321)) (node (lf 135805189939383) (lf 8560226107782356140102) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 153937533648904) (lf 1135019269370642508) (lf 153937533648904) (lf 153937533648904)) (node (lf 47834058006599) (lf 918834384776822838) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 1044936277747367944) (lf 1925351) (lf 1925351)) (lf 3449251)) (node (node (lf 1400971) (lf 918834384642424848) (lf 1400971) (lf 1400971)) (node (lf 5302231115) (lf 9372026963314640552008) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 12349194254) (lf 136904835915977) (lf 136904835915977)) (lf 3293509)) (node (node (lf 134702591025317) (lf 8265006128515753967656) (lf 134702591025317) (lf 134702591025317)) (node (lf 101553901283135817486237712) (lf 1130531058946473992) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856946281) (lf 12349374500) (lf 62129856946281) (lf 62129856946281)) (lf 3342711)))) (node (node (node (node (lf 1335435) (lf 131954482479139) (lf 1335435) (lf 1335435)) (node (lf 105015777091735) (lf 1116985074618318888) (lf 105015777091735) (lf 105015777091735)) (node (lf 186924762071122) (lf 1130531059349127182) (lf 186924762071122) (lf 186924762071122)) (node (lf 2007157) (lf 936856486981271620) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 1135007172595253302) (lf 1155085) (lf 1155085)) (node (lf 8523358271) (lf 8265006135112823734324) (lf 8523358271) (lf 8523358271)) (node (lf 2056413) (lf 16846225512) (lf 2056413) (lf 2056413)) (node (lf 136905641238745) (lf 8707908156658962727000) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88255274414891845003001860) (lf 1135024762163740739) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933703852103) (lf 900825483825446976) (lf 48933703852103) (lf 48933703852103)) (node (lf 6778560549) (lf 8707800026287440527368) (lf 6778560549) (lf 6778560549)) (lf 3408153)) (node (node (lf 11142328850567594852366) (lf 1144024264971190288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306155323589) (lf 9372081008709192351820) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 130854232948846) (lf 16040943787) (lf 16040943787)) (lf 3424597))) (node (node (node (lf 10000375941) (lf 13086867472) (lf 10000375941) (lf 10000375941)) (node (lf 106115288719541) (lf 7896017207143898185774) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415303) (lf 138001058545686) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298276040563618513076) (lf 1071975470918910040) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1225023080250851340) (lf 1135012670153392192) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 175926223028284) (lf 8265105214304626065460) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523604055) (lf 6124958618387998687240) (lf 8523604055) (lf 8523604055)) (node (lf 2056427) (lf 135256305746036) (lf 2056427) (lf 2056427))) (node (node (lf 8486285992611741450374) (lf 1144052856904466556) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99135164195684672269221896) (lf 1135012667535769664) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 101165003014156) (lf 7047274535) (lf 7047274535)) (lf 3260711)) (node (node (lf 1974447) (lf 1144031961552699408) (lf 1974447) (lf 1974447)) (node (lf 100949364644900102929465414) (lf 9150593984532266614870) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980517101) (lf 1062968269248233560) (lf 16980517101) (lf 16980517101)) (lf 3375457))) (node (node (node (lf 9597689991) (lf 900812289283219496) (lf 9597689991) (lf 9597689991)) (node (lf 1007677) (lf 9298023799943902789678) (lf 1007677) (lf 1007677)) (node (lf 5973401673) (lf 138001998348358) (lf 5973401673) (lf 5973401673)) (node (lf 136905775538359) (lf 8707800059272789360708) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5838921751) (lf 1117002671837872200) (lf 5838921751) (lf 5838921751)) (node (lf 1613893) (lf 8855301946572114755638) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 828752500516749320) (lf 15101321425) (lf 15101321425)) (lf 14093884496544365527102)) (node (node (lf 12416524453) (lf 1080959575597105168) (lf 12416524453) (lf 12416524453)) (node (lf 128106595131529) (lf 9150503904843137646664) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 9076770938758344933388) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473723)) (node (node (lf 1387141674136125476) (lf 7527082322370501181480) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 53331750395977) (lf 9372081028500401651824) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 8707908120375079010326) (lf 140203907735787) (lf 140203907735787)) (lf 3342697))) (node (node (node (lf 4899086345) (lf 1144009973803499566) (lf 4899086345) (lf 4899086345)) (node (lf 1548349) (lf 9298122879135705120814) (lf 1548349) (lf 1548349)) (node (lf 123709622509769) (lf 1130537660177088582) (lf 123709622509769) (lf 123709622509769)) (node (lf 9150697582724241866934) (lf 8781623065464292442182) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 2326588) (lf 117660831105102) (lf 2326588) (lf 2326588)) (node (lf 98531217821732469624815622) (lf 9298077847537477845046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 12349145096) (lf 1990891) (lf 1990891)) (lf 3383707)) (node (node (lf 1941675) (lf 1080963973643681808) (lf 1941675) (lf 1941675)) (node (lf 1053954476615417994) (lf 1008918473160114252) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835899561) (lf 118756785979406) (lf 136904835899561) (lf 136904835899561)) (lf 3293511)) (node (node (lf 134702322458773) (lf 7527172394363048755240) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178579145) (lf 1130538755527983112) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792662171728) (lf 8707908128071660404772) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3449251))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9002857884217955877012) (lf 9150485872852442087464) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 131956429430984) (lf 1130511268005314572) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175194345) (lf 1062950678270148646) (lf 16175194345) (lf 16175194345))) (node (node (lf 92368171745412) (lf 1008905279020490804) (lf 92368171745412) (lf 92368171745412)) (node (lf 8389107765) (lf 9298276001523035996206) (lf 8389107765) (lf 8389107765)) (node (lf 136354476007638) (lf 1130531064315183192) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528440393817) (lf 135253218738246) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1843393) (lf 138549404860494) (lf 1843393) (lf 1843393)) (node (lf 127008023044231) (lf 1116992771199713334) (lf 127008023044231) (lf 127008023044231)) (node (lf 8929278100447367282850) (lf 8707745983091911983112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301)) (node (node (lf 1941669) (lf 918839882200645648) (lf 1941669) (lf 1941669)) (node (lf 44535388872717) (lf 8265105227498765598796) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835670185) (lf 101166076821540) (lf 136904835670185) (lf 136904835670185)) (lf 3457357))) (node (node (node (lf 1089541) (lf 105564055535632) (lf 1089541) (lf 1089541)) (node (lf 135801968418983) (lf 9150548923247225389096) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 16845488142) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727597867061) (lf 972886383511928902) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112159649513604) (lf 105564055650368) (lf 112159649513604) (lf 112159649513604)) (node (lf 1581247) (lf 9150485879449511854132) (lf 1581247) (lf 1581247)) (node (lf 2056403) (lf 1130538762373087342) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933496) (lf 130856380121176) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8412526037914533249156) (lf 1135030264486920288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259986953) (lf 9298059838636526469184) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 8781623031379431981064) (lf 16443613413) (lf 16443613413)) (lf 3440925)) (node (node (lf 12819226791) (lf 1144026463994478608) (lf 12819226791) (lf 12819226791)) (node (lf 130305886822541) (lf 1144031961552699470) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429734148749317144652) (lf 972885281584382020) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3424599))) (node (node (node (lf 13221798021) (lf 131952334995472) (lf 13221798021) (lf 13221798021)) (node (lf 106115288703145) (lf 7527091332868290822190) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804116164759) (lf 16845553686) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 1108016362565845102) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 918844288233209928) (lf 14161191059) (lf 14161191059)) (node (lf 1581247) (lf 8855446060660679245876) (lf 1581247) (lf 1581247)) (node (lf 17114587351) (lf 101165002981384) (lf 17114587351) (lf 17114587351)) (lf 139104664527037)) (node (node (lf 57727112241189) (lf 1008898681950502928) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311039013063) (lf 9371909865326282195008) (lf 119311039013063) (lf 119311039013063)) (node (lf 6912794663) (lf 7969669056758351577100) (lf 6912794663) (lf 6912794663)) (lf 3408175)) (node (node (lf 16174817449) (lf 1117024657037197328) (lf 16174817449) (lf 16174817449)) (node (lf 100949364644899552838074382) (lf 9372026971011221946454) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167116) (lf 15973122158) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 1080971124227833896) (lf 11208351879) (lf 11208351879)) (node (lf 1564861) (lf 9150485876150976970798) (lf 1564861) (lf 1564861)) (node (lf 66526426882121) (lf 138005085356148) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775440055) (lf 118760409858116) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14429642887) (lf 112155421147171) (lf 14429642887) (lf 14429642887)) (node (lf 125907571875973) (lf 900819986267308086) (lf 125907571875973) (lf 125907571875973)) (node (lf 843877) (lf 7674593206973476683784) (lf 843877) (lf 843877)) (lf 1148555360443547838)) (node (node (lf 128104447385737) (lf 918833285130780688) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 9150548940839411433544) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820872) (lf 82472901722126) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3473729)) (node (node (lf 134702591025331) (lf 7527091329569755938856) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843418129) (lf 1130493675550572552) (lf 62127843418129) (lf 62127843418129)) (node (lf 1144046262788374758) (lf 135249997512726) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 11437260579116744491030) (lf 7896125290236420390952) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16309215443) (lf 1130531059214909452) (lf 16309215443) (lf 16309215443)) (node (lf 1085498367919587536) (lf 114360350015526) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 109962438189188) (lf 864791194952532022) (lf 109962438189188) (lf 109962438189188)) (node (lf 16980123837) (lf 7527091336166825705524) (lf 16980123837) (lf 16980123837)) (node (lf 778323) (lf 1130538760896692312) (lf 778323) (lf 778323)) (node (lf 1693419988264484952) (lf 118761215164496) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 352291) (lf 139651063988302) (lf 352291) (lf 352291)) (node (lf 8486466154191170060422) (lf 9298122883533751631926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 7969885227341442498568) (lf 7047258181) (lf 7047258181)) (lf 3408145)) (node (node (lf 15906152589) (lf 1116998268757737488) (lf 15906152589) (lf 15906152589)) (node (lf 12248998395249496195084) (lf 8855446073854818779212) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9150634525732254580904) (lf 972868788909965350) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457359))) (node (node (node (lf 2483134469) (lf 109955995164688) (lf 2483134469) (lf 2483134469)) (node (lf 135801968320663) (lf 9150593959243499175976) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 118757188919384) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641320629) (lf 13289062470) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745222795) (lf 963875879145463872) (lf 11745222795) (lf 11745222795)) (node (lf 17114325175) (lf 8855355988668131672116) (lf 17114325175) (lf 17114325175)) (node (lf 16980386013) (lf 16846340214) (lf 16980386013) (lf 16980386013)) (node (lf 1121530463204868280) (lf 129757942218856) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 88859811120682653817520134) (lf 1117024662070427760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745221) (lf 8855355995265201438784) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 9003074032256896827400) (lf 16443547813) (lf 16443547813)) (lf 3178789)) (node (node (lf 16040583343) (lf 136347495546896) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898132620) (lf 1117024657037197390) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177963) (lf 972886381096009798) (lf 16175177963) (lf 16175177963)) (lf 3359067))) (node (node (node (lf 4764803079) (lf 138549404860432) (lf 4764803079) (lf 4764803079)) (node (lf 1116998273120780468) (lf 9297978763947629002798) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8191327264458147414166) (lf 1130512369261789222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975260759) (lf 7674737355146901635140) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 98966046916740) (lf 963880277192015939) (lf 98966046916740) (lf 98966046916740)) (node (lf 581699) (lf 9298239976024551850036) (lf 581699) (lf 581699)) (node (lf 53332690018385) (lf 972858892500008968) (lf 53332690018385) (lf 53332690018385)) (lf 1139548160517701820)) (node (node (lf 1333122667058069512) (lf 1144006672784883728) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 119310502125705) (lf 9298239982621621616704) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257831) (lf 12349177868) (lf 15638257831) (lf 15638257831)) (lf 3424565)) (node (node (lf 3557187603) (lf 1144050653250650128) (lf 3557187603) (lf 3557187603)) (node (lf 62127843434573) (lf 9150666047623862812768) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574767) (lf 936849887629803542) (lf 69826572574767) (lf 69826572574767)) (lf 3228003))) (node (node (node (lf 13356032135) (lf 864786796906020910) (lf 13356032135) (lf 13356032135)) (node (lf 1564851) (lf 8855355985369596788782) (lf 1564851) (lf 1564851)) (node (lf 8120967257) (lf 1130531062973005892) (lf 8120967257) (lf 8120967257)) (node (lf 140204310323415) (lf 130855037943876) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 18790662152) (lf 1008918479804039244) (lf 18790662152) (lf 18790662152)) (node (lf 1026930679425286276) (lf 9150485880549023481910) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990885) (lf 882806691161735176) (lf 1990885) (lf 1990885)) (lf 3195139)) (node (node (lf 128105521160329) (lf 1135006070465789968) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 9150593976835685220424) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487591464) (lf 91268994875406) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3178821)) (node (node (lf 103916265447589) (lf 8855256902879259574312) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192721) (lf 1130512367248523272) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788341934) (lf 91270471270436) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3162487)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 11437512784544503480342) (lf 9371864816135868874792) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7852417093) (lf 16845471756) (lf 7852417093) (lf 7852417093)) (node (lf 16577880275) (lf 8707908129171172032550) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 963870381587324982) (lf 11476787339) (lf 11476787339)) (node (lf 1564735) (lf 7527136372163099492404) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 1130534363923857512) (lf 1827037) (lf 1827037)) (node (lf 136905775456473) (lf 130855843250256) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1400995) (lf 1117010363385823299) (lf 1400995) (lf 1400995)) (node (lf 48933166964805) (lf 9298167919530025418806) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 108860778528776) (lf 7315693605) (lf 7315693605)) (lf 3162391)) (node (node (lf 11142112669538808283150) (lf 1008916274136809488) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871749) (lf 9298239989218691383372) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 114361558532176) (lf 16040960235) (lf 16040960235)) (lf 3293521))) (node (node (node (lf 10000343173) (lf 112163272884240) (lf 10000343173) (lf 10000343173)) (node (lf 9076626847213796245654) (lf 9298275998224501112872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 138004682408046) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641205941) (lf 1098992670636671056) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 44531361898509) (lf 1080969471201927232) (lf 44531361898509) (lf 44531361898509)) (node (lf 1581121) (lf 1080962874132250676) (lf 1581121) (lf 1581121)) (node (lf 6510338127) (lf 7674476113383164837896) (lf 6510338127) (lf 6510338127)) (node (lf 2072827) (lf 130857722298476) (lf 2072827) (lf 2072827))) (node (node (lf 127005875364007) (lf 1135043453861691459) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 963875879145553984) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944167) (lf 135249057988616) (lf 7449944167) (lf 7449944167)) (lf 3162407)) (node (node (lf 8781505959233624260750) (lf 1080981565829988368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 1144050653250650190) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057823949) (lf 1044949472692207696) (lf 132507057823949) (lf 132507057823949)) (lf 3490139))) (node (node (node (lf 2617434119) (lf 139651063988240) (lf 2617434119) (lf 2617434119)) (node (lf 516157) (lf 7896071250339426730030) (lf 516157) (lf 516157)) (node (lf 9076798001593970114710) (lf 1130537658029604902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113038991888536552793096246) (lf 108864805060676) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12080816260) (lf 1080973869248479299) (lf 12080816260) (lf 12080816260)) (node (lf 1630403) (lf 7527136373262611120182) (lf 1630403) (lf 1630403)) (node (lf 193520556818512) (lf 8707538817509052563464) (lf 193520556818512) (lf 193520556818512)) (lf 14093884496544902529118)) (node (node (lf 15637749927) (lf 95662746484752) (lf 15637749927) (lf 15637749927)) (node (lf 114912455598217) (lf 9372081002112122585152) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 114358605185036) (lf 16577781959) (lf 16577781959)) (lf 3506487)) (node (node (lf 12282388627) (lf 7895990182247599030312) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 9372063005305799114848) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438291503) (lf 114359276273686) (lf 69826438291503) (lf 69826438291503)) (lf 3211625))) (node (node (node (lf 4899020807) (lf 1080959579020197934) (lf 4899020807) (lf 4899020807)) (node (lf 2056371) (lf 8265105211006091182126) (lf 2056371) (lf 2056371)) (node (lf 66526963769417) (lf 1130538759554515012) (lf 66526963769417) (lf 66526963769417)) (node (lf 9372063017957968363734) (lf 8707800060372300988486) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 18791202824) (lf 1144026463994478659) (lf 18791202824) (lf 18791202824)) (node (lf 98531217821735768226848834) (lf 7896125297933001785398) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990887) (lf 1062950676256882696) (lf 1990887) (lf 1990887)) (lf 3482023)) (node (node (lf 1925291) (lf 100060793061392) (lf 1925291) (lf 1925291)) (node (lf 7181295691) (lf 9298276015816687157320) (lf 7181295691) (lf 7181295691)) (node (lf 132506789388489) (lf 107761669537806) (lf 132506789388489) (lf 132506789388489)) (lf 3162439)) (node (node (lf 134702591025301) (lf 8855301938875533361192) (lf 134702591025301) (lf 134702591025301)) (node (lf 101553901350691461298454544) (lf 1130533257969762312) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856946257) (lf 114360215797796) (lf 62129856946257) (lf 62129856946257)) (lf 3375481)))) (node (node (node (node (lf 1597579) (lf 107214061027344) (lf 1597579) (lf 1597579)) (node (lf 101717107859607) (lf 1134999473396236328) (lf 101717107859607) (lf 101717107859607)) (node (lf 186924762021956) (lf 1130533258372415502) (lf 186924762021956) (lf 186924762021956)) (node (lf 68727597867123) (lf 972885284000301124) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5167521805) (lf 900825483422752832) (lf 5167521805) (lf 5167521805)) (node (lf 4228309039) (lf 8855301945472603127860) (lf 4228309039) (lf 4228309039)) (node (lf 1827027) (lf 1130534364192292972) (lf 1827027) (lf 1827027)) (node (lf 136905641238713) (lf 127557845188696) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10773348927598900822020) (lf 1117015860944044099) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874311) (lf 7896107289032050409536) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 9076734907762302648328) (lf 15906709733) (lf 15906709733)) (lf 3424537)) (node (node (lf 11142328850567594819598) (lf 112155421147152) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912724033677) (lf 1008923970718318670) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 134152767832180) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473749))) (node (node (node (lf 11074117765) (lf 117653516083216) (lf 11074117765) (lf 11074117765)) (node (lf 101717107974313) (lf 8264952088618760306734) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441649815) (lf 1130511268676403222) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135043461982863540) (lf 14497022040) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1225023080250851336) (lf 1135012667535679552) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 175926223028284) (lf 8855401024664405458996) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523604047) (lf 828740405888663560) (lf 8523604047) (lf 8523604047)) (lf 2072701)) (node (node (lf 8486322021408760414342) (lf 783718697226534928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614661) (lf 1144019866924728384) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986864231) (lf 936830095749414924) (lf 7986864231) (lf 7986864231)) (lf 3309863)) (node (node (lf 16174817455) (lf 1080987063388209168) (lf 16174817455) (lf 16174817455)) (node (lf 100948774286038799349235726) (lf 9298167937122211463254) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177933) (lf 14496727128) (lf 16175177933) (lf 16175177933)) (lf 3408225))) (node (node (node (lf 10134560903) (lf 918841537642201128) (lf 10134560903) (lf 10134560903)) (node (lf 516147) (lf 9371810776238875213870) (lf 516147) (lf 516147)) (node (lf 8120901719) (lf 138003206307928) (lf 8120901719) (lf 8120901719)) (node (lf 140204444672231) (lf 114362363281476) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10256777044238822162438) (lf 1135017065582231619) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5167980613) (lf 9150449851752004452406) (lf 5167980613) (lf 5167980613)) (node (lf 15101305049) (lf 7969732104954111623176) (lf 15101305049) (lf 15101305049)) (lf 115457101795695841518534718)) (node (node (lf 11342749833) (lf 1116988373152940048) (lf 11342749833) (lf 11342749833)) (node (lf 128107668971721) (lf 1080973869248528456) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 118756651761676) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 1387172460931489842) (lf 8264952085320225423400) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 62127843418185) (lf 1130480481410842632) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 127553416003606) (lf 140203907735783) (lf 140203907735783)) (lf 3195245))) (node (node (node (lf 40134926016521) (lf 819754099167117364) (lf 40134926016521) (lf 40134926016521)) (node (lf 4362575925) (lf 9371909855430677545006) (lf 4362575925) (lf 4362575925)) (node (lf 136904298930391) (lf 1130538759688732742) (lf 136904298930391) (lf 136904298930391)) (node (lf 9372063017957162926262) (lf 118760544075846) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 19059408908) (lf 123151745400899) (lf 19059408908) (lf 19059408908)) (node (lf 98531217821735768159698950) (lf 9371864823832450269238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925315) (lf 7305793433487435923464) (lf 1925315) (lf 1925315)) (lf 3178761)) (node (node (lf 11476967565) (lf 1116992771199516688) (lf 11476967565) (lf 11476967565)) (node (lf 1679437) (lf 1080976068271784012) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 9076842997451894620174) (lf 128108474212521) (lf 128108474212521)) (lf 3342663)) (node (node (lf 6936804533563976614036) (lf 900812289685913640) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353741) (lf 16845438984) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792662138960) (lf 127554355527716) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3539321))))) (node (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 9002857885867424645268) (lf 9298059825442386935848) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 1130512367516958732) (lf 1728595) (lf 1728595)) (node (lf 16175194321) (lf 1071957877524906022) (lf 16175194321) (lf 16175194321))) (node (node (lf 109960357789828) (lf 1008913530995081268) (lf 109960357789828) (lf 109960357789828)) (node (lf 1024061) (lf 9372080992216517935150) (lf 1024061) (lf 1024061)) (node (lf 136354006221000) (lf 1130533263338471512) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528440295513) (lf 8560262142076933308496) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1835200) (lf 138546787237955) (lf 1835200) (lf 1835200)) (node (lf 1035945575462789314) (lf 8265105215404137693238) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876069) (lf 8781532959386884407304) (lf 1876069) (lf 1876069)) (lf 3326221)) (node (node (lf 1548429) (lf 105558351282192) (lf 1548429) (lf 1548429)) (node (lf 59928820162573) (lf 8855401037858544992332) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063176) (lf 972867689398337572) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539277))) (node (node (node (lf 872488965) (lf 105557613084688) (lf 872488965) (lf 872488965)) (node (lf 135801968418967) (lf 9298122875837170237480) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254295) (lf 137998776827926) (lf 65426915254295) (lf 65426915254295)) (node (lf 8121131061) (lf 1044943977549987910) (lf 8121131061) (lf 8121131061))) (node (node (lf 1171471) (lf 105558351306816) (lf 1171471) (lf 1171471)) (node (lf 17114341567) (lf 918833285265195060) (lf 17114341567) (lf 17114341567)) (node (lf 2056395) (lf 16846274670) (lf 2056395) (lf 2056395)) (node (lf 1121531563521802424) (lf 134154915053656) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1368103) (lf 1144037459110920259) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 9371846814931498893376) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676933) (lf 118756383326216) (lf 15906676933) (lf 15906676933)) (lf 3473693)) (node (node (lf 11745419407) (lf 117653516173328) (lf 11745419407) (lf 11745419407)) (node (lf 8707854109071898132676) (lf 1080987063388209230) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788191944845590604) (lf 1044942875622441028) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3473751))) (node (node (node (lf 1105927) (lf 131954482479120) (lf 1105927) (lf 1105927)) (node (lf 136902151184565) (lf 819750794927980590) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804653068487) (lf 16845668388) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827109511255) (lf 15973417070) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12013723795) (lf 109956397858883) (lf 12013723795) (lf 12013723795)) (node (lf 1581245) (lf 9150593965840568942644) (lf 1581245) (lf 1581245)) (node (lf 1827031) (lf 882786899952435208) (lf 1827031) (lf 1827031)) (lf 1139548161054703836)) (node (node (lf 57727112241161) (lf 1080956277062172688) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 9298167925027583557696) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 82472767504396) (lf 16040927463) (lf 16040927463)) (lf 3457327)) (node (node (lf 131954281660584) (lf 1135039055815114768) (lf 131954281660584) (lf 131954281660584)) (node (lf 1712209) (lf 9298276023513268551766) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 16375775348) (lf 1957999) (lf 1957999)) (lf 3539297))) (node (node (node (lf 13355835527) (lf 1116985074618228776) (lf 13355835527) (lf 13355835527)) (node (lf 1548467) (lf 9371846805035894243374) (lf 1548467) (lf 1548467)) (node (lf 5973401673) (lf 2056376) (lf 5973401673) (lf 5973401673)) (node (lf 136905775308983) (lf 8707908145663846449220) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14429905047) (lf 112155421147203) (lf 14429905047) (lf 14429905047)) (node (lf 1026932878649893058) (lf 7896107283534492270646) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 106994141370981130044981282) (lf 7969741112153366380552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1148555359906676926)) (node (node (lf 12416524425) (lf 963869282075574288) (lf 12416524425) (lf 12416524425)) (node (lf 7969930299079227113608) (lf 9298122893429356281928) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487820840) (lf 6125057700878335901710) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3506497)) (node (node (lf 99517816152213) (lf 819747496393097256) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192777) (lf 1130494775062216712) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017710) (lf 828753601907441700) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 11437512784544503578662) (lf 8265060171711282511912) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134419) (lf 1130533258238197772) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 8560262118987189125158) (lf 7986913395) (lf 7986913395))) (node (node (lf 1006739467) (lf 864791188510081078) (lf 1006739467) (lf 1006739467)) (node (lf 1548469) (lf 7896026217641687826484) (lf 1548469) (lf 1548469)) (node (lf 778315) (lf 14496522328) (lf 778315) (lf 778315)) (node (lf 1693419988130267224) (lf 8707908152260916215888) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 417827) (lf 1008923970718318659) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 9371909859828724056118) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258149) (lf 8560181037701221892104) (lf 7047258149) (lf 7047258149)) (lf 3457297)) (node (node (lf 1062952877562298508) (lf 1135012667535654928) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12249124497688531386380) (lf 9150593979034708475980) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9150666052579047833768) (lf 11141283878) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3178833))) (node (node (node (lf 4630618117) (lf 109964249595920) (lf 4630618117) (lf 4630618117)) (node (lf 7010591510958326464662) (lf 9298167911833444024360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 138003206013016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576181) (lf 972891881070067792) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222791) (lf 1008911876090257472) (lf 11745222791) (lf 11745222791)) (node (lf 1564847) (lf 9150503893848021368884) (lf 1564847) (lf 1564847)) (node (lf 16980353229) (lf 666609719791681544) (lf 16980353229) (lf 16980353229)) (node (lf 2056315) (lf 130857453863016) (lf 2056315) (lf 2056315))) (node (node (lf 88859811120685952352403462) (lf 1135039060579942512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 9150503900445091135552) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 129751499767816) (lf 15369543845) (lf 15369543845)) (lf 3195173)) (node (node (lf 16040452239) (lf 138546787237904) (lf 16040452239) (lf 16040452239)) (node (lf 8707854107422429315212) (lf 1135039055815114830) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484331) (lf 1044943975134068806) (lf 16980484331) (lf 16980484331)) (lf 3391835))) (node (node (node (lf 1543626759) (lf 138551552344080) (lf 1543626759) (lf 1543626759)) (node (lf 1116994424628740264) (lf 9371765740242601426990) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 9076798002144061571222) (lf 1130522264866586662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260727) (lf 7969885260326791331908) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10000416900) (lf 963880284506996808) (lf 10000416900) (lf 10000416900)) (node (lf 614467) (lf 9298276004821570879540) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 1044916486538067976) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 9335178535360133824700)) (node (node (lf 101716168335525) (lf 864786790262095888) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147913) (lf 9372026958916594040896) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 7969876222341210996748) (lf 16577847527) (lf 16577847527)) (lf 3522869)) (node (node (lf 12282405043) (lf 1144052852273938448) (lf 12282405043) (lf 12282405043)) (node (lf 44535523155985) (lf 9298240000213807661152) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856700463) (lf 12349259798) (lf 62129856700463) (lf 62129856700463)) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 918841538044854318) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1564843) (lf 9150503890549486485550) (lf 1564843) (lf 1564843)) (node (lf 794713) (lf 1130533261996294212) (lf 794713) (lf 794713)) (node (lf 140204310323383) (lf 134153572876356) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 153937533648904) (lf 1080976073842098252) (lf 153937533648904) (lf 153937533648904)) (node (lf 1026932878448541828) (lf 9298059833138968330294) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876163) (lf 891813890416492552) (lf 1876163) (lf 1876163)) (lf 3219847)) (node (node (lf 1400875) (lf 864791188308672528) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 9371954905720602493000) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205353373736) (lf 936849887092932622) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3195205)) (node (node (lf 103916265447573) (lf 7527136365566029725736) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553901350691461298487368) (lf 1130517864806744072) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1144045712696983726) (lf 891813892295540772) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 101717107957927) (lf 963862685006020648) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852466245) (lf 1130494775464869902) (lf 7852466245) (lf 7852466245)) (node (lf 16577880243) (lf 127554489745446) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 1008906378532118582) (lf 13624270987) (lf 13624270987)) (node (lf 4362592311) (lf 864790089736650804) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 1130537662458789992) (lf 1810643) (lf 1810643)) (node (lf 136905775456441) (lf 134154378182736) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1466531) (lf 1117010368419266646) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 9371954895824997842998) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 7969930263337716285448) (lf 7852564549) (lf 7852564549)) (lf 3293463)) (node (node (lf 11142328850567594852390) (lf 1080973869248479248) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 112713566560397) (lf 9372026965513663807564) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 118759605043288) (lf 15906726091) (lf 15906726091)) (lf 3375445))) (node (node (node (lf 11074084997) (lf 10939383824) (lf 11074084997) (lf 11074084997)) (node (lf 9076653869361651826838) (lf 9372062974519473537064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 138005085061236) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664461493) (lf 13960151120) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 44531361898505) (lf 1116998271643877440) (lf 44531361898505) (lf 44531361898505)) (node (lf 175926223028284) (lf 1116991671688085556) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523620447) (lf 8707493781512778776584) (lf 8523620447) (lf 8523620447)) (node (lf 2089211) (lf 135255768875116) (lf 2089211) (lf 2089211))) (node (node (lf 6715398561535624495238) (lf 1144050653250650179) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874249) (lf 1080969471202017344) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 828740406157099020) (lf 7986815079) (lf 7986815079)) (lf 3211559)) (node (node (lf 1433769) (lf 1117010363385823248) (lf 1433769) (lf 1433769)) (node (lf 61028331806735) (lf 1144052852273938510) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177957) (lf 13959856208) (lf 16175177957) (lf 16175177957)) (lf 3539291))) (node (node (node (lf 4764917767) (lf 864783498371137576) (lf 4764917767) (lf 4764917767)) (node (lf 499763) (lf 8855301942174068244526) (lf 499763) (lf 499763)) (node (lf 1777753) (lf 16845684774) (lf 1777753) (lf 1777753)) (node (lf 140204444672243) (lf 7969930296323065118788) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1237015) (lf 1080973874818842696) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 864791189248278582) (lf 1663171) (lf 1663171)) (node (lf 193520556769360) (lf 9076473698983914684424) (lf 193520556769360) (lf 193520556769360)) (lf 14093884496544902529086)) (node (node (lf 101716168335497) (lf 963865983540641808) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906181) (lf 918844280381472840) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 8560262104693537964044) (lf 16577781927) (lf 16577781927)) (lf 3359035)) (node (node (lf 8929043885775664726162) (lf 8264925063722461151272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412305) (lf 9372081019704308629600) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438094895) (lf 8707836062781040951318) (lf 69826438094895) (lf 69826438094895)) (lf 3228009))) (node (node (node (lf 4899020805) (lf 1135002774548742190) (lf 4899020805) (lf 4899020805)) (node (lf 2056363) (lf 8855401021365870575662) (lf 2056363) (lf 2056363)) (node (lf 8120967257) (lf 13154345028) (lf 8120967257) (lf 8120967257)) (node (lf 9372063017957968363702) (lf 114362497499206) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 19059408908) (lf 1144026468625399884) (lf 19059408908) (lf 19059408908)) (node (lf 98530627489893313900199942) (lf 8265060179407863906358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892547) (lf 1071957875511640072) (lf 1892547) (lf 1892547)) (lf 3514795)) (node (node (lf 1400997) (lf 963870381587218448) (lf 1400997) (lf 1400997)) (node (lf 15772262603) (lf 9372062992111659581512) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388457) (lf 9076734911060837531662) (lf 132506789388457) (lf 132506789388457)) (lf 3211591)) (node (node (lf 103915996881045) (lf 9298023796645367906344) (lf 103915996881045) (lf 103915996881045)) (node (lf 101553901350691461164236816) (lf 1130534357481406472) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856913489) (lf 8560262117887677497380) (lf 62129856913489) (lf 62129856913489)) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 98966985670672) (lf 1335443) (lf 1335443)) (node (lf 135802102669479) (lf 1144006672785195048) (lf 135802102669479) (lf 135802102669479)) (node (lf 186924762071108) (lf 1130534357884059662) (lf 186924762071108) (lf 186924762071108)) (node (lf 8121131123) (lf 1044942878038360132) (lf 8121131123) (lf 8121131123))) (node (node (lf 9887797105876965343236) (lf 918839888039215168) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8523341879) (lf 9298023803242437673012) (lf 8523341879) (lf 8523341879)) (node (lf 1827019) (lf 1130537662727225452) (lf 1827019) (lf 1827019)) (node (lf 136905641107641) (lf 8781713147352444665944) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12148088997) (lf 1117015865977405536) (lf 12148088997) (lf 12148088997)) (node (lf 44535120453641) (lf 8265042170506912530496) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443580645) (lf 114358336749576) (lf 16443580645) (lf 16443580645)) (lf 3522841)) (node (node (lf 11745452199) (lf 963882476215304208) (lf 11745452199) (lf 11745452199)) (node (lf 121510062301325) (lf 1080981565829988430) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 1507476) (lf 1941613) (lf 1941613)) (lf 3539285))) (node (node (node (lf 13221601413) (lf 123156241842192) (lf 13221601413) (lf 13221601413)) (node (lf 136901614297269) (lf 9297969756748374245422) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804250415255) (lf 1130522263792844822) (lf 135804250415255) (lf 135804250415255)) (node (lf 1117027414004498612) (lf 1062977067757174888) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1225023080250834952) (lf 1144019869408149568) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 21475369022) (lf 9150548929844295155764) (lf 21475369022) (lf 21475369022)) (node (lf 15101321431) (lf 8559928836122088685576) (lf 15101321431) (lf 15101321431)) (lf 1711436586065756220)) (node (node (lf 8486322024707295297670) (lf 864783491727163408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125765) (lf 8855401031261475225664) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927751) (lf 972858892768444428) (lf 7449927751) (lf 7449927751)) (lf 3326247)) (node (node (lf 1581225) (lf 1117015860944044048) (lf 1581225) (lf 1581225)) (node (lf 100949364581849158054887438) (lf 9371954913417183887446) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484325) (lf 1062977065341255784) (lf 16980484325) (lf 16980484325)) (lf 3440993))) (node (node (node (lf 11208302727) (lf 107213658636328) (lf 11208302727) (lf 11208302727)) (node (lf 516139) (lf 900815588220796974) (lf 516139) (lf 516139)) (node (lf 729175) (lf 138004280049768) (lf 729175) (lf 729175)) (node (lf 140204444672215) (lf 8560262135479863541828) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12282159251) (lf 1135017070347386952) (lf 12282159251) (lf 12282159251)) (node (lf 97926681079912863791333380) (lf 9298023804341949300790) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305041) (lf 8707601867903835865096) (lf 15101305041) (lf 15101305041)) (lf 140204310388927)) (node (node (lf 15637749925) (lf 1135002771930857488) (lf 15637749925) (lf 15637749925)) (node (lf 119311039013001) (lf 1117002666804363336) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642313) (lf 8707908114877520871436) (lf 66528037642313) (lf 66528037642313)) (lf 3375425)) (node (node (lf 1387172460931489828) (lf 9150395800859894513704) (lf 1387172460931489828) (lf 1387172460931489828)) (node (lf 44535388905489) (lf 1130481580922486792) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735727) (lf 129752439291926) (lf 140203907735727) (lf 140203907735727)) (lf 3244397))) (node (node (node (lf 4899282953) (lf 864790095440904244) (lf 4899282953) (lf 4899282953)) (node (lf 532541) (lf 8855446057362144362542) (lf 532541) (lf 532541)) (node (lf 136903762043081) (lf 13288562758) (lf 136903762043081) (lf 136903762043081)) (node (lf 9372058511608756486326) (lf 8707908146763358076998) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1237135) (lf 131954482479182) (lf 1237135) (lf 1237135)) (node (lf 127008023060679) (lf 963870381587415094) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925283) (lf 7674728314962298044424) (lf 1925283) (lf 1925283)) (lf 3211529)) (node (node (lf 15906201765) (lf 1135007169977434128) (lf 15906201765) (lf 15906201765)) (node (lf 59928551710789) (lf 1117004865827618892) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803273) (lf 130851414065166) (lf 136905372803273) (lf 136905372803273)) (lf 3375433)) (node (node (lf 9002857885867424759972) (lf 7896107275837910876200) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132506252353737) (lf 1130481581190922252) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792527921232) (lf 134151425392676) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p24286 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec621282fa8f4b124c3d287fb0f613c4e10e8f129fb7019c7904fcf9f9e1e6278fc5571fb51f6e0368f1e8e071c0c3ed8568888f1f6c3814441888e11027a5c73f09ce1d743e8444985aa01ac224830c900312dc7a547dd90021f72802c03501113e0e2908f82a00700e4043475790221d5c13143b98a7e0ee417c5001806a021a185c2d50a960d3c1854fff82263c4a3f9c6550fe61cfa7fec66704693d060898f409ff7199c2284ff982da022a176c2d305d93fde01a80849feb13ac2f44ff3806602127f8c033010d1ffe1ad8fdc8e2b1ffc38a41ef83de078c13c4fef8b2616927f6c1f501a13cfe0d38f3e9fd70b341058fb11fa21cf639e877a87470e8c1cb84a8888311042544fe9832202c27f3c6570a093f960268fca845705543048588844b089411582789fc70d042c547f38eba1fca3e5c8010f96139a7f0c11302791fb63ff87ec9fbf152c1a08fdd8a421632048c09101613f6e10f813c9fb316542f44fd78c02151c2f44fd588423f3610480e89f070b4c7e6476f9f061dba7e9c10b0a86082c0964fcd80863f327e8c10b0a8a04b27a2c54d1e893f3e40287bd09a13f361ab82ec9f970b342a0842305f53f260b3808a9f8f183c32a4edb800e005c76d4fc5821602a40954fc3800e3f0600980ce9f7f061c0bc82789f7b3c543bb473d8f721cf27ddc49f074d3ee62b58fb79ede1f4a229c6770bc21412228c451093a114a76bc06d1dad3ed61698eda9f6700ec7ca473984161ce27d8c541085a0bea380c7b90e0108de02e8088846b08d413682369f5b147c34e858c8e73042c7d6470b81561ce43f7870a9f5f140c27a81a700ca04ea7d6c53b00aa04b2183c2d5060d3eae0b68fa986c6022a103c0670615080e103826704053c4e0368f129f4f131c2274fa588760c1a321c0c1019918f632184ed0c793e8e1fc84ab07613e8629c856a9c6b38d47184b7b87b20fb41f28b7a9db3066c3598ed88fb71d743ed4119821200b408c4e359c5e1a2471a4f9f9dea09e430b81d68cfb184431f46798cf213d433e413f8aae04fa7cec2d309560bba7cdc4c708953e6610888150ea71fec3a94f978cee19d4116844c9f2b02440524f93822a05cc0114f91802a14127c7c54505f30b3417c4f8d859a016417d4f8b839e09e27c4c043019d3e1e08985530a093e16313862312d91cbe040872f1f07200437f4f818bda1f4a3cac7b90f293dfe7b7878e901f203c40887969efb0f541f689429ef70f5c5ae479b8ff61e6a768c6b11da13de628286b90c2a12a27bbc109005a143c08e4f758a8e16227b9c3d7173d200e14c82b88de3200c37887bd09a51fe6403868b0de71bcc3fc42df85960b7a7b8c72d1edf1ffc3ba4f6d821204627b5c05d010d3da6165850d06520b7a382c7050e613d9e286832d0ad53d9606080ce9ec7132415986e69eb73d6c2694f618d6e131433886e49ebf0a9c35b86570dc93cee14c8f3a9ebb13547adc2bd1eb31f0c3e287668d9b1adc15384c10dca153c14684ad0d9a165406a4f5789823d4a7aac5a11da13d4e35b82a70dcd3d4625786cc9e9f172c74a40d58d6a1b2c36686110a4a1412068c0d100160352046c111006e14b40f981610249022e046800701151bbe02e808a8ddb010c1744005800a1bbc3764f4d8b320dea187c06b061d3d2e26a86db1e933b343dd471d8ff61c72187c2d5089215541874f478a420b9a7a2c113043a056409e4f438a1e04627a0c54d02793cfe089854d02aa04ea79ec1cf04613cee14082bc9e731ffc3e946e98d6e1ba279bc52707420bba3f0c7ff0fc13cd679887d49e6714bc02282ea8ee71ee43b94edd8c163b72798c8010e5d3cbe1a381a58a963ca20cfc1a5033e09e2184c2d506113ca616a830a9daf0b54794478d9dae1e32796c5950bc93cae35b813f0aa6155c3744f298ab20c2a793c55702793c96089813e9e471554790c2d5061d3c3e78784d49e3f0b542ac830e9e3b044c2ac813e9e3712ac1fc83a88e0b1fbc382478990221e223efc7ef0fbd1d3e25583a88df31be43a74f19895a0a4478bc6b50d993c56400876e9e27156409e47a190221e82788c7230f791bd637a878c9e1f3b3c3de47a98f8a1ea2786c6f30f493c2e3b987b90e653c263a687fb0e491b8e35b86e29e0f1dbc40087d49e0b0a6c1508a508fcb1f942fd4f038e9a1fec4034f018a92161a2c8c4e90ced163e2c784e90b213bfe27a84fb0bc93bf627484eb0bc93bee394880a9df3153c33b4ef78bfa1f9640788110fc91fa637a87e88dab1acc25e85cb0da93bbe1418eee9deb045408b82789d971acc2e58eca9de71ad414985c30d9d3bc62b085fc8d7f1ac435f46fb8df61d441084eef8d62189435f4eed8ec21c8e40287228e233b7c15c46f78dee1c423a5c8050e953bae16b82d909513ba622e840908353b9e20484329dcb028c090818e9dc7073c770c171051e09e276fcecf0ec13b760b481c69db714ac17647c98e5a17b63ff87348bd717ac27985ec8ed31be43b446eb8dd61f242734ed99da61b6a76bc7eb102d3b560cd8ed3902e1d1e3f587468e8720443a14ed18bf61b043f38ecf900a200a766c811101d3b2e14d84bd0db63b2615e8ec7901e20443af47298dee1ca2762c0bb0e4620143864ec387aa0b0625a84d4857f0b0412a82be9d8309fc07d4ebf86ee0e9a75ec297057d) (q (ReplayFast.packedGroup 6 0x188c81a4eb98c923ae2872c6f310291ebe3d78818a1c7194c36c50e181b6084286fc6490db14376869838ca1b73bf42a3858aa1b3153409c50d78de6201a86ad0cb01d9434e3c287268f531ea440c50d18aaa40a2867c8070de61a3a866c37b0951432e391871aa19301ac18447fb869e1fea7f1c5211fc5431e2a2812a836701940d950c585661b927dec3d907ca3ef2861c4c10dc943060f880d090231f642b4475780ca20423a4c7570e92077285fc1d902353ef616f8fbd1f1d42b629790ac82c701040b14fcd8a363f3285ec2792177184c0eb50b980d208747f050b78e0240220fdc0410a5a07ec09250b5807e0ba2859c33f05d942c6297804505dd1c0e29c83250052143c3815009804e012480450af818207c40694f13829e3c4a856c04505d91c0e3818080887310e421b84a8a1570e4c25450a9834e0242853c2c9020d42960c983b0842f14d42fb83b3042d428e27084828fc714841a987e2a143010c7da47e3807e1f8a84fc7850f65058e0b18523213b07c4092509b80d6069284cc51b05bd067e2a5819ea12f182c1a9858aa12b0ddc2ce50938a96162a848c1cf04650866350835d0b1d067e1a38206827b060409e84e9024a07840bb819f04f2086409b508f8ab204ea244c42109c2122238ac7150e59085e10b82f89e0f0b7c7838568a11b14b4092508b89d23ca2844c0370111421e7f0813b1dc60492842c52f0249420e1af808aa103182c2c5430b80c20c2a83fc061034941f601b8084a0f7016c7fb50798692021a7f4c1af01613f560d780909f9b00c47ea811a876314ec0a3812a87570eac24c83b09e4b17b47928fd100323f32792c54500b217b47f4812a836706cc2a98f24902306cc4084fb19f623d5a83bc2ab046541d629c87d50fa63c547b78f69079e0be23d8c0570f611e3e01783850f1d40f6269875b0f791e3e1f987910f1e3c547b7903ca0e7155c09d5071884e1952837cf7f05f13d0e2a78f42a0db3bf47ba46018a8e14743008588a04309448108252a0d70184042506987063da282bd05720ca3622833c6051ee9419601a8fc19f820212831c4c309c541861568278a0bf12b4363505d8a1217e42b2505b8aa23c8282cc0351ec9415e0b38df2a0ab12ac1d34f57805e3d5a829c105164541461328238a09f00e429082eaa09b073c0ff504b8a921a5c2c6504982d6022a823c03900c2021a2b7c1d50195054e0a9805f1e4d15b63c9877089cb15bc272856ca08b1f4c2b2504380c20c223fdc0610ff5410633d8675055640fe264810281330de404c503d85be139417c4fb19e0e3ec27a6c093072e3d32803c53905f13fae3ca87d89f6314342b443f59efe0fd27cbc73d1fa13d5e1c28f689eab1ab430886aa9e573cac7c74f439dfe19d2795c77d0e7e04aa793c1a91023154c09d48058ab20c323fdc54b0619114e2a784528fe3155c7cb413d82a204f23f7c6b11ea91fae0898f2a8fc70b4c79347d18066406a3e7c05b20351f1619090068457147411547c380b23faa3dcc2cd1f611dae0848f428d9b1b347ab46c38d621b0a08ec1090239046e084811a825f042c09742fb859a0bea095c10b02551b5e35986d68dbb1acc36e46d98d661b6217bc2cd05ed0bf616682fc8d831ac436046db8d661b6a395c76b0e551c7e3b5871e8e271dac38947af8f8a1eba3aec7c50f851c1e3ae87068ef71ee43bd47178f721c5a3c2c7eb0f091e063f587808e831fac3a0470f8fd61c3a3a6c7fb0e991d6e402875a8eb320143ac4783900a1e0a3d6c8110f591d4640887508f9b1f8c3f847938fde1e4a273c7d109cd1ede3e784e68f6b1f3427344938f6e124a3d9c7b309251eb63d684928f5f1ed4249475b8f5e124a131c75b04c51d663ac8262a077151402c83b505f140e62a883068773014c1dc503780ba3fca7e8c0591fa13f961918fe4840f0b5410341198a2a04627c7c0591f1d3d3616b8f4c9ea31ad47a846ed85a61bb279bc2d31e6d3d1e1698f468c331ae430c46e18d6e1b82372c6b70dc91b9e35b86e68277044c09d4139822604e21bdc2d706f504960888124826f044c09b42e985a60ba2177c2d305dd167635d859c8d971ad436546c98d6a1b22363c6b50d8d0c3616a830c83af045c0eb441185b21042367c6b50d9d40d614386be85d70b4c17542e785a60b9a116c069045911262aa84489e8b01a47a24f3f80ca3cfa7b0c2ad1ec13d8e35b8f629e3b01b478e4f3385a63cca779c4af1de53c9e1ce82ea85eb14e41668fb905e91bbe0b386ee82af055c789412d8a76042c793812ca06707ac13c503180be044c0a981a7027540be2f98564a05b15547944fc78d063f1a815c03906860222814c0611e51409e2a88f28a03b16542e24f3980be407239ac5390e6a3ce47d050259dc2071a811c05d010940860e38ee385523b8a7eac1d901a51dd602f81571e3d1cfe3ae873e8e6b042c16687350eea04b47ea82faa03f0de41d6501d82a6021280dc1670109406602d8086a02f021480ac0090161404e01c8359046d4046074800b0109403e2a785950a093c9e7c0856a845b044c1168f26842f3edc2b44095812a02c209ec113027a04ec10b819e9e3f044c78f4fa58aaa3e923ccc8050f31403677682b68f630b343d8500b821604b2804c0b3010104fe0348113045a04fa803c50b0d123e82789c1131e25) (ReplayFast.packedGroup 6 0x493e32286e8a49b3bac06a47eba01a46920d9c7eb0366479a925c2b32493132488487eb23cd491e137818e9ea316e47a8524584fe4692921ca2f02522a0a877c4bd21dd49068d28b8ea47f28ac8e88a0ea47b1b0477d91c0a477125488a52398d7605d413c5237851e048c31a81fea417482c05e52358c8a4312919c28f04f207f40908f92a44b1d443a18129244948c6143922d01f5485605792149dbf188c2398edea45f40dc081522d9df640d2915c3fb245316f43065227814e40fa912c20f04c206522dbc28f0b6e488e091818ea44301a409d521f813a1e141c747eb827e1fac032903e9feb13a47fa41b383661fac0348102a43b036c078521b8076033a90cc3d90179485e139826903fd485605680228c33074c30c5213852e0af22f1c5e10bc60ac435b9211851e3b8477a81d30a09483e38e80f2a3c719bc8f1520da3ee001c01c8f2106d9482e37b8766a41300fc1b74b01960202a4525520780f202f2902c6031ec5480e0e98278962704a4589520189da13a433d51ff84f23bd40ba8504a3fb469450751fb80f228b28fcd023207d47de1b7836500c23c828fac05f026d47ce811808523e3016c81f51ef84c2065a8f6d0c523123d8a8f5c1e104f147a62e391e789921b828f2c5e30a09478e3358504871f0f3c1c7509582ea42528f0c6612189477e39191d8a3bb0aac13c51db81ae03ca8ecc761057d475e15781b4a3ab0a0415f87611d9e43a28e9c4a3074d47462d086c0a39f0b8429851cd8a0a196c09a8230a39709cc0c751c9901a1da415f51c7831e05c40e351c58c361afa83bc07901e5196e32d86650a0941d60e790769f7b0fac7de478f862641d20a7c3130f1d04f60a7813c90031acc40051a3862e468a10bc31d042d45f629d917c85730a0415c4fb186523ec288dc2a1223546be25991aea05f14d4817519d8a1646728c1c04d230545562579154a2d314848b451c3850603ea87dc28f21f5425e29090968e07052438150a580964292871c29f21c546b614891aca3830a1c07e50a980ca42a284cc031213146360aa918ca18f01648634fe38a963f8a859c04321653e9616a8fa48457153411547b980ae1ee28d0c1eb2341467e295919ea2830a348a0504f86b6413a402c06d1009403e1538f53201e1b928dfc3e109a946f678880faa3770a1c8dcc72301f546de14380faa1c712ec871514389760a6c3239143057d46d626082ad0dc946ce25583fd09c546c625984d28bbf177c7b14f4989a63d2436c51af88b23b9a862c4c92189124e1b98492a35b18cc36451ab850243a28d4c09d1631469e1f280ba8b87170c7a851a5813a03f27f3c65d1fcd40fe159903e87430e541d084a8a34714e428691a308e63e828d1c7d31ede085622f91728427085412e82128bb3164c2ec51a1818642ea1d8c04b07613f367988fcca33f010c177502f8a1240ba83fc35b20fd467629b86830ad5466e23f86aa842f016410b51999e2a463a8cbc0071e51465676d8f28a323146c8c84f2b80b23caa8c8c0312321464e018851b1ed93e4600b8f90a3230b7c7858f6c9e571514795518f8a1a0b7a8b7c33d22dd3c3e78786c0a31b18242a691788fff15243ff518b8c12147484951898a9e17a28c3c035019d4616291860b02be162a3e4c7c91ed9460e18c82f88433182c0b48218a30300cc052472f8a3600c43978f6ca2ff050c040517d8a12051c2b4517b850e1b02847c06d211d0e061c087aca2f314742c551778cbe112a8b5c52700720d548b54fd78b2a3f5a8bac62b0d951c16382809e8e0701343815173809a0bea8b8c5951f0d45be293916aa2db14dc343856aa2d70e6c175516986ae1a842c6516787120cc416f476f85be1dbc04045b58a9a04ea2d5c5ab0b6a14128b2c2d905aa11328b1c4c70cce039c22751618d761664254515f81c20394011515d85a60b5c1d345b38b6616a4282515b8c5e18dc28250df896e437c7a484d2a2b301e405f515789ea13a431f47a78dea1e9a8aac5b9075d437e14f90de8e271c4c3e351539cb2346418c8e72a2a3102422f841a9bd7337c6fd81471bd5453e32f84c50dc9453620487aca297177c8a3514988261eb28a3c2b10dcd451640a86d8a2873b1c36c5141895a3c5a89fc557027144f61468f16a277125c227513980ca04da893d127100d44de06291358c2a1042872c68b21ca1b62899c6610dc944c62e686d6a1bf12dc86f512f8c523c0a896c25d03b90e3e1b9838ea2570dc416d83a6a25318cc36547e5897a1f92893c79b083516b62db85ad0a0943f625d90fca24b0a6c36c50ff897a43fa891c80d21cd448614286290d7d447e3d48432a1eb1f942fd848f21ea1f9a88ec40908ba191c20d880f0db1442e149910aa237173436d511986e21eb288bc1cf0401445624f83aca1af077437cc6f90f3d3b7e34590d70d7d0ae615c8edf0d81444e25183aca2230a4c887c4ad0d9544362b0868c9e070a1478186bea21712b487c51098aa604e2883c7cb0eed441676686daa2071cac3cf51018ed21ff287fc5cb0db543f632386d88bff15842ff50fb823e07fa107c129041d1fbe1f287eea1f316ec78b50f783ea18f23f2c7e50db543d63c1838e84c7072c09482630e8e065a879c555060d43c63c683baa1df175c36d4f039e060772876c6db0f1a0f02875c59f071543a631186bea1cf))) (q (ReplayFast.packedGroup 6 0x98c08347458a3e18ea131c1b90c36049c15281c3217a05bc13189dd13ae28bc4f5828503960a74358874884c7098c9248f630b8e1d149218e088e8b049c9708127162a0a7409481970e8a3b3c81a4b15a5ba28f2525cf0903b9098e0938a4b15922a0c58a8bd7179e0a0c95486b304c5292e0938a4b25c24a548fa913f227204dc03481031ae6131c05492751756335c5ce50bd824e42f430d812725c6277451792dd13d54b8e97192431892362c8d08278a5c7186c0938a4b252a4b8654890350e53202c39491c2a17b44e409b80690206004c25090bca5bf002c0098084949728f452592dd83963c0a131c5cd04c533861438ce1238135be00d800d0149352e6a58cf1016635ba96dc29b21fd47962f091e4a4a7080402081fe96f72dec9298b8ca4af353492b8d72a1330c4484c52d985fe0db28acc70f22b113ee03c8a2a89e713ec279867aa5af3b2436d46e9898a1ba23f2c6530db9038e2e583d90fc9037e07180df0045480e35c9202a5ab0a4489452d380f227aa968c0a7255949b6053926ca59f035c91352cd8c964382965c40f09514b2638e80f0a58f186c8a8526b855649aa475c8eb11da008a88fc4bb0ca6438c22f840901b6447a899c2ad226547760e791dca58b01e451752c381ce48f2960c29b05794afe03c80f4a57b46e440952bb850e1c8407d52b980b6021295bc4c70205124624d84a7074d10ce25c87890f420f042488432a56b15fc35652b3857a3bb677680fa9dab17341508ed522354ac6239841ea55f01e44eb52ad898e039c08152ab8aaa19da954c29d05422c5a953c729103133863958ce0a54b02e465e52a389923baa950c48d0f32106a5a3c547168d4a7e1e780a90175049e0938106a1eb0f9415085cd21e9432e86580f4a4fb3fcc019927ca1db12f48764a19a1fe2862926c6b5218a3d8c264854f24994a76324868a824f06fc093529b81ea432c07c5131853a44c2093c2c9024d05fe14781e102fd049e0dc8126a4c313dc27e85e4824f49844eb8127051e170c50781c314560f9404e80f924c71c9c38792630175498693090651b3d4a662a985e6a5270a3c31b85bf0d914a3e2a68588a51b004409b528b813a03e2942c287234918b62e68e46824f041c15281268c33103432c862d0c31335e32980db19ad049e0938106a4bf0d8404541278372049a927c3171a1548f60e7822ea3e301748f85123850e48f2670c80d0d8505fe0bf8278968f1524374423399c233aa093d0a72246073c1198b47024e4a3493041fd819e07f2431c863236d3b4e2ab80650275049e4eb81271da628c48628f63246708b43ab903e9da70a847698a18a24708cc5a391f5024e492c93089d713d628c450c829d1da51b8e2c48f750a921b8a86ac5490ced2c0614380fb0e56448a500c5c7249d218620884a88467041c0e18b47046628040e78231045e035c07180df01ce497c86a926110c1218e881915090c30a3c0e7923910c621844eb8a21145a11a458091bb06fa204c38d923f14621adc8f182792466048c7c9804301de1214732807b232237e291fc2a121f943560e7822f24be08c4322828f24724a1491b90d52516196c91f8872a5173bd403c8bfca47f24a448882a109764a2a86ac86310c2196a500cb47046628044eb8079149633ec86a92971b9e016c06d8103098e29d286ac0d7201f0a1c86a80fa96030a1c8fe8efb247d28065808b47140249844f541e783ce09e26bfc3eb017928065808b4704664a545004b1183a209e2500c287162228b46bf8cfb1b9e01ec06d80eb1402288423f8e3c962338245888dcf1aff03fc9474b1184163b7a580d293168e041c1199295050e2c0402e9023206e3fdc09091cb0406167c30d92910d852c060e18b11201e2c5c2e68b0100b64a5a580cb011afd4a5e7fb8d9e9aff17ac6bf529582523822807c28f0d6e1324862903f1dea016c0428ff31fee003c09091cb04061494308900ea5272d1c11992631ae6016c0428ff7238a048410151c5850e4714948c80b0e5246da947cd7324c702a450c525f851e017492f80849da7498c76990eea51b0a3c79c925f8242497a945c6d9251346ec409501780b6405a943c12919c54a160e7866104614a0e2e685eb1c8d49e602e80e8968f06fc0834233a4f22d1c1648232a4ff01a4793501180ba016c081492180ba4042119d279168e49fc1528a2f124a248414781b903862a0c5e780792502073c91c928317ae17349428bd3246e196c119823101c6037c7938d31194e3fdc91952858ac2390472385470bcd4a0e14781cf2472249449086b7218a478413c91e317a605dc90b851f0ac23902940d24324ab495467d527fa4f206fc5a3527d8022029293dc3110ad549e615a8106a4ef408c3e7810295ef29ac0948af6a4eb01e450c52738976446a938c0d7207d49be1578ee09dcf117c773526d81ae040a931c5d724c549ae33380e7046519461c386c08c9f193c32890458dd64112934c007026d499e8778a18a4cb44fc78e813700d21142670cce1028a34aa931c0a90339498603c8cfaa39b073c91b8ee30d72473292fc03503f906ce26482b30365490e9218b14a4bb0a0435f525b8b7646b292cd00d01ed44c63249130a39b073c77182a90d7647328e5c28f239607f292bc0b319f549568fa8e08a4a70f3c5d3525187ca2e123c1c783071d) (q (ReplayFast.packedGroup 6 0x10f4839515985360a6414b8a4e97a70b540898bd2a20b34041948d20807f148401f508d8a560bba839c06b061941862ac85049c1705240a18e0a9ffb18d4091853099bb33146808cdd1a411b3e14886ce9e9344143dd4e0f89ae3d6415f4df7818a033a6f4d0b106d1379e14d880097a301945e84d8b80f603ca6c2c3311cad34ee85681830755339e8dd87bc88eb28dc23a8a08807f00fc1764cc5998a397c18c8e7899bb0c5c6864cc5864a0cc47274bd785024b025e9c5590b552f4689c907321212e9e29082ec972312dc7a441d383a2074a4a4c9491602252a0e9c27503a621825c2c28f23fd2dee7388e87064a345a5a4c52705cd09b6136826504092c5e01a82049627018484441ed83da47aa57bc6b7039e4182565ce41159605140a48ce29597336c0a38de695932b2456581450292339a565ccdd028e37a2564cdf71a42050c7074aab8a5618e2540c4cb020d29fe0318065247929ae27a84e90c7128f60948e028e2346ac1408710841f0a741074a3188ee1a3250cd20b057d031e063810293bb189c52547298a5a18ea113c52d0c81031e13c8227018d19f684681250a521b2227dc0331f29054e0048a188177041c164815301761ca40c08185020e13ec0a08127054e4a0489e86c9092a14b433e86e48e53054c27d8141017643147b19233020e02ec27d8141024e4a0430080d11b1636640a28d8482a7054c08346318b7e18c43644153859202ec8f084fb028206e49258127250248740688153198a362c9698129255d1806153828d0dc6147c28e86c8818f031c30b81d68a4b12f4054924084bf04a48f7820e81db149432040bb817603b40938acb24322d22076c0bb17a249cc518812715960a0c076921d17220f948d2809d22b21c9a076c0bb24e6049c5658bd7250203b4394825e81db2f5c0938acb04822e3c58b40bb824e02ec562927313ba03b4093921d15562f4c1f28079017f02fc386819d8e464a2a076c12701762b249398287147a049c0ce89dc8177041c5358a7f24e6487414580ed03720b2415284fb0c0239042b091fb150202ec58992548c032bdc95785cd1c8e18047ba851f0d912bde67d808b06c22dec71b40bb95020a0c05d4a7f94d648740dc8ba714fd29ae93992828fcb051468c45c3853e1f92076c28b0372170c27d812701a203b41648153198a4b4c95785cd0252366c8848d8a82a747d493e8d8b1a76027457b40ed851606e412085c309f601e409380d1198a49f469d812701a2331427d91c3013a1c94535871d0b9a03b407a8d9b01ae117c0a98ffd17092e9e1418b8d234a1c9c387809d253e2e9a0cec2c903394a0e164928081db01e40765281833a13ea93ac1cb149549ce0a084faa43f0afc90f8760a4cf039c7fe526381fe06d2926c659081a112a924c6590cc616b27bcc5551ef1490e322868aa483175c58a501d9dfa407290fcecf2241487614985c2a433477c8e15175852645d28fec29304f144be29485c494970a0c52591c2a1c3192c22e868a812f025c1bd500d85661adc77a900d1e2d42f685d90858032004c05844fb89f6041a83dc62722a140362d7924c9f3311a490e41db8506076c8e14285850e0a1277dc03b0199275e14d89d689f706e427d4ec985364b5a5eac09d17092f4e04e8aaa979f006400580a4979b00640524bab897612f45ce4ba984fa4b023f2c4bb0fc91b0e30d86c2945f191c34547eb84fe1faa515d1c31df644824f5c2871d91275e80691c289f7041c0df89d709f628bc0e18a2b024e2774141828b0b86283c8fe809d07ca498a27dc127037e277427d89eb171f072c89744fb837e13ea58ac373079e0f0205dcbcd171e490404e83e50e421c9c766870f24e602ec9688bba8c5b036c3164a9b87b20eea51eca9b147a2b12563c28d0d952a0e2a58504945b102420c4a19800e02c2404c2ab25591ff631381dc8e8b4b24392462d853e194c7cc90e2833709740cd44fb824e27748e187210e563b3440681b90386275c5158eef145a478451882a1143106760dc819c84c7487c404425f95963bbc5ea419d84c6070c0ce8bcf258a097c8f08f61218a2f4c5de86450ac211a407a871f0ffa1a3212fd2c515062f3c5eb85cd175217ac0548b14833b098c093825f23c23d84862866b0c5a13ec0ce91fb19f647c484244fb89f62f345dc91c308d2432a316cac5158e2aec03c856108d233ec7208fa91c79097e12f81270e8a470c12f907b0e4e1c3c03c85eb0c5a2eac0549218a10b4a5c67d507b97a213ec2f58ba70152175c58acd711b3641ec67b4745958a4a0c565425f824e2c520cec6250ac239243a28e408333067412f81989e13167c1d54cd78e523bba131c263020d0846938821084c70b1c1314ab38c0a3d8a4f9c7230ec2484a142d2851df64742131c2630372041a131c263024e27744f58a2f050a275c14e8ab3256627ca559c26313d6275c14e8a2f024e27740e58285054a470c39087251d9a1d443a681dd0c4a28b45598a31218a453c32290e114412ace14e926684c7098c0834a91853e43fa51ececb1565098e0dc82628e930114842426384c64b1494041db8e4a1d340ed4263824e098c548862925c1098e13181270e9228f43128b150252382492a913f0272153435291fa962b4abc67d8d9f1fee00d400980cc947b049c51e812900f249523a4ce4904c7) (ReplayFast.packedGroup 6 0x188440dc1f318cd1b4e0c28c608c43044435c86bb0a0a0ebc64d86b7008e0b342a083af0fc244a426785f3103624b423f88d6899f06146504003875e14a40018ca10be6326a001c3af0a5a1f8429485070a82011c0018c930aca1f4c7b787b90772310407f8c1c80070ebc29687e10a0e15041668047258a164c0018c6d18e6159430787d50fa61f2c7b7810b0f720ee46258c3d1832069c91040038b260ebc354852d0fc2141c2a08645078e0bc41668047258a1284252800308aa035c32286b70c4211fc23e86a516e6280c5b590b90da6133c62b8c9b0f7e051c90746218d6a24ac5ec8c9b1956188482247e1993617663418caa800714b428386a9075e011c9628c9b0b26150416686b70aca1f4c7b787e10f720ee400186eb0c1e310c610806310be19345b985d914660d7c0c88bf9027621ae0a38c5490bf2d8c8b9835f17f1000e2a085650faa3c54001892b11a6463c240837d08051aa62a08645075e0bc41668047258a12842528c8518d6112c286885f0a5214b46438c8b0be6164c30786830aca1f543e987cb1ede042c49587b9189e1aa485c8c3e90bf143402386bb0d721adc088850510360614643481b8be6164c40d89331226191c3269044875f2d841ae8523030a0ebc432885f193e31bc20b8c8690bf2d841ae852310ca31ec962860b1eea16242a4885f0a664a3c166859324aa31cc6358c4b18ea14440858fe50c1e441a432c6b90d6a18e242fd2c518e2322420b8ca303f630d21d7c3af0c1606145b0835d18f6148c96286bb0d721ad408885730a0a2194619885f25ba4bac435807910b921ae35a85a100f221aa975c84f0b4220d296ec6bb0d6e4b72619d2c50d6a1adc47b893b0b4231bc6438417186607ec64f4865908e01e4432485f8b96217a92fcc7924ab324420b8caa90bf217c03c883a96c3182c1d7840096bb2d742e785d716e52d765b085cd16b931ee962925f17f90ebe253849b030a060c1d7404798f6011c18890ad24a94226350848a9e97129c24d83a9031a0e9a63dc311258a022a5f7c4a7093606140c183ac949f1a0435c86b718d6293c63d8c74949f1a043418c5918fa31ca2d2c5930be61692023c047062242b463c404785aa1aec13b84a70d721284138849b0d6e09d408882cb25ca14341988bef20c23de428285330aa24224023806b00ce01841828be3047206d45ef8be717f62fdc1058193021629245238a4f025e17443268f4aa1134b94198831117fa4b148444befa5ca0ca4196833106224b149748b1317dd4ba6296852909d21434165827104ea081c845804700d601b40308be317ce2fc45fa8bf917be14ec9708bf70b26064c2738bfb255e08bc94144e78216183c10584e70e7e04ba973d2c501114b9664d92e38222148c53352e18d761adc2a886070bc94a0e35c86b70aaa4a0a96ec5e5193941a60159068a0c31aec35c82d520c14b5e35c86b70aae19d2969c041215d4abe35c86b70d3231ea955c6b90d6e4aaa63ec6b90d6a4aba63dc555087619d2394cc730d1231aa34fcc7b0d0631f20f9c6b90d6a07cc34f8728a5a31ae435a822783e6089a962c15b18cd4abe0f98728a55b1ae435b86750cee10841048f96a553191c6564f979f2e3e32541c43f0ce9299e35d86b905aa2a0a531ca670b96298a8b3c0270a12459a94bc38905bd4a0e21d867ea50314242f98566a4e7172c65352559902461663c831917f945fe21e90c8a25314342858c72a18f42b41fc90b0a12f00e417446558846150432a50818a7615aa3a2c74501f541fe2e68800a0130a4425691289c8f46dc721cf1108b135ce15386e48e0f0a3c77092390bd11bfe37f87071a291bf637e8e771caa0c9c73e47079caa0cbc73e46ff8dfe349c18c8e648dff0c541918d088dfb1bf473283131d191bf6178831b24e50d4e1bb83ac813f496434b85490d2a38f492a809f06a633ec83f8e2d0636420471b435386220c8c7168449252d027e34b9255013e33ec0aac35b2091027e34a86971c7a4a5c92a8697013e38b41a08448813f1a5c0aa809f1c1105560aa822c813f495434b8549013e1bfc37e8f310bda3dbc7c783531a9a1f8c71b903b076635cc72380631fa90d4e92a86970a920d4c0a09097250638da1a9d0c7032203fc6b9903b077238dc72383531fae461472181191be5027e04f877d250638dc9549280813f013438380ff1ae64aa471b80b7013e353480481831be54026014917e813f02dc0139009011e050c6f981851c860e1c04f52a98fc6425c6a6814120114a5e0758dce8f4b1e9421a52558d221a5c92a508186c24202941d03b250303fc6b94f8d8a8a3e32840c16b210149ce72e83151ced0476018811ca4bb4974333866116d14976573865f15e1116622c91b0a4ab1a5492a52598d2a1a4434b852124ab38f471084171c91127624e84e287b749544cb83db134549561f483e316b10f9e1f383ed1325492e07c8f1109a13eee2558fbb09c5490614686c89f9f12cc7e791509e131ef43918ecf238245ec04d8f088c5b072c31647f98ff24972919c5fb0fd21f02905c47709ad47fe1468f50a3f70ad454051ef8a960c1a893d1210c52449a2dac0650b6947ae1508b908c630a4c3184bab896e2eaa877c2a121dd1cd602c87349e4b018c792511d89764472520c29f148146ae13f92589e9312dc7a484d2a0e7)))) (q (q (ReplayFast.packedGroup 6 0x17cc2848047029e1f543e98f150bda07cc0488beb075e06460c18bdc81233c542678509008e0244852861e8123133c78a819125a214d42c98509008e4b1430380910216051c02583b12016082428985d88123312c60b83af00ce024460041918a12011c0c883b10c3f312c1d781831801181e2848c550c0e06441d8460798e630841d78067012230422ecc1910a6a164c30d85d9255e497a2ecc61b1e2a14242ae85d90c1e1f2c42d8867068a1a8a2eccc7518460ebc03380911825144e26785090d02144c63e92ab18ea32a4165861f0f95053e2678509008e15943408c7d05aa133c02386bb094e128424d81110a2617643448cad1ef24abc2148c4f22fa053c52745d997f232a48be842918a9144e3408c7d0bb10d7e10a8535099e17cc2848003008e31a45f68c5b06be3c543ea917d0aca3134340842918fa1a7a1afc047075e060c60342158006320401b806106924b9a0f9d2c5094212942ac8fff00da3c4c10f8f291e420d14227414f97e20d14974402f9902000e30386bb0d6e00bc00185470c0a1792001cc79042a00bc63c80031e9607cc0a786d319261adc1af81af0bd50d7e4898c510a26011c60d903b03061ddc6068f15075d053e0f980031e960bc402392c506be2d641b480372572000c0f98f4b06be2df40c183b5029e2ffa1afc1f300063d2c36985f9194107ce1af802f03e6000c7a58047258a1aec35b872919361de43bd81831802051c5ee865518051dee0c18bfe8ef30bc41da8b5706d2419461c435f8be2326c0a7c6b70d7600bc3948c79029e3d5c78a87d506bd1ca60d485178aa617ba1afcc6718f2143429c8047184a19541af414f80a60ed405a814e805f329c0018c791e960ecc01785170e521b4c64985f716fa000c7a58c790766145c39486d3044f0e1411346d38d761ad48974517830a000c7a58c790c1a00be1d986bb0d720444291802f0a0a0854474402f8a460ecc02386bb0d721ad42a686d30b8a1ca46298f8f0eee3c540c18c0f005e0e145ab82df0ae6145c31c8c9e8e530e0c2fa8b7c8da7148c02386bb0d7204442f8821516fa2d5c47485710a091abe1c380b507e5195601b87ce8c43014c1da900683e731e40f986078006320a1d7c02f252d07ce0f9821587060e1410a42278306303a10ac183030a303a0fdcff3181d07ce61c80031e960bc402392c513f607ec0b181f306d107ee61c821500063d2c96286b51426011c4fd81fb0c4628442408a0f12820f5c50541fb98724b140fd8c64842b4b140018f4b0d6a284c35b8a1510ba011c4fd82f10d761ae4250827104ea129408883650a46058c282854d0ae615241188a11089627943118a0d053e4472001c047258a000c11386210a7208540fd824f0d020ebc8d18f670fa62f847b780370a7219521d7c215258a07ec61542158c4214e4113800308ae011c89483af0e5215ac3e98f6f0f6230f4357821517d50ebe0018621044e468c30383ae8cab1ec48118c268c0f105c5fc8655186d0ebe3bc8002844f0ebc64d86070006115c17886b909421adc25282270d021a24343824f17f232a40a387f118a9093e2968864844f14e43038003008e4b141138beb028e312c127818518e231bc81787d31ede3f943d88c75045a30f2113c0030d721ad43698227030a000c3bd87b9882e327a3bdc0030c0e1dec20b886b17f11dee001824f17fa011c20b8ca3205e1f543e98f151ede459c1dc8c1121523082369c6d30ef3105c63246d3a58a07ec61446078c0e02346334607875e181c62f86551861181e3038c3718ca195696281f28c0f181c32a87790da64b140f98c388da7000c02385390f621dec3ec84a505e2128422b80d7089a1a2435c82710d6e09d4117867f0a9e318c81786d28ef300dc9628779204630ea3bcd2c50d5e07cc61346af806e4b1481146558c0e000c32a8417187a30ac9698c588cab000c3448539008e1ec43bc87cd082e31d4625860f04161952303c05f085700dc9628084849f181c489400398ce000c1278cac88531ae435b8557043e19da127cc9118721a641d78047258a1ae435b86a903e2141c2748529049e19d410f8421210610a46368bf3192631440158f8d0eee3c540c182df07123032214cbfd18ae051c956435f91a615a20f9c03703e24b7c0694003875e0bc400185f118ce206c0f98c8512560daa0f9c81b18ce000c2f88541075e011c0f9835f18f210a45f98bf90a1a1a0c2b287d31ede1ee45f092d317c510a60018c79075e326c015804d0a82011c357850d0fc21f543e98f151ede0b7c3dc9173200e0dcc21584290f5a1c64078481b98ce000c6488c7903e615041d78047258a24b440d86210a1a4b4c5198bf90fc21f4c7b789328fc317c402387e10ac924ce2a08932946714342f885410d0615943e98f6f17c224ce8b98421214524b62508645094a0bc422a90a2925700dc635850d0a82011c0468c8b0d0615943e98f6f0f7230bc8578c3e92271aec35b81a92531206e01b835f046d000e00183af193632446538c790fc2061465086b71dfa143402392c51036060c60a8389231e1db478a8f6f0faa1ee47d08c45122624ac93f8c569257051c8118bfc92271aec35c800f006e3e1c469cbfd10bf051c62b481b805e060c60a47e190361f82001c00309d24b146338c390d53010484e4621875e326a001c6a90006) (q (ReplayFast.packedGroup 6 0xc44169831f021e3422266c311021f005c0078086821b0434087875888d70f1c127865108d60eba127c24f0ca20fce1f984cd0d3f138426c84dd19063baa266c4cd07e61a7c1ad84df1d191a7e266835b192219562618eea8c3f4a448bd450185aa005c00782d307fe0d9c1b285830109093e1f9824f19ce135c26a84b50a0211dc4814501896214022d1c09d21b9140616a82d9096612d425b88fb121a11fc8bb44cd85a60fcc16f90a71c410b7e26684df05bd13361698e5c86bf0fe41af43f3849e0a1c266850107e6168c22b847f0902187c48845a3899a0fcc2d18457050e2c0448b861f881203ec30ec7250f3610622d1c47b0c3d0fce26684570c3a0df421587bd0b4611fc58083f28c3b133422b86550f7a168c23f861c8cab0f1c767917b05a61c8c8e0809b0b3e0eac32a83c705a61c8c8e0809b1d9e45ec2cf83ab106919561eb88e88a03109412784cd08ae28ac8dd87bd0a02187423f85a30c0d187628084cd08ae2c0448f84d3096a240a2d1c5a309a5140626683c709020d7c58088f0899b13341e382d505a60d9430e857f0a021af42778639078e0d7c1698655109620d431184251cdd1956007801d078e0d7c05285010d7a13bc31c82d30caa23c43118e6f06b63a9a32ac2d3013a10946a844cd878e0b4c16a83650c3a15fc266861f9602247a30ec4cd078e0b4c16a836506ce13dc277861f0b1205b40b2861d0ca328ac303461d878e1af42778021001e1404067863904060d7c30e8a2b1105187e1e382d305aa0d941b38017001e1614042435f89560d7a30ec61d108e0f3441d461d850a0f3c47f46079086049c44344cd899a176667384ce899b12c426685a322ca035c14387448b4712d425988fa88570a1c3918ecf0ca247021f9c8f10796240a127c24f11a20fcc16a82d90856339c26b84d5096212cc25b88cf11c6112c32f847711b510ae12788d108561ef44648513896a133e23784d288570f1c14382d30e463b3c8e0917b013619442cf83ab118910961c283832245093e1f98425118a12ac1af82df06b632441274425905e0fcc00782d3003a0df404e80a51aa20d6c6ae43f3850e003c00e845707e62314212882f014a02748d287230e561ef440691b122f623441698d51070613846aa442588ae0fcc4628425050e233c21588d109a61ef439191a5105d109626788cf08561092267c4b9119110ae23e8b0111b50fce1f9842b09c21092215c35f0956109646884b511910fce1f984e111a2339c26943f385a60d7c25588d11e12134a1d7c287237a135a1afc2d705a645741d4859f0136448a1adc41724610b7e1698c79049f136c77542278066482210ac54f0c063f620fdc3610c16163a0f9c50f0ad102262568ac68007000c0444191884a3112001c00318ce431c853409186b6022a044c00317de42c2023c85f193500be65383b31901000e02392c5022202441e38f4b000601c401792e30112064484785591ffe01b483082090a0e14b479381a71dae3c841b78421087611fc22b81f303f631c460c8a4f016e0edc4d641fb8bf20e0c834876d0ee23c543f687930faa07ec10a8ca3076e308210ac215076e329429b8fc6842b307c6118683205d07ee505807907e507ce6368c97192a306c64c82cb00560e0c16f85930a7a0edc307877311ca1eda0c8c02f25c6326c04480030122011c2fc8191189614ec0a3804b22fa1f4c2f6900b03e60e1c0c18c0483e7082401792e3000601c404883c71e96011c96286b713f628541b784572506293c63a8a110ca611fc5064191808e000c04480910bf241a478a87d522fa315a044c091011206141138c6e8113093c01792e303e6000c0158071005e4b8c04883c701120dbc7a592c50d6e14347b4876d1e2a17b43ea8191142a06142868191005e000c02381fb18a614ec02590812016082432492831d6d07ee2868191005e011c08890610a5a327c8ce8eb7255e31820c8c02f0006024402392c5028e06146308c5325a24abc0368f27193e3adc64e85370d0617dc2b24089805e4b8c0018091078e3d2c02392c513f6061464981471dae314a001c00301124b8c6404089805e064410a8089030a2fd2044c1fb06be02240c28c8702221ae435d82d5193a1544282852d0f710d7e16a86bb0d7204446378c710a52154428241fb83f6093e0c28c6e83f7011c29a80910bee1434044824f0aca1f5478a8f5700c24b140c281fa849f0b5404883c71e961ae40888681049e0d7c3448687193e32a436985550b590d7e16a86bb094e128424d8111190e322c29486831ef23232044c061006e4b140444215832207ce0c28c9283234b140c8803720d502261a68088832307cc16a8091008e4b1435d86b902222fcc5fb8beb0aa214142968bf9042a06442fc85091eae3c543ea85650a762f9c0368f26842b1a0c3448bfb17e24abc5f441f38122011c96285930bea08545f98beb0a1214d41c1818317ba3d5c3b687711e2a1f7c3c987d50b4641740f98bdf06be2f9c0d3908e86bf2fac165810b0dd62fa430e92d117f107ce2fa81f2842b018421541f3876e1aba048c02f25ca00bc0488c83029f4b8465340919906133c1af8091042a2ff40a78f15099e14240238c59075e060c601414f8a6a17cc284804702221f542b2917d189241842968c650d123b5c1a28c5c81230d7c10a8535099e) (ReplayFast.packedGroup 6 0x1ae435a85370d0e105c7b38cab18721f540fa80c11f9a00ec076826a82af20740ab85590a96326c3f1884706722ff4427c0391ed5211e40e81570ab2152c42787e3995a326c3438c5708ae12841388275094a31142278239084e082c58587e30d45055e22b881d195a000c62384a1094a211c64d850f02ae45b43e985ed10aa31142278739100a315a42ac81d108e055c427c84f17fa000c6238cad1936143c8b687d51e6200a408d81d91872010c321484f80d6400a0abc81d195a211c64d86870a6e115c63384a1094a0ce41998bfd19060184813916b040e0c346538ca1184a113c94081570fa6315c2f6819300a204aa423c6bb0d7214847c88f28903b155440e902917f920762248c4518ce4abc0758c908fc7428461c42318d7209c435b8275046208bc2a48a828f971ae435b90d48dd3003c08986bb0d720c8418a8c9b18f2153429085048d3f000c623831b06420c546418c9b18f21f8c8b58c1502323282280c54f0d721adc77c867f08420bec190809f19350e9e274867484ef319c00781410006311c35d86b901162ff40a481431936315c79f81130a9a463461285051f5a14846558c7904ee0864280427798f23284253849b19060e9c05b832b0706264a135c00304ee09ac0c742c187ae0b021f9c2a70dd10f9e2c78549049f49642c540f799de33cc18e8cf0802f191c892400f801e03dc00b869f07ce003c07b83f3078e1f2c1ec83cf1192093c2de886487cf003c42780f685af0fb470742d59eb2043a007c4cb001e041a0cec4c10dc1043e13f92c0803b0ab4373400f85ae003c00e802110a9007608280f7001e00740e18847096e13543dd8ecd223606e440e400f85ae003c010c4c91ea5003e007801d8386041416a80f6801f043c0ce8021001e007405288b1019e350a0ced21d10b9043e0ce810f243a06e41f3410f8386043c90e892e833b041407b84b70386067444188ee833b041407b84b7037223442e6886f237e06743de48d18386041416b84031d290f9e08280f707da217445183e6910f0a8c44348cf896e446a454c3ed11470a8483f488784764242439c2330de3050c0a48e168d831bc43604829863a0cdc67e44f78812449a16bc87301ee0b5c27b83fd0b7a093a16bc2d7038613da16bc00f003a0b5c45180a51052027443980f711520f3c44348c9821e23ca458c8f7013a215216bc8b105ae232442e42d790e603dc16b8016919321cc1f980f6916321cc07b88b1109f043c1f9884e9163231408788b0918b0a6c8d548b190e603dc27b809d221623ca443c01709c2005c60484dd09b23baa441c09d10f311bc92548738f6e13da27ec255237913de27e84f690d7392472086831c9513f693082d709f9219e25a84d090cb043c49742d789ba0b5a42fd23309ad13f600b84f7820e13f427b81b90bd12176087893a90b7095407d483b813a492a16ac2d507aa0fb441d484b88063a321f3c10f10f10f6e1ed83e107cd210e1928cfe8d2b1a548624835a19603ea417c2931e2d206e1e584d48fdb11bc8de84d08f97043c48447b98566453a3dbc1c315011e0e78891c28dfb036c3a246078006421a16bc6b725450b4e305840481ef210c30386fd0f060b5c16987b7050622c43dc87cb0ec21c8c07b91a50136455447647e7852616ec36447e1852643e23dcc7b90f051f3e8e1910308351f2e3db82b711611ee614c829b10e6177c49447b783861e0e05d884284030a24100477b895e4b52100c1cf047608023bcc28124251d660e7823b0cab0a8c11745c59e22135a280c417192113be58a87890e410b5642383d711fd005e00b850105a9005e16a80170c161de2235c28313ad0fce25686b50ca90b5616a877b05aa12b4831435f895a0b6626084e285ab0b5423583f3109d0b5600782d5003a11ac1af82d90982138c25580a500420fcc48488f307b202740678d3c85b31adc16c42df8f061f9a16ac35f05be11ac16a84fd09ee17941f988f3121224ec1e68f4e86bf11ac3db42df88d60b7c46b835f125d0b7e23582d509fa13dc2f2875905be0d7c49d42df86be213c48483d91e9d0b5627e84f70bca13bc16a85c507f2235c46488e30b96329c16c42d585b213f427b85e505aa0fe446b88c924e6238a16ac2df11d223fc16a890885bf13f427b85e505be1ede1f9892e85bf49cc49d88f705ab1684650401785a60b5400b836505be1dee35a82d885bf0b4c16a801706ca0fe41b5801d2302043c479884f013a305416c401788d60b5400b800f0ef20f1c16c82df1902324464d8087105e2ff403c91a28ef311ac83184ad0eb3043c46f47298c821ab237fc4bf08991bf60878924899b12b425f84e288d7133423546eb863236b2369ccc506460ce41978e508ca30c541908d0288d70b4c16a86fe875f0cb468742d985ae0b64235424f89564572087c24f021e0ebc16a82d705b2194434f84d909ba0c4c64084a88ca319441d782d519220c54640465185aa0b5c16982d90dfa11ae26f84db09510ebe16a82d305be0f1c37e82d309b2137463c8eea821f093c16a82d308d6043c22b86fc821f093c16a810f075e0cac18984cd1a290ebe08783af08d6093c18880170ca23fc436983191a3d1b4e23582d51ced1abe198924e8ca311ac1278021002e003c169801d05ba23ac1d5859f0c3d043e23582d31cba0b541698e55049e))) (q (ReplayFast.packedGroup 6 0x3c06f4465801e4922229c00f23c910a6007921487eb003c2f143b9801e484217dc00f23990bd600791e284ef003c7f34275801e45c2138c00f0b5909ae007865a846f003c8af421f801e16ca10ec00f0b550866007915a842f003c22941f3801e3e4a0c8c00f0d99035600780d482b3003c2824023801e008a0abc31d07ea18820a8c23f1e79053e2a280591f7a1e3c0f9412b896e1b02084c6bb0d6e145a076c043174d018e03180ed14ee172c53e40ed8bae173c5e24063974a29cc2e68b9e80af2d745318a5e805f09dc0318c9b01da320463384a1094a00bc02b86970d4204ac2258c9103220c8c18a8bfd18f205b401c823680af00bc0318c9b01da320463384a10d6e129402b814f02123244191831b17fa320c0b6904f0ffe163c51b847507fa112c2328bbe821304240318c9b18ce03b4640802f029e148425086b7094a412c6568151188a11542168a28829f31e41898315190608646484057805e018c64d80ed1902319c25084a5029e15243e58057044211340848216829f00bc0318c9b01da320463384a1094a053c2258455021205640a8d01317fa0c7c10c8c82829f32b40a8802f00c6326c0768c8118ce055c0c8814e842f45a40ac4191988a32b4138827506461ba45fe8c57047205b410589e882af05440178063193603b46408c671e8a315c0ab8a250c923f4439b8f31090e3244191869f17f905667d5918482af018c64d80ed1902319c0b68bfd0646053a0a8c063193603b4640842100ae32b4211814f890e324202bc6b90d6e152433a402f80c6326c0768c8118ce1adc02b8421025600bc62b815925ae28249548a04805f319c0318c9b02d200ba095c6970d4232b42118c90805f003c0318c9b005e329c2a38057084203b46408c670006311c35d86b90d6a1adc42c8a0714123eb42828cab0a0e148463c814f0e6e3f4410486530cfe32b2017c063193603b464086b70b8e042450481911e5600bc2e58c830c16280a084c063193605a4633405780c6326c0768c8118ce04240a88ca70a7e015c3be873f02ae315c02c812b02d2064635b8a090bae27f20abc4a1094a3d1422a844d0d3210a202bcf8d05f6315c02b8f4518890546007810900c6326c0768c8118ce000c62386bb0d72128435a84a50a8e05a442c8a071f5a141465585070a4231e40a787771f1a315c7a2845524b210a20a7c0311e6218a408d410980c6326c633816913fd018e0768c81059a319c0018c470212128435b84a50a1e05446488321042e329c0318cad0896108c3438b6916ca053c4ff82f50486172c2e8864f15cd018e6338003188e018c0a2814918ae1dd45fe4063842e329c0768c8102a232441908c670d6e018c2148c5702ae19e4104822103223e5a0abc0ed1902054464883210006311c63384a1094a10842268f8d0dde055c0148bfc80c70c8429c8003188e143c340856b0fa63dbc3d883b91872311461280c10442018c39a80e918ae10843ba917317f9085e0768c8102a23244190853918ce000c62386b909421adc252821718ae154c10e87f1043e1dd4349867f17fa32ac210814922e63edc3e2421d801e1ae435d80ed19020544648821718ae3e1c190855d18ce128435a84a5195a112c211868716ce2d9435186350c362a8c78181cb04ee2b9c12189fe842f0c840018c470a1e051402c8217195a45b47db8fca842f01640018c47028a0c8429c850f0a9e4ab43409081025a1f4c1048f6f0a0105460a887e317f9054663381510d3210a462b814f01da320429c8003188e143c0148325255a153c65382171906055c244917282af000c62383b10eed05460a780ed1902319c25084a5195a1f8c5fe832502ae311422a842d0f8627fc0a88c5682af03b464087e317fa0c940018c47005232b40a7850f02ae315c1358fa1043a08247e8873707633cc43b5426b864a01340018c47005214e43e987d90bda3dbc38083b122e6401c040842101523c94612421d81da32041928003188e00a429c850f0d6e087432591731ee23db210ecf970c8e2bc20abc003188e143c0768c8118ce1adc10e8151064a14e450489e30ca619247dc9172829f319c0018c47029209aa076c27701da32440ab814f19363e0c61c414f9872000c623850f02ae03b464884a7093642cc29386ed19420df439c8c15075a046439887df0b4a053a39cc1570dda1ce41ce8c83066e2ff40308ff08e73000c623850f02ae03b4648881d195a129c24d87fb108e311439c8c392166149c37683ad1f863fc45fe80d1005242fa39cc72d1e6217b43ea8739233a315c65581130a564182423c0ed1922055c83984e9216630e23fdc7e317fa30e40ab80ed1922207465690a1216632ac27486ed233a081c1ce87d9184a42dc60a415781da324440e8cad18ce31e40ab87fb0432326c29b8003188e146c270848b0d0215ac3ea8f3123251fee64187e317fa055c3fd8c1502ae31e4423838303163282423c0032322311a3fdcc8318f2129c24d809b01720e141d489928fc73f24633415798f2319c0ab8c9b066209ae7e48bfc82af31e40768c9118ce055c5fe832b19061384844415798ce01840b69005187103b640e8cad094209c413a84a508ae055c63c80ed188a113c213880518ae08e41058ae7065a0cbc64d87fb17f903b60ab881d195a03b484d8c9a81db000c6238c7918ce) (q (ReplayFast.packedGroup 6 0x33a2088cdf119ee050c70340cd9c1237cc0a18cfa803f390470481451be5006e43982331bda051c6fe4015897e11f48d9400d803606ec00a85a9001a167445d8905096a1c0200ac01f001b16a42ca859d003606dc0668015001a0abc08884ff09f213c428183b90ece08bc31d87c9117622dc3128dfe802b006c0db859d022900362ca859d003606dc066811303fa382400d81b70b2a13e42788113001a005408b8111203621cc2c4926f045d07f600d82af028a16742d4801b036e033427c84f1001a00543b388bb03fa406c720876f045e16220fec4ff09f213c4089811110e616241dc822e819b044c0068015106e315c08a8143019904563b38856803716740fe801b0ece223200dc1070b52006c08a81c709fe13e42f381fd0a061d9c3e988bf058e0c343b78249116e19dc75c4115822a16a408286ef051e0c361178620858f07f42d488bb10ee226c0df87c3025221a208ac107058e04520fec1fd058e1bbc18641fd83fa041a186c4ff09f2006c2f382c9058a0b1c18687c301fe3bd439f8ca703261fea0fec01b0b5207f441282c9038e08f4310c7671176188445b482583fa16a40828767117622dc3b7862199ae21fa0fec1fd045d006e42e81c10386044c3b3882510da215c432888d0252006c3108d6c90cb070c3b3885d0566045c27c84f10d6e140c007887f0b5222ec08384a519ae22da42ec1c310ba1d9c45f485d83861d9c43681c30b5222ec94490ef11491cfe6128ef48b3b0b242ce40cd97fa406c633401f8996003400f810705920b14163873f1dea033461c459d858a0b1c2ce481f851e2bda3b1c71d0ec60afa2d4c5a9103e0b1441282950b491c0638082be903f16a442e82c70522209490c881e90bb1ad477a4229855e2072111c229044609e242cc06d204d215629786a890a3130c8d9484d8a3e147436340e98016001c07448479c86470a357c29d2449005e25b80168ca30c8c328439986521aba070c4c701c107ee0b581fa823b146c08e40938732024a422c5b1212920fe0018be4906f000c623425f853a097a418c1851a7505fe001817e85f708fc17d413d800604f20f6c00303d920ae149900c81ab03547a94821854e453a08ac115022e1adc1538278903b1ad48fe47ff813a448a382c02d0e0a3db2282c51b0a091fee43a88710b9621ea310c0a9114916a62d48621020d1f2e14191a48d9b12b427145a9895a20bc14986cd0ece041488586b51dea0a5490e859f113e06dc43686ef0b511b363b387cb020a22dc88588b30d9a13e4278858910ae158490e889f013a35823f8c29123b91f8e8ef92448b5302743f585a911651f4e459886d0b9a22fa3e5d009045d188635a86208f931d9c43f47c382260a2c1628c571de907f6147823f03f91ec615592c2857709fc15d878fa3761d823bed13b09c51dbe147873e82af0ed40ab476b88121f3a3b3c66d057d1d162f7860c8e7f045c08891c503fd1ce626091b28e6b13048a54731851e063a397c14517cd1c4e14b85a48e031d9c37ec75d099d11b623684d28cdb19b43b046ef8d6e0acc77a46c187ae219a34fc2bb22021a3232ac3291e0d1886152828d1de916a687a88be845f0414117430d8226045c32a401b802a006c2ef80b0845f0c3431086c1055647842d4822f243e1a7a117c113022e222442689190506117c3a2883501ae01e4117824310d11bae22f86fc8d830c3431086c10dd60a04314887d13e63b02375c30d0c42222444d829704f91b06918888924ea226a310c87f1176470c31487250f36454445585a9171e22322d4c113022e0aac073866704710c362d484e10902003400a808709f211f418684f105da007c06986c10c422202360c48108fa13c400682ed002a13e4186808709c21884465840908ae1f3c30d91108c4318843608dab06563682360c319063e368a310ccc9198e0c4c66545a9803e00340668621095a13c414185a90986138c1e380fb0e421c9c76687850dd620c417786ef08e220ac1ff8837108a0dcc360861b082e43ac36346c1949649d412e882121fe1b02377c1130222361c6c68745106a369402a814305ba1cba375c4f909e2003400a83f910560bb47948471106a1bac6d245a9803e003406686210b52367a374c3f909c516a690e82830d6a045408b85a9013a0a4c8e182790e46041414a8761056e227a2d4c00d002a406c3668d3f195e03ac69c86b5020216a2366d21d1add1b0625288508b7312b48d983fd0b724452310c10510fe007c00680cd1b3e1884862869f8b66222a310c693222116a61498ef48b3b319c77a41fd801a007c08b811103f9126631082be84d316a424c86e7092a127c78b82690b391266132826f1e2e12642ce46798a963f6a33ac65119f902960088007014913be27791a48cdb1c8c7604661a46a3b9a32dc7130179035606a86e481c3103c070844e8c9f19b433481588c433d6426945e3a4f2002c7b545d188e61d122d9c27f021f3bb4087427d84fa4aca2d6c2910d9516ae26084ad0dca035437345a584fe4aca2cbc0290286012c3e4900a8b2b02ec41f456b8d9612543728ef504ed145e18e83ef1efe401a282c02b0656012c3b74501852645d43188f170b5e056206ac54f1e2e165406a44a58cc246d224dc06706111226240857f0d4511d633d8af70ce9024e2cb809306f5003e0078b8481bf) (ReplayFast.packedGroup 6 0x11b44da841d12ae06e44c489a709070f542e58de6883b0a1c20e89a688db0a1c4d3841d08b706ec4ab4431852248644b3442f9dda3cea20ed2bd21dd0f161e589a685a30f544d342cf85121ad48a089b3096e11b43dd8ecd23ba05c44ab88cf038626d2166c10513650b2e2aa83c4857b165c21782bd0bfe10c215ec41d085e116c20e842f05960af416882cd059e40f42ca8c8f18fe0cfc24588210905116e165845b09ae1ef43cc86ee88b712c400682cb096a239c1f18838883b10bc20e82cb0dde1e7c3cc872b0f7a03e426b8853013a0fb42d488f488630ad420e82cb1272116c23b84630861116e165863b0596134c3de872305a20b3c81e825b01f510c62d18934885f11bc165441d85960b4416786b3096e11bc81e43c59e420c3c033903e87230e44393433b8cc619640ac42cb857a0b2c49386b305a20b3c4208127110a470c39086770f590b2e15e82cb121e117c15e845b057a0b2c4878885238623f439084b905a20b3416787890f4210c406b903f085e029c32291e907890b2e86282bd0ce2225c32f891d083a248c262833b08a60b2c949888485970a0c0e5862721ae0b2a273c1cb13b90cee15e85db0675131615e84c51ea622bc3388713112d09a62ed8268883b0af442082bd09ce22bc093888511fa0acc26486e50dce19142e3841d0dfa243c32f891c8deb0a643f544e7857a139c48e8821121e3d8c86285c70c8a23f420ec6b105a20b3416784b90f66107437a80d7244e0f1220ec6b105a20b3416787a485970b2c168841c89cf0af43b2862509cd1d9691682bd2386139a3b1d10325611c06263821f02051bbe16582d1083119de25e88fc8c7712d448345c9852e3d6a2d1c91b104222f22cbc2bd020d165616582d1059e31dc81e451989920032273c885057a116e0938840867702ec42042bd820a0cec15e88ad09ce227422d82cb05a210643cb879f0e56146446091b70b5622f228cc2d1059e1acc25d87ac8677041415e84e7113a0cec41383d3114d0cee28c8457057a139c44e82cb05a20cea28cc1050a320af4273889d05960b44238833b88321e743c0833b104d146608282bd0a322304273889d0b2a228439c88b507a2229a2cac105057a139c2cb889c8a330af42738105113a146445085950b2f0f7c4134595820a0af44138105057a146445082bd0d66165425e88a68a330af408284bf0a3246cc45a4519857a041441388a70b9214643c582552371165616582d1059e02742ca44358c4e107a1dec7631b150af631d84e7057a1a043b742bd8cee0af426185a309ce46cc46184710b4620cc27388c300f60b2c16687ce857b1dfc27382bd105a212441c83d10b2e214c252882309860b4416682cf05661ee437390c3107a171c32284b901b60eec3d38434857b1dfc27387fb0e260ef414d86ef118e224c03d827f057a1d943878781017a0cec0538467101223e21dec3bd1202242c2528892877b130c273870111b2226449b82ab077a3d8448a47018986139c38082b30f72129444a83bd11211c06273870111c10ef625c83bc8b2f12f416682cf0b2d1fee1f583d9118d1dfe273870111a90ef616882cd059e119c19d877f0f121e841de926d08610bae183830909d2001c17547d380d63ca239fc30721e61cfa3e7cd271cca411c73e47c98aaa081a2d1c5a30c751f0e17482e7000e422a2d1c67709ce1dbc238882d0b46491422f83c70e4623348318761092e12b48b188dd0ef222423b7c47108e6236239fc5dd03390cee16582cd00f60cea363c2e7169214ac363470188e218ea37ed1c91ddd1bbe14d85188dd305a40b3836e8cef115c31d464f8c4e1f3a31dc2cb05a2188630e8ec089cf1d9c27345c5839e49aa28cd0ff0f1a1722273c10509cd0e463c2839089cf209c2e284e7020a0acc28c835f117a17fc239845f1172453c45645ff85960b4430e91b68a33139c08282cb05a2115c240847b117222b420c879f0e3e1cac7cc91b701f6223c45e827b0a31179e88180fa89cf041427388bd1182229c25e82d1059e1ac43d692ba8b9312f416682cf0b962a6a273c105114e041488588b507b2139a2e2c3c707fe171408284e7859a0b3c46088a7116a1acc25e85cb0776139c3c545c587fe0fe41e381050b560b2c16788bd114222d42d0838b0f0e1cac94245ab895a20aa2d4d1ff1261168e16582cf0b4649122cec5cb07b243b22cbd2db0b9643c22cad09f0719164e25586e88a5f16848bd4519855a0c32281c2891f151406105859683db2024820417d82fa07b2057c0af020513fe09389c089cf0b3c168875a829b0a1c787414b88de4484893880b091a1bf2079c03b179a033a027c56100f217fc2fe80f3017a05340a5868f0d1a164c2e4804f0a32139a27cc2a107ae175c40044afa36e11bc2e2400d854e0a34257800c836b05c40da44f19d9a4b6a232c60f0d0a41c20adc52f02b61aa206ac15d20f9003600680d488a700343274429801a1402186c00d0b550bee0068a6681bf003406f42f5801a1192163c00d08a509de006842884e3003417d426b801a0bd211bc00d04ed08ce0068270845f0034135421f801a08da10ec00d043d0866006821c842f003410c41fd801a085a0c8c00d03210566006815880470034011405580aa3f4a08bc4bf1e4104561508ed8822737ac0898e15028634a2089c149028a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab2131c2870b42098c8e842bd844e3e5215dc2bd1fdd0ade0bb818104f108461f69250815f27544518a288137026c0578767168503de14784748137066c04d80f704220adc15f921905760a6c561827108b50afe0cd80f70422026c15b82bf05360a5c58742bf8576026a15bc171056e0aec14b82bf103e48645808abe857f2c0458542b78562130435b84ab02e2129486191470cae0b1c92c85c105760a5c90c8a8f051e49bc0918ffd031e3d340e9421181ee06ec07b809b0422053426a829b17ae1fac3af8b8709e22de2108c14d02e2486415d8297057e1d8439192451552207c57a40f7856e026c0cd8211085e03dc2d98a7c857b1f7c2ca40f7885e431416584b1218a1ce41fe814d017a129434a869903660704418808b159627fc03d80f684230adc04d819b029a0a042178a7714e63b2c90c8a7d14760a3c1088a61017a12c2108ca7714e60f6403d821114f211e450c92cf077908461598a7714e60f642528f63218a29243229189052e3af491c8a190ebe0724053875104210ae613590c4856f026c0cd82b70571013e15e804e8b2b0af43da4005857a001215bc14d056e16545808b888b2b053414092450e56203437a90e914f10ade140859514d22de405482b71716165e5eb8ec721dd0ade5348299218a12943228af50382283415b86af0ebd165692287230ec23cec2ca8bd714f916562528779149111b60b980de81c70ffc07142b981360534217846c852b16843f782b90b8e0a54373409b815e026a292c07b1afd13ce24092b489ab2f141428b8a88db29dc1428a68815f04140cd409b8336026c2ca84d507fa11b45a284c3029a21442408457163a46dc03d87210e4a3b3438e80ef01ae2cd487783d314aa36dc68f82af015e400226ac46d168a05345958b35250a1cac4069035013a1c9c3c286b1097a0f3c1b98493082a0e32236c4c3029a1cd48628a55166a0b6459583fd2366165405e8699163a0f4c71b42d9815202741e78524817b12ac1fc80e281372cfc0cd809b166a02f45a28595236e28ac3908a991d9a09c45488ad8817b05342368b2b095602f41fc859501c7120416c40bd829a2cd41ec814d163a01ec8db87270e1e02f40539271201d026e0a68b3f08da2cac52a84d5168a0a8459a80a907b2038c2ce85250b3e0dc404d84f28b2b2c045a044d5967e053452a846d165612ac7b190c50a9e2cd48c48fd901520f642cc852501361352292cec5238113ce25584d5875a0fe458e807b017a46ec386446da50a02742d087270f0a0e3c59a42cf80f6347a0eec3650aaa47da0e2c4e11a4d06f62708e648337041c0a682cf177a06f405d84c91ea6177c5ce85c714ea02a414381271576470c39087250e861d443a681c5177618940ee82610335071686286450bbe29d48f081c5160e28840e5820e837b0b3c0a680bb059e2efc0de82cf08da29d2262c5250f1a43ba236c14d024e2aec8e187211d9a070c5dc8bab2235107603c91da859f06e416743f587da12ba167c2cf07ea10740a6846d16022e82258cb0114f111d69018474883b3d8c2648d7323c23d7c35b81c3083a0a948c4859b0516075e91c80c7210a075a20ec1c3083a3d8c2e3814d07da0a1c768859f048e47840d981bf0962275403c8cfb23e203547f98ff7239512c62368aff252a285a236cce7058110762648d730c8a47840a68a77161210747b9846c883b107455e872103961d4410781bf144511b68f08b091ec613247af8d73054a053453b865d0c8a1adc5cf9189015213ac00781bf0392288c03c820f017a1bdc3aa43f587ea0b3a22dcb0117910fd61fa814c88630fb41f18b86883b470c55e43f587ea0f5c1f681c3173d0fd667382c109aa12dc5d242cf8372053416783f503862f0c1f68bc724161f043f48f630b8e17f42b0841c87eb29ec8f08b0d099235cc32283f51582470c0e587210ea2083c20ec1bf144d0fd68f081b3161a29ec0a68247037e289c03c928723e224840429015207d0b3e0a68bcb059e2f0c45481b914f50b3e0de8bcb14f6053427c8ba2859b11cc31190cf21cd09f632e819c829b0b3c4c4814d05660b341fa814d059e262416686b704fa26e20a6c9bb029a12f44d342cf820a0b360a689b3096a269a0a6c14d13660b340828989059e26ec15983f588620c32167c14d136604144c4827f059e26d476485cb134d0b3e166814d221626ca166c9b9029a26cc1668989059e26ec35b827d885e255c13e89b719ae259c77189770f1e3af213ec42f12ae05c415984c3094a25dc37286e7052e195c13e82b923560b1c4b3859f0136048c39842d185321692167c29b059e26d44d389eb21fd0b3e4d3845b050e175c76442cd859a05360a689b9243a267c16789bb05663d8c86282d1136a46fc3de87232386259c94983f5078b153c35a8fd923121c1c8d681cf09e50b460a689b9059e26ec7b190c50a9e48744cf87e70bb6269c10b881b0f06259a167c14d137248744cf82cf136a269c8df87bb1d9a446c4ab848303722622167c45b029a26e490e899f078a0a840a689b90b7613543dd87bd1d9a1c8c36c91c312ce46b44db864912ee0b3c4c4827f1eb9053620e89bb1ec60b444ab81710bbe269c4da8ec307aa1ef40a687230b3e470404d8a2b12ce0a3c91183f485a30b444c4842f850e10ba168c1c3136a0b4414387ec883b) (q (ReplayFast.packedGroup 6 0x532236c46d20e91076155823f039e48dc1479239045e107484843e3815e118c1f184b310750e0620c825b0701122e96387e688ff4afc8c94435890a0a8a214c23f0c6648dc929822f01be4242206cecd14b22d4c8778b3887c30f5c57943dba3862a521e5d1c312c90e2e8e18aae86770aa47c542c3a596008a151c0d11b7904fe09f844a849f050c28241f7849e163a0f3c1f703cd0a66239843484f30a8c281419788be13da057c00b015d06561a190468297016c7f9413b8a1a195209cc4631f9d04de14c829b12c101be0cb83b7032901a60348b2d07962cda034c3d507c22ca2032c2910c6e1b2202bc9ab12aa17344d8400b950206e454081c30015004680887828017004490e84cb080619f4005908f1502015c032880901fe3b4c2638887081901968479265227247d409b848b000e01a4037405780ae004490e863f0996100c33e800b211e2a044108631054a1dfc07f901702a616d489c8ffb05de11fc2ff86948023002c33e80571502004403282a30272052c13c8808827308ec2ad40659502015c33e801108de002c89f838b027218ec535854d00ca21ac4ae89cd135a0f544514065801619f41618a808023002c33e8a8106760044151866707b601942da827902750f6e40480119502002c33e9139026e004400382a50e010cee540800b0cfa0904161c2c3058b44e43bf427981ce2f420a5c63d02963e14724413b9f5e04ec27786a48017132c02b8a810592002c90e833a8017002c02b8a8105920b14265867d129216fc245879704f2405c06a803700221c0213cc183030a1cc41ab835d075609e2070c03905dd03360bb81231f3d002e54088210cfa015c14584cb058a0b242f5878d019a487400584030c7e1d9432f808b06c61404070869109e10cee20182798c7e38da066c0571502208433e878d0bd60b24162828b019a022c23f833b06c20d3c13c88450b460b3e263924c84f318fc2dd40cd80ae2a04410867d0f1a0a2c0668731000605dc29182790c260b3c23f809f0d4d0b3e2658405059d0cee356801f067614b43099238801706140bb84290d9246b440e800b07b51dfe404928d0efd140617f85730a011e364a3893d129a3df4451463b92f6272486f89c48ab7034431e814b1f0a371a280c6630ab507ce2a1850080af2a040dc81f31502070c33e863b243a015c26382a5202e1e7408180d70f1907ce540863b054a1dbc0f9815305921e7e0678d9e8f3b0f5c1f68bad16022eba0f9c2a5098e040c16480e503e6028c92b467d837e2a02206c40d08a910a635a818502ee10a433e42fd8a8a0bf2214c4290d911e5e0668fa9003d1e3e8ab85888f1b11bc26b92c90f7d1e2e17f854908a11e0e7fb907d04051e061b683670a423dd22c8c4ed0b211dfe40492690e010fa60699000827f04fc2264057950206e402b43dba4ce42ea167c0cd1c6e20c41ed40579502070c2df847f150220840df83e90996101404582cf00ad1dbe00c800b210a1c023afc75f0d5913c636484f10d4d1d7e1b2875f06d90cee355833b0d591d963b28df48c27184c0f486408ecb33c40a18e02849f198c127475f80724232398ce4119f6051c704465f9bea38c40a28e02885307a413c40e18ae610a424b91630d4e0384319862b2176197a2dfc7310b7d18ee2658a8103861cc4201863b1c6d1d7630c85a28eaf13b427a858a8eab424c22847299eaa1ca219dc52d06751cc61648a808e1b0ce41968cfe8dfb37dc1d146f786ca00e41b646f5851e3b92377c49723a51b2e2aa854906d90a5e14b8299148d10c68e18a92881b0a4c24b840d0d9610c478b422982e208a2351c6410d451abe04e8b2e8ce33e1433846999d2217cc749469592a2266c45189968b4f1f742d341f383e60284011463f8c7e0f541e589a28c7f26ac1f0899c80df01bc31f813909d20bba0a5c9cb029625aa059cd531a3a02cc6bb43e987da0fa47bd40978b32025a347d1890dcd19de3ab82388b8b08fc2e24671939618a44b545b78246485c2db4239839e08e22d8c5c10b6205620f9c1f30045197e91c85a28c7f01bc86c83688c770fb41eb83e316f908ce119818e80af17ac02b8e948c4b347c7e48e368c2b1a8c0fa86aa83cf000c0f345ffa2a60e644218e4c8b7f11bc71e45a9853616a22ddc46f1d1916a61508a408a271d7428945a38ae615e40ac459d9c7a373c0758cfa8b2b103422745119d1a37540758d1e89e319641de44ef89d219020f9c1f30131135600c840f219910c62df863e87e7018483c43c59662448454a425f8c92097a106c12904190e2e884913f07e508461b99149071502be05781c305bd02be04d84cb015e1354242921d029a132c108884a815f026c16f81bf078a053490e81b90996084421880af178a12dc43c40af815e11bc03c929a878b478416f82a701360a3435a845b099243147b18f5f046e0f142cd81d688632f54108809d170e2e2c4518a6881a7004c00380d2842308442188bb889ab11bc2398bba85bf041c04d910b05bd053e018851b029d0966313868e822b0454409825923710b7e16f921d01350b7e3b38b3f029a026c0838b2b0b562d1459a85cb013a0f9425682931e2e167c16f85fa846f18c411b44b1815213ba0eac1d51f7d116e3188f63218a195c163442f8c2a032420843bd8b7e16bc0ac42bb8a220aea15fc6a707ce) (ReplayFast.packedGroup 6 0x125421983c101b627b2219c0a908650fd61598f63218a46242a7817508e90f0603c82a086eb0c3c35542c18c96260215dc46109310a861eb80a90cb61b02086c6470ca625f2031c063002e487400b810d054243bc2898818854312d42ec89ce821b1edc086412b8386041a086c5eb021a1a0416087c10fd21c3c3de87230f761e2427c80a907ae0df425a80af08c6133c2e792070a4a0f0c1e0885f0bfa0dd42848fa10faa13442d3410d89960b043de872309f2002c0578463099e173c2428ea480c7005c8fd806307ea04348ff877b167211bc8f58647015d04361fa837d08de02bc1508f490baa174c8f5864d0be204340e18b3a821b12dc26987bd1d9e3d24359828702561afc08682ba87eb2cf48ff8bb70273391c05740638272018c23782a1096e3d2426985cd0f763b34057877b247e2eb2031c13908de0a847a485cd175e002c031413993622ec41f683f5176e02bc779861b02710fd61fa89b089a3339c8d844cfa36e2f6a0b9cab7096a176204cc1730131018e7238062898f0f5c55a44998c8e2e42245cad109f22ae2241c1471acd0f8623683e084cf099c828446d88da1c3410e446d864e0ccc19a8d0288bb05a4129444b9c7e33d40a38e04886b34645bd83211a150f868828d1687b7483484640c181823e221e5c22f0f52170a1ddc0e90c85097e12f9130845f12ec117425988e609621c5d2a71521095e12b86fa85af41ec37c82d686770dcc15342d785061ff216ac40908ba193a12fc5cd04bd0a9e25c914c842f43f4407821684fb0a44186425f902e1d1c40a875304bd09ae14f84bd0776170c36e82f105be191423e844a84d31acc20487af21f908de2ee827c842f117451641318262085a10ece591d0e0cbc68c406984a60cec128406599ba1b4c33a404f9502008600b90c50c8a008405784b308b2036c23687ba80430e040328017054e013c010897307c2141426340659502132c005819b0702005c010806501b611643dd87a1099235cc32291ae80cb11643de8723236e2bea027c0210702002c027806505bd013e027801705ae08dc22d404f8702008400584cb033611643de87230796041c22c87bf0e3a118c4238a8d01b641dc027406588c612cc4238a8d152a09fc2e44021802e0e0400582d507160f6c22c87bd0e463b040108065165a478459784c9055a14044f7806909ed01961348f63218a1774335826b043a01921edc2df00431adc14891dd004208ec862859b0cde09ac10b80650a52485a1c5c01723c20b5e00584cb08de10d216aca81002e0e04005809b08b21ef416a91e10f3216d41f1861b1dd10b5600b91e10992002c1c0809b08b21ef439182ad0716470c0e18aad12ca0fb427b804f837e276a00bc0170702002c5c5804f16660b545cb846305ae2692027c00b0702005c5c5804f15fa036c23184590f7e1c744d29077037e2852027c0170702002c027828d0d6a2e2c22c87bd0e461e648e18ab10476073c8ee91510c3605dc0ff404f80160e0400b8b8b1c8e2e6a00bc2d5009e005c1c0800b05be118c14d8af915aa0b5c4b9429b88c60a7c3298b90802f120c00b804f09160b54214838108b21eec3de87c71d9a1c8c3b483db17520a6c55690ff154d005e02782d50702126422c87bb0f7a3b3439184cf0c8e005c36a8b28899f3b045974499965a450c5c94483809e0b541c0800b170e2cac2418b78809f002c1c082d5009e126426784590f763b3487188cf03722912267c463096e2be406d86531dce1e8c3d58f0d0e461c7c3df80f901de134405c89a289332e1c57a829f08de3d242e58b78809f02bc24582d50702126402784590f761ef47668723119e10a42d1404f8702126423184590f761f043df8ecd0e1e1d043f4871d0de6233c1c081b912a629bc0df83ed009e274a24cc4590f7a1c8c8e18aad085211643dd8ecd172606e491f8a6c8917002c1c0809b08b21ef4391848b23763b04598448b87020b54005809b08b21eec7668e47172a233c0dc8a7085ab002c1c0848b09322e2c25b82d5099d16fe25b85d88ab711b4390448b8916156c1c084590f7a1c8c309925b0b7d184e2ad84590f7a3b3c3dd8ecd09160e0430981c316662cc4871903515aa18ae30d81e68c27156c22c87bd0e460e042dfc1c307b5122e1c0855b0b7e11643de8799091516fe22c87bd0e461eec76685bf236e2e6a2dfc7230b6a16ee42d90fc8b6b46ec5cc45a3a38606e451c455b8702002c0e18b2a892b2c0c06d8ee6846f09a43f087e70c6208dc24a855a88db1e84773445b9ec643142a784c9051a1ad415291e10a0a08dc22d8fd902ea48e492090bd018d08be06d86531dcd079e14782ab047e073c88b925303fe48e491b81e7045e11b22b5c23d2479140614981cf247214022adc62b0dc217740ac4503851e4772263c0af08c6002c26584851d1a070c20143e38516140c11d904c87030f8c26384b308c6134c3dd87bd0e461e641c0420d853a0832296ce03028e38c2282c28f0d6e18cc8d686310b5e15aa280c1cf055a08f42804503823e1adc14791dd02e60ab40e792390246048413580df23ce19dc81f4501a1f6085c33781311e790e0620480fb070203e227bc7bf0de61f043f485611de2280451844f18a9e11d2277c1cf047a4b1c87d44998966118c24c4429839e0aac40e8173051e48e421444c78016))) (q (ReplayFast.packedGroup 6 0x84c0a181bf07d914b63228653218a0eba276c82107c22a441d74057820e47840e183af044a10d402b83d5085346ec409911b03721132120d1c307e9015e8f083af0386090421481b901a2015c2f58d9a899f019c82d44b1897212c221ac4bd07c1089605d8432833706c4112412d886a066c09684cf1a190a86150852d14690e9e27683a68a5b1af4150862913bd14961c28f570ada0fda28bc51b0235144e580898e87830f0434c85f50bee3ab2280c63d01a219c46ce44ff8b02022a27ec1c3017513e6776880289ef46dc395880d050e2c048e88b2e89af12fc23e86cc89a7373467880eb1c5d1346240836c899717042654483890632fc6b581431ad1120e2418cbb028a32e2241c14909050eb62cc83ac899f066c18e8d2089970b847d1404980920ed4837846c853b37d470587e519c9066e21a812d06660c6c687412d866e0cd40cd4129879a28f2037c129053a1d0c3a8812d00dd10d621a8b7b06720c8c739446d863e11b2264c09f20cd131e1a69042840b08140e78250896f14b467844b584a2207c12944b386ae163a23ac265248d11ae256884c873311ac2ff8399105111ae2ff846b06560c4c687446b9a060c7c72843c19d6a3abc2fc8e94821f043c59681050781043e1e0810f08ea2e542598b9320120fbc3dc846b172d12ce25985b3172d12ce23a8b95021e0f047b08af909ce12cc1f7447588ea2c045c9447588ea28ac1f744759d821c8c3b0810f0b8a3af457c410f896a2e5c23a810f172911d623a8b93170e0f0480483ef2222186c22f876a896b11d45c98b8704fe0f0425286eb15f111d65c383c1228611a45cb82b3218a191423a82d5172a09f41f744b3856609f224cc4c104de05c40ba868f218510ce2198499138e12b4259882b139112ce21981050b66262a24cc499131619b458089c50932262c21984b3139212943bc897a896712645eb898a895f12b42d64499820a10ca035c44900d6409c8f3449584921aaa245cb250a5e2c62242c48107f21b32087c281021d11de22f8dbc88eb188c3fc42579dbe095c3fa4277837211d20d0c1a1162209da23ac1c3017611320d9cf2d036511be22c83f50c5a0eba236c3b507e10a2e093828b16020f5a231c5a10c3d11862ac903083af0aa433981d687df0fbc3b381051539002e005851682af002c0ab4459801625e2226c00b12b10fc600583f08867002c4de441d801626821fbc00b07ed10160058ae887f7002c58f43f5801625a21f7c00b15890fb6005894487c7002c1f743e1801626a21ebc00b137d0f5600589c08783002c5c643af8016270a1cfc00b16dd0e260058b6c8703002c4ca437f813a2cc216bd1f706020d92056c0ad01bd0b06226902d089d0aee17490b5007232d215bc6b90d76056204fc09f21890ac615890c284c3177c0a9421d87c2098415b821d0656397a15bc3371b090a86311862713c102ee00580ba8517002c27f41278016049a086c10d051502be51787f50fee3b343a5912d0db1002e54081b90016211c057429b84320fec1d6428b85822732144c2cb218909ce2d48a5d053a2b82130c45708d9096e00182b68133028404c40cd8006033210ac5551fb5015e02b85d70b96256a107c1cb05ad08365908b1b15222b4a101c6490d1907467ff81d11fc107e60fc903283d32ccc8718ad483af04d411c41d18aae11420d9cebf0bc9019666e80650da619441d7419b863e39e20ccc497222505ce34d8202806f00dc58b413f86da1bdc95c412f8e1604ba09cc4ed09d219fa07ec2c91b9d013e10c8ebe80433c7409f40178e460e241bf80fd04b61d6a008c37103a500361488f5080170044005800d070228e2006c0110016487409c8a3e80172a043db8011001a005c010800b0ef605cc4af400b80421dec00580af0966118c0d987bd0f7e1e6438e85d908c62a1c14d8a4d083a13bc4ec400d809e2a043db80110996008441084c9001a066c25981990bb2257a0ccc4cb00422084264800d0336118c6b98645226606cc3dd87a10966391c77380db1499008601080170042002c05781d112c206644ae41d1815e075c0d987bd0f3207a48dd81d1150907a605787bd0f321c8c3dd8ecd237616ec0e88a8683af11dc2318a788367135c1f6845914ed008601084c909960034005819b1c8e13240068a8508b21ef43df87990e3a45447cc861b07c629320ccc45909fa0aea0b9c5bf12c100460088173009e487409c896c82e700440cc84c905662a043db81d7015e013c90e8459036605cc5668acf09ee06fc4f04173960205ca0ebc28b099244cc7af8d7309920acc35b91ed02ea075a0e8d2c71de506660088199243a005a0ccc0af1c8e06620d9c3ed098d0666245896c825b098410640638ab603ea008c0631502002c008828903860fd2008c04f1ec613246b981c32312166432e82b30d6e1c1c13981bf042a46b42e391330366091c41086f503a20724265819b0c8a00442598459025a1eec3e087510fd206641ea85fd0aba1cc4723894a83a3405c8fc41999286083c4ba412d8bb2271a008c4cb0336074c259864508b21eec3d0801107ae0fb424a40118c8a1a0471b84590f821fa43dd83c10bf617f4284855d0e8609cc37a81d1019e118c2658405073e0c448e581e900221cc423082a1015210cc039819901b604b2230c4af14390f063d084630966) (q (ReplayFast.packedGroup 6 0xb7618b801085b30c5400842d186260042162c33900210a8619b8010852b0ccc008428d8abe0042000c31d0001012618f804885170dfc4c7414f863a053a13ec3290a4909e605b846c84e745641394277888a10ba04ac4af012909a613e809483930724367425fa0120252066c1810199053e0a2814e801f0adc007425da08647bc109419185be064404d4259864e004212bc3c3091e0efa123c4710021091616f913d0135090632c85948477416411d848106e908ee240821f0d5908961878126843f0dac09383f9233d01ee03d8010822f156403681168253352c09492a51a6d08768ab8f28842f36cc6c080eb1995084e10e836f0021083e1ee8010841b0e4407c41c9895a0252005c2f3002100061f1800b0f2200048cc41a389fa041a086c10d0299065e49092b9020504b631e82a11b3904a605b80b5196501fe03f8010824f0db40968010819f0da41cc801080cb019400840bb85ba0042057c4730251004605d876700222c9c0678b1d015e1ee409340cf8ece02ec06780af024d033e3b380bb163612e40578b25050e0fec0088b27094a033c06d90c50c8a018a057c76701760fec00885ab164d005e2348647097602ba008c017034602ec3b38011164a0a1c1068b1d01f61c843d0822f032e033a00bc0bb0ece0044592820d163a188c43140118392068c05d87670426294411483fb002e033c14f84ad041a2c7425d84c3041e2a4c0088268842702ec3b383fb22162c841068b1d002e0f2c06740178d6a02ec3b3820d163a102425d898307f607240d182d51526442c7718b2114a23c1490e911b042e2c648d48813002e43d20cbc0bb0ece083458e8197246218ac549420d8ece02ec1fd820d0842260c10981a308e6087c1128a930862034414184e70c4e193c3908725106a1744246840b14963b343a6879b0de61384039807901ba097436d86d903be4ac412c8db70e2e14f428d85f71021089605d8767041a0fec10981a308e612bc30d8225019e07c614f81f0844b12b41488f170d6a05ec8ee421f8ece02ec1fd84731b7a034425781f51c79084e10681c981761d9c1fd921d0391083605d8767164a0a1c1fd8b010346084c07d87210e563b344068a2b1526171410f80150419087e3b380bb091606ec590421381761d9c5288b25050e03ec3908ecd21de2c6a05dc1050175074e53581d2838702741c740bb838602ea104cbcf1df5080637582de83ff09fc37541f18c924a7487292a10fed074e0f88eb103a63aea0f8c1f10d061a2475441f19d661a1474e41d38d0e3a9a0e5c47d02561a8a0d1c1a316ee072c591827f03a62dc47658b5e83a7072c59181a316ee0e248858b75037629942cb8b5e83470e2482981a30712074c2d58b7483a72d6c4cc8f630b8e0a040e987ef16e1074e5ad899907121cd453282d916bd068e1c490531ec6074c2f090c50a9e171c0f88b7113322d7c1ec81af034609fc81f81f116e20acc017838924322a9413e8b751da2167c37a881f0772026410f920083e30e2439a81d394ca072c1688b22839704141c441c9820a072458c812b020a260c8048a930f961c943cd87270e1e027459091a7014e444430d927522a2033c4048b1c839316cc2d5839f0ece041459341bf892e12720dcc4bf0ef906c6365920c8257442c095419b87b647da094c62304ae1a2a067c0cf15a6041420240cf82522bbc06791d515d9033e0948aef050225c420280cf0982066c57181b1052a2baa0d8cae3080a033c36882810e6a290c7b190c50b8e49742588ae4833704a45778ae5019e066c20284ab24322a2c8628f630a9e1b4492e87b90566130435b86b109721c1c760840903a64464390419b8da21014862925d0cae3d8c2a784ab0d621ce41fe821915ca115c25c8ec108121c84310912b0f59033e14080cf15d613e40dd8a42819f2bc414080ce825310140828ad312e248743f18ae2824f2c8c5808b24819f3b2c57240bb81760e02042c085011601841b24095824e015e08381c300ae089404a80cf0252146420e90c503363f0c0d883e108060f3471b41b1844a0f5c12281f11e3e0fb43008ff70ac237f43788d2a833708941eb8d9f048a0fb430085611b8104a606780570515033e02b83d707ea033c66b83d4819f02541128519083a03441f08403079a36da04ac12908b20ebc21a8225012a204c88d8276812b015c1eb87230f323b3c87383d504821ad4152805707ae09e411d80cf0c363ba40a688090f6229fc0d88094819f08ec0e7828d0d6a0a94100925303fe3f0c7b280cf0eb241d42ab819b074e43ec303419b9012066c3b74129875e10d411282a500ae0f5c324829f0db220543798129029a0f842e581bf07da11cc0dc929d0ede17ac31383f5048a38ec7228d9b087e3f0c0679015256d06fe3248473221904a61eb822504ee0ebc21a829f0c921b6440a86f30ea6082412f83ed08de4b3487082450392186c87d4057820e04ac02b81cb07ea084c1d784350372113412382a5044a116422d814d07c210a41ea921d037e107420183ed058a04a222dc1b9089a0f2e2e683ca84270a9422c850510420f540a681db850e1baa0e5c12b00ae11640e5822503b60f5490e845b083a0ebc8e18a4b07c21acc21a87270e56186c24983cd06e61e14920841521d5076e0e591c303b61c84766875109da053406d900f0a5a) (ReplayFast.packedGroup 6 0xb6417945979ba20b446ea45939b6e0a846e045698b2615a22bdc4310ac61346045816d09a10cd67a382e7212e0ba42749197024d0cae19a832b00ad158e2bd856288df130c26f43a989560ea424f84de886310c423784310b2e34041688d0c85e70bcc692459b943e194c4f345999cf60fd41978d128b2f10c418b83251c9d164e2c98e3905b2387a2c9c2f105ba164a2b4ce271c320cb471241f78b1e07dc2b487548afb02d402b457b8afa0a542bd457d8afa0c4c12c8e508afb15f472c4595865a3a022c9ce1d063238622c3c2dd05b23a722c0c3191cd115f616c8e728af7158c18c832d1c9915de1b4856d21310a165bf8bb3050a2eb2199c333066a10ca2b2c56500ae043c1ec8b288acb159421983cd130d15961f283cf166d13462b28577062613422bbce1b05b2388a2b4c51f24b21a9a2b2ce251c5e0b4470e4563883a395c72783151cbd107620e8e7105ba3a1a20ec2d1064639e2083c41d020d0ef61de810688d711ac083419d833a041a2b0cf19020d0fee1fd810687030e0408343d187a2041a1d7c3af020d0efe1df8106813f027c083455f8dfe041a1eec3dd020d07160e28106822f045c083421f843e041a0e5c1cb020d005600a8106847708ec083455b8e9e041a2abd055020d154e88781068a7b164c08341918322041a0dfc1bf020d13362668106837306e408344d789ae041a242c485020d132e265810689331264083452f8d9a041a158c2b1020d09ae1358106846f08dc08341bd837a041a279c4f3020d038e0718106817b02f4083452d8e7e041a292d0c3020d147639c81068913122408345198b72041a186c30d020d0d7e1af81068a0b3eec08340898112041a27ed0c7020d13e68d9810689e346d408344eda222041a272cf9d020d138e7d1810689c33c6c08344bf897e041a23ec47d020d11ee23d81068903120408344c18982041a261c4c3020d0ff61fe810687f30fe408344df89c6041a26ec4df020d136e26e810689b3136c08344ad895a041a255c4ab020d134612c8e1888f311e408343ad89b2041a13ac1070aa612ac13a83ad02b112c61d9853f073d12be08384ab0a8e3f5c75f85e88367041c2558547036512966de8cd3093b03ac6c143df80c2416a082c105020d0dae2708106841f0f7c107805680cb0dac0324497907e1cbc5f94493820e049c1e383dc891f163c0e48586891b199c8cd439f873e0be2028c0511f89122e204845f0c41107620786fe877b0a4c8878f17077a18442ca420f841e107223cc3c908e206f41988e9c88e30b141978e6887930f24693446f86420c4c12c8cfc88db163c0e48f0083f70fdc0fd410589c2033a02bc057020a1d9c4c244678bee14d41b48feb06dd116e7e1900088b33a748f78e7c886b390471082dd1c590f2e1e58e65086a349a226d2db0b963bda222c50d0e663cc43b987d51ed20f941b7419d8a8e163c2c590db24b206721efc327066e043a169ce1b1c4605ac16941fb87be39720e4c1fb02d2072471b42d385e633c20fdc1fb02d215f429082d31c420cbc67d42d382d215f416984e11c790f2e1e5831b065e395221ac2f31cf907ee2bd81fa874f150c1d342fd80b20bf2218c4311cae33fc18d8e4c886310c419782f31ce110c668582d91a2d10be22090f2833b06741588ff4883b043c19b8432839315dc20e85210afa13a421981c9085e40a403d8d08885f14842be816b07ed07262be82d1064a15ec28e8577083a10cc19a8bad0a3e13a42178325066a40a40b481c907de189c67c41c983922ebc3118cf8885f05a40b58cee88530c94697441d8afa0c9c2bd8333135a2c042be832700ae15f419983270a3a147c82f89ae840b0814129440b87fe33ec71b8317054238b47ef8e40880b09b411c4403880a100c192832319e5101670d8cf1066238c2201cced0542387a1ffccfb1c420c9471b43fb89020d9a0b9c6a102e50fde1fb82d1062e34221fbcd15064a39521face631ca60c6c68343f187e239841628e6687e30cc41978e9a86230c4437243ed867e0ba21f5ce9d05423a321f1c3e31cca3a341928d2687c70f8c72e83211a110f8e12c832f1a3d074e0d281d31e510f867188e1b05ba388a0f8c47303e10f761e183dd06360c7474e43df9a3e0bcc73b43dd9a2a39dc74084e1058a39f21edc34d06962b2a1ebc3b3076a35c21eac3ff020f068c083422d8bb60ae2096c0d10259027e04f84d083a308b40e843d385be0c7c69343d1855e130c91743cb9a120b6468a43c99a560cb468443c39a4e34ac18c8d14877f442c5a543b980c23fca17bc053076a0e7c17b43af837e1bfa1d3c05504161fca1cfcf7f06d90e6600382ec810b021410943919b3e467c10941a383460e3e0828056834704140d14389848e01fc41a43818902164a11ec23d242d0dfe149805705660c32188c4f10dcd0206188808086eb0c442b2436f862215a21b6c31107e10da618883f685f30c4417c42f786220bda03bc31109c9004603b8010865f0cbc00843398ac60042198c33100210cb6196801080fb01f4008433787be004219ac3d300210cce1e8801086570f24008432988f20042193c3eb00210c96195801086470ca4008407580ea0042190c33500210c7e2338010863b0c94008431b8646004218cc32100210c5e18f8010862b0c74008431386360042179c3190021)))) (q (q (ReplayFast.packedGroup 6 0x263a046c00f0256068c046898f0b66273a046c1a3001e02344c88713130102362d98165098613e402b81a312de0a1c07d87210e563b343c4880d085202342eb81bb129d023625e8373053e05941ea81bf0dba09ac32283870d861222022c1ef01a1003e0dd857f02ca0f5411981390912023429581dd024e068c02280b305fe04040d88619001d01161ea8165011a04e4244852b01d206e402240e982a60472059c0e902390116095809b02ca15fc1ea8139011a077409381a304e63c74244852b04960b8c113920d0086011405984f5042e0a7432084950b360f3c2d289ee849705941ea813909120234295811c83bb122429583d502ca00e408ec4e508dd023609c8489046615fc09581650d020f542f8821306ca01840468f1d03ba14cc17f809b03461ba43e88ff70496248482b81d908be099408e850f1eee3cd41ba411d9b4e3a1c1c2811c84cb353c6ab8d491a8a356c28d814507d107762bf83d502ca0d941098061027212241198f2103461ba40dc824b0202186431a800f83ca003a09cc2330afe05941ea81390cc60774109836505ae1ba43e8830f01aa405c95b82f508e9077609c86630afe0f540ee84eb0a4e1d120eec139002a0f54858857f034608cc349816501c20bbc093815300860c3c95b826d0363070412541398afe05941ea813903ba130c27c80e103620bba119c16507aa11bc0b2857f09e60f5425583910466070493e423382ca15fc35583d509561d7c187855509e6066c21392b704de09941c8806101aa3d54119442782ca0f542bf84f30722070480b429d89062b2414e8427016e02d4658442b8d5619940cd43f187e239f42ca8e5487e3161c1f842c1897e0b021f8c5811cc902ce6a080b3016a02e4660432b87e20cac19b43cd9d0a3a6418b8d34866f16cc19b81a316722c041e68b3a866f068c1e385b308520a14594833702562cec942872b101a1c84766857f0da21ffc51590350b3e2a5c30d860d0912079c0dd85c70c8a09cc36b4429871e261a1e6c12b05090ad62568308850b068c3b38564850305942974201850210cc0d185650fc60802140c1a30aca08041e683e5135e10ac8ec42018402068c2b24201821e015c1ec8b8105020ad4214828523c21ee41008af2850b043c02b83d917022c041424429821e159402b83d917020a045c18eed17ad0f361e683cf08650fa629b85671f0201521f0c36b1d210c1e261810282e7102430e80f882cb0dac0b286a1090211f40b9844107c23a4468f8331060e39721f0c3e1060e08721f0c325064634aa10ecd09054239a20b9c36b02ca1a842408fc905d105961b5847d090208748f783e108ca05941f4842882cb087423284810116059422d817288cb11f4240821d23de0f840fd421d87c21204201847d098e12041f0821c888311f4263443d9baa0c8c6ee442f86d639da214cd951b220b446c943f186562e0c19b89b087c30fc4240836b07c2102e71b8e41062a38b21f8cf831b3d0e8e20883a287c311f424083068733165c6e9431389b612a2188cccd199e0c64664430586ee0de40ac83050045047684c8f0b02390c2625f847b09bd0ae62d88504836b06d40e3421d843a0ae416883231d01087672e821d1d210bee128840a85d7130418842e985d60c4c17483171a550bae7488e77063a347a174c31506250b76045840a812f025c1f042b99cba395418a8e68843b0b7473b4097812e0b441918e26812f387c18a8e18803b1adc00e84a922c2025c15c819385c2138a002c113000a064c6888d1b062a34a20c9c19305420c5c73f41939d1e0c7473a411386d600146978e8306363a8a002c0051a5e064c1978112832710a4749411386d63a8a03ac3850af9001610e8005032601d476b8e6b05d20bac856811285d73b5c70a82eb22fe3e946ed8eb700aa1cdc7988307097e10dc1d190ad1b7e357c6fd90b3004e141c274811b1e52076406942eb9dae38542558e9b06423a3c1c980d91d6e0bac8648245084e376a175c543097e12a42218ddb0416015439d87cd08ca36fc8508eaa85d300b4735421d8f8639aa0c9cc9318de148417d4075800a3414694802d8a420e640d24005800a34140168d2d21423342016c02d1a460a5468d8bf500ea3adc06c85551e52001c17440d989560e4c2174075805a348c14a8d1b17ea15743e184ab07263b5c6748075084212fc85684a90226110c0088cd480eb0914864842719a900b63e18307215a337c287843d19aa10ec75b843708fa12fc2108bf50aba0e8c65b8ed7005a33a408980550e6e3cc408d81d9002234b476d821c80231a0c06c4005800a0a841b58e92800b0fc4162807b00ea00441508e89000a3b5c70881930dda36ea0c9c4bf08420b141508e89190e01fc03d84ab07260ff425484410866110c75b828d1bae0e9c3078dbb21423a82002c8051c2214ec86482eb093640e46eb839d1af23a7c6ac8193011e0012183c309060e13a41cc43f1854215741f8836b1cb50fb601c83ec880b068c16f43139d020a8468a423984a608e4128412f84a61014128410b82163a3469383171cf9042e0858321063639da085cd150626347a06cc60f074d02ae6d1832d1b69001600280d9025d001608580050e1202aa2d0cfc3042d166674e8e6506463a32238c0d703710fd62a3848e87930f242388e9d06623992179c59907ea) (q (ReplayFast.packedGroup 6 0x66c1a6847b0fb61cc20dfc1850306138a0cdc3f9030604be0c2923b0a7901be03781cb025e3b5c0a08b130e6104be16481cb00de06fc0a08b13025e07241b58402825f05040e58b1300de06fc0978165079104be0a081cb162601bc0df812f090e0f22097c14104a2039c0e5814104a60944589806f037e3b5c0e9812f0336075c3e481ec83a705041288ed71f4a0aac11c41cb80de3b5c0a0808b003507260a0808b037e01bc1e4419b855208e2097c213018e05040e3406f837e05048f7854b097e04bc291806f018e123c063809e825f16340cd858a80df06fc0d28007002647bc84d8ed7095605048c5855700de0c1428f81a303923f0c09782dc837f05040e591ef097e06fa0e5d0ad028206c476b801a839343cc7d284bf09bd06fe7ef819b1fc506c6030902a833f3fcc109419b82ca13e20cbc2471b6502061b38430809714ec025927b088e02020c8c4ab056e3c840ac801306ee21820b9c4ad0d8d02fe1f2809d017d054e1c991370951054652d8b3b16aa2cc4262898e827f11b41fa91e68273152c24740b395ae2b7c1318ad4802b068c0a8812b016604e400490c51f4a191400a85df08ae1a0406384871ec210fc14b903f027e09fc130901900f6189434f83151a2904e609c801502562c045db415182a204ac59d415182722cf400480b308ae005406386bd02a104e609581a3002a16cc09c41518d02188c87382cd100e1e6c20f83231c6e3a5c87b8db6816702cc23980148167005406380b30012054416d815302e613340c88bb70c461d8c8db417382a600540638173032e0cdc04d84691d19065e06384c30a5d05ce0598009174a00540a98469016600245c1815105b626c404e81728323031c19b8e8c82a302cc00480c7002a130c27c852f08e63a347328337176e10945c140b3818e02cc25f84f9066a15ec06380b3097e13e419a84cd002a0f8c340806121a2074a059c0c7016647bc0a884d10861054605984c309f23d1a059c4c3018e13e406183352086158a00ac151002a02cc0078165018e0cd40a9c4c309f102ce0078165018e064200ac00f02ca031c25f87b9002a0cd419581530166065c061808b2052434427484950395065e06381a50616426c2d04153801e05940638152832309740a9c56309fe10c20a8c15103462ce20a8c0c704fe16cc5da8f630012091c1c48a1b02a23d84116852d1742121c0e4841d0915054676087230ec209fc9098b04827f1c444d7413996022cea074c0e909d63fd400485ee825b130c29e411d8b3a047401c812d05da065480c8fb508a2055481f88090d5a1642096c31f0809047608e82d9065a38b403090010616366208ecd9120020184824856881c7031c20040cd80161162063c3d507fa031c03d80cd048e3d1c02b80bb037903361b583d5018e01c423c83d507fa031c1b58071078e1f0c1ee40c787aa031c0e0808a818f0dac1ea860b07fa0f243e183c281870cd410940b389ea1f4c12040a5a3de0f2a04fc1650282022c052809f033a0afc1e582c91dba3b5c0cf817123ad027e0a0808b013e02960b2814108f2059434e81f721360f2a04fc16507923f2415f408d882e36a2037c1650a090086235878f1de500767df80c3243500269028ab3003a13042ef82b30012040c84281530f3d002615990c500de007401083d50c1a17742ed800f0256002426584e301fe05641ac80c10c2e04a412d808c80130f548628277004218342ed80a50012027a052c4c10d6e0dec189409f87aa008423d801d00de07040958289001e3d9407f9023025237a4046d1cb0a0101be1ea8179030e060c095802108f618342ee85db09821adc00790c505663efc17586170c7a031c0ac8fd5239e029200ec1a3001e00740e081790969007601081a30bbe003c0e0825109e20884156847b0982040c26d9085226a0072010c3d50346177c00790c5056601bc7b0876f0042094437481671f12049c18784a480430f5426082b30c1a177c037876f1ec206fc01090c50cd2176c229851d06be003c0e080cd013e023429885b705ca04b48f98aca813f0af493e8225207d023631e8aab2396084c01a808480df0f5430685dd03224834144812723e2406c22f8e3c801f0f540b2857f001e130428e87b9046e038c8f0920d033601bc244860d0dbe0b2c04f819702ce13ca037d20d1e6e47da007c00f07aa05940df82ab22c601bc279848904860884046406f82ca0f5400784c309f206fc8b1857f00de08fc215406f816615fc0b2800f02561ca4121806e816715fc0b283d5001e130c27c81bf22c613a40cd408d8afe05941ea84c30206085409f406f87aa05940df857f0256130c155916309be01bc90686f709ea19943ed848902a21902037c4e50109003e2bf83d5001e0234059838f023a167c30685c700de25bc462898080df04ac0378713131d01be00a8057097e05940df828723821c843918ecd0f121d849098991130e0a7c25e8373038206ec36e826b127e253c322847100dd0476007808d02560474891897e823b0f54059808d0256003c00a805701f21c9438e87210afe059408e89cf135e1acc25e83730f5a083420982db01ea01c4109411d81660234007801500ae0e3c07c87230ec21c843588ce10ef226444c384bd06e61eb420a820c81670234007812b0346026c05988c503fe2602059c96f03b6) (ReplayFast.packedGroup 6 0x12c014815b1b9101b608b853d01e5016666c8dd5054211ec02c87db1b9501666ea82a1067e3744015847b0076011c2ae8c450a76136c1d68fc301e637dc1be84a90276416c04983c08093336402482c500a70dac6ec404987f20d1419e8dd91ba2105c6f1859d03ea0822023c149028e37246e78dcb00da04f201fc345007e0cf46e8834919b216746ec849d082e3fb46f1403f9bb200fc0ca8dd1065a0c2c6ee403f9bb2336419782c51ba2377401bc0ed0949008621684231bb1007e2f3915080330b7c044809a801b3f4439e82fc8007000c096801f0346050401083e7033a479c01b800d0032261c2d989b0803310cc0a0819d07ce479c2e5899104fe0e22006c1a3003e000c01081410032003403f810b033a0bcc692839b063e011c16f403780fa000c0d1800d07a6007c0a0800d00420f9c0018019007e00dc023c0030032007c0a0802107ce11440d1819d008e14841ce84fd0b1615340e3817108ea498a023c01f0282008404f858e807f007c0a08021033a068c001801922f215341f3845101fe04040da4037806e0202010c003003e068c0068019024e01941cd839d004100f618f82de8043019409384fd0282471c147802100fa0f0a010c0d108660ce41888db9063636ba00fc003001a006400f8020806f3e6c01f81988043031c085401f800604b2009c3f90141000e0068019004204141b581a300460b840108165001a050400f801300061d240c181772456140c13a82510e61004e01184c305c211ec0a08037007a06a479382750212004c1d1403d803e008491440378042003400d401f8046059400f40238042003400c82e88043068c0a080230042013c25f80c702ca006401b8fdd007e1524304819905ba11540738250806f008c0a080210032003406381fa804705040b2858f0346007a010c0c706ae00f200fc141003e094412981cf07f2003425581c70552008c8128021094e156c0c58556804305040e382a9039e409425080470966137a00fc00d0282007c0e3802300420b8c1708037038e0aa48338589036a15240568234806f050456580471dc61d22010c01f0282071c0118037001a00641fc8081019e08c4771802100f21402011c2a907f206a40d381350266211404c85b102b2064c17080a30aae008c25381d4806f003467d401f87f2003400c837d0282071c00f81af0f0206a4029804919e200dc65e8ce3076a15141cf82f902521ddc0c18f151596336c1ab90991a1101260a083f9001a00643c0847b035a06a40248acb20da132490085248093006400681a900a605041fc878108f606bc1be8183037e061426580cb025212cc16381fd0a6610cc25b844b021a01242fc8d7c80a705046778e010286051c6f78e270a463dd200fc3f9001a006400f8cef1c4638ac02980790865014e2fb85f51c4e38a40c2822b1bde050c700401f801a007c67d403780b2014c67181a71979007e1fc837d009a01e400f8e33006e0f5c6b8839f05ee14cc2a084210cf6391201bc14118c6071c00681a7035604440c081bf05c606843a4401f80f201341fc837d096238da006c4c30282003480b80c5020600dc04581a305560594128835906c647d40df801e806f050401b40c58282022c81182e3206e138c2de8141001a068c0e3404f82ca121a01ec00f0ae215d4027400d828201bc255808b061200340a0808b00de130c157803d07a2040c02e8921204641f417183ab0ab6129c06281710312088c00f40c586c60ea201ec4c30282022c01e814100b641f40d3801f001b05040068037825a022a006c2c9028200340b2825304a2073c154808b06b201bc77085b1092100360a080c502ca050412884e904a6073c154808b06b201bc03880330ab6129c812800d0c7200dc13d8457106903160b28251075a0aa493b40a189560c22037c3f9011500f61b1853c803301bc00c833f0259006603780a1003200f4270849f094e031429e8559028205941ed82c92041031603780a10b62138a00cc0a100de0fe400c834106960ea200cc0a100de048417080c505fe156400c40c5895605641bb829a803301bc00781a3028204840d8803d1596094417080a105c60fe425580192476407c0c885550556037c11c401980de003c0d18141024206c401e804705c2028419f85190c720b8c10c85550606031400c8411019103160a08acb008e008c06280c989860e82062c251019203141338204824301bc050803d09c62f4c00d84e1093e0d3429e404f895605640278588814301bc1fc80a10242152c1a582b8824305041dc80a1007a01bc1fc84ab042611ec3ed818b1d7e0484004922b0aa206ec2f74121808e2b2c0b28141059205e40c38069038d011e0238496814305040d8803d00de0d0425583f90146028419f82e1072e04843ed801a824312fc96c8301056e0b0a01ec1830079032e25581590b620d4a01ec03d00de0cfc1fc812e807b050403781cb03360fe40918303007a41f4109403d828213a4181803d0d5205940a0818d09c20de425181a304a60944090817f043615bc011403d8d520fe427185570dde00f40cf8379024a059401181e102fa032c10d82a504a1048e03783f90396066c0e4815902820fe429484e303a6059409181a304a5074e16b819e839312ac0e441cb87f212ac2a583410a4605640e4c3771d7e06342ad419b80de))) (q (q (ReplayFast.packedGroup 6 0xbc68f8d3119d634d419185f71a120034699850b0d060fa40118f330035003627484f502ca455c31c848705ce12b42b083950871001600080051a3e34ac010854b001a3d1c1fb4021800a34ac00381651a3e00841fb8f831fba05a46cf4021800e05940028d2b091e347c00a820719860edc3028d30801b347c27a854d0a8e152c2a4800319d634c468a83cd04160ecc216800c800b001c0028e9100423e0c6db4021800e07ec7d28e991dae38340d28e5d0056000403f8db700aa0ffc069873702c6076479885171be900160038005004205940fd81390a960c9401482071aea0edc3028e6c805307ec0b280150271008618b80071f0605946cf8db102d23f7a002c325043a00143768592800b0c9410e800702ca000424382e9005e12fc21d8437215a3acc1d08dfd1dae00840024007800e009e08583e3004e00a40168e91064234aa016c2c5052a347a014c10b07c6009c1f58d26804f47bc25f84df09563d1a010ce170a2a07ca003c0070792000425290a10086091c1e480c7005e349c7538e9d063a01fc03d8e7d086645bc08985f31d4a216420090391c26036421080111d51001e00382f1006e0f2a003c0010052008401380071e5d00a673e91ef0842031c09c86811a4e00042ce807f0d2e1a747548ea70c1e3b5c1d38e12804f031c5d383cb0272029425f84a50b3a1a5c6fb844e804303ac68a400180023754063802107f2009c6ee80291ba63cbc09c830b000e059466c8dd9065e2e9c6e840298002375401083f90052336418d80528053009c6ee80011baa008402c806e804f00046ea80530002375401083f9065a0c641628dd11ba6065466c40219b06008466c80351f82008466c81671b9d00860138071094a00846ee80011baa01c401f8dd3004e01946ec919f1bc600b46e4802902921f141d887d4805b009c0108ddd00023754038803f09fa0192010c0011baa031c01083610801009e000836b1ba900860008dd5018e3114200834706ba16740b480fd038e00840b8869708ba0a3c03440219ba63794228802105bd000601682850002374401980270682374c00a83b30c0a3782013c3c7000237440198049005a009c6e98127009a00541d983b51bc2359407084e9035e03a2013cddd009a00cc0008dd1068633640248dd9005a0f1c2f884a50086467c01d80471bc6351c28586890172009c03b804b0fae372c3c9811706d2137c1c38f371bbd01360168284806700b40008dd1006637741508315052a33646e983ed1bb100ce01680011ba2413c3e18cd9062e374a016c0011ba200cc026802d1ba60c5c66c809100b305b46e7402d809a00cc000802d1ba1013601980011ba23774150831519b2411c6e9403380023744024812c800300cc00082db078e0c941cc830b19b100ce02c8cd90002016c1a58dd300da37840b2803305b60f1c02683b51aca18140d784ae809b01b46f0804d00660df400082db078e00540d984af056201d46e490990eda1dc47b7879305f209e42a28d65034e372a03ac06d1bc21b7c000852302be1b8a036c04d00660df41d9853f0962460c05c87771a8e3c540c190991b91016e02c8cd90066004c1be800105b60f1c29e80810a0a045c33c8dcb1aca02dc12781851b910166019800106c604b2019c28500fa000402c803300b6160c7fb8d8280b301f412c806d1bb100ce6b2834f1ba60ed400a82848003377402c80011aca01d40198d468003377402c807d000211846e5853b00c20a1427d85f11a8e03547d881451b91000602c807d1bba374c29c82850be2005400083b3076a351c6f08d651f6205040d7901680b30f1c21e8ddd05b6022402c8d470756156c05c80b5093e0de466c8d650a7a06141a6805b016237246e981a7029e372a019c03300010226044805980b20002044c3c7087a004c1be8ddd05b6351c2ad8f5704fa0de43b885f70f2637841b680891f86360a044d05b1ba60ed47f48d6480b33774019c5f90316377a000c0010066016402b84330706377c00a84fb1aca0edc3018de080b300040198ddd0a1a0f1c21e837d0aee3724009837d1bba01646b281571ba601841ef8ff31bc20504233405982ba052a019c3c7087a377466c807d00560df47b4856d06d100061e3843d1bba0b6c019837d0026000466c80cf005602dc6b284cf1bc214d409d87db00b100061e3843d006604b4019837d1bba0f1c21e834d1ba600041d983b51bc2359402d8fd480670f1c21e807d00660d3414280151ba60ed4044403380fa00cc1e3843d05b60d94030901b1b9d022627d8d6480fb3364044807d1a8e02dc6b28fb31b05022666c80570706377c03e818b1a8d01f605c838500ad01b61e3806d07da374421e8fab1b9d01b61e38dd307320c548278ddc80b3051c6e5404986b233646c183511baa0cfc6e983571bba010c02c8049017202dc6a38fb31ac9016602183ad06a23754622805901721bf46a3405986fa0cfc6e983571bba14e41a88dd500b2377c28485f90e060da46e487950fb20dbc0a088551b9d016602183ad188a37dc1d04049a1620bbc6e485270e0617e46ef403f99b20dac6ec803f058900ee02480590aba084c6ec8cd91baa0a8401d804700da372c03e8013074a3f0c0688f231bbe416c30a8de50bf21834343845f178101f66ec8cd905423ecc8cf859d1aca378c05b86890a16) (ReplayFast.packedGroup 6 0x1ae01f8a5680d300fc5a54067807e0fba032c3d90001016e01f85ea80af00fc0874039807e2d32015c039005d000601f87670346015c4c680650da210cc2398513000200ac16f847b130e36f42e580d11d4a02540f582290bd500ae0d1876700ca015c4c6851305aa258c04a861b005500063b381a300ae2634289800100b5015e01f84c30002015c0d1876702ca0194359843308c6263c140825f078e258c06891c31b7a1c8439389870f0a12f4030821080b705cc02d406583461d9c4c8803f0002015c3b3804d131e118c219405b807e000402b820f0176091c02d40618b3e011a02fc0bb00b706f472e403980d6003a017c02f092500d6005831f1cf9003e261803480031d9c0d18001131a48742894001898600041c08165029a068c4c3800b063e00148648e7c8003004c00080e7000900060d1805f029a016c4c882b3000226340b280bd001a00c4007898700163892000c96f0d02016c4c882b300be053406d8039131e09a4000824d0776367a01cc05f029a25bc32580db0071017e02d89910f72263402f83f908f60d7c289405f80b6264401f87b9131a10cc146837f059a263a02dc03f00b6059421981a3130e172c25e896f00c20034032825f00bd019612380d11b2d017e01f8987097a0a7c21985cb00bd0186261829f090a017e4c792890db5016e01f84330346261c2e584bd12de0a7c36d88150de6016c009911f0299016e4c6832900b50176009800480b700fc4b78433131a0a3410140598d6a1fc202ac2ab060d014e169809680a3059430a4031834600c2027c47b0f150136256882a809705947fd400980121622024c00913e9011e256882e807f0704004403d8012409201dc1650d5500e605782551dbd00de03c80be806b14f4002401783b2470c395880d078a12b4417859f006a13b4362801705660c3200bcb330b3e00d4276861b006e2cbc14181d9002e0b7c06884730ba236f406b847b000900de261828302ca04ac140810f078e470c00f92750e420b7c56a87890f7220240738b33014e3fec59482f10b96095a01ac61f166100ce14886b5047a4772016c167204100ae00f8255223900260dd8008804f03046cf4015a13606940338306801f432424d83068013068c004800f002a1d9c4fc4015801e00ac00a80270ece2742013c4bd21de02a42eb8114801f1d9c0078009005611cc016400f8986031c01a852f001e00243b38b51050e00ca007c00f004d00d63b38035006e2c0409589f6806f00d43b3845700560024016cb01257e1c64766812b16aa00b452d40358ece05942f8800900660a1c1df8b50806703ec2068720805b43bc00a402b804e003c004802d00562632016c009005604ac289402b826e1692013c08b018e009c0028165009e039c17d4009818e0024862808b004e001421f804e8033003400784d70032004c1004019805605940038018805705941d7401982ca1442006c165003200ac01681270ac600e4043805d001900c63dc803c805b059400c802b005a00be1f8884f000900b61e3802b003205941ee402b80564324002402b803200ac016819502ca091c2cc402b805e059c00c8165018e00ac200402f811600b600c8165005a00a4015c4bf0956137c017800508f2110c85540298802030a00cc0290d3a00ac00c81691ff20c7c2ae81651a4e01fc066894280570e3c015402d82ca031c013402b9ff2059401380e302ca3fe401380c7086605a43ab83c70f721574001894d1286113449f40299ff2059403d82471a4d009612f82a28047102422f8418804337dc2af4011802a2cda003c0111c7a00141a180111c420d2471b834f1c8201846cf8ff7028200d400380d51e7237cc704853b0062143422f80d1029a0764222811a8023001c00882c908be0b7a008c00506860d2437480611fee36f2003c005069201841a1834f002606e40038ff7010a41f47f98dc1004a367c3ba8db71b5236246a18d8f050a0e1429d81450be204ea003c0050106001c71e80612035001e2398005010601841a7800720363902003c141000a0d2418484ad0372004c0308343000e3a3473282850be201dc3ea8f311c7a464c0b08df8800f001404180072036367a003c083028203cc003901b1c41001e286800724f601dc29d85f1040238dc3ba8e0c800f1f5478a8417000e3a5c71b869321ed001e1428f57001e353487b8d62800b00147e48011001a001c0028d9f006a0fcc21a4011801a0dac002808b02da047471e400d800a022c006816d000e38dc1858e2d05a23882006c005011600340b38e36801b001c002808b001a0c8c0b38e20801b001404581671c81001e002808b02ce00140ca800702aa102a003c005212e001401c808700be022c0a09019032a0dac8b5837d073a001c006842109fa0bb428382471d4639f46bd8e131d3a35746fc8539011e0464382872d0bda3dbc02882fc801b137426c8005032a0dac8b58001048a00bc18f8e7d085a3aa40a98dbc800f0554002c00706d6001c00080050aba0ba400680211a3e0c8c684855d05d2059424390ad084210ec69a8ed71e52006c6758edb002234ca010c00106620a8472e8fa51d3200848ca8e9680430a841988e5d215a37d40a48165090e108476b80111c190036002855d05d2001c00084e9001a0cc41508e5d2166164a006c55d05d215542ac855109ea)) (q (ReplayFast.packedGroup 6 0x2488f80d715aa015402c8ee3014e05bc76a8a528017186c2a94009800a191c25d8ee700c63c3412a9144800f001400180090652005400380050006002403d8329013e003a003c0070016002484b808b0006027c05b8ff901c6014a004c47b00020044009804f001205ac0b4859c8027001c009801108f6000435a802d056a0d2408391871b3d004e00084ed08f6004400084a508f612b410f82ff0151004600080470016000435a84ad0b5e05ec04980010526154c08080e7103a42ec8d081e51b3d002e009800a801b4874000c767002e002c00880030002004c1fc8005000e2d5416f8647167601942e5800c8003004400b8003166200044fb81b702a1005e0088b3b000a000c032800b002e11cc04c847b05661adc00c83f91b660074068804503f2132c14792031c6a021c0654019800600441458b3101f2000439389f70e1e02240db8a5a802f001416f801105663d8c862854f0132005c16a8a9e802f001c07b400b800a000c194807b013e002c00a401196020012006ce9500fa3a62005d049001d000e3b3800500062c0401c4003800a1d9c026807300161c6c3918085238603ec02b806704aa3bcc30d862f223a000c0f882df0092006c036400b800a1d9c026807308e6023c024800b102a06dc00890ef00d5002e002876708e6023c024804d00e61e6c786801700320b7c00680f101ae002a00dc11f05260aac0e780e70ad600cc91c8130803308bc277806c801700143b384730526006430d86c91de6167c02b80750016004200cc00508f61bcc3cd841b080e490c7d34017800a1e6c3a6847300ce03d4078828313ba0b542738627053201c40e681df01ba1c5404b400d800a0ca40064015800a027c14683e11d390026003846b0011003e0e28d1e801b01ec07a400b813a1e1c39580f8800b068c3b38007167200340078b2f000a0054392879b0e420b7c8a8861b1de62d4430f859f001500161fc8004802b068c3b38007001e2cbc8db921d16a1003e00381a30ece01a459c8091001d00360d18767000e2ce4034800d165e13dc007c08516a21c9c3c2806101390036009800d000e1d9c0d1809501c62cbc03d8b3900d2019412382bb00bd00363b381a3000e01ec59c806900ca003402e8d1f1b6e0394800400d83461d9c0038b3900d200ac02e8b5301ae039c56e8a91102a1c7403d824701dd001e3b381a302ca001c006807b002a003c00b82471b7a116c0e240178022027c0b28017032d00560088b2901c6118c0568b3a801f00340d182df063e003c59e8409223e009456b8b3b224e0064918400d8346003416f8015001e026c59e8b3b050e447c515801f15ae00663158a96802b068c00682df00222ca423180311675003600880131652118c59d825f152e00044f884ed006e186c93a8ad6800f1d9c01180070026001c0b2805d020200bc00a800d20920f2a006c00d004d005e22d8fc3002e03047c4840f0581005e04081a50425001e0b280af000e003407183350af6005c22d8fc3034a00a200bc07b19e236cc18580aa800f001c05680af02ca068c7468db701e6005c6aa8e5d06b60a2a00bc01702ca03040ca801909a5005e0b2801706ca0fec2c29064802f03040218020800f05940d1801b01a2005c073804b000e129200dc1a3006a097c00d803b00de068c01e828719a60d5441a835b1b5100f601c80b9166100ee02489ef012227da00dc5c504be05940d18fc320ca00ec0f190c1007a01440e8801b009227bc23189f6807b05940d185790ae60d1c34b82b708a2040401e403ba0ca3f0c07985c504be1ee40b281a30b3a03fc0808f65047601043ae8f41016a0a3c0ba80a3031d00d60b281a30b0a00dc00b82491b3e08ec2ce80070106008200bc7b901a2005c01a40378b0a090c24640179456005a01aca9500ce2a24550838b0109005e0b28dbd015e0a0c00b91c306e601d401b87270b3e1e141c6804705b600e40468034806f01fc869809c8047008c0d182df09721d9c01b803b0d7a0a1c0488a2b236e007c54a87210c363b343d081e7016607a406d86608077059422f802516620a2c04287210676302c0798c2c804b059401240378046068c3b3803700ca0b7c0b28005001e0fe404d8b550b96447c22f8adf1b663a2c068827100b500de8db872b101a45ec2cf87250f361c840d182df000a0fe4005c6b100160a9a011c1a305be059400280370142015a005c3710016008a01bc45f010a1c84647833a800b02c400240358f7202bc0b28db71b8e370c07180351b8a17cc6e08579068e0b3c320403580f201dc320403184be05940688476801f47843dc8165017a003c03d85e30062349a015c36b07f200aa005c2db0aad001600282df2192002c217803480570294015402f801a059401784490075000601b8000805b00fc0164029807e00a205cc0bf000102ce0598000816f00fc09c40b5807e06d2058c03f066502be01f8284815b130c14040a989860ef2052c03f027d028e01f901c8143130c1c0409f864e000203dc07b000102760e180008137130c2424099807e126204bc47f0001025635780008127130c26a409184c60002047d2bf0001022694f8000810f130c5a34085a516000203fd1a5000101f601f8f4280f300fc77f4077807e3bf203ac09d000101ce01f8b4e80e301cc000406f80f20002036c03f15b5) (ReplayFast.packedGroup 1 0x34600343b380010526001c16f8003010a1c943cd800b22a1000e002800705be000416a86b500062a540268b330976))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24286 : (runProg 6 (evenMask 217) (s24286,get4 s24286 0) p24286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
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
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h42 h64 h72 h76 h78 h79 h80 h86 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u42 (R u14 (R u12 Z472 12) 14) 42)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s24286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1356,Z5377,Z1356,Z1356⟩,⟨(R (R Z2079 u72 72) u103 103),Z6052,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2867,(R Z7579 u28 28),Z2867,Z2867⟩⟩,⟨⟨Z164,Z4430,Z164,Z164⟩,⟨(R u29 Z1504 29),Z5578,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2285,(R (R Z6600 u64 64) u128 128),Z2285,Z2285⟩,⟨Z3052,(R (R Z7786 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4639 u103 103),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1800,(R Z5682 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2518 113),Z6841,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3357⟩,⟨⟨(R u88 (R u86 Z1132 86) 88),(R Z4848 u72 72),(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,⟨Z1931,(R Z5794 u103 103),Z1931,Z1931⟩,⟨Z2672,(R Z7180 u10 10),Z2672,Z2672⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4002 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1396,Z5403,Z1396,Z1396⟩,⟨Z2189,Z6160,Z2189,Z2189⟩,⟨(R u42 Z2952 42),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R u86 Z283 86),Z4519,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u29 Z1568 29),Z5607,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2320 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3098,Z7824,Z3098,Z3098⟩⟩,⟨⟨(R u86 Z926 86),Z4702,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1826,Z5713,Z1826,Z1826⟩,⟨(R u113 Z2551 113),Z6863,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3451⟩,⟨⟨(R u88 Z1177 88),(R Z4871 u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1967,(R Z5825 u103 103),Z1967,Z1967⟩,⟨Z2748,(R Z7248 u10 10),Z2748,Z2748⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4031 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1446,Z5521,Z1446,Z1446⟩,⟨Z2229,Z6276,Z2229,Z2229⟩,⟨(R Z2997 u106 106),(R (R (R Z7722 u28 28) u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4551,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5641,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2411 109),Z6746,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z989,(R Z4790 u72 72),Z989,Z989⟩,⟨Z1847,Z5740,Z1847,Z1847⟩,⟨(R u49 Z2589 49),(R Z6915 u10 10),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3512⟩,⟨⟨(R u88 (R u86 Z1240 86) 88),(R Z4896 u72 72),(R u88 (R u86 Z1240 86) 88),(R u88 (R u86 Z1240 86) 88)⟩,⟨Z2001,Z5857,Z2001,Z2001⟩,⟨(R u86 Z2779 86),(R (R (R Z7282 u10 10) u64 64) u128 128),(R u86 Z2779 86),(R u86 Z2779 86)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4294,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1477 29),Z5545,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2248,(R Z6516 u28 28),Z2248,Z2248⟩,⟨Z3032,Z7749,Z3032,Z3032⟩⟩,⟨⟨(R u79 Z551 79),Z4587,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1750,Z5662,Z1750,Z1750⟩,⟨(R u80 Z2479 80),(R (R Z6805 u64 64) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1029,(R Z4825 u72 72),Z1029,Z1029⟩,⟨Z1863,(R Z5767 u103 103),Z1863,Z1863⟩,⟨Z2646,(R (R Z7026 u64 64) u128 128),Z2646,Z2646⟩,Z3615⟩,⟨⟨Z1335,Z5350,Z1335,Z1335⟩,⟨Z2044,(R Z5964 u10 10),Z2044,Z2044⟩,⟨Z2828,(R (R Z7394 u64 64) u128 128),Z2828,Z2828⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1360,Z5381,Z1360,Z1360⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6072,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u88 Z2879 88),(R (R (R Z7587 u28 28) u64 64) u128 128),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z191 u76 76),Z4462,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1527 93),Z5587,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2293 u76 76),Z6640,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3066,Z7798,Z3066,Z3066⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4644 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1813 u103 103),Z5694,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2523 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3384⟩,⟨⟨(R u88 (R u86 Z1136 86) 88),(R Z4853 u72 72),(R u88 (R u86 Z1136 86) 88),(R u88 (R u86 Z1136 86) 88)⟩,⟨Z1943,Z5804,Z1943,Z1943⟩,⟨Z2676,(R (R (R Z7214 u10 10) u64 64) u128 128),Z2676,Z2676⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4008 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1403,Z5407,Z1403,Z1403⟩,⟨Z2203,(R (R Z6192 u10 10) u28 28),Z2203,Z2203⟩,⟨(R u42 Z2965 42),(R Z7700 u28 28),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z310,(R Z4524 u103 103),Z310,Z310⟩,⟨(R u93 Z1590 93),Z5619,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6704,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3102,(R (R Z7832 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z941,Z4708,Z941,Z941⟩,⟨Z1830,(R Z5717 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2555 113),Z6869,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3456⟩,⟨⟨(R u88 Z1181 88),(R (R Z4878 u72 72) u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1972,(R Z5830 u103 103),Z1972,Z1972⟩,⟨Z2762,(R (R (R Z7256 u10 10) u64 64) u128 128),Z2762,Z2762⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4039 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1454,Z5526,Z1454,Z1454⟩,⟨Z2235,(R Z6408 u28 28),Z2235,Z2235⟩,⟨Z3006,(R (R (R Z7731 u28 28) u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z447 65),(R Z4560 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5645,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6755 u10 10),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z1005,(R Z4796 u72 72),Z1005,Z1005⟩,⟨Z1851,Z5746,Z1851,Z1851⟩,⟨(R u113 Z2603 113),Z6964,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3563⟩,⟨⟨Z1254,(R Z4900 u72 72),Z1254,Z1254⟩,⟨Z2031,Z5861,Z2031,Z2031⟩,⟨Z2792,(R (R Z7319 u64 64) u128 128),Z2792,Z2792⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4306,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1486 93),Z5553,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2252 12),Z6536,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3037,(R (R Z7758 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R Z562 u76 76),(R Z4592 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1760 u106 106),Z5667,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2506 113),Z6813,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3263⟩,⟨⟨(R u88 Z1033 88),(R Z4833 u72 72),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1867,Z5778,Z1867,Z1867⟩,⟨Z2651,Z7089,Z2651,Z2651⟩,Z3619⟩,⟨⟨Z1342,Z5357,Z1342,Z1342⟩,⟨Z2048,(R Z5988 u28 28),Z2048,Z2048⟩,⟨(R Z2836 u103 103),Z7494,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1383 u28 28),Z5387,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2133 u106 106),Z6092,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2921 113),Z7613,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4475,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1533 93),Z5593,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2306 45),(R (R Z6652 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3080,(R (R Z7807 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4676,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,Z5698,Z1818,Z1818⟩,⟨(R u49 Z2527 49),Z6851,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3397⟩,⟨⟨Z1148,(R Z4858 u72 72),Z1148,Z1148⟩,⟨(R Z1949 u46 46),Z5810,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2680,(R (R Z7238 u10 10) u28 28),Z2680,Z2680⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4014 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1408,Z5411,Z1408,Z1408⟩,⟨Z2211,(R Z6212 u10 10),Z2211,Z2211⟩,⟨Z2983,(R Z7706 u28 28),Z2983,Z2983⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4536,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1594 93),Z5624,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2382,Z6715,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7841 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z971,Z4719,Z971,Z971⟩,⟨Z1834,Z5723,Z1834,Z1834⟩,⟨Z2574,(R (R Z6880 u64 64) u128 128),Z2574,Z2574⟩,Z3491⟩,⟨⟨Z1186,(R (R Z4882 u72 72) u103 103),Z1186,Z1186⟩,⟨Z1976,(R Z5834 u103 103),Z1976,Z1976⟩,⟨(R u86 Z2770 86),(R (R (R Z7264 u10 10) u64 64) u128 128),(R u86 Z2770 86),(R u86 Z2770 86)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4046 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1464 u76 76),Z5532,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2239,Z6428,Z2239,Z2239⟩,⟨Z3017,Z7735,Z3017,Z3017⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4572,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5652,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6759 u10 10),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3211⟩,⟨⟨(R u88 Z1020 88),(R Z4816 u72 72),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1855,Z5750,Z1855,Z1855⟩,⟨(R u113 Z2613 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3572⟩,⟨⟨(R u93 Z1286 93),Z5329,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2036,Z5865,Z2036,Z2036⟩,⟨Z2801,(R (R Z7361 u64 64) u128 128),Z2801,Z2801⟩,Z3774⟩⟩,⟨⟨⟨Z141,(R Z4390 u103 103),Z141,Z141⟩,⟨(R u93 Z1492 93),Z5557,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u42 (R u12 Z2257 12) 42),Z6556,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨Z3044,Z7769,Z3044,Z3044⟩⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),Z4612,(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28)⟩,⟨Z1765,Z5671,Z1765,Z1765⟩,⟨(R u113 Z2510 113),(R Z6831 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3331⟩,⟨⟨(R u93 (R u86 Z1070 86) 93),(R Z4839 u72 72),(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1871,Z5783,Z1871,Z1871⟩,⟨Z2660,(R Z7124 u28 28),Z2660,Z2660⟩,Z3635⟩,⟨⟨Z1347,(R Z5365 u103 103),Z1347,Z1347⟩,⟨Z2052,Z6004,Z2052,Z2052⟩,⟨Z2840,(R Z7518 u28 28),Z2840,Z2840⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1391,(R Z5392 u103 103),Z1391,Z1391⟩,⟨(R (R u42 (R Z2158 u10 10) 42) u46 46),Z6132,(R (R u42 (R Z2158 u10 10) 42) u46 46),(R (R u42 (R Z2158 u10 10) 42) u46 46)⟩,⟨Z2942,(R Z7688 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R Z244 u77 77),Z4503,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1555 29),Z5602,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),Z6668,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3088,(R (R Z7817 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R Z906 u22 22),Z4686,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1822,Z5708,Z1822,Z1822⟩,⟨(R u49 Z2531 49),Z6857,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3432⟩,⟨⟨(R Z1171 u24 24),(R Z4865 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1960,Z5814,Z1960,Z1960⟩,⟨(R u113 Z2719 113),(R (R Z7242 u10 10) u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4019 u72 72) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1412,Z5512,Z1412,Z1412⟩,⟨Z2220,(R (R (R Z6232 u10 10) u64 64) u128 128),Z2220,Z2220⟩,⟨(R Z2993 u106 106),(R Z7712 u28 28),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z366,Z4543,Z366,Z366⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5630 u103 103),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2393 45),Z6734,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7851 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z984,Z4731,Z984,Z984⟩,⟨Z1838,(R Z5729 u103 103),Z1838,Z1838⟩,⟨(R u49 Z2578 49),(R Z6901 u10 10),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3501⟩,⟨⟨(R u88 (R u86 Z1229 86) 88),(R Z4892 u72 72),(R u88 (R u86 Z1229 86) 88),(R u88 (R u86 Z1229 86) 88)⟩,⟨Z1996,Z5853,Z1996,Z1996⟩,⟨Z2774,(R Z7272 u10 10),Z2774,Z2774⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4274,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1470 29),Z5539,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u42 Z2243 42),(R Z6496 u28 28),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3028,Z7742,Z3028,Z3028⟩⟩,⟨⟨(R u12 Z515 12),Z4579,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5657,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2468 80),(R (R Z6778 u64 64) u128 128),(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1024,(R Z4821 u72 72),Z1024,Z1024⟩,⟨Z1859,Z5757,Z1859,Z1859⟩,⟨(R u113 Z2617 113),Z7017,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3591⟩,⟨⟨Z1307,Z5338,Z1307,Z1307⟩,⟨Z2040,Z5869,Z2040,Z2040⟩,⟨Z2809,(R (R Z7382 u64 64) u128 128),Z2809,Z2809⟩,Z3799⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4416,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5574,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u12 Z2262 12),(R (R Z6568 u64 64) u128 128),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3048,Z7776,Z3048,Z3048⟩⟩,⟨⟨(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R Z4627 u103 103),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨Z1788,Z5676,Z1788,Z1788⟩,⟨(R u113 Z2514 113),(R Z6836 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3339⟩,⟨⟨(R u88 (R u86 Z1124 86) 88),(R Z4844 u72 72),(R u88 (R u86 Z1124 86) 88),(R u88 (R u86 Z1124 86) 88)⟩,⟨(R u109 Z1906 109),(R Z5790 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2668,Z7153,Z2668,Z2668⟩,Z3647⟩,⟨⟨Z1352,Z5372,Z1352,Z1352⟩,⟨Z2067,Z6020,Z2067,Z2067⟩,⟨Z2852,(R (R Z7551 u64 64) u128 128),Z2852,Z2852⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1357,Z5378,Z1357,Z1357⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6060 u28 28),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u88 Z2870 88),(R Z7580 u28 28),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z183,Z4436,Z183,Z183⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5579,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6628 u64 64) u128 128),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3054,(R (R Z7790 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4640 u103 103),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1801,(R Z5683 u103 103),Z1801,Z1801⟩,⟨(R u113 Z2519 113),Z6842,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3359⟩,⟨⟨(R u88 (R u86 Z1133 86) 88),(R Z4849 u72 72),(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,⟨Z1936,(R Z5795 u103 103),Z1936,Z1936⟩,⟨Z2673,(R (R (R Z7187 u10 10) u64 64) u128 128),Z2673,Z2673⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4003 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1400,Z5404,Z1400,Z1400⟩,⟨Z2197,Z6164,Z2197,Z2197⟩,⟨(R u42 Z2958 42),(R Z7697 u28 28),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨(R u86 Z292 86),Z4520,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u93 Z1580 93),Z5611,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2322 109),Z6692,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3099 u128 128),(R (R Z7826 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u86 Z927 86),Z4703,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1827,Z5714,Z1827,Z1827⟩,⟨(R u113 Z2552 113),Z6864,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3452⟩,⟨⟨(R u88 Z1178 88),(R Z4872 u72 72),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1968,(R Z5826 u103 103),Z1968,Z1968⟩,⟨Z2755,(R Z7249 u10 10),Z2755,Z2755⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4032 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1448,Z5522,Z1448,Z1448⟩,⟨Z2230,Z6284,Z2230,Z2230⟩,⟨(R Z2998 u106 106),(R (R (R Z7726 u28 28) u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4555,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u80 Z1638 80),Z5642,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z6747 u64 64) u128 128),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,(R Z3183 u46 46)⟩,⟨⟨Z992,(R (R Z4791 u72 72) u103 103),Z992,Z992⟩,⟨Z1848,Z5741,Z1848,Z1848⟩,⟨(R u49 Z2590 49),(R (R (R Z6916 u10 10) u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3536⟩,⟨⟨(R u88 (R u86 Z1242 86) 88),(R Z4897 u72 72),(R u88 (R u86 Z1242 86) 88),(R u88 (R u86 Z1242 86) 88)⟩,⟨Z2002,Z5858,Z2002,Z2002⟩,⟨(R u86 Z2780 86),(R (R (R Z7286 u10 10) u64 64) u128 128),(R u86 Z2780 86),(R u86 Z2780 86)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4296,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5547,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u12 Z2249 12),(R Z6520 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3033,Z7750,Z3033,Z3033⟩⟩,⟨⟨(R u79 Z555 79),Z4588,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1751,Z5663,Z1751,Z1751⟩,⟨(R Z2482 u128 128),(R Z6807 u28 28),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3259 u128 128)⟩,⟨⟨Z1030,(R Z4827 u72 72),Z1030,Z1030⟩,⟨Z1864,Z5775,Z1864,Z1864⟩,⟨Z2647,(R (R Z7035 u64 64) u128 128),Z2647,Z2647⟩,Z3616⟩,⟨⟨Z1336,Z5353,Z1336,Z1336⟩,⟨Z2045,Z5968,Z2045,Z2045⟩,⟨Z2831,(R (R Z7396 u64 64) u128 128),Z2831,Z2831⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1380,(R Z5382 u103 103),Z1380,Z1380⟩,⟨(R u45 (R u42 Z2090 42) 45),Z6075,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨(R u88 Z2885 88),Z7606,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4466,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 (R u86 Z1528 86) 93),Z5588,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6644,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7799,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4647 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1814 u103 103),Z5695,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2524 49),Z6848,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3385⟩,⟨⟨(R u88 (R u86 Z1137 86) 88),(R Z4855 u72 72),(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,⟨(R Z1945 u46 46),Z5806,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2677,(R (R Z7216 u10 10) u28 28),Z2677,Z2677⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4010 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1404,Z5408,Z1404,Z1404⟩,⟨Z2206,(R Z6196 u10 10),Z2206,Z2206⟩,⟨Z2973,(R Z7701 u28 28),Z2973,Z2973⟩⟩,⟨⟨(R Z321 u15 15),Z4530,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5620,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2357 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3103 u128 128),Z7834,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z959,Z4709,Z959,Z959⟩,⟨Z1831,Z5719,Z1831,Z1831⟩,⟨(R u113 Z2556 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3458⟩,⟨⟨(R u88 Z1182 88),(R (R Z4879 u72 72) u103 103),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1973,(R Z5831 u103 103),Z1973,Z1973⟩,⟨Z2763,(R Z7257 u10 10),Z2763,Z2763⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4040 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1460 u76 76),Z5527,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2236,Z6412,Z2236,Z2236⟩,⟨Z3009,(R (R (R Z7732 u28 28) u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R Z455 u77 77),Z4566,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5646,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2435,(R Z6756 u10 10),Z2435,Z2435⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z4797 u72 72),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1852,Z5747,Z1852,Z1852⟩,⟨(R u113 Z2604 113),(R Z6984 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3564⟩,⟨⟨(R u29 Z1255 29),(R Z4901 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2032,Z5862,Z2032,Z2032⟩,⟨Z2795,(R (R Z7331 u64 64) u128 128),Z2795,Z2795⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4308,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1488 93),Z5554,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u42 Z2253 42),Z6544,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3038,(R (R Z7762 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u12 Z574 12),Z4602,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1761,Z5668,Z1761,Z1761⟩,⟨(R u113 Z2507 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3318⟩,⟨⟨(R u88 Z1034 88),(R Z4835 u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1868,Z5779,Z1868,Z1868⟩,⟨Z2652,Z7101,Z2652,Z2652⟩,Z3620⟩,⟨⟨Z1343,Z5358,Z1343,Z1343⟩,⟨Z2049,Z5992,Z2049,Z2049⟩,⟨(R Z2837 u103 103),Z7496,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1384 u28 28),Z5388,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u42 Z2138 42),Z6096,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u113 Z2928 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4483 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 (R u86 Z1535 86) 93),Z5598,(R u93 (R u86 Z1535 86) 93),(R u93 (R u86 Z1535 86) 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6656,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3082,(R (R Z7811 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4680,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1819,Z5699,Z1819,Z1819⟩,⟨(R u49 Z2528 49),Z6852,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3399⟩,⟨⟨Z1167,(R Z4859 u72 72),Z1167,Z1167⟩,⟨Z1951,Z5811,Z1951,Z1951⟩,⟨(R u49 Z2682 49),(R (R Z7239 u10 10) u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4015 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1409,Z5414,Z1409,Z1409⟩,⟨Z2212,(R Z6216 u10 10),Z2212,Z2212⟩,⟨Z2985,(R Z7708 u28 28),Z2985,Z2985⟩⟩,⟨⟨Z354,Z4538,Z354,Z354⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5627 u103 103),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2383 45),(R Z6720 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7842 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z979,Z4720,Z979,Z979⟩,⟨Z1835,Z5724,Z1835,Z1835⟩,⟨Z2575,(R (R Z6882 u64 64) u128 128),Z2575,Z2575⟩,Z3495⟩,⟨⟨Z1193,(R Z4889 u72 72),Z1193,Z1193⟩,⟨Z1983,(R Z5835 u103 103),Z1983,Z1983⟩,⟨Z2771,(R Z7265 u10 10),Z2771,Z2771⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4047 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1465 u76 76),Z5533,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2240,Z6432,Z2240,Z2240⟩,⟨Z3018,Z7737,Z3018,Z3018⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4573,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5653,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z6763 u10 10) u64 64) u128 128),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3228⟩,⟨⟨(R u88 Z1021 88),(R Z4817 u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1856,Z5751,Z1856,Z1856⟩,⟨(R u113 Z2614 113),Z7014,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3575⟩,⟨⟨(R u93 Z1287 93),Z5331,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2037,Z5866,Z2037,Z2037⟩,⟨Z2802,(R (R Z7369 u64 64) u128 128),Z2802,Z2802⟩,Z3793⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4404,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u93 Z1493 93),(R Z5560 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u42 (R u12 Z2258 12) 42),Z6560,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨Z3045,Z7770,Z3045,Z3045⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4616,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1770,(R Z5672 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2511 113),(R Z6833 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3333⟩,⟨⟨(R u93 (R u86 Z1076 86) 93),(R Z4840 u72 72),(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨(R u45 Z1873 45),Z5785,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2662,(R (R (R Z7127 u28 28) u64 64) u128 128),Z2662,Z2662⟩,Z3639⟩,⟨⟨Z1348,Z5368,Z1348,Z1348⟩,⟨Z2053,Z6008,Z2053,Z2053⟩,⟨Z2841,(R (R (R Z7521 u28 28) u64 64) u128 128),Z2841,Z2841⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3958,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1392,(R Z5394 u103 103),Z1392,Z1392⟩,⟨(R (R u42 (R Z2159 u10 10) 42) u46 46),Z6148,(R (R u42 (R Z2159 u10 10) 42) u46 46),(R (R u42 (R Z2159 u10 10) 42) u46 46)⟩,⟨Z2946,(R Z7689 u28 28),Z2946,Z2946⟩⟩,⟨⟨Z247,Z4506,Z247,Z247⟩,⟨(R u29 Z1557 29),Z5603,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2316 109),(R (R Z6672 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3092,Z7818,Z3092,Z3092⟩⟩,⟨⟨Z907,Z4687,Z907,Z907⟩,⟨Z1823,(R Z5709 u103 103),Z1823,Z1823⟩,⟨(R u49 Z2532 49),Z6858,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3433⟩,⟨⟨(R Z1172 u24 24),(R Z4867 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1962,Z5816,Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R (R Z7244 u10 10) u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4020 u72 72) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1440,Z5515,Z1440,Z1440⟩,⟨Z2223,(R Z6252 u28 28),Z2223,Z2223⟩,⟨Z2994,(R Z7714 u28 28),Z2994,Z2994⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4546,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5638,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2394 45),Z6735,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7852 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z985,Z4732,Z985,Z985⟩,⟨Z1840,(R Z5730 u103 103),Z1840,Z1840⟩,⟨(R u49 Z2579 49),(R (R Z6906 u10 10) u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3503⟩,⟨⟨(R u88 (R u86 Z1231 86) 88),(R Z4893 u72 72),(R u88 (R u86 Z1231 86) 88),(R u88 (R u86 Z1231 86) 88)⟩,⟨Z1998,Z5854,Z1998,Z1998⟩,⟨(R u86 Z2775 86),(R Z7273 u10 10),(R u86 Z2775 86),(R u86 Z2775 86)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4275,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1472 29),Z5540,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u42 Z2244 42),(R Z6500 u28 28),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3029,Z7743,Z3029,Z3029⟩⟩,⟨⟨(R u12 Z522 12),Z4580,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1712,Z5659,Z1712,Z1712⟩,⟨(R u80 Z2470 80),(R Z6795 u28 28),(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u88 Z1026 88),(R Z4822 u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1860,Z5758,Z1860,Z1860⟩,⟨Z2626,Z7020,Z2626,Z2626⟩,Z3594⟩,⟨⟨(R (R Z1328 u10 10) u28 28),Z5343,(R (R Z1328 u10 10) u28 28),(R (R Z1328 u10 10) u28 28)⟩,⟨Z2041,Z5871,Z2041,Z2041⟩,⟨Z2815,Z7383,Z2815,Z2815⟩,Z3800⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4418,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1500,Z5575,Z1500,Z1500⟩,⟨Z2273,Z6592,Z2273,Z2273⟩,⟨Z3049,Z7778,Z3049,Z3049⟩⟩,⟨⟨(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R Z4628 u103 103),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨Z1789,Z5678,Z1789,Z1789⟩,⟨(R u113 Z2515 113),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3341⟩,⟨⟨(R u88 (R u86 Z1125 86) 88),(R Z4845 u72 72),(R u88 (R u86 Z1125 86) 88),(R u88 (R u86 Z1125 86) 88)⟩,⟨(R Z1920 u103 103),(R Z5791 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2669,(R (R Z7157 u64 64) u128 128),Z2669,Z2669⟩,Z3649⟩,⟨⟨Z1353,Z5373,Z1353,Z1353⟩,⟨Z2068,Z6024,Z2068,Z2068⟩,⟨(R (R Z2864 u24 24) u64 64),Z7552,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1358,Z5379,Z1358,Z1358⟩,⟨(R (R Z2081 u72 72) u103 103),Z6064,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u88 Z2873 88),(R Z7583 u28 28),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4451,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u29 Z1507 29),Z5584,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6632,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3055,(R (R Z7796 u64 64) u128 128),Z3055,Z3055⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z4642 u103 103),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1811,(R Z5684 u103 103),Z1811,Z1811⟩,⟨(R u113 Z2521 113),Z6843,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3375⟩,⟨⟨(R u88 (R u86 Z1134 86) 88),(R Z4850 u72 72),(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,⟨Z1937,Z5802,Z1937,Z1937⟩,⟨Z2674,(R (R Z7204 u10 10) u28 28),Z2674,Z2674⟩,Z3675⟩⟩,⟨⟨⟨Z35,(R Z4006 u72 72),Z35,Z35⟩,⟨Z1401,Z5405,Z1401,Z1401⟩,⟨Z2198,(R (R Z6168 u64 64) u128 128),Z2198,Z2198⟩,⟨Z2959,(R Z7698 u28 28),Z2959,Z2959⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4522 u103 103),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5614,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2323 109),Z6696,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3100 u128 128),(R (R Z7829 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z933,Z4704,Z933,Z933⟩,⟨Z1828,Z5715,Z1828,Z1828⟩,⟨(R u113 Z2553 113),Z6865,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3454⟩,⟨⟨(R u88 Z1179 88),(R Z4875 u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1969,(R Z5827 u103 103),Z1969,Z1969⟩,⟨(R Z2757 u22 22),(R Z7250 u10 10),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4034 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1450,Z5523,Z1450,Z1450⟩,⟨Z2231,(R (R Z6292 u64 64) u128 128),Z2231,Z2231⟩,⟨Z2999,(R Z7728 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z441 65),Z4556,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5643,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u109 Z2420 109),(R (R Z6753 u10 10) u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3202⟩,⟨⟨Z993,(R Z4794 u72 72),Z993,Z993⟩,⟨Z1849,Z5742,Z1849,Z1849⟩,⟨(R u49 Z2591 49),Z6925,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3538⟩,⟨⟨(R u88 Z1245 88),(R Z4898 u72 72),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2003,Z5859,Z2003,Z2003⟩,⟨Z2781,(R (R (R Z7289 u10 10) u64 64) u128 128),Z2781,Z2781⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4300,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1484 93),Z5548,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2250,(R Z6524 u28 28),Z2250,Z2250⟩,⟨Z3034,(R (R Z7753 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R u79 Z556 79),(R Z4589 u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1754,(R Z5664 u103 103),Z1754,Z1754⟩,⟨(R u49 Z2490 49),Z6810,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1031,(R Z4829 u72 72),Z1031,Z1031⟩,⟨Z1865,Z5776,Z1865,Z1865⟩,⟨Z2649,(R (R Z7067 u64 64) u128 128),Z2649,Z2649⟩,Z3617⟩,⟨⟨Z1337,Z5354,Z1337,Z1337⟩,⟨Z2046,Z5976,Z2046,Z2046⟩,⟨(R Z2834 u103 103),(R (R Z7397 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1381 u28 28),Z5384,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2121 109),Z6080,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2887 u128 128),(R (R Z7611 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4470,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1530 93),Z5589,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2302 45),Z6648,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7802 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4648 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1815,Z5696,Z1815,Z1815⟩,⟨(R u49 Z2525 49),Z6849,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3393⟩,⟨⟨(R u86 Z1140 86),(R Z4856 u72 72),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R Z1946 u46 46),Z5807,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2678,(R Z7220 u10 10),Z2678,Z2678⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4011 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1406,Z5409,Z1406,Z1406⟩,⟨Z2209,(R Z6207 u10 10),Z2209,Z2209⟩,⟨Z2976,(R (R (R Z7704 u28 28) u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z340 79),Z4531,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1592 93),Z5621,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2358 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3104 u128 128),(R (R Z7836 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z960,Z4712,Z960,Z960⟩,⟨Z1832,Z5721,Z1832,Z1832⟩,⟨(R u113 Z2557 113),Z6875,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3488⟩,⟨⟨(R u88 Z1183 88),(R (R Z4880 u72 72) u103 103),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1974,(R Z5832 u103 103),Z1974,Z1974⟩,⟨(R u86 Z2764 86),(R Z7258 u10 10),(R u86 Z2764 86),(R u86 Z2764 86)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4042 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1462 u76 76),Z5530,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2237,Z6416,Z2237,Z2237⟩,⟨Z3011,Z7733,Z3011,Z3011⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4567,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5648,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2440,(R Z6757 u10 10),Z2440,Z2440⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z4798 u72 72),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1853,Z5748,Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R (R (R Z6991 u28 28) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3566⟩,⟨⟨(R u29 Z1260 29),(R Z4902 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2033,Z5863,Z2033,Z2033⟩,⟨Z2796,(R Z7345 u28 28),Z2796,Z2796⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4378,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1489 93),Z5555,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u42 Z2254 42),Z6548,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3042,(R (R Z7765 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),Z4604,(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,⟨(R Z1762 u106 106),Z5669,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2508 113),(R Z6829 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3319⟩,⟨⟨Z1035,(R Z4836 u72 72),Z1035,Z1035⟩,⟨Z1869,Z5780,Z1869,Z1869⟩,⟨Z2653,(R (R Z7106 u64 64) u128 128),Z2653,Z2653⟩,Z3632⟩,⟨⟨Z1344,Z5359,Z1344,Z1344⟩,⟨Z2050,Z5996,Z2050,Z2050⟩,⟨(R Z2838 u103 103),(R (R Z7500 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1385 u28 28),Z5389,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u42 Z2144 42),(R (R Z6100 u64 64) u128 128),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u113 Z2933 113),Z7618,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4491,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1553,Z5599,Z1553,Z1553⟩,⟨(R u109 Z2313 109),Z6660,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3086,(R (R Z7814 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4683,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1820,Z5700,Z1820,Z1820⟩,⟨(R u49 Z2529 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3422⟩,⟨⟨(R Z1169 u24 24),(R Z4863 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1956,Z5812,Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R (R Z7240 u10 10) u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4016 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1410,Z5415,Z1410,Z1410⟩,⟨Z2215,(R Z6220 u10 10),Z2215,Z2215⟩,⟨Z2987,(R Z7709 u28 28),Z2987,Z2987⟩⟩,⟨⟨Z357,Z4539,Z357,Z357⟩,⟨Z1606,(R Z5628 u103 103),Z1606,Z1606⟩,⟨(R u45 Z2384 45),Z6723,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7845 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z980,Z4723,Z980,Z980⟩,⟨Z1836,(R Z5726 u103 103),Z1836,Z1836⟩,⟨(R u49 Z2576 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3498⟩,⟨⟨Z1200,(R Z4890 u72 72),Z1200,Z1200⟩,⟨Z1984,(R Z5836 u103 103),Z1984,Z1984⟩,⟨Z2772,(R Z7266 u10 10),Z2772,Z2772⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4048 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1468 29),Z5536,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2241,Z6440,Z2241,Z2241⟩,⟨Z3023,(R (R Z7740 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4575,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5654,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6774,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u88 Z1022 88),(R (R Z4818 u72 72) u103 103),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1857,Z5752,Z1857,Z1857⟩,⟨(R u113 Z2615 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3578⟩,⟨⟨(R u93 Z1292 93),Z5334,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2038,Z5867,Z2038,Z2038⟩,⟨Z2805,(R (R Z7376 u64 64) u128 128),Z2805,Z2805⟩,Z3794⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4406,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u93 Z1495 93),Z5572,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2259,Z6564,Z2259,Z2259⟩,⟨Z3046,Z7771,Z3046,Z3046⟩⟩,⟨⟨(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),Z4619,(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28)⟩,⟨Z1786,Z5674,Z1786,Z1786⟩,⟨(R u113 Z2512 113),(R Z6834 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3335⟩,⟨⟨(R u93 (R u86 Z1077 86) 93),(R (R Z4841 u72 72) u103 103),(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨(R u45 Z1885 45),Z5786,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2666,(R (R Z7136 u64 64) u128 128),Z2666,Z2666⟩,Z3642⟩,⟨⟨Z1349,Z5369,Z1349,Z1349⟩,⟨Z2055,Z6012,Z2055,Z2055⟩,⟨Z2843,(R (R Z7545 u64 64) u128 128),Z2843,Z2843⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3996 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1394,(R Z5395 u103 103),Z1394,Z1394⟩,⟨(R (R u42 (R Z2161 u10 10) 42) u46 46),Z6152,(R (R u42 (R Z2161 u10 10) 42) u46 46),(R (R u42 (R Z2161 u10 10) 42) u46 46)⟩,⟨Z2947,(R Z7690 u28 28),Z2947,Z2947⟩⟩,⟨⟨(R u14 Z262 14),Z4515,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u29 Z1564 29),Z5604,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2318 109),Z6676,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3093,(R (R Z7822 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R Z908 u22 22),Z4699,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1824,Z5711,Z1824,Z1824⟩,⟨(R u113 Z2549 113),Z6861,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3434⟩,⟨⟨(R Z1173 u24 24),(R (R Z4868 u72 72) u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1963,(R Z5823 u103 103),Z1963,Z1963⟩,⟨Z2731,(R (R Z7245 u10 10) u28 28),Z2731,Z2731⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4027 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1441,Z5516,Z1441,Z1441⟩,⟨Z2224,Z6256,Z2224,Z2224⟩,⟨(R Z2995 u106 106),(R (R (R Z7717 u28 28) u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4547,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5639,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2396 45),(R Z6737 u28 28),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3158⟩,⟨⟨Z986,(R Z4785 u72 72),Z986,Z986⟩,⟨Z1845,(R Z5731 u103 103),Z1845,Z1845⟩,⟨(R u49 Z2586 49),(R Z6909 u10 10),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3505⟩,⟨⟨(R u88 Z1236 88),(R Z4894 u72 72),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1999,Z5855,Z1999,Z1999⟩,⟨(R u86 Z2776 86),(R (R (R Z7277 u10 10) u64 64) u128 128),(R u86 Z2776 86),(R u86 Z2776 86)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4280,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1473 29),Z5541,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u42 Z2245 42),(R Z6508 u28 28),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3030,(R (R Z7747 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R Z538 u15 15),Z4583,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u42 Z1723 42),Z5660,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u80 Z2474 80),Z6799,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3237⟩,⟨⟨(R u88 Z1027 88),(R Z4823 u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1861,(R Z5764 u103 103),Z1861,Z1861⟩,⟨Z2628,(R (R Z7021 u64 64) u128 128),Z2628,Z2628⟩,Z3613⟩,⟨⟨(R (R Z1330 u10 10) u28 28),Z5347,(R (R Z1330 u10 10) u28 28),(R (R Z1330 u10 10) u28 28)⟩,⟨Z2042,Z5956,Z2042,Z2042⟩,⟨Z2818,(R (R Z7387 u64 64) u128 128),Z2818,Z2818⟩,Z3811⟩⟩,⟨⟨⟨Z160,Z4422,Z160,Z160⟩,⟨(R u29 Z1501 29),Z5576,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2274,Z6596,Z2274,Z2274⟩,⟨Z3050,(R (R Z7781 u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z4631 u103 103),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1791,Z5679,Z1791,Z1791⟩,⟨(R u113 Z2516 113),Z6839,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3351⟩,⟨⟨(R u86 Z1127 86),(R Z4846 u72 72),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1924,(R Z5792 u103 103),Z1924,Z1924⟩,⟨Z2670,Z7161,Z2670,Z2670⟩,Z3651⟩,⟨⟨Z1354,(R Z5374 u103 103),Z1354,Z1354⟩,⟨Z2070,(R (R Z6028 u64 64) u128 128),Z2070,Z2070⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7556 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1359,Z5380,Z1359,Z1359⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨(R u88 Z2876 88),(R Z7584 u28 28),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4452,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5586,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6636,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3060,Z7797,Z3060,Z3060⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4643 u103 103),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R Z1812 u103 103),Z5693,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2522,Z6844,Z2522,Z2522⟩,Z3380⟩,⟨⟨(R u88 (R u86 Z1135 86) 88),(R (R Z4851 u72 72) u103 103),(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,⟨Z1940,Z5803,Z1940,Z1940⟩,⟨Z2675,(R Z7208 u10 10),Z2675,Z2675⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4007 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1402,Z5406,Z1402,Z1402⟩,⟨Z2199,(R Z6172 u10 10),Z2199,Z2199⟩,⟨(R u42 Z2962 42),(R Z7699 u28 28),(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨Z300,(R Z4523 u103 103),Z300,Z300⟩,⟨(R u93 Z1583 93),(R Z5617 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2325 109),(R (R Z6700 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3101 u128 128),(R (R Z7831 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z936,Z4707,Z936,Z936⟩,⟨Z1829,Z5716,Z1829,Z1829⟩,⟨(R u113 Z2554 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3455⟩,⟨⟨(R u88 Z1180 88),(R (R Z4877 u72 72) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1971,(R Z5828 u103 103),Z1971,Z1971⟩,⟨(R Z2759 u22 22),(R Z7251 u10 10),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3721⟩⟩,⟨⟨⟨Z88,(R Z4036 u72 72),Z88,Z88⟩,⟨Z1452,(R Z5524 u103 103),Z1452,Z1452⟩,⟨Z2232,(R (R Z6400 u64 64) u128 128),Z2232,Z2232⟩,⟨Z3005,(R (R (R Z7729 u28 28) u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z446 65),(R Z4559 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5644,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6754 u10 10),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z999,(R Z4795 u72 72),Z999,Z999⟩,⟨Z1850,Z5745,Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R (R Z6931 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3540⟩,⟨⟨(R u88 (R Z1252 u72 72) 88),(R Z4899 u72 72),(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨Z2030,Z5860,Z2030,Z2030⟩,⟨Z2787,(R (R (R Z7291 u10 10) u64 64) u128 128),Z2787,Z2787⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4303,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1485 93),Z5550,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2251 12),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3035,Z7754,Z3035,Z3035⟩⟩,⟨⟨(R u79 Z557 79),(R Z4591 u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1759 u106 106),Z5666,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2505 49),Z6811,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u88 Z1032 88),(R Z4832 u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1866,Z5777,Z1866,Z1866⟩,⟨Z2650,Z7082,Z2650,Z2650⟩,Z3618⟩,⟨⟨Z1341,(R Z5355 u103 103),Z1341,Z1341⟩,⟨Z2047,Z5980,Z2047,Z2047⟩,⟨Z2835,(R Z7490 u28 28),Z2835,Z2835⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1382 u28 28),Z5385,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2122 109),Z6084,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),Z7612,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4471,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 (R u86 Z1531 86) 93),Z5592,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u45 Z2303 45),(R (R Z6651 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7803,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4675,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1817 u103 103),Z5697,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2526 49),Z6850,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3395⟩,⟨⟨(R u86 Z1146 86),(R Z4857 u72 72),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R Z1948 u46 46),Z5808,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2679,(R (R (R Z7226 u10 10) u64 64) u128 128),Z2679,Z2679⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4012 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1407,Z5410,Z1407,Z1407⟩,⟨Z2210,(R Z6208 u10 10),Z2210,Z2210⟩,⟨Z2979,(R Z7705 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z343 79),Z4535,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5622,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2363 109),(R Z6714 u10 10),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3105,(R (R Z7839 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z962,Z4716,Z962,Z962⟩,⟨Z1833,Z5722,Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3489⟩,⟨⟨(R u88 Z1184 88),(R (R Z4881 u72 72) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1975,(R Z5833 u103 103),Z1975,Z1975⟩,⟨(R u86 Z2769 86),(R Z7259 u10 10),(R u86 Z2769 86),(R u86 Z2769 86)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4044 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1463 u76 76),Z5531,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2238,Z6424,Z2238,Z2238⟩,⟨Z3012,Z7734,Z3012,Z3012⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4568,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5650,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6758 u10 10),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3209⟩,⟨⟨Z1017,(R Z4815 u72 72),Z1017,Z1017⟩,⟨Z1854,Z5749,Z1854,Z1854⟩,⟨(R u113 Z2612 113),Z6994,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3570⟩,⟨⟨(R u93 Z1281 93),(R Z4903 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2034,Z5864,Z2034,Z2034⟩,⟨Z2797,(R (R (R Z7352 u28 28) u64 64) u128 128),Z2797,Z2797⟩,Z3773⟩⟩,⟨⟨⟨Z139,Z4388,Z139,Z139⟩,⟨(R u93 Z1490 93),Z5556,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u42 (R u12 Z2255 12) 42),Z6552,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨Z3043,(R (R Z7767 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),Z4608,(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨(R Z1763 u106 106),Z5670,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2509 113),(R Z6830 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3320⟩,⟨⟨Z1042,(R Z4838 u72 72),Z1042,Z1042⟩,⟨Z1870,Z5782,Z1870,Z1870⟩,⟨Z2654,(R Z7120 u28 28),Z2654,Z2654⟩,Z3633⟩,⟨⟨Z1345,Z5364,Z1345,Z1345⟩,⟨Z2051,Z6000,Z2051,Z2051⟩,⟨(R Z2839 u103 103),(R Z7513 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1388,(R Z5391 u103 103),Z1388,Z1388⟩,⟨(R u42 Z2150 42),Z6120,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u113 Z2934 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4495,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1554 29),(R Z5600 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2314 109),Z6664,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3087,(R (R Z7816 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4684,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1821,Z5701,Z1821,Z1821⟩,⟨(R u49 Z2530 49),Z6856,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3428⟩,⟨⟨(R Z1170 u24 24),(R Z4864 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1957,Z5813,Z1957,Z1957⟩,⟨(R u113 Z2713 113),(R (R Z7241 u10 10) u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4018 u72 72) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1411,Z5416,Z1411,Z1411⟩,⟨Z2217,(R Z6224 u10 10),Z2217,Z2217⟩,⟨Z2990,(R (R (R Z7711 u28 28) u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z360,Z4542,Z360,Z360⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5629 u103 103),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u45 Z2385 45),Z6726,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7848 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z983,Z4727,Z983,Z983⟩,⟨Z1837,(R Z5728 u103 103),Z1837,Z1837⟩,⟨(R u49 Z2577 49),(R Z6890 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3500⟩,⟨⟨(R u88 (R u86 Z1228 86) 88),(R Z4891 u72 72),(R u88 (R u86 Z1228 86) 88),(R u88 (R u86 Z1228 86) 88)⟩,⟨Z1987,(R Z5837 u103 103),Z1987,Z1987⟩,⟨(R u86 Z2773 86),(R (R (R Z7271 u10 10) u64 64) u128 128),(R u86 Z2773 86),(R u86 Z2773 86)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4270,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1469 29),Z5538,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2242,(R (R Z6448 u64 64) u128 128),Z2242,Z2242⟩,⟨Z3026,Z7741,Z3026,Z3026⟩⟩,⟨⟨Z512,Z4576,Z512,Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5655 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6777,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,(R Z3233 u64 64)⟩,⟨⟨Z1023,(R Z4820 u72 72),Z1023,Z1023⟩,⟨Z1858,(R Z5753 u103 103),Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z7016,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3589⟩,⟨⟨Z1304,Z5335,Z1304,Z1304⟩,⟨Z2039,Z5868,Z2039,Z2039⟩,⟨Z2807,Z7378,Z2807,Z2807⟩,Z3795⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4414,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u93 Z1497 93),Z5573,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u12 Z2261 12),(R (R Z6567 u64 64) u128 128),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3047,(R (R Z7775 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16),Z4620,(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16),(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16)⟩,⟨Z1787,Z5675,Z1787,Z1787⟩,⟨(R u113 Z2513 113),(R Z6835 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3337⟩,⟨⟨(R u88 (R u86 Z1122 86) 88),(R Z4843 u72 72),(R u88 (R u86 Z1122 86) 88),(R u88 (R u86 Z1122 86) 88)⟩,⟨(R u109 Z1905 109),Z5787,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2667,Z7150,Z2667,Z2667⟩,Z3644⟩,⟨⟨Z1350,Z5371,Z1350,Z1350⟩,⟨Z2056,Z6016,Z2056,Z2056⟩,⟨Z2846,Z7546,Z2846,Z2846⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3998 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1395,(R Z5396 u103 103),Z1395,Z1395⟩,⟨(R (R u42 (R Z2162 u10 10) 42) u46 46),Z6156,(R (R u42 (R Z2162 u10 10) 42) u46 46),(R (R u42 (R Z2162 u10 10) 42) u46 46)⟩,⟨(R u42 Z2949 42),(R Z7691 u28 28),(R u42 Z2949 42),(R u42 Z2949 42)⟩⟩,⟨⟨(R Z270 u22 22),Z4518,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u29 Z1566 29),Z5606,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2319 109),Z6680,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3094,Z7823,Z3094,Z3094⟩⟩,⟨⟨(R u86 Z920 86),Z4700,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1825,Z5712,Z1825,Z1825⟩,⟨(R u113 Z2550 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3439⟩,⟨⟨(R u88 Z1175 88),(R Z4870 u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1965,(R Z5824 u103 103),Z1965,Z1965⟩,⟨Z2734,(R (R (R (R Z7247 u10 10) u28 28) u64 64) u128 128),Z2734,Z2734⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4030 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1443,Z5519,Z1443,Z1443⟩,⟨Z2225,Z6268,Z2225,Z2225⟩,⟨(R Z2996 u106 106),(R Z7718 u28 28),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4550,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5640,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2409 109),Z6742,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z988,(R Z4788 u72 72),Z988,Z988⟩,⟨Z1846,Z5739,Z1846,Z1846⟩,⟨(R u49 Z2587 49),(R Z6910 u10 10),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3506⟩,⟨⟨(R u88 (R u86 Z1238 86) 88),(R Z4895 u72 72),(R u88 (R u86 Z1238 86) 88),(R u88 (R u86 Z1238 86) 88)⟩,⟨Z2000,Z5856,Z2000,Z2000⟩,⟨(R u86 Z2778 86),(R Z7278 u10 10),(R u86 Z2778 86),(R u86 Z2778 86)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4284 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1474 29),(R Z5543 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u42 (R u12 Z2246 12) 42),(R Z6512 u28 28),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨Z3031,Z7748,Z3031,Z3031⟩⟩,⟨⟨(R u79 Z550 79),Z4584,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1735,Z5661,Z1735,Z1735⟩,⟨(R u80 Z2476 80),Z6801,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3255⟩,⟨⟨(R u88 Z1028 88),(R Z4824 u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1862,(R Z5765 u103 103),Z1862,Z1862⟩,⟨Z2645,Z7022,Z2645,Z2645⟩,Z3614⟩,⟨⟨(R (R Z1333 u10 10) u28 28),Z5349,(R (R Z1333 u10 10) u28 28),(R (R Z1333 u10 10) u28 28)⟩,⟨Z2043,Z5960,Z2043,Z2043⟩,⟨Z2822,(R (R Z7391 u64 64) u128 128),Z2822,Z2822⟩,Z3813⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4426,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5577,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2276,(R (R Z6599 u64 64) u128 128),Z2276,Z2276⟩,⟨Z3051,Z7782,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4636 u103 103),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1799,(R Z5681 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2517 113),Z6840,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3352⟩,⟨⟨(R u86 Z1128 86),(R Z4847 u72 72),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1930,(R Z5793 u103 103),Z1930,Z1930⟩,⟨Z2671,(R (R Z7169 u64 64) u128 128),Z2671,Z2671⟩,Z3652⟩,⟨⟨Z1355,Z5376,Z1355,Z1355⟩,⟨Z2073,Z6032,Z2073,Z2073⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7565 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24286 ok24286)
