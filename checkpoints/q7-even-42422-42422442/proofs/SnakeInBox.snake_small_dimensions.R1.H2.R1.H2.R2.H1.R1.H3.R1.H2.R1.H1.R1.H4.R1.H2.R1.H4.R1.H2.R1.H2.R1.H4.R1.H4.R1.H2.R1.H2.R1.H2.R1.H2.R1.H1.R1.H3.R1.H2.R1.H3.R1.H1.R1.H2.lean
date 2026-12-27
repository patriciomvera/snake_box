import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s33232 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375405) (lf 57349) (lf 57349)) (node (lf 6509764625) (lf 963849490866536464) (lf 6509764625) (lf 6509764625)) (node (lf 12953559221) (lf 891802896575283236) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 1044917583902015510) (lf 1925315) (lf 1925315))) (node (node (lf 1677860873) (lf 3490135) (lf 1677860873) (lf 1677860873)) (node (lf 15772016811) (lf 7896026204447548293148) (lf 15772016811) (lf 15772016811)) (node (lf 14430036103) (lf 1108015261108060268) (lf 14430036103) (lf 14430036103)) (node (lf 59930162339885) (lf 9076770951952484466724) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 3288473615) (lf 10939990040) (lf 3288473615) (lf 3288473615)) (node (lf 7583834161) (lf 123159664394326) (lf 7583834161) (lf 7583834161)) (node (lf 1513271052884082704) (lf 1153011673955860492) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 140753663541480) (lf 1071986461069115440) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 118209782161559) (lf 1008911880586788928) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418983) (lf 738675560167014408) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007711) (lf 6789140490831622602772) (lf 1007711) (lf 1007711)) (node (lf 14093884496544902529086) (lf 1153056759033544792) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335435) (lf 3408183) (lf 1335435) (lf 1335435)) (node (lf 99517413499013) (lf 10201235480) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341871) (lf 1071947981182058534) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 8707610890496253411364) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3178861) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 98967589650476) (lf 130304812884133) (lf 130304812884133)) (node (lf 127557845942408) (lf 8707538817509052563464) (lf 127557845942408) (lf 127557845942408)) (node (lf 8855504637150434525356) (lf 140748628820006) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 79724123619464) (lf 1008895937198424092) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638579221) (lf 7896125292435443646508) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 972854491232206860) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 1062950674377605176) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 6420151563962208682000) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543159) (lf 140747891343368) (lf 4362543159) (lf 4362543159)) (node (lf 999920077649821850) (lf 1044916484390125588) (lf 999920077649821850) (lf 999920077649821850)) (lf 141304358904001))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 7896026202248525037592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 140750441922748) (lf 1071957876786708536) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798631) (lf 7231952429390097743908) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787525) (lf 3252619) (lf 112709673787525) (lf 112709673787525)) (node (lf 91276186993368266130636814) (lf 131953073193006) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 8560036922513145774088) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194287) (lf 1153049059096592422) (lf 16175194287) (lf 16175194287))) (node (node (lf 46731190542357) (lf 13690830915) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859493557) (lf 8265006135112823734324) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415255) (lf 6789140487533087719438) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050111280234678) (lf 8707836088069808390212) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 119307280507017) (lf 94567664025616) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288719513) (lf 140746883817484) (lf 106115288719513) (lf 106115288719513)) (node (lf 8523620447) (lf 140747421122580) (lf 8523620447) (lf 8523620447)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 3457357) (lf 4764852231) (lf 4764852231)) (node (lf 7046897701) (lf 95667980976156) (lf 7046897701) (lf 7046897701)) (node (lf 11953940565910645915652) (lf 1044943975603830854) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145191) (lf 7969885242734605287460) (lf 16175145191) (lf 16175145191))) (node (node (lf 9961448974183116652550) (lf 3506559) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737416622125) (lf 139650191573046) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040681615) (lf 8560181037701221892104) (lf 16040681615) (lf 16040681615)) (node (lf 62129722695761) (lf 1107994367903711280) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 810731505810817156) (lf 17047249022) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424633258023) (lf 1080969471202066496) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510288981) (lf 8781478919489890746382) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338057388088) (lf 1044953867785797712) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1946329101) (lf 8264916043329066860560) (lf 1946329101) (lf 1946329101)) (node (lf 1548467) (lf 1044920335634071572) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942040) (lf 6789149499130388987926) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391773)))) (node (node (node (node (lf 155659) (lf 3506477) (lf 155659) (lf 155659)) (node (lf 1297089471120080912) (lf 9371954874934276915216) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 12685058221) (lf 1062939682415673380) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 1153040261929697302) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268778631) (lf 3391835) (lf 10268778631) (lf 10268778631)) (node (lf 59926672416805) (lf 8265006121918684200988) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638143175) (lf 630578719991365640) (lf 15638143175) (lf 15638143175)) (node (lf 132507057873069) (lf 9003056033251550101540) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175837705) (lf 819744752580083736) (lf 26939175837705) (lf 26939175837705)) (node (lf 3691421747) (lf 139653010145376) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 140746883989516) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 1108016358136594480) (lf 16443662547) (lf 16443662547))) (node (node (lf 963853893275631750) (lf 1144019869408149568) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135801968320663) (lf 882780298318929928) (lf 135801968320663) (lf 135801968320663)) (node (lf 679963) (lf 8560027921910960783380) (lf 679963) (lf 679963)) (node (lf 141304358953199) (lf 1153052362060709992) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026919682631049378) (lf 139648178307096) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819292335) (lf 108862053597232) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 1153012775078117412) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 3244399) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 11543412780) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679563) (lf 6789140484234552836104) (lf 1679563) (lf 1679563)) (node (lf 69826572574767) (lf 1153022670817132582) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1204243) (lf 13087637548) (lf 1204243) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 1008900880974118956) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 8707908114877520871436) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 1153040264211398712) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 7895891089861657165840) (lf 3825410069) (lf 3825410069)) (node (lf 3825655833) (lf 738675560435449868) (lf 3825655833) (lf 3825655833)) (node (lf 6510321693) (lf 7231952420594004721684) (lf 6510321693) (lf 6510321693)) (lf 17248821441))) (node (node (node (lf 13221601413) (lf 3260741) (lf 13221601413) (lf 13221601413)) (node (lf 2617548809) (lf 7896071238244798824472) (lf 2617548809) (lf 2617548809)) (node (lf 581699) (lf 107762542051396) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 8560118002699601379364) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384971431) (lf 112162266251316) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 74772159791112) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 101160438923312) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840614172431630340) (lf 1597524) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 7896071254737473241142) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 8560027918612425900046) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913369) (lf 1153049061109858372) (lf 7986913369) (lf 7986913369))) (node (node (lf 119309428007061) (lf 105562780467216) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717040857240) (lf 85221681004558) (lf 101717040857240) (lf 101717040857240)) (node (lf 17114603743) (lf 738672805482364950) (lf 17114603743) (lf 17114603743)) (lf 3326217))) (node (node (node (lf 9597689991) (lf 3211601) (lf 9597689991) (lf 9597689991)) (node (lf 7046832137) (lf 112160655638556) (lf 7046832137) (lf 7046832137)) (node (lf 1026932878448541828) (lf 130852286480464) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449976939) (lf 1153030367264423972) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387271) (lf 10939924496) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288719377) (lf 123158187999296) (lf 3288719377) (lf 3288719377)) (node (lf 130856783528134) (lf 1107960283043332104) (lf 130856783528134) (lf 130856783528134)) (node (lf 13577312605488510992432) (lf 129749620490288) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 47832447000599) (lf 864785690951942188) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104703966975552176150) (lf 8855446067257749012544) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691792317210438565912) (lf 8560262105793049591822) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1007723) (lf 140751984590928) (lf 1007723) (lf 1007723))) (node (node (lf 846763051944411276) (lf 8264952072126085890064) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564843) (lf 738675561106538518) (lf 1564843) (lf 1564843)) (node (lf 843877) (lf 82468741185558) (lf 843877) (lf 843877)) (lf 3522845)))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 7895909108658213191704) (lf 417827) (lf 417827)) (node (lf 1548461) (lf 91269867372582) (lf 1548461) (lf 1548461)) (node (lf 7315693637) (lf 1153052356557783062) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268844169) (lf 3408225) (lf 10268844169) (lf 10268844169)) (node (lf 90673421238059478307651620) (lf 8265060165114212745244) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564237449) (lf 6789068426640514777096) (lf 14564237449) (lf 14564237449)) (node (lf 132507057823949) (lf 1153051257985663012) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44533509398541) (lf 10469269532) (lf 44533509398541) (lf 44533509398541)) (node (lf 12148170899) (lf 7895990184446622285868) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 8707691942095406694412) (lf 14430134419) (lf 14430134419)) (node (lf 1108019665060905138) (lf 882806687403638840) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 963870385950048390) (lf 1008918473160097859) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 85221278613512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 9076536755975767752724) (lf 1810635) (lf 1810635)) (node (lf 1153061708850118846) (lf 9076897092324469669996) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 7895981166252251250712) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 129752774836272) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 90165322580004) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720907) (lf 3408241) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 139649520484396) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 8560027915313891016712) (lf 1663115) (lf 1663115)) (node (lf 140203907735787) (lf 1153030367398641702) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013707411) (lf 12080930868) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 8264961095818015064110) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 1153051256375050252) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 1153049060304551992) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3825410057) (lf 6420169578360718196752) (lf 3825410057) (lf 3825410057)) (node (lf 466997) (lf 882790748511567884) (lf 466997) (lf 466997)) (node (lf 15101305037) (lf 1153029266679037972) (lf 15101305037) (lf 15101305037)) (lf 3195139))) (node (node (node (lf 7231862348606289805445) (lf 3211591) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046832167) (lf 8855355973274968883224) (lf 7046832167) (lf 7046832167)) (node (lf 1630403) (lf 1062957274601717828) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 9076626836764408348708) (lf 16040911015) (lf 16040911015))) (node (node (lf 7526974222789667537028) (lf 3187075) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384938639) (lf 131953475846196) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464516) (lf 1071931485487235080) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9372026984762366017710) (lf 1071957873766367280) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339626131) (lf 15033720928) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 1008906378532257846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 9076536752677232869390) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986683961) (lf 1044943972181082182) (lf 7986683961) (lf 7986683961))) (node (node (lf 972878684850667668) (lf 123154966773776) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499763) (lf 1062934733740933134) (lf 499763) (lf 499763)) (node (lf 1843297) (lf 738672807629848598) (lf 1843297) (lf 1843297)) (lf 3260687))) (node (node (node (lf 10134610055) (lf 3391829) (lf 10134610055) (lf 10134610055)) (node (lf 10920940896786848202760) (lf 131951865233436) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1468229558381068294) (lf 1044953871208480856) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 15906726059) (lf 1071946878650286116) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222791) (lf 774698305241579536) (lf 11745222791) (lf 11745222791)) (node (lf 62125695688721) (lf 117661435084876) (lf 62125695688721) (lf 62125695688721)) (node (lf 130856783495310) (lf 1153049057083326472) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507192107241) (lf 1044953867785797680) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10256777027746147745798) (lf 864786796906020910) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135802102669491) (lf 1144037459110920276) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272217) (lf 9076861011850404134926) (lf 15101272217) (lf 15101272217)) (node (lf 17248919741) (lf 140753058463824) (lf 17248919741) (lf 17248919741))) (node (node (lf 8117414155484147122316) (lf 8265006115321614434320) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 85222218137622) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 140747555078166) (lf 1990885) (lf 1990885)) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3473717) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 98966247473176) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 91269867634726) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 7305658340891777351716) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3514795) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 8855401011470265925660) (lf 95119232770189) (lf 95119232770189)) (node (lf 118760544960648) (lf 6789077433839769534472) (lf 118760544960648) (lf 118760544960648)) (node (lf 132507057627309) (lf 91264834207782) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5436219409) (lf 783715955829489692) (lf 5436219409) (lf 5436219409)) (node (lf 16308920467) (lf 8264952087519248678956) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 8560172032700990390284) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724904574675183108148) (lf 8707755016679445807160) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 48929945346069) (lf 1144037459110920259) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558581) (lf 1062934733338279944) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 747678907372978196) (lf 1826971) (lf 1826971)) (lf 17249067249))) (node (node (node (lf 4630683653) (lf 3440961) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 6715425574329711493144) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197728441) (lf 882806692436803640) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 1071946878650023972) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093899) (lf 3506545) (lf 112710479093899) (lf 112710479093899)) (node (lf 25841409253391) (lf 112161863598126) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921869) (lf 6789149491433807593480) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 8560262118987189125158) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 12885426211) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 8855446057362144362542) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441748119) (lf 6051207674188580175886) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310192311) (lf 972885277557784644) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84122774184073) (lf 702640712344371216) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543129) (lf 1044920335097200652) (lf 4362543129) (lf 4362543129)) (node (lf 14832738461) (lf 1044916484390387732) (lf 14832738461) (lf 14832738461)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3342663) (lf 2617319431) (lf 2617319431)) (node (lf 3825606693) (lf 8265105198911463276568) (lf 3825606693) (lf 3825606693)) (node (lf 46734412128261) (lf 140750642249755) (lf 46734412128261) (lf 46734412128261)) (node (lf 1908841) (lf 7969876235535350530084) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582788) (lf 3383707) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1071961176664260750) (lf 12214501430) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854107422429315212) (lf 7969822176946659196936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946225) (lf 1044942872669356080) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 99516339626117) (lf 16107044931) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772698647) (lf 9372026953419035902006) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603545) (lf 140747018207246) (lf 48934106603545) (lf 48934106603545)) (node (lf 7047159865) (lf 140750776565830) (lf 7047159865) (lf 7047159865))) (node (node (lf 1286299) (lf 7084324422609508073488) (lf 1286299) (lf 1286299)) (node (lf 516123) (lf 85222083657748) (lf 516123) (lf 516123)) (node (lf 12986944728738600517712) (lf 9002749780780306956310) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162391))) (node (node (node (lf 13355901063) (lf 3539285) (lf 13355901063) (lf 13355901063)) (node (lf 11745468587) (lf 8264916049926136627228) (lf 11745468587) (lf 11745468587)) (node (lf 1630343) (lf 1062977065811017832) (lf 1630343) (lf 1630343)) (node (lf 1941613) (lf 8560262117887677497380) (lf 1941613) (lf 1941613))) (node (node (lf 26939175854093) (lf 918841536031588368) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416605713) (lf 14362001492) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843418129) (lf 8559964867118130970636) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153054011731837160) (lf 1071984262045827120) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 100615582834835) (lf 864791194952532022) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 698134917183275016) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 675621313334919188) (lf 761931) (lf 761931)) (node (lf 140753327849660) (lf 1108016358136594512) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 4362313745) (lf 7896125277042280857616) (lf 4362313745) (lf 4362313745)) (node (lf 4362575901) (lf 747687708499165220) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 1153029266813255702) (lf 1990887) (lf 1990887)) (lf 3227943))))) (node (node (node (node (node (lf 90117) (lf 3391789) (lf 90117) (lf 90117)) (node (lf 6510092313) (lf 1080943082922999824) (lf 6510092313) (lf 6510092313)) (node (lf 12953559213) (lf 90170356006948) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 1107967979624726550) (lf 1925283) (lf 1925283))) (node (node (lf 9739988966106397196292) (lf 3211609) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633859947400709554314) (lf 8264961085922410414108) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564253893) (lf 1108016360619688046) (lf 14564253893) (lf 14564253893)) (node (lf 110016382146554406048989228) (lf 1153040262869221412) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5435957263) (lf 10201096216) (lf 5435957263) (lf 5435957263)) (node (lf 7583703057) (lf 131955757547606) (lf 7583703057) (lf 7583703057)) (node (lf 12396716473473078755344) (lf 828739301008605196) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140753663525096) (lf 1108015258624950320) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118209782145171) (lf 1008913531800387648) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 747682759421771784) (lf 105015642742935) (lf 105015642742935)) (node (lf 778267) (lf 7231862348601457147924) (lf 778267) (lf 778267)) (node (lf 14093884496544902398014) (lf 8781713156148537688168) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597579) (lf 3424567) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 117657945423896) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 1098969578946330662) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 8781397866791225835556) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932939) (lf 3309933) (lf 42333143932939) (lf 42333143932939)) (node (lf 130303739076749) (lf 100067101294636) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1153003977105915912) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 828753596270444582) (lf 1957999) (lf 1957999))) (node (node (lf 9731948684) (lf 1080953531236483100) (lf 9731948684) (lf 9731948684)) (node (lf 29140480991253) (lf 8265060173910305767468) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 1044912086343876620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896951) (lf 1071957873766563896) (lf 7986896951) (lf 7986896951))) (node (node (lf 48929945346057) (lf 6641512492847125954576) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543159) (lf 698136016963354636) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 1062930883168043028) (lf 1810525) (lf 1810525)) (lf 141304358772929))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 8264961083723387158552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441922744) (lf 140749837656120) (lf 140750441922744) (lf 140750441922744)) (node (lf 6912794663) (lf 7305739405685070168100) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943850287122169894) (lf 139649654702126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344237589254090412032012) (lf 1153012773199069192) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718443) (lf 9076861025044543668262) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801155093) (lf 13691805772) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 918833285667848244) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 7305649321597894688782) (lf 135804116164759) (lf 135804116164759)) (node (lf 1112522164304265398) (lf 1153040265016705092) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119309428007063) (lf 95667175669776) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288703129) (lf 140747891376140) (lf 106115288703129) (lf 106115288703129)) (node (lf 8523604055) (lf 1153049057888632852) (lf 8523604055) (lf 8523604055)) (lf 3178761))) (node (node (node (lf 2617434119) (lf 3490125) (lf 2617434119) (lf 2617434119)) (node (lf 7046733833) (lf 98966515908636) (lf 7046733833) (lf 7046733833)) (node (lf 97926681115943859833552900) (lf 140750777180230) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175145189) (lf 8560181053094384680996) (lf 16175145189) (lf 16175145189))) (node (node (lf 1215997189231337478) (lf 3539327) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 26941189365777) (lf 112163071557696) (lf 26941189365777) (lf 26941189365777)) (node (lf 14966907023) (lf 972852292208951304) (lf 14966907023) (lf 14966907023)) (node (lf 62129722695729) (lf 140750776483888) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 810733704834072708) (lf 783720904101576748) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633159703) (lf 8265105220901695832128) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332377) (lf 9002839848374808018958) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693417238545760312) (lf 1062968266563715152) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 85837127663780156267462668) (lf 6715398548333900709904) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548459) (lf 1062934734143586324) (lf 1548459) (lf 1548459)) (node (lf 140752589668572) (lf 7305658333195195957270) (lf 140752589668572) (lf 140752589668572)) (lf 3440925)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297089473536000016) (lf 85772107743256) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 12685058205) (lf 1071946881670430756) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 1153049058022850582) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432581) (lf 3440987) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416781) (lf 8855301932278463594524) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564253833) (lf 7969633025762309292040) (lf 14564253833) (lf 14564253833)) (node (lf 15906726093) (lf 9076843009546522525732) (lf 15906726093) (lf 15906726093))) (node (node (lf 44531361882121) (lf 864780748853870616) (lf 44531361882121) (lf 44531361882121)) (node (lf 3691405331) (lf 139654083887216) (lf 3691405331) (lf 3691405331)) (node (lf 5839167571) (lf 7231952416195958210572) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 140753461166128) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870386017198226) (lf 1144019866924638272) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 7010591510958326464662) (lf 882790748243132424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608356753915930) (lf 8707601874500905631764) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358953151) (lf 1153055660595642472) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 6420241640352802766872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325175) (lf 10402529328) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 828752495148138532) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217805837) (lf 3285391) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877763674252) (lf 117659287601196) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772262603) (lf 7305649318299359805448) (lf 15772262603) (lf 15772262603)) (node (lf 69826438324271) (lf 1153029267886997542) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1543675923) (lf 11678277678) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 8855446056262632734764) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 9076842996352382992396) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 8707908139066776682552) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893717) (lf 8855121781696298680336) (lf 5972893717) (lf 5972893717)) (node (lf 4362543157) (lf 747682759690207244) (lf 4362543157) (lf 4362543157)) (node (lf 6241820749) (lf 828743700665794580) (lf 6241820749) (lf 6241820749)) (lf 141303419248833))) (node (node (node (lf 11074183301) (lf 3293509) (lf 11074183301) (lf 11074183301)) (node (lf 7046750245) (lf 8265006119719660945432) (lf 7046750245) (lf 7046750245)) (node (lf 614467) (lf 972885277557686299) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 8707691955289546227748) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093893) (lf 3473785) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384971407) (lf 12080283700) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 972852292208689160) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452463) (lf 972878680487821360) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840616371656237060) (lf 14362632278) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 6936804533563976614036) (lf 8265006136212335362102) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 8707601871202370748430) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913337) (lf 9076861041537218084932) (lf 7986913337) (lf 7986913337))) (node (node (lf 119309428007049) (lf 112159850332176) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565532897432) (lf 828747553117241358) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827031) (lf 6789140491931134230550) (lf 1827031) (lf 1827031)) (lf 3244301))) (node (node (node (lf 10134560903) (lf 3244369) (lf 10134560903) (lf 10134560903)) (node (lf 7046897673) (lf 10469670940) (lf 7046897673) (lf 7046897673)) (node (lf 1630279) (lf 134150821412944) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261412394) (lf 972867685371740196) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9731956871) (lf 9664225296) (lf 9731956871) (lf 9731956871)) (node (lf 7583703087) (lf 131954281152576) (lf 7583703087) (lf 7583703087)) (node (lf 122059348295822) (lf 140746615816200) (lf 122059348295822) (lf 122059348295822)) (node (lf 13577312605488510795824) (lf 130849266335792) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 47832446984211) (lf 918828892922937388) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407757334) (lf 9371954901322555981888) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272279) (lf 9002983963562884136974) (lf 15101272279) (lf 15101272279)) (node (lf 17248985325) (lf 1062977062656868432) (lf 17248985325) (lf 17248985325))) (node (node (lf 990878240020267148) (lf 7084369458605781860368) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564827) (lf 747682760361295894) (lf 1564827) (lf 1564827)) (node (lf 106994141370981130044981282) (lf 1044917583901753366) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178785)))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 8855139800492854706200) (lf 1351843) (lf 1351843)) (node (lf 1548445) (lf 828753601303609382) (lf 1548445) (lf 1548445)) (node (lf 7315693605) (lf 747687701318516772) (lf 7315693605) (lf 7315693605))) (node (node (lf 684626317392527492) (lf 3440993) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90673421184014633310388236) (lf 1008892084881096732) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15637979273) (lf 666607517010395144) (lf 15637979273) (lf 15637979273)) (node (lf 132507057823917) (lf 9076897052742051069988) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3288473609) (lf 10940022812) (lf 3288473609) (lf 3288473609)) (node (lf 16308936883) (lf 8264925065921484406828) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 8781478918390379118604) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 8707746009480191049784) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 117658683621460) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 972852292208517128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 1153011674492731412) (lf 1810587) (lf 1810587)) (node (lf 1153061708849987774) (lf 1153056760375722092) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 3691372583) (lf 8264916047727113371672) (lf 3691372583) (lf 3691372583)) (node (lf 4362543153) (lf 134150821412912) (lf 4362543153) (lf 4362543153)) (node (lf 7449944167) (lf 972867685371478052) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743115) (lf 3441009) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189316623) (lf 98967723868206) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 9076536749378697986056) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 972868784883367974) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 12215148598) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 918829987132964910) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 1153052355886694412) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805995245751) (lf 9076861034940148318264) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5972893705) (lf 6715317483540607893520) (lf 5972893705) (lf 5972893705)) (node (lf 3825639449) (lf 891797947766325260) (lf 3825639449) (lf 3825639449)) (node (lf 1843421) (lf 891794095449096212) (lf 1843421) (lf 1843421)) (lf 3219847))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 3825524745) (lf 963853888913047576) (lf 3825524745) (lf 3825524745)) (node (lf 1663171) (lf 1071964473856475204) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 1153022670682914852) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 855780147877691534) (lf 139650057355316) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 990904631520952460) (lf 140746615554056) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 1107986671322202160) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657349) (lf 15033172035) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 8265105215404137693238) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 1153011674090078222) (lf 1777753) (lf 1777753)) (node (lf 7852597337) (lf 1062958370958999622) (lf 7852597337) (lf 7852597337))) (node (node (lf 972878684850667656) (lf 131951059927056) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499755) (lf 698140415546802196) (lf 499755) (lf 499755)) (node (lf 6510338137) (lf 7969732112650693017622) (lf 6510338137) (lf 6510338137)) (lf 3326223))) (node (node (node (lf 11208351879) (lf 3424597) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 139648446742556) (lf 1400875) (lf 1400875)) (node (lf 12027736550504384708614) (lf 1108004265991782488) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 1098968476817162276) (lf 16040943819) (lf 16040943819))) (node (node (lf 783705509597364358) (lf 810737552788455440) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362477613) (lf 123158993305676) (lf 4362477613) (lf 4362477613)) (node (lf 1071978770662473870) (lf 9076861008551869251592) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 141303419363565) (lf 1108004263508508720) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 84023517546404981246148614) (lf 1080959579020197934) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 9371954913417183887446) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866687640) (lf 6051207677487115059220) (lf 123159866687640) (lf 123159866687640)) (node (lf 140753864851676) (lf 1071986461069115472) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 1946361873) (lf 8855301925681393827856) (lf 1946361873) (lf 1946361873)) (node (lf 855787295240175770) (lf 972862741730230294) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1876163) (lf 7231952421693516349462) (lf 1876163) (lf 1876163)) (lf 3260709)))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 100065759117336) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 972868789379727398) (lf 8523358271) (lf 8523358271)) (node (lf 15906709733) (lf 747687703466000420) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 3539297) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125925) (lf 9371909845535072895004) (lf 130303739125925) (lf 130303739125925)) (node (lf 127556637982856) (lf 7305586267904576503816) (lf 127556637982856) (lf 127556637982856)) (node (lf 15906676941) (lf 972868784883105830) (lf 15906676941) (lf 15906676941))) (node (node (lf 79724190736521) (lf 864780749122306076) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 8264961094718503436332) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 1153029266142167052) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662517) (lf 1153030368606601272) (lf 16443662517) (lf 16443662517))) (node (node (lf 1677910025) (lf 5756068777307456864272) (lf 1677910025) (lf 1677910025)) (node (lf 3825655861) (lf 1071941932593037320) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 828743699055116308) (lf 1728715) (lf 1728715)) (lf 17249067233))) (node (node (node (lf 4630814725) (lf 3473729) (lf 4630814725) (lf 4630814725)) (node (lf 819750800901554310) (lf 7084360455804573614104) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 106115624304824) (lf 101165472284728) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986864231) (lf 1098968476816900132) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552835723) (lf 3539313) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026049810471) (lf 11677630510) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 7305658325498614562824) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192058031) (lf 1153040263003439142) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 12886237248) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 9371954891426951331886) (lf 134702322573461) (lf 134702322573461)) (node (lf 122610110881943) (lf 1153003977508569102) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805189939383) (lf 1044942872669454404) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 101715094462613) (lf 8264843985735028801552) (lf 101715094462613) (lf 101715094462613)) (node (lf 466969) (lf 1062934733606715404) (lf 466969) (lf 466969)) (node (lf 1810589) (lf 1071938082557263892) (lf 1810589) (lf 1810589)) (lf 3449251))) (node (node (node (lf 4764803079) (lf 3375437) (lf 4764803079) (lf 4764803079)) (node (lf 3288637449) (lf 8855401009271242670104) (lf 3288637449) (lf 3288637449)) (node (lf 11953940565911115702338) (lf 140750642962500) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7584161895) (lf 8560172045895129923620) (lf 7584161895) (lf 7584161895))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 117659958689846) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062970472097415308) (lf 8560117987306438590472) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856913489) (lf 1071964470836232240) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6641530511650192507012) (lf 16107724912) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508519) (lf 918839882737614912) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288983) (lf 7969822180245194080270) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862825560) (lf 1153049061244076102) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1269907) (lf 7527046280379342618640) (lf 1269907) (lf 1269907)) (node (lf 417835) (lf 828747553519894548) (lf 417835) (lf 417835)) (node (lf 141302345490649) (lf 9076536757075279380502) (lf 141302345490649) (lf 141302345490649)) (lf 3211543))) (node (node (node (lf 13356032135) (lf 3359063) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 7084333436405832597532) (lf 11611234443) (lf 11611234443)) (node (lf 15503909063) (lf 1071984265065775208) (lf 15503909063) (lf 15503909063)) (node (lf 62129722712141) (lf 8707836070477622345764) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1140973577) (lf 1008895936393117712) (lf 1140973577) (lf 1140973577)) (node (lf 62126769446957) (lf 15033172052) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192721) (lf 1153003977374351372) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837160) (lf 1099005860212703280) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118207768879251) (lf 105564055699520) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669479) (lf 698136016694919176) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 8707538824106122330132) (lf 761883) (lf 761883)) (node (lf 134156258083004) (lf 140753863868496) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 6509797393) (lf 8265060158517142978576) (lf 6509797393) (lf 6509797393)) (node (lf 4094074925) (lf 90170355744804) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 891795194960723990) (lf 1892547) (lf 1892547)) (lf 3326247))))) (node (node (node (node (node (lf 155653) (lf 3440941) (lf 155653) (lf 155653)) (node (lf 6510092305) (lf 8265105194513416765456) (lf 6510092305) (lf 6510092305)) (node (lf 12953559197) (lf 972867689868099620) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 140747555340310) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432583) (lf 3277145) (lf 84122371432583) (lf 84122371432583)) (node (lf 1417261) (lf 9371765730346996776988) (lf 1417261) (lf 1417261)) (node (lf 15637995717) (lf 140753998102555) (lf 15637995717) (lf 15637995717)) (node (lf 16175177963) (lf 8707908128071660404772) (lf 16175177963) (lf 16175177963))) (node (node (lf 44533509398543) (lf 13087473688) (lf 44533509398543) (lf 44533509398543)) (node (lf 62126769446929) (lf 139652339056726) (lf 62126769446929) (lf 62126769446929)) (node (lf 1513271053890756624) (lf 76971183046668) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 111830139851395719213236274) (lf 140753326932016) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 118209782145159) (lf 1080969474624847936) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802505322663) (lf 85221278351368) (lf 135802505322663) (lf 135802505322663)) (node (lf 680011) (lf 7305649324896429572116) (lf 680011) (lf 680011)) (node (lf 14093884496544365527102) (lf 9076861061328427384936) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335443) (lf 3522871) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 123155503644696) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575599) (lf 101165472088112) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 9002758795676143108132) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957921293) (lf 3342701) (lf 24740957921293) (lf 24740957921293)) (node (lf 846771849111306380) (lf 105564659515436) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7181279307) (lf 6125057697579801018376) (lf 7181279307) (lf 7181279307)) (node (lf 62129856929839) (lf 8560118003799113007142) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9731948680) (lf 1144003926019784732) (lf 9731948680) (lf 9731948680)) (node (lf 64324987412517) (lf 8855355984270085161004) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974708232082422267924) (lf 8707836057283482812428) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800663) (lf 1107986671322398776) (lf 8523800663) (lf 8523800663))) (node (node (lf 48932092846103) (lf 7526956208386795044880) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655833) (lf 698139315498287116) (lf 3825655833) (lf 3825655833)) (node (lf 6510321749) (lf 1071938082557001748) (lf 6510321749) (lf 6510321749)) (lf 17248952545))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (node (lf 3288653861) (lf 9371765728147973521432) (lf 3288653861) (lf 3288653861)) (node (lf 140750441906360) (lf 891820483057057819) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040927463) (lf 828752496758816804) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479126669) (lf 3408249) (lf 112710479126669) (lf 112710479126669)) (node (lf 91277957943850287122169870) (lf 100067638165556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 828737101985349640) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 1153056755678101542) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801187861) (lf 1335380) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 1008905279020630068) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 738668409583337486) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050110474928310) (lf 8707908145663846449220) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 101715094446217) (lf 98965710602256) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532897460) (lf 140746884603916) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101321431) (lf 9076861015148939018260) (lf 15101321431) (lf 15101321431)) (lf 3211529))) (node (node (node (lf 4764917767) (lf 3539277) (lf 4764917767) (lf 4764917767)) (node (lf 3825606665) (lf 100066027552796) (lf 3825606665) (lf 3825606665)) (node (lf 15369609413) (lf 127553751547984) (lf 15369609413) (lf 15369609413)) (node (lf 131957033582820) (lf 9002902910864219226148) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 96216999387275) (lf 734172510832263184) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695688749) (lf 12885590080) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040648847) (lf 1044909887320621064) (lf 16040648847) (lf 16040648847)) (node (lf 62129722499121) (lf 118753162035248) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 810733705035423876) (lf 878297596391964716) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 93696104730989123407855654) (lf 8855401031261475225664) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385241) (lf 9076626824669780443150) (lf 5973385241) (lf 5973385241)) (node (lf 1040507) (lf 1098997064119550032) (lf 1040507) (lf 1040507))) (node (node (lf 103914386137229) (lf 7084333429808762830864) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548443) (lf 1071941933398343700) (lf 1548443) (lf 1548443)) (node (lf 140752589668568) (lf 747680006884605974) (lf 140752589668568) (lf 140752589668568)) (lf 3473693)))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 6346382606463792283672) (lf 303139) (lf 303139)) (node (lf 1548469) (lf 140748495478820) (lf 1548469) (lf 1548469)) (node (lf 7047258181) (lf 9076861016248450646038) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731907717) (lf 3318163) (lf 9731907717) (lf 9731907717)) (node (lf 59926403915789) (lf 9371810766343270563868) (lf 59926403915789) (lf 59926403915789)) (node (lf 15637995657) (lf 6051198663690790535176) (lf 15637995657) (lf 15637995657)) (node (lf 15906726061) (lf 1153049058962374692) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473613) (lf 89620398899224) (lf 3288473613) (lf 3288473613)) (node (lf 7717969971) (lf 7084333445201925619756) (lf 7717969971) (lf 7717969971)) (node (lf 7718215763) (lf 828739302619283468) (lf 7718215763) (lf 7718215763)) (node (lf 16577880275) (lf 1108019656671526960) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026202252887867526) (lf 112155823800387) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 891787497707888648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 8781388850795878055956) (lf 1827037) (lf 1827037)) (node (lf 141304358887647) (lf 1153056760107286632) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 872488965) (lf 3473723) (lf 872488965) (lf 872488965)) (node (lf 1026919682161262724) (lf 7084324427007554584600) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114325167) (lf 118757658394672) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 882795691481890852) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000833945388945089052676) (lf 3309935) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 123156845821996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 738665111048454152) (lf 13758980235) (lf 13758980235)) (node (lf 69826438291503) (lf 891803991053746214) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3422740499) (lf 11677491246) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593337364) (lf 9371954890327439704108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 1153049057351761932) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975031351) (lf 8781695115361749106744) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759285257) (lf 85771570872336) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543157) (lf 85221546786828) (lf 4362543157) (lf 4362543157)) (node (lf 6241820701) (lf 8560117993903508357140) (lf 6241820701) (lf 6241820701)) (lf 1157564758318907584))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (node (lf 3825606695) (lf 8855301930079440338968) (lf 3825606695) (lf 3825606695)) (node (lf 680003) (lf 972885282054144068) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 8781478931584518651940) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552966797) (lf 3506553) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015105872015) (lf 117659824472116) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793800333) (lf 1044909887320358920) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 1044936275599491120) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 9371810780636921724982) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 8781388847497343172622) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986815065) (lf 1153051260133146692) (lf 7986815065) (lf 7986815065))) (node (node (lf 828746454143238280) (lf 9664364560) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565532881048) (lf 882790748645785614) (lf 105565532881048) (lf 105565532881048)) (node (lf 17114587351) (lf 7231862349700968775702) (lf 17114587351) (lf 17114587351)) (lf 3162383))) (node (node (node (lf 11208302727) (lf 3342673) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786848202788) (lf 117658213859356) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1468229559387742274) (lf 135250333057104) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16040960235) (lf 1044925280483409956) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 13087408144) (lf 11745239183) (lf 11745239183)) (node (lf 35737416622097) (lf 139650862661696) (lf 35737416622097) (lf 35737416622097)) (node (lf 130855441318030) (lf 8560262102494514708488) (lf 130855441318030) (lf 130855441318030)) (node (lf 13577312605488242360368) (lf 135247849717808) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 47832446984199) (lf 918841537910636588) (lf 47832446984199) (lf 47832446984199)) (node (lf 101717107957927) (lf 9371954907919625748556) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509721) (lf 9076770939857856561166) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248985309) (lf 1071984262045827152) (lf 17248985309) (lf 17248985309))) (node (node (lf 990895282651873428) (lf 7527136352371890192400) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466539) (lf 85222217875478) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 1062931982679670806) (lf 1892581) (lf 1892581)) (lf 3244321)))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 94568200896536) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 882796796832153638) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 6789149506826970382372) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 3473761) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 1080949679992766492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143113) (lf 8707529810309797806088) (lf 15638143113) (lf 15638143113)) (node (lf 16175177933) (lf 1153056755543883812) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957257) (lf 10469531676) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 7527082324569524437036) (lf 12282388627) (lf 12282388627)) (node (lf 1089988771729391762) (lf 1153022669072302092) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679253) (lf 1153029269094957112) (lf 7852679253) (lf 7852679253))) (node (node (lf 1677910037) (lf 123156241842260) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 972862740790706184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 6789149498030877360148) (lf 1827027) (lf 1827027)) (lf 1153061708313116862))) (node (node (node (lf 1409392645) (lf 3375425) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 8855211858086892765208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806208975238779568176) (lf 135250333057072) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986815079) (lf 1044925280483147812) (lf 7986815079) (lf 7986815079))) (node (node (lf 112709673787531) (lf 3457393) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026184060967) (lf 100067235512366) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388921925) (lf 1153011673687425032) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090799) (lf 1044926379995037734) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 12214362166) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 8265060175009817395246) (lf 101716973740181) (lf 101716973740181)) (node (lf 103366625961301253300994070) (lf 1153056753933271052) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310323415) (lf 891820483728162884) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5973155865) (lf 7084252365015470014480) (lf 5973155865) (lf 5973155865)) (node (lf 4362543129) (lf 85221547048972) (lf 4362543129) (lf 4362543129)) (node (lf 15101304989) (lf 1153030366190682132) (lf 15101304989) (lf 15101304989)) (lf 3227907))) (node (node (node (lf 1006706695) (lf 3260743) (lf 1006706695) (lf 1006706695)) (node (lf 7046897703) (lf 1008889885857841176) (lf 7046897703) (lf 7046897703)) (node (lf 1728707) (lf 1098986071620747332) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 7305793448880598712356) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980976582794) (lf 3416479) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1071961176664260774) (lf 105565330604086) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1062962225558880396) (lf 7231952413996934955016) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946281) (lf 140749836845104) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339658901) (lf 15033983072) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 8855401025763917086774) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 828740400520232974) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852597305) (lf 1098987168514834502) (lf 7852597305) (lf 7852597305))) (node (node (lf 972878684850651272) (lf 139647641436176) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516147) (lf 738675560972320788) (lf 516147) (lf 516147)) (node (lf 6510338129) (lf 8560027923010472411158) (lf 6510338129) (lf 6510338129)) (lf 3195157))) (node (node (node (lf 13355835527) (lf 3473749) (lf 13355835527) (lf 13355835527)) (node (lf 3154485291) (lf 7527046286976412385308) (lf 3154485291) (lf 3154485291)) (node (lf 1761479) (lf 140751984590875) (lf 1761479) (lf 1761479)) (node (lf 16040943787) (lf 1107975676206120996) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187857) (lf 864780748316999696) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 131955086458956) (lf 3288702993) (lf 3288702993)) (node (lf 62128917192781) (lf 1153056753664835592) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363561) (lf 140751984590896) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10256777044238889312262) (lf 864790095440904244) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015777091735) (lf 9372026971011221946454) (lf 105015777091735) (lf 105015777091735)) (node (lf 778333) (lf 675621311187435540) (lf 778333) (lf 778333)) (node (lf 140753864851644) (lf 1108015258624950352) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 4362313753) (lf 9371810759746200797200) (lf 4362313753) (lf 4362313753)) (node (lf 4362575925) (lf 1044920335768289302) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 828744800177422358) (lf 1876131) (lf 1876131)) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 1597575) (lf 1597575)) (node (lf 3557138469) (lf 105563317338136) (lf 3557138469) (lf 3557138469)) (node (lf 4228309039) (lf 1044926383417786406) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 7969741127546529169444) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3195235) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 9371954881531346681884) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044953874094915720) (lf 675614716265152520) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15906676909) (lf 1044926379994775590) (lf 15906676909) (lf 15906676909))) (node (node (lf 79724123619464) (lf 918841536836894748) (lf 79724123619464) (lf 79724123619464)) (node (lf 1482805) (lf 8265006130714777223212) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 8560181039900245147660) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547829) (lf 972878680488017976) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410071) (lf 83572547584016) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813337) (lf 1098963530357309448) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728667) (lf 882786895388868628) (lf 1728667) (lf 1728667)) (lf 17249067201))) (node (node (node (lf 9463472261) (lf 3506497) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652258) (lf 7896017195049270280216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1153027620231151800) (lf 1044936279022436408) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 1107975676205858852) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321394720901) (lf 3506547) (lf 86321394720901) (lf 86321394720901)) (node (lf 34637770711055) (lf 117659421818926) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 747672310303211528) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734831) (lf 8781695105466144456742) (lf 17114734831) (lf 17114734831))) (node (node (lf 46731190509587) (lf 12885450816) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447589) (lf 7084369478396991160372) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 6125057700878335901710) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050111280365782) (lf 1107993268392165444) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 119307280507029) (lf 8855139796094808195088) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719541) (lf 1071941932861472780) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 1098959680724140052) (lf 1826911) (lf 1826911)) (lf 3482023))) (node (node (node (lf 1543626759) (lf 3391821) (lf 1543626759) (lf 1543626759)) (node (lf 7046832165) (lf 9371909843336049639448) (lf 7046832165) (lf 7046832165)) (node (lf 11953868503918561476612) (lf 108862053679174) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7584161893) (lf 1153029267752779812) (lf 7584161893) (lf 7584161893))) (node (node (lf 9961448974183116652550) (lf 3441023) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 123157516910646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040681671) (lf 1153022668803866632) (lf 16040681671) (lf 16040681671)) (node (lf 62129856913457) (lf 140750642249776) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 702645114753925252) (lf 17046986878) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 65424767508503) (lf 8855355995265201438784) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348761) (lf 8560117990604973473806) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693418338862825528) (lf 9076861042636729712710) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1269899) (lf 774698306382430224) (lf 1269899) (lf 1269899)) (node (lf 94905178124558540946620442) (lf 882790749048438804) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 141302345474265) (lf 1153011674626949142) (lf 141302345474265) (lf 141302345474265)) (lf 3277079))) (node (node (node (lf 7305658333200028598407) (lf 3408215) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 8264925057125391384604) (lf 15772000427) (lf 15772000427)) (node (lf 14430036103) (lf 140753058881640) (lf 14430036103) (lf 14430036103)) (node (lf 62129722662989) (lf 8781623046772594769956) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 26939175854089) (lf 1008885487811190800) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695672337) (lf 16107044948) (lf 62125695672337) (lf 62125695672337)) (node (lf 1513271053890756684) (lf 738667307924226060) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507124990184) (lf 1108013059601662000) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 100615582834823) (lf 105558753960000) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669463) (lf 698139315229851656) (lf 135802102669463) (lf 135802102669463)) (node (lf 778323) (lf 6125057704176870785044) (lf 778323) (lf 778323)) (node (lf 2089087) (lf 9076861052532334362712) (lf 2089087) (lf 2089087))) (node (node (lf 6510092317) (lf 8855355968876922372112) (lf 6510092317) (lf 6510092317)) (node (lf 4094074909) (lf 828752501791981604) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 1153030366324899862) (lf 1892515) (lf 1892515)) (lf 3424553))))) (node (node (node (node (node (lf 90119) (lf 3457325) (lf 90119) (lf 90119)) (node (lf 1297071878934036496) (lf 8855401004873196158992) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 1581245) (lf 1044925283906158628) (lf 1581245) (lf 1581245)) (node (lf 1990819) (lf 9076770944255903072278) (lf 1990819) (lf 1990819))) (node (node (lf 9731907719) (lf 3359067) (lf 9731907719) (lf 9731907719)) (node (lf 26941055082509) (lf 864776895999770652) (lf 26941055082509) (lf 26941055082509)) (node (lf 13356277897) (lf 630578717843881992) (lf 13356277897) (lf 13356277897)) (node (lf 132507057873101) (lf 8781695104366632828964) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1140957193) (lf 810737553325326360) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 131956428636256) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078755344) (lf 1062926485121531916) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16577896691) (lf 1099009158747635760) (lf 16577896691) (lf 16577896691))) (node (node (lf 819738705199775878) (lf 1080969471201927232) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802505322647) (lf 828747552714588168) (lf 135802505322647) (lf 135802505322647)) (node (lf 1007699) (lf 738671708118220820) (lf 1007699) (lf 1007699)) (node (lf 115457101795695841518534718) (lf 1153051262549065832) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 810742502000967812) (lf 131951596797976) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114341567) (lf 107762541953072) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 9076545771971115532324) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143965709) (lf 3162479) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062952877763674276) (lf 112161729380396) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5167996939) (lf 738665108900970504) (lf 5167996939) (lf 5167996939)) (node (lf 62129856897071) (lf 9076626837863919976486) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9731932296) (lf 11544059948) (lf 9731932296) (lf 9731932296)) (node (lf 31339638464533) (lf 963864884029325356) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400518164) (lf 1153040261258608652) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800631) (lf 140749837041720) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677893641) (lf 684626313834856464) (lf 1677893641) (lf 1677893641)) (node (lf 466999) (lf 698140415009931276) (lf 466999) (lf 466999)) (node (lf 6510321741) (lf 140747420860436) (lf 6510321741) (lf 6510321741)) (lf 17248952513))) (node (node (node (lf 11074117765) (lf 3227973) (lf 11074117765) (lf 11074117765)) (node (lf 3825524773) (lf 864774696976515096) (lf 3825524773) (lf 3825524773)) (node (lf 565315) (lf 891820488761327684) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 7969822192339821985828) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552868493) (lf 3424633) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218744414351) (lf 105565196386356) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939107644646129676) (lf 882780298319101960) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 882806686598234160) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980732527781374738436) (lf 688195) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 9371954894725486215220) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 7969732108252646506510) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913385) (lf 8781695121958818873412) (lf 7986913385) (lf 7986913385))) (node (node (lf 119307280490633) (lf 100065222246416) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495992472) (lf 738675560569667598) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1843423) (lf 6125057705276382412822) (lf 1843423) (lf 1843423)) (lf 3227913))) (node (node (node (lf 4765048839) (lf 3178833) (lf 4765048839) (lf 4765048839)) (node (lf 7046897713) (lf 105563585773596) (lf 7046897713) (lf 7046897713)) (node (lf 13758931077) (lf 129752774836304) (lf 13758931077) (lf 13758931077)) (node (lf 1925227) (lf 9076689887159191650340) (lf 1925227) (lf 1925227))) (node (node (lf 9731956875) (lf 9663963152) (lf 9731956875) (lf 9731956875)) (node (lf 4362477615) (lf 117660629778496) (lf 4362477615) (lf 4362477615)) (node (lf 16040845455) (lf 1071931485487497224) (lf 16040845455) (lf 16040845455)) (node (lf 62129454063665) (lf 127550328799280) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 864785697394393132) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 9371909865326282195008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288921) (lf 140747018469390) (lf 6510288921) (lf 6510288921)) (node (lf 1007731) (lf 1108004263508508752) (lf 1007731) (lf 1007731))) (node (node (lf 121506572181645) (lf 8264925050528321617936) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564851) (lf 1107970730417373204) (lf 1564851) (lf 1564851)) (node (lf 140752589652184) (lf 828744798566744086) (lf 140752589652184) (lf 140752589652184)) (lf 3490077)))) (node (node (node (node (lf 1138821) (lf 3440943) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 6420169582758764707864) (lf 319523) (lf 319523)) (node (lf 12684992669) (lf 140748495216676) (lf 12684992669) (lf 12684992669)) (node (lf 7852630117) (lf 1153051257046138902) (lf 7852630117) (lf 7852630117))) (node (node (lf 10268778629) (lf 3375457) (lf 10268778629) (lf 10268778629)) (node (lf 90671650296583557193433100) (lf 918820091528314908) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638143173) (lf 666607514862911496) (lf 15638143173) (lf 15638143173)) (node (lf 16175177957) (lf 9076861023945032040484) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957261) (lf 107212584943640) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 7527055302971760164908) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 8560117989505461846028) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 140753998102576) (lf 16577880243) (lf 16577880243))) (node (node (lf 963870386017198214) (lf 112163272949836) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653869361651925142) (lf 891797947497889800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 9002749779680795328532) (lf 1810643) (lf 1810643)) (node (lf 1153061708850118878) (lf 9076870070726705397868) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 7527046284777389129752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1144019871287656622) (lf 127553751547952) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9003074085041038983332) (lf 891802890870849572) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017446539126980612) (lf 3375473) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062952877763625100) (lf 131952938975276) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925323) (lf 7969732104954111623176) (lf 1925323) (lf 1925323)) (node (lf 13503521126143666995246) (lf 8560181054193896308774) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10134659219) (lf 13087653934) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 8264952088618760306734) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 65426915254295) (lf 9076861010750892507148) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310421719) (lf 9076843020541638803512) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 48929945329673) (lf 6346382602065745772560) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825639449) (lf 828747552983023628) (lf 3825639449) (lf 3825639449)) (node (lf 6241755165) (lf 9076626827968315326484) (lf 6241755165) (lf 6241755165)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3162439) (lf 13221798021) (lf 13221798021)) (node (lf 3288653833) (lf 918817892505059352) (lf 3288653833) (lf 3288653833)) (node (lf 1614019) (lf 1044942876092203076) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 9002839860469435924516) (lf 16040911047) (lf 16040911047))) (node (node (lf 6346382602072256233604) (lf 3539321) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131404458746023) (lf 123157382692916) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886822541) (lf 1062924286098276360) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 1062950674377408560) (lf 17114718383) (lf 17114718383))) (node (node (lf 99516071190675) (lf 14362894422) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 8265060179407863906358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 9002749776382260445198) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986815033) (lf 972886377069412422) (lf 7986815033) (lf 7986815033))) (node (node (lf 972861642219094152) (lf 117657408552976) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516157) (lf 1044920335231418382) (lf 516157) (lf 516157)) (node (lf 2089183) (lf 7305649325995941199894) (lf 2089183) (lf 2089183)) (lf 3244303))) (node (node (node (lf 13355786375) (lf 3375445) (lf 13355786375) (lf 13355786375)) (node (lf 10920940896786177097736) (lf 123155772080156) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 1468220762288046086) (lf 17181139024) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 15906726091) (lf 1062939679261327396) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 774708755769425936) (lf 11745222795) (lf 11745222795)) (node (lf 62126769446959) (lf 13690896460) (lf 62126769446959) (lf 62126769446959)) (node (lf 130856783528078) (lf 1153040260990173192) (lf 130856783528078) (lf 130856783528078)) (node (lf 13577312604388730732592) (lf 17180524592) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10256632912558071889926) (lf 819750800632234030) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107957911) (lf 1144031961552699476) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384921) (lf 1153040261392826382) (lf 14564384921) (lf 14564384921)) (node (lf 17248985277) (lf 1108013059601662032) (lf 17248985277) (lf 17248985277))) (node (node (lf 990895282651873420) (lf 864770298930003984) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466523) (lf 882790749182656534) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 1107967979624464406) (lf 1925349) (lf 1925349)) (lf 3277089)))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 95667712540696) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 891803996086911014) (lf 4362592311) (lf 4362592311)) (node (lf 7852564517) (lf 7231871364596804927524) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 8265105201110486532124) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127557845958852) (lf 6124994647185017716744) (lf 127557845958852) (lf 127557845958852)) (node (lf 16175177901) (lf 828753594659766310) (lf 16175177901) (lf 16175177901))) (node (node (lf 44533509398537) (lf 13087506460) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308953267) (lf 7896017206044386557996) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 7969876222341210996748) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852433461) (lf 891813886658396216) (lf 7852433461) (lf 7852433461))) (node (node (lf 13745439023113) (lf 123151745450051) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 1044920334828765192) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 7231871355800711905300) (lf 1827019) (lf 1827019)) (lf 1148553160883421374))) (node (node (node (lf 4630618117) (lf 3408193) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 7084333434206809341976) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197744825) (lf 17181138992) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274567) (lf 1062939679261065252) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049483) (lf 3482023) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026184060943) (lf 105564793733166) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162635) (lf 747672308155727880) (lf 59928820162635) (lf 59928820162635)) (node (lf 140203907735783) (lf 140748629082150) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161207443) (lf 13087719478) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025331) (lf 1008901980485746734) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 6051198666989325418510) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323383) (lf 1153030369411907652) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 48932092846089) (lf 7526974222785304559632) (lf 48932092846089) (lf 48932092846089)) (node (lf 532537) (lf 972862741059141644) (lf 532537) (lf 532537)) (node (lf 1810637) (lf 972858889278717972) (lf 1810637) (lf 1810637)) (lf 3260675))) (node (node (node (lf 1543577607) (lf 3293511) (lf 1543577607) (lf 1543577607)) (node (lf 7046750217) (lf 1143997876692221976) (lf 7046750217) (lf 7046750217)) (node (lf 1613893) (lf 1107993270875504708) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 882795692287361060) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980775231620) (lf 3359103) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071952929991475342) (lf 112162400469046) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472097464460) (lf 828737103596027912) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856946257) (lf 107757508788272) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516071190661) (lf 16107462768) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 9371954895824997842998) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 972855590743572494) (lf 5973401685) (lf 5973401685)) (node (lf 7852466233) (lf 1107994367903793222) (lf 7852466233) (lf 7852466233))) (node (node (lf 237595) (lf 6420241635954756255760) (lf 237595) (lf 237595)) (node (lf 516139) (lf 747682760227078164) (lf 516139) (lf 516139)) (node (lf 6510288977) (lf 8781388851895389683734) (lf 6510288977) (lf 6510288977)) (lf 3277077))) (node (node (node (lf 11208417415) (lf 3490133) (lf 11208417415) (lf 11208417415)) (node (lf 7181033515) (lf 7895981168451274506268) (lf 7181033515) (lf 7181033515)) (node (lf 1892551) (lf 140751984877656) (lf 1892551) (lf 1892551)) (node (lf 1071986469458493610) (lf 140748494864420) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1140973581) (lf 864770297789153296) (lf 1140973581) (lf 1140973581)) (node (lf 7583703085) (lf 139651667968076) (lf 7583703085) (lf 7583703085)) (node (lf 53331750395921) (lf 1153002877862707212) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419347177) (lf 1062977062656868400) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10256777044238822162438) (lf 1008905279020490804) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505339063) (lf 9372026976508780085344) (lf 135802505339063) (lf 135802505339063)) (node (lf 761939) (lf 6789077440436839301140) (lf 761939) (lf 761939)) (node (lf 140753864720572) (lf 140753326932048) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 6509797401) (lf 918813494458548240) (lf 6509797401) (lf 6509797401)) (node (lf 4362575917) (lf 1107970730551590934) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 7969822184643240591382) (lf 1925351) (lf 1925351)) (lf 3326245)))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 112160387203096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 1062940781927301158) (lf 8523341879) (lf 8523341879)) (node (lf 15638241477) (lf 8560036937906308562980) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 3359083) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 95669054717996) (lf 103915460010125) (lf 103915460010125)) (node (lf 127557845958792) (lf 7969669054559328321544) (lf 127557845958792) (lf 127557845958792)) (node (lf 15906480301) (lf 1107976775717486630) (lf 15906480301) (lf 15906480301))) (node (node (lf 79724123619464) (lf 107212853379100) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638579237) (lf 918828887621337132) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 1153030365653811212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706416615604) (lf 1044936275599687736) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 5972893719) (lf 6346364587667236257808) (lf 5972893719) (lf 5972893719)) (node (lf 3825655861) (lf 1107970729612066824) (lf 3825655861) (lf 3825655861)) (node (lf 1663131) (lf 81369229557780) (lf 1663131) (lf 1663131)) (lf 141304358904033))) (node (node (node (lf 10000343173) (lf 3522881) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 7084369463003828371480) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1153027620231151800) (lf 1062950677531951160) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 140748494602276) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743109) (lf 3277173) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049777679) (lf 123156980039726) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 7969741112153366380552) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735727) (lf 9076843010646034153510) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 29139004497941) (lf 13087801408) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 8264961099116549947444) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 738668407435853838) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050111280365750) (lf 140750642348100) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 101715094462601) (lf 9371648630159615164432) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974297) (lf 1107970729880502284) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338135) (lf 1107966880113098772) (lf 6510338135) (lf 6510338135)) (lf 3514795))) (node (node (node (lf 2617368583) (lf 3440973) (lf 2617368583) (lf 2617368583)) (node (lf 3825508361) (lf 94568469331996) (lf 3825508361) (lf 3825508361)) (node (lf 11953940561512599404548) (lf 972886377069330459) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 925801) (lf 891802891542118436) (lf 925801) (lf 925801))) (node (node (lf 1215980696489771014) (lf 3473791) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3288719405) (lf 131953610063926) (lf 3288719405) (lf 3288719405)) (node (lf 13624729743) (lf 891787498379329544) (lf 13624729743) (lf 13624729743)) (node (lf 62129856716849) (lf 108857020432432) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 810733705035423890) (lf 17046683715) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 30239992635415) (lf 1008911876090396736) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 8707691943194918322190) (lf 5973401625) (lf 5973401625)) (node (lf 1693418338862694456) (lf 1153056757825585222) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1286173) (lf 7895981161854204739600) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 85222083919892) (lf 1564861) (lf 1564861)) (node (lf 123709958095064) (lf 747680004737122326) (lf 123709958095064) (lf 123709958095064)) (lf 3375389))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 7527082315773431414812) (lf 11745452171) (lf 11745452171)) (node (lf 15503909063) (lf 1071986464089030764) (lf 15503909063) (lf 15503909063)) (node (lf 62129722466349) (lf 9002983975657512042532) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361898505) (lf 734172511369134104) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477585) (lf 17046683732) (lf 4362477585) (lf 4362477585)) (node (lf 1513262256791060496) (lf 738667310071709708) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 140753663541484) (lf 140753058463792) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 118207768879239) (lf 963875884313002048) (lf 118207768879239) (lf 118207768879239)) (node (lf 100617327796375) (lf 698140414741495816) (lf 100617327796375) (lf 100617327796375)) (node (lf 778315) (lf 738671705970737172) (lf 778315) (lf 778315)) (node (lf 14093884496544902529118) (lf 9076870059731589120088) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4362280977) (lf 9371864802941729341456) (lf 4362280977) (lf 4362280977)) (node (lf 4094009373) (lf 882795697320525860) (lf 4094009373) (lf 4094009373)) (node (lf 1990891) (lf 972859988790345750) (lf 1990891) (lf 1990891)) (lf 3457321))))))
set_option maxRecDepth 524288 in
private def p33232 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43fc73581a32203020c0028172a1ff016c86e90fd8336020a87dc01f01ad43e61328e30a1ef186c33250ef8c3643ba87ac7511ce943ce1bd8240a01314a42968dd103764022878c6f70cc943be33290ed8dee39da871c447006611842a7851921c639cc1a38d86a1d703b409250e985020fca829d0531089439e0f28162a1cb00cc2a750e38066153c739861d0e894386325901ea1bf085412050dd8066123c72b50db8dea39da86cce5f1cd61124296846ea1af112431f852b08e543564428e72a1a73fac42850d190662162867c34702c143360c981cb038a39ac6c3852d025605c2865c59709a141ce326878920e643262ff86d08a7714ec29c85a0a18f0df473a454f888e185428b84608a9b15342ca854ea18b1c1c3148608a187002406f50c18a32118285fc44700ca14c485cc393217205ca85ec4750ae542ee073812282e31124239817121730d5442a43938c7e14c4239439187220f9c1c950b7807a046c77450b580ba05c2859c8c10f9d42c6008800d030d42be006818886ab22ac3ee435186aa0f841a850ad8b9611d42a34fe980f63fa2855c5c70bc542a62e786bd0f1d3fe62168ff8831f163421587928317063c00c818aa14f084c0238226a14b0eec1db8a3aa14712a42754fb3803e02e47d950a18b661e942f14807916e201a405c8411015427e13a82c4a13b18b4117509b8cda1b4284cc097019d425e1bb837107e5424e8498a26a12b24040ff893aa12707fc575509188520e2a847c607005142360978188a11717b4844c5ef0da1421e50b8201157d3ebe16287651f5d42160da81ab1b55420e19d815aa1031c1c839507f825e058283ec09701e541ee2e585a09dd3025c06947458e0e1c7a3a0c7410bf21d1236acee91dd61b547735079944e080458350778b6240a283ac58d0b2213a2837c44f0b6211a22f3cd6920dd17962f3858d0bc920c647183dd108220c21b3c36711ba208e4648822948b1cac3928a44a0e719343c4873ea0e3113c3148468a0df28940f98a6ea0db41ac8368205143941b6512906b840207fc574506986fa15220f7c1d903dd419e83381ff03f2282a833ca1d03e6299a832c09701a1418e0ee81d901a1418610b827b0051417e3c486d0917f109421d47f381d604923d7c7af109e11c238cc64308e3112423846178c2e087c38c87f3115622fa82ec30f07e5416e026815ca0b308543288608a0af171c27550558ca201b411f505391a61f12828d03f10cd413e42788d10f85235e46b88d910dd413613c82d290e72324439504b8d9e03cc27550498c121c342d050478c8a1992463c41908691eee3dd88c6a08b0bac1198e9ca0870bac3745041888e117a236c44908d940fe468884ea07b29840fb8a16a077164c2cf84d29a0b041c08a81131a0935de0d3819b036235da81cc06900de13aa81bcc07048a307281ac073206140ce8198b7f032a2df2819c1a703362f4a818c07b09d540be223860d08bd40b61288f60a05706ac28c8a54a053171c2ef50278e12168206cc12f02b9035606a800f01b140962e687390f25408e3b287250efd406621385c90f461e4c32684070b661de433681649adb17243d18d6b884e1e526b4c20103f6282a6b2c5b70ef105963bb87790e0e188c304415f82be00440b244458426010431583450459110e22283df08851ece00587b30f61358e7d3888e9ab7196432b8d691ac635b46ad854507121d0c3aa87071ad5358e32b87590ea635946b18545203140862168796a03f08541bc8240a03b10ac3c8501b842a192c11f50198712221280bc61d0cc9405632990138e0e0df43a15011862e0fca807c30f071940368068f1d1e3e1d34792500da01a3d843a88f6ea01b1d643a78f66a017007c0c45009825e06326b4d0091ad21d3c6ad50098ea21d346ae5007889e084c0278028914f2344453484b911a212a3f8c8d30fe1221638387428fef04c41f947b98f721fda04fc1dd013d18d645588848c6718cc31a8f08a00b16c4801c4a909a5400600f81909fff19541204243842a090a7fec135030d3fee09781869f3716d47cd4fe583b23f927fcc5cf0d9e1e527fbc2150cae090a7fac40508813fce42387cb91821f2a7f8c40708813f8e0ec8fe29fdf22ac3eb481d8b62134a3e0c7c110393fb620687789fd7234c4224fe98cae090243dc8d910f5200e46a8802910322644404fe78f7621fa7eec1d91fb93f962dc8fe3880a07ba3fac84b111a1fd27f0c5b709b1220e42288d311053e762dc8f9c9fbf205c46487e29fbb16ec20981ee9fb7197c10e8e34916b22d43754fd991ae23644094fd784f20b527eac5ed0e7d22d646b88d9115d1ef63de88b49fa7100c21d4fd187863e927e7c3ed05b93f3606581ee9f97085c10c83f29f9309e41554fc788221a7c3bd4fc58cbe1bb23f0c8d50fc13f0e41b881591aa20527e0c45308aa16827dfc5570a16148a7dec50b0a6d3eee1998fb69f730c3c7dbc27908120fca7dac40b02aa07b27d9c1ef03d6102c0b04fb191c610d441fc7c1107d3ebe7d587849f5b0b147d5c8df102322dc408480d91b220327d4c12f00513e9e46c88d69f4b100421d4fa388120a9a7d0c8d711b220d27cfc3d705293e760ec80cd1f37103c0f747bf8f7e1f9a7ccc5ff0bde104c2dd81ed0ef6055438f41ed83b207b27cbc67707e216827cac4af09d1) (ReplayFast.packedGroup 6 0x64c325812503420d5c11e82b1223e44c20d0cdd1109e39d41bd89c6828f00bc3e18082825b064c32590dd01f6020c3e487c3106614a429888591cea43e41bd8e710e861d0411e85f10d7e1992002c00500da440a002ce45195a051c65680731a8a001407e8e30800b397c656812d034239ac03b8dd10a5a39140db80530fda00140b8863d08ba39c23f6ce5f195a04b40d08e6b00ee374472281b700a6020c3e4883310b2436222ec64b21b644320d0ce45034201dc0a341a19c8a094c70d8e451ba2068486e8053001a00640398d4501f6020c3e3845d11821fb40ae81df040e10cc71847d98c3619b437886a08faf0d5c0b7445d8c96112402987c50f92234c419884510b20e4c73a848f1cae1f0c294845c8f9f17a423847c38f9220cc42c846f889211ba096c12d00ee386c7228253195904b6656812d03a6014c7228cad1ba2094c70d80731a8a192c0c9801b21ba020c3e188d10f9a1f643e780731a8a014c1ab90c302dd1f3e11e845f8562038a22ecd8708ba39cc30a851d08c1117630e87070e3e1d0c187840d069504b6722812d028f094c70d412d80e643fa051ce6d08be32b4246814701ea117c6568e6d1cbe112442b87d7092a024c7358493002200ac01f803d1cae361c67f8519014643840968e1b00ce190c239885111a621143e7845d1ce613048778e6e8147117c6568e6d028e215c07a87d7012600fc6c384931cae12547358dd10332028a3ebce6d08be32b40a3885701ea064c0df81cb0926028c72b414788be32b4736848d028d1f5610a8fe88f9f00ac021854f1cad1ec601f809284df10cc17b8a491fa628c20a3ce5f08be32b47368857028e064c1378dd121c2386c24a84931cd6395c3d88093007e06ac6c347b18c86019c0c98449011a06ac6c3812f025a11cc42888d3108a1ec467f80370a9e433c73947b180ce046c7188d45056643440c3426f892a067c735414b832a361a0a3ce6d08be32b442b8495092639ac72b814b014606fc049803f1b0e14644d3412d8a5214ac863818c814739ac22f8cad1cbe11246e880650a5a04b4107864308e6214446988450f621f541378093005600fc01e8d8719fe04ac28c800b028e028c22e426f80ca4332096ce5f1cd6374429680651cda117c65684491c3604b410a864b048207141ab837b1b0e39d409590b8829739b422f8cad1cbe215c2498e57092a39ac04887cf04de38c48708e1b0c86019c67f803708923fec1e4831d02960d1c8048e7308e6434c2a7414b8c86019c67f80370892361c28c81e102961f5c455885508e614a40c54ffb80ce0df48688e75056a435c738885111a621142a78e731cee28f630e832f8dea411a137ce6d08be32b472f88570926395c3e78cff006e023404884951cd611246e880650a5a04b4321847310a2215446988ab108a1f543ee854f1ce609bc6c3834707920d5c0b9812902c109be01b812b0a3207840a3412d9cbe39ac6e8852d00ca39b422f83970892386c10a864b04820d5c1bd8e750a9a0e4c42a826f0e9222ac3ff8e730fba22dc0b98819025a04ac1978d87068e28f23e7ce5f10ae02442498e57092a39ac08d8e311a8a01848978e1b0c860acc8988dd1220a43441e4831d0f9e3fec6c347cf80c2112401c85190a9e39cc899847310a2214c46988c10faa1f3c0a4800901b944ce294852b1cea191c44250d18c86083c1ab837d046a39d43fd90d121ad44166a28061220944c603084490a5a11cc0b88853001223043e780dca25f39ac72f82150c96407c1208dd106f614b42a68a22a25b11c4895c0e1225342cc42951278c3a44963238664a247166c2cb8546a207386c8818e44a243199430482810d6a0b6242bce4510ae386c881c24d1c6143d642288d300ce440a42bce45042a192c12084951cd6215c6e8838921e9215e72f84951cd6192c10a823f05623914296806508921d5c7398e770c3a199436986f70dea39bc738863d0cd2215c239511f8c7a436c73848ad91a21f6222fc8ad08bd44761be818ca237166c2a351198a820df40c55117868e0f3288ac33f066a0fca889c4a909dd44463348682a21f0d1c0af510d8cca187c24c510b8bf617f401450ff81f63512266c4cd0992168287cc63d08e122b60898e3088bf39b422f88ad221143be3b58e76a1db1eb4871c5b3205122b630582150c9609043328357115a39d487c8e45203e37448718e570c2243b473750e3891e1214735884f1cbd22b632588ac913b016c86b488d8e160fca1c2c381070a0fca22fc45f1cd9213e0d1863f109d117e22f90ef0c9644222f5c8d3113a17aa22fd10921fe22348718e75090a395c735864908a239bc10a8241047e43d41ab84291c8a407c1b68dd10a5e117a871c4851cae00cc735910b1c3601641298e4521c6211446987c50366020a885c649115b0854456824088bf068c02b8c03088e00cc04187c50f86234c46888450fb2153c22f846102e639cc2608519025233fc6c38045068e00a40b1809903ca0fca456c37b1159414e8298082915b43e4722488d891243fa42bc8570d5e223445650ff9cbe43e472290ff2213386c883c24f1c6144061a3871e909f016c224852d08e6213c42a88d111561f0c3ee9100a20b2114469910390a21c6287fc05b08920854325901f048237441ab837b1cea0e4c298884f10aa234445587c30fba)) (q (ReplayFast.packedGroup 6 0x398c70c82511c5d23260df81c11192391a804cffd0e313ffe31b86e708e23ff682885049fef1b9c36f8e869fa739443a68e489f9b12f48174fc78ea21d647454fb98dce1b947424f9b8b2a166c2754e7588520e3272fce5f1c6539ce71782671cc539b605880289cd716d40f54e5f8a5638f246cc8d904aa099c7094d6da052171c7f448d99c6a093470f48d58ca208fa464ce1d04aa39e2460c74f1c7922f62e390a2916f0d5c0c548ab8206046469f489fa052171c7dc48999f82431a0b8c06502e1185e1068616912f072486748458db22112445c44f21890e4e2248392911304c48414887a03235b2420c5c32045118e2dc8fcc843f083410f41e383ae078a22dc44708b508d62238462841f083c11a4473889211ca3c0c7650f011e1e3b287868f071d943c1477f8eca1dfa3c2c7650f09209642088248fd321043f448779132225a431c89910ed20ce44c88628fa720cc3e947c990661f22430c8b710c11ffe45b87fe902f232440b47fd91921ff2415c8d510551ede46a87b690bb235442e466b91b219aa416c8d91059207e46c881e8fdf22ac3f7486b918221aa382c8bd0e0919ae44f866a8b17222c2c5482d910e162a415c8890b150f7641583dc905320b41ee47b790520f72005c7b700151ed63da800a9c8b018487c4e318426427270dc21520a91c6603387189b0f10947e94d4580ee407a601c1d91f3504e60ed81388507085c141423f842a08fa11ec215047907a60ec81e883d707640f541f183b207c2117c213045d08b6109822c8453084c114422b842608aa11dc215047511a622784688637086418d451588aa1452113c213044d234e03b8ffe91a3173c46942cd80ee4382157c42b204905de03d8ff6829716dc7e340038006234460182af00d6361c72f814b00c2019c6a28e1b042a05dc71882671c8a0de411d82cd058e3ff41f983c908020f2a6e8c0290bf608fa0bbcd871cbe052c0338e1b055e23440df81771c89361e468848b1cd60abc00187590e9a1d4c7228e751ce615162a29014855f23446e88e6d00ca361c72f42a985520f8c1574fe98b2213ba736c14b11a2361e6c3848b1cd5361e6c38e6c9cef1b0437e4d879cee23446c38e6b1ba201942458e5e9cef23446c38e6b0916052a6c3c8d1220e395c7f447dd8fba22ac3e8460d80721832120c0ed0245052e7188003220a39d485f814b2012391446880030e8e39cc73b806b1b0e064c601821506f20f2c1e4823b048210dc21c83370ca2440a882d0091c8a000c4688e57217d40261dd8d8682ef000c3ac90091cd5052e6c38dd1029638c40018177217f094470d417791a200fc6e88d870326397c00191051c8a395c85f8e7510aa1d1c29888ab1ce61f74867834702520f241ab8176a20b099c00150f38b1a3ee62c884ea905f10a47dc47e78fce0f7444c882ea1df01b410a90550ca20b241679118a17f234472b8e751b0e064c0018e5f0c6e112423983930a5243646e84d8791a2000c6c38e6b0eb21d347228e751cae43cc70d4e5780da269a6c3cd87220d1fee41987fa9b0f23446c381c7007e397c001806d220a37448778e45134e39d424887471cae39cc1a383c902c20d5c09490bea20b000c8828e4520131d3c73a86550a820e248045119848244461b683f2815b0784056510d8952135a6c3cd87220f441c70d51098c9a42e2883c00321e7094471850d18cda3e526c3d0f30006234403689a71cea434446890f300da269c73a8d870006397c31b91051ba204ac2988170a20b000c468806d134e39d43a38e73039608546018379047609041e483cb0ca2100419b842522070fcc16384eca1ff42cc0714fff842a0e247ff50f39c8a43be00182671c6143762cd8550a1b7172c2a550d986f2062a86ac21506f6195411e50d18e9a39aa866c4a909d13ece2dc8fb2934f08544d350c1912221c646a88708c1b111c30690c09cdf112473748858caa0dec44250c7a04e168409b851488c3111c23050c3881a0fca85cc7890e7923464688e30a013000c3aa90d49ff718dc2384fe99fd2000a736ce6d000532b610a8cac9fd31d3473a4e7181de00a2737c52d08e539b63ac8e4499ff08541c48fe890ff14cc2c5887f1192222a656c3791fd123464688cac94931c1c3149100934f195487948d38d9e4082468c269000522a6095819902e5215e27185a089e312a42d044ed89da165c27847cd91a21f32427c8c111512116145861109824442413c1c322311fb63cf85c90bc51f0e15980e288bb00240b740a391b2209c1ee40038146000c0378cad00f64422001c0a31cda397c001806d1c3601a46a28e310566190c0358dd10202125473581b7833e44c20d0c4270f4211020a4c12b0332146401c8148800739b400180a2828f17dc332412d8e0e1cf2001c0031c36441c6564005882607b2001ccad000a014c00d807700e604b403b8dd1036e39ac0398d45000a192c72f8053003603ec29681a3180606840a380031b0e11741e483cb047a0cd419f842505620fcc1648e71225643e222ec35706f6213c73a41b780ee37440cd800521ba01cc6a280771ba2192c72f8053003603ec0d0c4491806020c3e4883310b20e4c87c8e751ce20dec1e483cb047a100421282c907e60cd41898d870e8614a40a3412d9a8a37443258cad1cbe04b488680fb1ba232b46a2812d1cd6) (ReplayFast.packedGroup 6 0x390c21987f88f870b3472b87c28ff71c642f480030bae18e42a991628ff31d5c3a88e651cd2399c30e90f90e0e19943d091210f3e260a31cc553001212343fc86391c9206d47e387571d12364474646398aa632b472b8dd5226618e23fcc003020a12342438e5b01221fe40e28d8e8ff3154c6c947198012196438c91350e9a395c73347c39b9e067c8628a228e33000c2f486e7020a00242eb850510ce1f340368657047e0ac432c87590e9a190438c8cad1cae376a38ccfc719fe372a320c05d01c518d631a8e63092a398231ac48b091a39e22f4c5e91c5e122c71945e9801238bc2468e35057f1d643a68e2b1cae38f206fcfcd097a456a02fc7591c55002600188ab001234f406f8d471a7e125402f40df8006002469e8d3f01be350c15f85d720110afe37386e50dbe35246a581711a99037e69f848d00bf09446a4400980be018400180090206037c70982bf1c3e12542498e1d1c2e175c31a850510d2219c7f5903f08e2391423785e91c46155c0b8845b0976388231ac0030dca1b7c71081711c450afe03086370dce11c4429886b0a0a17442eb85731c39037e001810300be0184004871910a642cc31a849509261f0c38c88590ff6040c7198e2d0bae453c25d8e3701be45546e440df8c86018406f82bf02e238e231ac05f00061c6442990b3020601843e1805f0006040c0048e350c6a35f471946359c6a017c001871910a621ac08185d70a0a1b8471b8e3f0ed61d4c71d420f8c22025401b828b015e3fcc820405f8006040c02f8e131c3245642eb848b091a387c373850510ce1f348a8874d0ea644fc7138e251c52017489c80e3056e388a02fc0090006017c24a848d1fa639846eb800900be1254246849300d6423472a8e6100063f4c6c2889f2055017e02f90190916440a02fc05f0006040c004820f0bae18d471a8dd50566067c07187d10f9a1fbc433820b0602141231ac0030bae154c128874d0ea6372471e8e3b22ae38fa107c8d92032017c00181030012175c31a8e350566062c001835706fa3a2c3208749041e3a2474687f910d614143b58fb88c6b09443a687531c7a405471d40df916e083a004c0910006040c00480df092a123470e8e190bae3734296852b1b8e389c0df8e150eae450c71240df8012000c0818e1f0c6a018431b847110a621ac8a988c901bd18d60048e1922b2121c6c68e168013000c08180910326017c72681cb037e0714004848d0926397c38c8853216645a438c88550c6a0d54429886b10a23fac6b98d829cbf000c0818fd322c105c6322861b0de21992004ce4d038a06fc0c980031cbe05c40044e5f9c9a072c72f9102a03f094473c4e5f9b1a451472d82511c59393600181030122236424a848d0926407c38c916710a621ac72685d71c6609347234e4d8006453c6e6850509761b4c72f824d0dbe392c726861b208d397e72f914b1c6d45a63e18e32a2cf38b41268e40a23f16e48954d8b8e9e1d546a88d4f2272354a6b9c0031402453c28284bb0da635cc2b484ed0a32411c30d8d8a9ae714b48838d730c8e447c3324a018ab615845004dcd913e28126c1cdcd1b0614b409590b4a2cb1b4c89351638006040c7e9809122c3227c4e8515f8ba215ca1b7c36f1bb5454670f91511c3944d673187591c8535f638c885310d615cc2e8913481bf01840c980091c3e38746e38637038e072c2388d7d1c2a21540958355074e05ba004c19300c21c64429885521660d5400481c70396037c6ea8d891c9204ac1ac816e81bf040c06f82551b02038c095915e81bf09546e540098326374c08180df01c600248afc23302dd4576817915ba17e14028acce19091638728a3d1590916451a8acce61090e39628abc19f1b2344e46b68a249b1b000c2a980911b1a387c3a687530206175c7138e251b2238a26c6c0910aa6000c6c681030bae363c0e28d939f8e39243ab8e891d1a364689c8d6d13a1363e6c485191399363600181030ea61d343ac805f0006175c32f850510d2219c7f587cd0c1a36340e28fc71c9e394c89c80e3057e39326c6c05f1b1e364c6c8913901c60afc6c651558a5a18e60cf8a2282e3000c38c885310d611ac31c81710206454e0019153226905c66ea8d890a5a04ac0b851538bae000a8a8c7591c2945162438e630e9a1d4c8a28e66a29f1c6482884fea29b00e40818095097a02b28a5c64721ed26a60cf852d1351452621583f29bb321ac2834dd78aa6373c0cf889f14490dbe6eb8ddd227237620c6c36f0319450e8a18e28a2131c348845147892239528a2ce651cd2450e89c84eca283159c2ad89a8a27f371c70e874d0ea6389c80a8e24a27b16c4268513ba0a214027e6c0371f9944e63839108a26f185423051358cbe1412899ce790a5e3a2a898ce330a5e38f23e9c5970bc518e631c86431cc5140e37280e30a061f4c436512f8d8208fa895c40503d9447e30f861d1b9a376488cc0390a9d441e6e9852b1bb544168828dc6a207440c73c51059baa09446e4510384a238ca87cc6470259438610a8028a19f085432890df00520c5409c48d991b2392470a82511c55431e2cb85dea18b14b42978e66a17f21ac423509d8c4a44327e9c5d71cc13f1e7e38fd2a10730042d05055874e0ec456250258e9e35023e7c7cf2081408e0358188a03f3864721824d1c5d39ce7398e42a033))) (q (q (ReplayFast.packedGroup 6 0x3c0c24682511f0900d6034800b1a5e00f404980971efa3c0c10a81731f1e00d47ae8451090e123432b87d500523d2c7c28f750dfa08fc21483150dba0e3c0e28dc502321464501403580d205cc7c7800b1a5e00f404b8e0d1efa3204032852d0c7a11cc4288feb02563e1424987b50c963d2c747823f0c3200ec82082c70966034c832840f054d002e0058d7100d202847818035067e3d74243848d1e963e147ba826f0dce12f44fe86fd04a205cc761433f9efa383401a846b0a5a153419f812b1f090cfe05084931e963dd413784bd13f104ae781826704ba0cfa01ac10d1e05002e7068f7d0cce023c04487291b8a04ac01a800a8e533c0c64081c51e660964133824d1d1e0d567c287b51d85002e04481931e0603e404a805d01421ca46e281e111ce23ac4d6800b1cd60d544e889cd0aaa42d23dac64b0c421d2e86f823f045a20bc11547298326017478181c51e66239c4758267049a1ecc7c28ec30fb6192c3eb90de8ccf3c0c07c8e0d1efa199c7ae854d13511c66316822c8ccf02842438f4b1eea09bc25e89ca8c831f2c3da463980d606fc04946358082089a2f4c5cb2225136e2e5854689ab175c081855308d6458222fc51921ea118221ec155081610ce2dc81ec86df3df41258255067f3a3c799844505a31d4c7c8426f89aa164426d42438cae03b411f41a585a21944121417385a223520adc5130e1e04e2004c009025322ac00140e380ca39ba004c0e300120dbc6a18433087a34e4032845f1a8e14b40d28e571aa20e4c42a835509da2f1c036865121de437c1ab88a91a6e00fc19f80930246067c0f281730252056a0d2c0e306de350c21e8d3908be351c2968009086635040d284ed1a8201b4328823f1a7e0b3c1338d490bd209bc52d45e98dea354a22fc00901c60dbc2198bc7092a352422f8d411cae35443a38d4f113e354a281d0ef09d9117e071836f09da12546c58d48887b038c1b78d43001201b400188d31aa210f46a384951a92117c32890df06f2409222fc36f09d910f64698d51087a352416687511a8110f64698d510a56175c31f806d087a194486f8d3f06f2099c6a0443d9a9a1b6c7fe846c8867038c1b784331a8e12540e58d491a82362c276443381c610cc69c809106de350c00185530bae14b46e64439878210ea219c0e301220dbc6a18009000607044698d470c6a35421b7c36f001201b432b80e3091a35242458d47000610f469c819f047e10e43608d3f0dce10cc52d44399a8e067c00185d71ada10e452c443d995a356a1b7c00900da195c11f809101c612346a4848b1a8e000c1b78d39087a1b0469f86e7140e10ce29782670866354221ec0031a8e175c6b68a05087314bc6a887590867269c6a0436f837e356a1a0c29d0ce21f0a15bc423087900de01b84bd056d0afe4038828856f140443488671fd640fc3e742818dce1b6c71c420b861e0d2a103c655047d06de140860882df16542cd84ee81c700240718e570bd20184001816f092a0b340db885308e211bc39491070a5a3a020dbc06d0c9608fc158810321fd05be00181030012038c72b85e900c201b40b781cb0c72194470d90df05620de44c181b708e211bc31b87291d1506de081806110a642cc3208dd522be3ffa0b7c0030206038c2f48061001205bc73c8e330c6e11c442990b3036e0ac415b8e1b1cf906de3208dd302eb06fc86c416f8006040c00480e31cae17a4030846b0bae0afc6038e8b02de1d2429590ef1d1237347468341087202441e6416f8e3238d2071c0030bd20024036810301c612543258493047e437c158835702de1c8446986390d4605c40ba8e591c66374c73d864109761b943e688670a0105d608180610bae05d47158e411c9612ec281417580c21d5c0da836f0a5a19043ee817482df00242f480e3092a124c32580030206018422f817102de39647408e331cf618fc25d86e5227611c20b7c1710bae05bc7288e2b1c82392c86b84bb0dca3764429416f8eae1d447498e950c3a1bd433240e38006040c2f48061001201b40db820b1c9238d421986671d161954469823f21be37541588357033a038c3e883550fde05bc10381290256077c6c4803f038e0572333c4911cb6000c08185e900c218fc3a584711d123a34429886b0ed63ee474284bb0a01117e31c85e88417002403685e9036e1244001810300c218dc238885310d6117c10586e704ce14047288e411ca612ec3a38e4b0ed6393a22fc0610c6e11c442990b30206195422f823e8417230471541b78006040c3338fc70bae1954469823f056206dc7248e350866082a0dbc6370eb206dc6e5466780c2000c2358215092e391c73c8e330e9e1d5431b86e71d0239fc74184710caa222c89c88530cce39f442787fa857f3ffc15f498380c238f46e4864122520e4a464d05108e122de2cc859f09d51fee15b86ae841737540ce864104161fbc3e847199d0e3fdc7fe8e448c7311ac27646358a56175c6e645e9801217a431c91470c6a115c32c87191802125c3fd81cb1cae399c3a38e651cd2227e27690ef068210e41e647fb8cb239ca3fcc6750f870264141471980061b9c082800900da122c32b82671c8e32b472b8dd3047e3a0415887470c8239fc74187cd10ce140425d876b1cf518e62f4800900da085400187190bae18e4731864b047e437c21487fb0f86) (ReplayFast.packedGroup 6 0x148a887c407220f1e74881c427088143fe2dd81eca1eb158429150e784ea0b9414a50d988261de2862c4a909a1430e0508fdca1231c5c804c3f7201220dc21a83d707aa419614a832d209f205c402500990062054804502590ee149c25d85d8a03303a409250158276148229bc50b0aae14da804c29507b60cb27f9c7a521553f4e3e088ce9d0312c47404fc7846e4242349c7310e6e1a2634986890c113ee604581269cab170c72a4fa98e4a106c3c14fa58f4e110a21cc42308713e4e21184409f23220429b4d859b121bac2bf8d8511613e3e32f86ee9f0b3e9c7bec5c11a853dd643b85230afa1762727c40f018607a40a68153010a41847274f5d8a16155c392852311ae1e0a734c5b3082217243cd842b0ef21e4c3ca868d1cd1396e2088e5a9e9716c42ef4f338cbe1ba2742c0bf1d093c0e13c80ed0d9e10b416c4ec387560c0421a4e93876e10d2747c6a90f093a1605980289d03039c04f4e7f861e0d3a73ec7c110f139ee32f87609cb716cc72d4e73847a05dc36484ec9cdf194411e4e6b8e4e1e0c6a7875c9ca3103c7284e698c9a0592733c8631199399610d8d5a9cc3092474e4e5f90f21f0419847e98fd221e272dc7a51b8939663d285e49cab1c943c14e518b6a34ba727c0c303d20aac15281531c9b189c1164e458cbe0c0c3774e43884e100c3ce84409c831dac1534e218806352a70dc0c31fb9385e38b875e9c1b08cc1b24de386121c9c1198365104623746a1456d8b8a15b42f04ddb8ada40a26ecc65f0eb9375e03980289bab1aa46c44dd3890205fc2a64dcf8b6a100c0f68443039237362e385e09b971ea46e3c5c70b66178a6c1c5b51b05371634b87789b2735446a14d91818e0aaa6c7c7a90bc536363dd865f0ec5362e3d487789b1322d43c24d8590ba13126c1c7ab215535f640882c29a9b1d9439683091a9935ce2038d4a9ae3409c38f4d6d86a60fb41534d5b81420aa26a9c4270f4611026a8c75f1a9f1eec46e4d4d90621e1a6a5c425088135262da912a9a8f1cb43c14d43883e1c9c3c14d4187f616ac0558d3d828a078a69cc64b0479220644088e09a6f18ac1144d2f818607ba67fc423077a3e92679c04b044d326e55780ab14e1325e3108228990308a411385ed001a08fa52dc5b503dd296621183c1087d018e52c806300ce019464b406394b232ec0318c9a94b3015c02c805b1bc5281e0dc908c940b1884501c0410455079e022816303b2079c2d049fd80e23ea24d4c71f061e430a4c1c1310635239e33a83f2834b01cc0d248a98a3a44da0b9c07302e521562ff871e8f9f18b4027822a8a9f011c115436f80961f3a005c54f1f0a21540058cf31e060dbc454825b1d1d2306385831a915b0114227802908d202e40b148a98c42411a44fc04521cd1d2e316804f0e95222e23a8a0690cf18b4027846890af108c7e848559e060dbc42a8f850dea3e4a42ac00b04d233ca427c28307e519d633a8282905317fc2f7871e8ff704bc1a181608fdf012c1a4805c8fd718b41a48469018e08ba3eec04f0f691f5e26f88568fa321ac3e347cf8c421f361a1822c8f871864820445d861e0e3a1b7cf8f001633cc1b787c31a5e011c22e47c38a9e3e14015800b19e63c0c127826504b604247618f331d1e0b34027804b1c1a3d2c6e28057032e020c3e3886b1eea002c67981090dbe12f4280472980ee1ed2333c3750795162e03d87b48a9f002c67982691e05140e32b823e89ab18f402d802d0216117e14f847086df002c679836f08bb3a3c12d8f0286df002c679845d1e660dbc761824f1e0511760058cf304ca3c0a1b7cf8f1e063dd40058cf31902045c1348f850c421ed4166822d00a601ec0398e0d06863d746b88dc5005e065c722829fa09e020a005cc811e06002c14f8f3303960dbc01e848b092a3e1412e82511d1e3b0c03680930236140c095c33d02550dbe697800b1e0612447a584951eea3e1419fc111097a3f34373915a853f3c0c14f82591d1d0a7e19f8f0319020a7c1268ec2867f3e141338f0281bb21cc2c5405d8c5608b201ac30f08520e3a005cc811efa01747478041001601bc19f8f8506de3b0c3ea80350cae08fc41780dc806b0cfc7c2805d1d1e01047be803504590dbe19f836f1f090d562048fc8867f123400542d182f604e214fc04100da1ed2104c6210455037611580358c560b42005cf5d006a002c043805d1d1e01047818c81092e1ed43108ec3045a03741268f3281bb00d47a5805d1d1e3df422283431f22371430a803908bd00d624980351f090176781805d09260a7a02ec33f1c1a3df47a5819f1e060914761806d04ba3e1432590df06ae08fc15882591e6600ec30c800b1eea01746b8811b01220d5202ecf7d0bae067c00580f500ba1fac421820909aa153c0ef8dc51f220714887405d80ba1f34456845d01b918e62ca85de86ab3d2c10d8f031a5e0aa41378287097a28ba19fc33f1e05002e1aa800a89ab1464230435580d63c0c640833f1d1e010431c8f3304ce09341aa433f84ba091412c8f851d860b34799429f84ba3e12005c00b1eba00d42468f8482570a7c113403582563df2005c00b1efa35c426a8f748017002c697803d1c1a3df47818069012600d47618063067e3d74296864308e621447f5824d1e6607146e2824502563a3c7c2844509263e4488c8f4a867f)) (q (ReplayFast.packedGroup 6 0x164c2cf832f07e20fac30982d50c76096c13484d509b20b641f282ab0212479414580ed13b51a0e30486698d221c4226ac04f009a2ea46038bd5108a121460084d5000518ee2cc859f065e18ec3348457145e09745cb848509d119a631d8b7905160f941f882ab07d6184c16c859f0b2613645c584c101da2c3c4ed463b87e20fac30982d901da0cbc02091df0b26167c02184d907ca0fc415583eb0c260b545f281d90b32167431d8a2f1762097412c8c4f1872395c166849518ae2fbc626854b0a5e29dc59080a713bd18ee1f883eb0c260cbc02091df0b26167c02184d9007e0b54158802b07ca0aac31d8ba90982276c08880028c771b6412c91e50c2219a40ec8a750d06228445188a5114e212c3dc86af046a087c318863b028a437c5ed837b17cd2f962cf81d90b262ef45cd828b008600fc26c8c5317ca13046104b0f96f204445c84a2f945e013c0218b80945f2e2c0208bfe92c70de4858484583b6064c0d6819717fa2fa41bc81868c272114309896317024774134823f0c96301a4b1c613108a477412d825d047e192c5cb4613908a184c5d4825d048a2ee480d8baa8c27164c2cf832f008613641f283f1055621144b191df00861b643098bff09822c3c59282b518d22fe2309c04304ba091430984c1189e406c60a4613848a184c01f86d90cd200ac0ec8b0f14ea1a0c59282e9114a276c3dc808b18d2087c517813f17ad258e605825d048a258a63fc1d91841211619783e507e20aac2cf81db03b2164c0ee9007009613644228c53177a2f94260828b1843078453a49639842406c63d484583ba076c803832f008200ac4228b79049e2eac11f864b04d22ee2422c9630982184442288a310964102634c23f0c961bf24b1cb8b049e305411f864b04d2313a197c3e507e20aac4b2832f07ca0fc415581db07d607748f591f123be258c16a8215125200a24b5c25b1731258e8ef896b03b607744b191ef18d231fc15a8c1f1ba308546e84c6992c625ac2cf81db0b32077425f8c6909d20ad422890e1183147be4b181db03ba2eec5de82b517560854014844f23c9477e8f791df177547c62cf859309ad47be143828b181147ae1f283f10556167c2c98c3123de2eb2197c3e507e20aac2cf8593065e30c45d691eb23df135c5fd828d12d612fc61551ed84922e128f5c3e507e20aac4b251e98b3225b622884ea92cb076c0ee896c865f25941f283f105560cbc2cf859309ae47a45d5824504a22ea41048bb8a3d3076c0ee828b12d6479425f90071832479e122800292db08ac10985f3005125ae0ed81dd12d625b401451e5a3ca12fc25d8bb0a3cb2ed42608c48a3c340dc24991dda3ba091412d8b82a3bb2fe41278b80a06f40dc12e825117f125961f283f105560cbc0ed81dd183e4774014821312c947761f283f105560cbc60f91dd12cb0914604432f8b3e076c2c981dd042a00a422785f309b20cbc5dd8965045630224b2c44f18a20a1c4b684bd18cd0cbe2c9859f089e13644b2828912da478419791e384ba2ee2197c5930b3e113c26c828912da47842f9832f1785478622784c1097e31224b2c5f3089e2594145896d098208ac5ff496584562ea24b1c1db03ba25944b18028a3bf0a245d451dd8be608aa3a5c65700f61d2a8e5c20523951a461a282288d0f1a1c34886088ce719cc2d051db9fba011400251d98b821d940eb85a91055475e13f82d8a3ab113c22984d0a3a71a3c3428608a3a31c6c38e86088bf317e42f6871e87a73f742dd841303da011423490710d1e1dea14bc59b0b2e152a149c29707a60a4a86ec5cb21ba13ca8e7c5c115d947364e491cb83f6299a8e4c0eb090213b28e3c4130eed471628585590a4543662dd90d8800b16ec00251c38856173c3c95091875a42428dbc3f705c246da8e0c8730a4d40962d38863204946fe315822ea37b16ec7da45858b0a12d429042db8b96120427942d785b60fa416b5173881645ca8ddc0ed0d820b628dcc2df236f09d414a51b58142047a8d9c69509a146ae35f91aaa2ff1ce48bf51b182fe074a8d7c7831a9e385e1d68e16a35b1c9429b51ab885a1e528d4c5b51f69469e0628fdca34b16cc2e4879b0bc5468e2d6814523431c5c8cfc5570a16148c43c87c122f13fce2d98ff2a33b03140f5519b8f56371a6c5c5b31b1546663518231084a0b528cbc6550479465616f9154a31f0fec17b918ea32712048515191880e1ea452c518f843a0a5a8c6c4070ef117863d485b30bc1462e20083c3087d4626039823aa30f0b9413a867f01560a528c2c65f1f11460e17282750d5208cc16151818faa13b28bfc181071d3f4e7e98762a2f71c5c6a0814522f61f8a8bec4270f3a10fa8bdc81722f30fec10e83b1066145de42e8871098a161487a51758962027a8b9c15503d145c627a8d88a2df10947e8516d8f521ddc3bc88558c46215435050c98bf243227edc2f71fb545ae3b28727061220c43c15169846e0f228b3c13322c71c3428a516185ca37528afc70f130545663af8d4f0f05455e03b823aa2ab0fec184839b043a0ca48278296a2a7189c114515184660b028a3c5b521554516262857f0bb1450e17b821d05220cae1ed832aa27f1aa43c0513b8b4a15842ec5137845218ac313877aa26b03147f251338b6e42aa894c297209e0cc22c4c32d1026206c05188630b12) (q (ReplayFast.packedGroup 6 0x4f45fa420d995a243209ec057032e1402057c1af1096068c5cb810918ca2ee40ee81db08a2228c10a80290b3e07642c980af09a6313c25e825b180e012c5f08173024207844db40af800e19b442581a3177207740ed84511146085401481af07e20f943129007054a301c1068287015e1a843798c7c815f01345f08b9702122ee401581d9096613940908bcf13ba26bc4788055012a02bc09e86408347001c0b880070c3607740ed845111460854014802b0cae06bc2cf83f107d6164c24284d3121e32b42818489134e0b6412189630212068c33286f718dd068e0d18c53189a315c5f786df0a5e222c37b8c5a834716642ce854b07d61e5c0d18bb718e612f44ed41a387d616643cb89df177e320c5fb84bd0dbe015c0d185018a021f4404149df93b612f45de8ba70dbe14bc44586f71785276e4fc872513fd258e2cc859d0a96167c2c984d316f22e445c58b7f161e2e545cf84bd0a5e27e2487c1af000e243c4b186f704ca310a4b1c8a30cae43dc003490f800e186c45186570cca1bdc5d048a3921e2e0c5c88b791146001c0d7859f07e2076c1f5859303ba09348ee8b87200e0dbc24484d317162df45ca84bd0a3205c416a8b9b056a2cca487c8a3035e167c0ed859303ba0424127826523ba2eac60c8c13200e0dbc24484d3182a2f5c60d84bd0a32049c4fb48a3909606bc4518b96921b099461e48a7a00e1a420a3c61b028e1a82452c64b0cc9228e1278c1c91430254896484b835e09a44254109822e04245da484b90962e82426c59f0b3213a2425c1af000e09445c1884b04ce2e1a425c9a7173e1d1c3b58b9c8c7709745c044d58cda41621c9c1db03ba309c14f8bd90a320664487890d00510a7e0ed81d902b906be14f81af185e001c3a9863a853f06bc6178bad185a13544258c290c6e0a7c5c280430082309c5fd8261049630946088c2b0396395c7e68963186a210c5f6903f00ca14c4239429f8056098c135825700b62fec6128c110096269c5ec8c35109a064c0e18bed020e0a7c1c9484d80b600ac083896317da0e4c0cb829e9097135401581af185e2eb44268b8504c6212c5fd804b17b121362458c2c9097076c0ee826304d6095c5fd8c251822401c65686af184e2fb40cb8c2b1f9a042c829453f83b614fc0c4484584420a9231dc63b18651abe02d805900ae30a46088cad17d91a0e1358263184a1f345fd463b8ed630da309c1db03ba181484744d5835e30bc0ed81dd09aa00a4109821509b32fec1258c1089ab30ac5d6859f0b26113c61384d3065f12f44a1428b83b6077488541af800e06bc30d80ad815a19920d7c59f0b3206b6322864909d103e60ed83eb07de06240c881c3071902b637b8c36800f0fc41f282ab065e03e46188bad000e309c027804317f62e140568263091e30ba056c043170a01345ec8c2d035e013c5fd828d03b216642ce826304be09246178c251822269c166864b186a152c5f690df0a5e29dc5188b27028a0efc58b400781f22eb4618832f0c2213040d6828d17f6012c5ec8041170a00ac8208847109a1f2c3e4828b020e020c00380ac8517012c5ec8041034e2e120d6c5930b3e115c26c80f9175a30c42608611065e00ac1f283f105560a2c020804b170a2f6426a8c25035a09ac6179041109a1f243098489185230ac02d810b0105184e5ec86af1859135626a8bd9068a18ec58a44d597b21a0c619428b8b26167c22b84d901f22eb461884c1065e00ac1f283f105560a2c5c280510c2613543dcc3470ef5184e5c28bfb04be309226ac4c10c2213540c981bb17da015c0839053208113560ec815e8517076453a803f03c22f62107c111097a276a07cc20f07ca0fc4155832f01f231441458b99008200fc5f191df0b26167c26c8bbb18ce12f463f428b841e0f941f882ab065e004c00a828b04d231e2145c25b181218842cf83f107d6093c1328c1f187e192c11f86130c1219dc0b9912081f3013c021896b181102be04a80f9015d083e1f283f105560cbc26a820f108a0a2c2cf85931096135c5c884bf02221ee2425c84505160764021803f109628bc5ee810d03c226bc0458a0d048a096412e8195182a30e462782cd17dd212e2c9859f0086136401f80410516130463f8bd517be1b94592824517ae194489748458b3e164c5bc8043008200fc26c91df175209745dc91e5092a2e945d88bb70d5f146458f4669a2b64102107c20f09aa21141348bb90c8a2ee41978013002a0f941f882ab07d6093c12d826517562ea4357823f0c4219a2422c24f02e62eaa348c25b180d083e2cf859309ae083c084828b00fe0f941f882ab0d221ee609389da8d2312fc1348c64841f096c107463b83b229d40a28b1e841f083c03f91dd05160cbc1f283f10556167c0ed859303ba401c025862109b2099431d8691049e30545eb8c2309821a0e28e8b1e8c77093c609420f84ca1354322810905160cbc009801507ca0fc415583eb02e608fc31d8621041e19a62ff91208c7705cc03f83e507e20aac2cf859309ae048400184bf13b5083e0b9801503b60774803862120b2184c5e58c390982083a309c3ef0b3a269c33444d5865e004c00a83e507e20aac2cf859907d6164c1f7859d1f2e184c16a863b04b609a413286af09aa302c63d868318811abe1f7859d17522ee45d786838c42192c4d3868289ab) (ReplayFast.packedGroup 6 0x90a3e5c3eb03460f9421d81db03ba01ac015803d02121f2c26c821511a61f4401484511146070424b48a388a201ac0ed85990b3a06242a3856b0c811f2e035802b007a167c2cc87cb01261234450c84d09d51f2e035802b007a0fac0d183e508760704057464183b20e4e49f891703fa2552057c1db0b32164c0ee80910bbe02bc4a889550051068e1c9888b034608540ed81d903ba0244047828b0052437c1e088ed048724fc0fc8916815f07648e580ae8347068c246888b034611441c981cb04861f2c0ed85990b2607742ef808f005225442eb86408347222c0ed81dd0346228480384d891430e4c0e581a3092d1f2e3e58c04909b046c01543938b3e16641c9884d00d201b4037806b17d62fb412888a0909b0e4c0ed802b007a0a2c08488a30926125414f88a70312061c1be884c914f164c2cc85df17e22fbc5f98bd30bae40aa451c4d91a8a2fa45f6825d17e90426151810891432fd40b884f2909b16642ce848d092a151a425d06713390e4e1c9800d007a00aa320c64100051f2e638824b1835190660c824b18c90e4e445884b0f96059c2cc859d012600ac08d884d09b2123424a8549053e19040048245072630b2426c59f03b616640ee82151099212e3e5888b0fa20854425488b8b3e166481c44d9a06e1362425c49323c2136626c8c2e8f97167c2cc862704560a8c81c802a8c8316742cc81670a92306c60b8c1517ae14b428c819914a5001e2cf85990c8213ac3e58487000d04f60ed81dd042a01ec0144007827a164c2cf84d1000e2eec42587cb8f962e62425c3f107ca07640ee803d054e035a3e5c13d1812096c6184503854e140a320cc31027a30240038bbb07e20f941538503023625aa281c59f03b2164c0ee80d5019e0124268413d800e2eec2cf81db0b260774023813d183e140c80384d120c630c43e5811b0c811f2e0038bbb03ba011c2cf81db0a06084c8f480288a07140c2cf859909d630c40348b99027a093c60f4641849e2e62281c06f1732190409ec59f0b3240d40038bbb008e084c2cf81db0b320774014845109d6001c5dd81dd008e167c0ed8213005211442cc817309d1001e050800717a21f2c09e850317311f2e60f8073005504f60038bd1014204f2121c1db03ba090a003c59f01421f2c5cc859901b613ac03780068f97036c2cf80a10b321904818802a8c83307c281c24f186104f60348006815f076409e81d9015d14060ed81dd011a024401481d90a02246c47f82031241140649d82b383ea2402106c07b0a0506be403883a827b26b40fe89d0822304446088269183904461278257185d041e015800d020e2dec039813d07ca0fc40d782ab02222e120d7c13d0056041c5bd8075034504f6015810716f601cc5c18b8504a22e5a088c20923b9041e0158111171e2e1403d8b8305660fac06d83f105a6041a088c46b01b622da083c0db01ee04744e140f7805604445d6810701ee2e140348bc88223044c086810116f201a45d140afa39a27c2015c00700560444057817118c902be057820d022206bc09e82671876269c2228c6d0e8e31aa09ec111041e06ba088c7cb0c8208340158651047e0ac40d7850102221a8c05782150fa208c44258c47027a18dc03088a0909707740ed820d042a212c01481af005605cc28081110b3e164c05787d109a612f409188f8909706bc32086e7000e083405782150fa200ac0b885010222037c42547cb835e1904003820d015e08543e8802b02e205cc28081db03ba11440148041007e212c7e688470f9609745e3914d17a9212e020884a8c83001c106859f0b2602bc10a87d109a600ac0b88173035e14041f881db07ca077462784bd116e11440148041007e0a946038be1050e31fa280c02b000e14040d7820d005605cc05782150b3e076c2cc81dd0c820104426c96d0051190612e8ba88057222c057820d042a06bc0ed81dd00563194426845100520104107c25d000500ae057820d042a167c0ed859903ba00ac0208640805706bc057820d111600ac2cf8593042a1f4426983f107ca0fac152884d0a060b64451884b01da083a425cc4f04ba2ffa320c029065f1144274402b850a0424015884a821301044b2402b842a1f4419781db03ba04243208451005200ac4518111050e12f46038ff722b9228e8f18ba89117167c0578599091a13a2425cbb5050e000a197c32f176119062cf85990b2616745d982872105083610681af206e19040d780af041a40dc246884c8fa3076c0ee844f008600a2320c00707ca0fc410682a5015e1f64249903a865f0a1c5ff420d841a07740ed90070b3e164c26980af035e001c1978bab03ba076c1098041005211442cf859909d20944280c17117710cbe0ee81db0426010401490070c4e0cbc60a804103b214042228c55045a0d0c5ee81e1123e094428d8c4f092a3132280c24d1871090e10980410051083660c8bb5015e06bc0ed81d903ba0944122824d18ca000c61d8213200e01041b78445005231245ef8c6b0a3a078448f410988d62132057c1af109602bc08481a3000d04f6629813d1799068e2cf859902e213a209ec173182904265cb81db03ba096c6039007093502be42581af03b607740d18b97114e06bc42581a318ca02bc63d86df172e04245dc81dd03b611444518215005200ac62784bd04b6301c0258be1041a))))) (q (q (q (ReplayFast.packedGroup 6 0xa3a627d07d001a4262626c7a7087d312635484211f5a2432623c4bb0f85310e21086a905892fc65f8828e988310742108b56987f1efc4704b9f84662e7a61ec2611d3930ee2108b08987332e46528261198130de3d08ba8986b15f4438852298670d1c0024c3189f20bc421086a91b09305e3618c16985b0bfc1818b688f7316ec3dc80049837306c71a8e611999306e60d825704c6384a28dc75d0a361d82614ce6f1d412fc610d8bf0984f01a403682d298471b3486f82d2984305f47e3433987da0ce41534c1f876e0eec5254c1d8e4e1d7a503c409140e0a9c2c983450ef52f4620e8bd0980b334c75082491c7d0cce20483331809306e653824b196d290e1d383bb148530662e787950f261b0c4f84c178d92474260ac4090e3a1a743ba4beb8c8e2fac39f4c1385d20c0c59c4c1184ca09a41278ea4981b11dc27646898d122e1e5c3860896a71c945a94c0b8d9e234432a84aa9813330c669825119e1301e187838a980b0a6c1f94c019f4e222a5ffc03d01252ff63958ed280d701ac0c34bf984660e9c74b4bf788ea2fd62e584e897e70fb41524b7f8b962dfa5f8c13b06952fbe28a85a097db108472a4beb8be219925f4c27d170d2e7e1d38b9e97cf39bc8cb879097cb0b64169865117c701b486f4b83885a2e0a5f0c5c312192f7e33c84d697bb15647de4bdb8d7a1c025ebce6f17ad2f6603b90dc97af05dc8c484ec97ab1ce43cb4bd38b061e0a53cc3f907ee29e25e8c727227d0aee15d878097071b2c3628b8296ff2dfc2a44bcf895e1b0c33b4bcd88ea12625e5c76d1f8247425e4cfc102c92f1e33c876b05222f0e10d834c977f1c844684bbd9a723b325ddc42b17531af45d44bb98f323fe25dbc6951ac92ed623a84ec976711f42a64bb184322e125d7c4c11e212eb613e83f286c30d841614bab87463b52160c81f101a08cc1d082c09753173c3ca42bb87b60aec1b24ba781e239c25d2c1db06223eda5d1c56f03a52e86110815706a12e7e6aa91891d2d2e768c48e729737201c3f242c19c1a0f6c1604b9980ee08fa0acc15102b200a25cbc3a315b906de1f683e307e206da5cac14f00512e3e189871097170d341a7804b04552e1e2578676970b0c440144b8388123edc7e583130c1127c639b89f0970305440144b7f8b3613a2255c2d516660b62141c4ab095a0a0a0dbcfcb036e0fca5bec41715b92dee023820896f301cc4d34b3380e6437a593c04501a52c960f781ed008a3ba2349c6bd0b9e10ac349879696430c4c1f949af935e0d4a58fc3f31f9609f4304432f88a60cba503c409140d2c5e0248468962b08cc7504b0f80da08ea53bc279081202547dd82a494eb0f6c1614a31860a0be45954a2f84420aa2503c2a713ff0ccc1f949f98d9618224f8c7310c11277e13e867693bb1a8c16149db88f213b24d7c3ed055925b635986b90c1125ae20581ec92cb172c277496384f20a9a35ac6b50d761822490c42122c122b620f8e6a8fa31f4472745858c5222b2082c1051ffd15e62bc8584923f169487a490f801e3eca486c4211d1d2136254884c8d0716fc34147eb80b611c23b4c42b22fd1d9e02287ea831b04d40c6466b8ed219aa382c7670e09222e20f888a8f8700ec3e1453f80f214fa47fc40722f922a601c88a891f301ac5034463881e34ba095c04702550fae0ec846286d7189c1b5433b86760faa14fc629053d04f6228813c91e3101c6c548a78b76471a451c04f1c6122860ec84130ef61a6c34585a10a1e1822195c32b051d227e0f791db01a5222e2e18d46909b427426947d1818645ca1b0cfa70f0a1e042c1836101451f2e17788c68d5f12a42db869f09ad1a463d38ff08d0715547de464185aa0b6404b8dd68b3b1674277463b8b7207ba309c69f1ac9167683e807509d1140621686bf0f210dae02382a3045d0da61b583d506d1136602281e521f6227a1f5c13111810a7e0268468835b00ec30c846081ef076c0ee80f6832f16641f5876b0f2904467f5902e820f01c407940fd83fa282a07bc213008e00a2070c6250092133c23440ad8b320fac1f7859d0e221dac3c94095800e00b6056809502220384084802b00f602b404a80e1021200ac0888073005903860708c2f04c62fea070c2690d2100b604a859f0b3200b42794095815a02bc0838b85172e042431d402d8cda02b41f7859d022219440d68d4501ee09a412d8c61179e2fd4603805b01fa189c084802b17720074006802d012a41641168343068a2f84388819721aa0ac407090b30f8e020a07bc0ad035a2fb46148c2f0d5e098c31b8bfb08e2189c0848859005603dc5d687c9001a00b40418683032e2f620d6c1ad04d609a461241ad921a30ba056c59f0b3206b414f80ad021200ac00682090c3602bc332869910ce11e424c429f8b3e16640b8848909d104260238108815b02bc121864b015a0a2c5d040ad815e090c056864b181a0a2e30d90f0815b192c30d825b0159090e8ee8c1123da2fea0d1c04d053d02be44580ae8213189c151822a815f1f2c1f581a307ca10ec1f885990b260fbc015803d02120a2c30980af0126213412185e30bbe12542b584d921be08fc1c790b905b1090e3208500815f00ac01e810907d6068c1f2843b03b607741218029042a136424a80ae84870fac0d183e50876167c2cc845104862284476424383b2) (ReplayFast.packedGroup 6 0x486e55282f51391486620b8364948f159c5234e0d883a383290bc55b15cd48562b08aeea427030c09352118ba241b44ce82031391291e2b08a46a41f0b9c1798a9e89e7166c2794a538ac2294a4ebc2e705e6275a906c5670ec12e7e1738b9ea41716fc29951038c0a17ec3a149d985d20b7c4ec4fb188363ec472a50d58c0a17cc38f43218642439a7c9c41b161130a6203910318513c2e16f8f0a98e731cc46f4e4d8556012c7264c2998522b3a785c275058530a65848b071f2643542018e21157e30a4598865f1e1530a617586a918514356583840723da4354556520185d60bdc58951f18f9e454c853826ea1bb1c842848550a13b164c84e80949f27101c7c950d5843a0bdc71f4f0b8d520bac78591f11dfd42262fc86d08d9b08e436682d686430c844004d3da08e191484448b5916a437469e91bd20d930b686a8e6f0f1d22d669e88b5240210ac5a58c2ca4130c248f25201a1ba104c900520782fa08dc1c85201a1ba22d40ec8fcb0b9e1e549008792985b0f1469e8c2d1da948168538cf303d1480e1f9836d05a5480636186c9179307645e44c7d98fa2b725e4c5bb179108be313822e98fb31f451248e7803e0c5447351ff8dc23bba644c0c902a607a2086cd0519120434664514b88560f12894c01f003203ca86ecd3d23f540ee10e8e2a9ab30f7c3bb4d379a6e454c3b94d3d916a31b620391029463200c14748b5961240ec69e8c6d21b2476c0028fdd0cf2053405088b50c2602dc583830512a2255457d8af3005216ac6188089157e334c5d380fb1ab122d66368fdd014234f4002813b21b219e44538713237a40ec45a8a31155a2b3c86e900898270ff4609503b916a2ba269ec8b520d931b645a91fa982716b469e48b5880e2c1c45a8a5918da388481d8e211826101c52c8abf15ba1aa43938bd111ba237c411881114eb08cc1d38a751c193a4611d8b0f00ee0732636c407116a29645838add155a31b48948425231647b4567821d0e4e197c7468e9522963a42894c407155a31b452c8add157e09d417886a9083e47fa6b2c1d714dd31b633c867f1aca2bca45acb07080e31b43098e210bce436433c8441157e108c45a8adc98db31b422183970bce229c86c80051fba30cc3898679027602845568acf043a44a28ffcbd111be20443de82c502061baa894c3fb225130a67858233185147f61d88b40a1eb16e40a990f4a3f72ba40fc8a6ea3f33ec444551f78abe2f84392865f1a9f353c3b051f58e9e1ba26a6c2751a9940e60bf806903a5378e1cd84211bc50afe0eb9039057e078a8f9c2571d4147c60b890470c3a1dd28f7c24b19c9448609f9120a3db34dc8a98774a3d70fd419650f5819607aa15dcfa70eca2f4c15d407d890201f26a1cfa721ea160c6a150498ca641228f4c1432389479613a83fb0f6d22d635482f115e62f4427c88b4a3c712bc35051e1801e007c0b051df800a476c0b051dda1921c7a192c8030f6e0c9414846138822184a8e6c41107e5471e09b85a08d4f18a438f465b8d4e196c37651818e56155c3af517f8d1a1a744f8517d8e2e47128b0c5cf0c1227c43648796a2bb104434f8ee90295453634b8ee90ee944fe09d83289fd316347f447118a261c425a9c72716a544be18c83f29fb33f6419450f5861243d2896c475093d44860a18a92871b0f6c183838c9f5b05147d640d1807a0342818c1692061442e18a838e9f7b028410d88db1f7a0a9287dc403088143d63b28727057543c620b841b16ad438639c88d0a1bb0eb457450b991b63952859c7130ef542c6383873ea13b19e48c64bd588562f52847c14521071c5c1964e178a161482193c5571c2d0c867d3890c857f0c9c19082bf051d40e61fd9038a0b31c1c2fc873e902f205c1ee503b98822cc420f8b3a8ceb0c8c14742cb859619d26a6c41d0d52170c6a650398fbe1f94051880720690e361c68231058540d61ed831f051d40c620f872d06ce222a815c6271f8d401e18a83f29fff011c7fbc62104593fc61318ecc9f8f01041164fbd84e61eda7ddc7bd1f892cce3258b328e33013c38c4fb38fc6205c1944b4b9f662cfc1d58b4a9f670e6c1d08b409f5b3f7c1964f11802200640494ee985560a9c02ec04700b93a3e023804506952dce5b98b5316ad2dce393872b16e539ce3ce8ff89ce310943484e6b8322073a4fcc3f705211b1636289f89cc31c9c6a84e4f87ee0a52718c8030529375e006815c9b17103462b877a9b0b036462d4d47802e00340694d39804600540674d2f8cc211dc24d4cf198b601041a54c839642182263fc237072928c65188b1d05fa2da263ec1691601233e8c082d6904b20944674c7b8caa1d0a63cc217042a0b52638cba718e131ce3de86e8851b3b3c715828d1a05316e1a58c5b045522ee40588ba8d8f1b1c366860898e30b5c8eb8237005131be022804706a131b617a83031655308e61182d898d7194486f4c698962227a633c5b70d2a4432619cc33114d19d604e8674910322042994c658a2216825c0c7bb0eb5277611889dc87d7102c0ec85b9087a0fac4878b8112d515662e1872d1116156428581691f21318662d854f06952f0e3898bc298b70d2c315834e98af0d343138b8a85070a0c1f94c55807e0572629c5b70d2a1dea1b0c421101a0d8215dc41d1f4e207c15d80a2986f109c61b4c5184ea)) (q (ReplayFast.packedGroup 6 0x44ba08cd2530232484c317c7a701f203f2189c91703ee2412165ca7303ee28a208cd25306261bcc37a86b90d661034165812509c2139c08c8215196d0b2e18986f3081a1acc35c86f501f2494c3b380eb01ce138416581270c5e48fc2db80c1089e321c5d8802502ba318265fc421125d31be2e5911a89c735b406b4313a4a6341490f8451024e049407580e709be138c18991db000a031491c83d3197e05443848bcd0a290c4e18986950ed631bc06b431388a21bf43248313090a48fa189c40d01ae3a3c637871d0625487e3d38d0501f2494c90f86f7093d487e09386fd243e031407e521fa0ea49a430e921ea453286c0fb8a649cd7159c50a4d6d803e0572682cd0524a603e42e886f70d2a48a2682c0f90ba21bf43d390bd20ea15cc93486610cc6172c38d832f1f2a182449d8bcb8406240207cc0f917961bd43b384e5093d320e133826504b232c2317c40d1d1e035c1f3862e979703e43b384e724a6039c35986b90d821bcc3cc8d6d078607241df8127000a10bc2068c832436281c1f683f105322f2c1a94c838de610343608799085e138435986b90dea0b2c31780d7247e314c227876d23a118be206801500260124682804723a2164c3178c829adb03e492f8766972b29944458a7293272b544458aec8edb48b449d4767824a494a00bc017001a035a19bc56114d503e6206925301f2049c8de8125012e03ac19b83bf03aa074c0a781810eda12a434a923f18a6113c3b38b95042a264c657476d861e494c09280eb024e025c2068e8f0d2e486c37e8e85249a114490f4337a4a6049407580ed0f321e9c8de812701f2103419b84a90d2a314c06386fd0e2619645fb922f072e48c493a4337a4a604940758127081a0cdc2e582d1065e1db434b921b1d091db619b91bd01f2494c0938125012e035c0248bcc866f1e643d380f924a6049c8de8125012e03b421780eb245e0cdc37b8e6b01ae281c1f882991ada18743b6834708d2073c0c881370fae12626b6c40d243649a46b6858d065e2e52735c011008a39aa19bc6fd01c21282168c14f05a103e63d3840d24a6049c8de8125012e49cc07c830f077e3a3c34b921b0dfa0efc206830f249a1a5c244866120ea49a438d92770d1103e63d391bd24a649cc09280ed024e025c07c86f70d2e035c0239189241e306a07cc7a724a6049407691bd231203e42b78336963f33241248e98866f0e5c37e86590f3210bc2a984890cc2198c83a92690e261c6c1a28337048649d458f9277927e07f448b5275a41e1d8c4618fa724ea07f455b8ae717da2bb293aca6714be29b45cfca7307ee3ec207cc56f24a61bf43d3812501da1e6421791bd24e603ac06d8127012e1d0424486610cc608f483a92690e362e7c49d80f9039a24fc5ca40f9832203e4013801106222c7c06b52738d2a12a4268c6fd091e122483a84d0a4e33df456d526f8b8216fc582526d8b8227525c3c6f509d916562e5854889e71654279431384320fb41898b86a4d7098c1248eb48d13182413e8688a4d310343bd526787ce0f7c1a65265803e0044069526382660572930c24504b632f292fc6f502e632da90dc213243549762dd877a88ab126c22784650c11046691c85bb08aa046292dc8670935490620088be995f32bc920525984b6000a92bc15903d9495692a9210867310241108ba106720d2a90dc217054d2d6e2d385a516b52e7690d82ff173949067658ccb04be38ca168c51105a132de9208cb693ef169c2d289f6a4a7494c3d39255a37a2762929c7a7242149462dd8b24a49f33241298e98a49b1874310834ca49710343dc52498b52169c2d28a8ea48f17442f3899d03ee26b2540c727150149162ad856115f1490e3dd87608673102419c498f8b4e16944c749938ab615844c94b6f8ab615845b74d0580260054643c40d023347443bd410d821a34140878119190d4906608924104a2099c65c5241982233041268cda937316a42d289b8a47f16dc2684bef86222fba912ccaf244948f625d86110cd12fbe1898bee997f102c5d8834f069a084c0ac4cafa47a32fc1228caea47b096c1278e1ca47716e4268523983b216ec2d0523787ce0d4a91ac0a714bd3a3e74780d6a46703040144a038c4e280a168c31105a148c690b81fd0ab629b25cec9c105e6486a079c0731739003e007800d01e52c7e2048b1ea45f07540e9814f032148b60fe8912975f2ebc7904b95808a2e52914d0bd024e48a424d4b9d8b9e2e74103842b0f2d48ae57181fd14d135b62048d6ca237446c2744b9f83fa29845cf8a6481fb03f450e81f714cd03f610180fca453189458b521f824e2c5c24c520fa41e487a913c56714a5452605480a514d1294e2ad8a5293ff272c05589ac867b0cf44ff4e79861e452261cce792452489c1258263187148a673c826b04aa30e2913cca904ae385273cce79244e091c12f8c38a44f3a941248cda9cf3392470f8253196133b66768e790496098c65f4e79995e095c70e4ced9cf233b41248eb8996f489c74b8e9d04d632da913d227199a0954662522784ae094c7664a019402081490b52259d36332c1248e32a4470c440a7813893b3472c4e481fd1359275e4eb89d8970b102c0ec8b0d9f962e141f949d993b22c3417a89e493af0bfc4eb52218ace1584510463b818a18ea90fcab705be2a9290ec5611399) (q (ReplayFast.packedGroup 6 0x17cc00a844f0046035c66090630625250e4a184f512b5330670a8b1f198212540934e1588a20c6c83a80150046034c19789551fc64b22660c31b0f4e1c0258fc44f08a212641978955063641d427690b7163e4b242028b24963f0c6c2289075089e1264197895501223f8c189432f86360cba494c00324c22c7a18dccc1063624a44aa81d925124a42660c92912aa451c18d491784b6091412e8cc086370c6c4948955233624a44aa8917252134a670a8e2b049e32a265fce9704963b324c7c4bd1a5115e62bc882c925347544c789290625263e494831b22022412494c929131e0c6c360923b1f8217043518cbf11c221dc94bc5d90aa64a3265fccbf0f0949de1e08d86a4770c6c91d86a31f82170418d86c1125e10843c288dd0f76475400e8027002a008c6e885d71aae17ec2288605089e0244946856f09361cf44a786590dea1c943b08f0f049a3b1291dc90522020c4a8eac31b2592440449f51b38786110a7e0c31b1aae258215bc401056d3a3671f8d539d1a09447144c6d8b821dfa494d1b306351e362e790a289cf114c22792b086370c6c63689290f1a139c86c839289cf16cc27383e50ef11e36636831b25161e346a985dd25ae0e4a6a9cfc103b21e6c1c94929925218042f991d50d4231b4229844f247625546a984d3018a49da91dd1a50635475630085f30b6e1a82636c31b18da1e7418d4fc58bf617cc7e250638122412e332849a92530c6c49485cf254524a64948d530bf617cc94b8fc581221994966492986364a2c49489178ae24a8448b4d53a0960c6a665c2eb1f8924a62018d5289cf16cc665431b92b60c6c27385c70b62475433c80951f81139e273831b0d4625544b084fb01ea1704964844f08a616e426980a1247619e49619063125222c417e88031b120f5c1e78294a0c7114c227923b258619e449488ed85fa1baa273c31b0bf61804368928b20c623b42288453089e03b487984eb09a6171c062895524ee10942739286a0c71144229844f20c603b487984eb09a6171c0629296a0c7114c227923f0d3e34e495185c70b334b2c4aa44e78396049218dc6010bf6418c2e385cb0b1a1b44945831b257e139c6b9839289cf18042fd90630b8e0c6c36884e70b324b6c20881250f5a41348778d86a5b7418c2e3928b0b1a172c18d92bf09ce005401180d702454afe30085f30826386c350877b257e15ca18dc5fb0c021b44831858d0b8e25542738599004e181401192c90826001444f827925b61eb42128d8724060fcc88a831aa5b7388449f50638bf61804368845108a613ac95180ed20c63f042d992d2a5b317044b052d78f1a4a8a961c453089e16e406684d2927f4b0c49f52d58b9613aa969d2c912a934e6229844f1a724b462db84d2a56316e495852c9a592245a967c40508754b36228844f093524164828203127d4b2e482820111d94b260fd88eca097173c228801d08a6008c82584e8a58f218444a52c5843a0022961c20511d94b063cc8ba897771e645dd528581220492941d2852505440e2e691029aaf114422985cf1aad4afe7da90d4a2031e9c45385f30c0a00148808442a57b030c09152bb8b5a4ae638b8fbea56716ec20990d9176e4aca95bc4110d2e1dd26e2c4111b894ad610e82f31c5546ce2db91b2a5671a5c44f52b1818a134a614c79d18514abe3d392ad8d2e463240bc81706514aae32f8f2c92c71a5c4b142b7877a0ada8cec5b923394aa639392a7874e08cc7534fe188a6113c34f80c71fc14a9604881d4a54707642dd8fc087170c3c1de842307154a8649f81f512094a7e32f920ca53b22442ec529b8f064a666b185d8a51b1144227928ca367114c22791b2a5234a2c94c92910bc9418e00e801520c600aa94cc451089e125a75cc25d048a3ae2826c42520994a5e1898954a52b100c0d052938b9a1682945c5f30bf61144227928aa5231bd419751d58b624752197c5c7065d4a3e2e385a0a51b024424c528b8cca125a944c5dd0bb63f02888c8ed09ee250a6abc6bd09d1332e2e48fc0846b147411a42879a42000c1438ee499170dcc88845f78bda17dc3504113880a352a080cccb022604046454ccb9aae03ec665528584ba4a12943c40708754a1694182611d914a0e78f82591dcd00ee01d8460a4a716cc929474b809e04f43a5528180c23fea788c50b01ba47123e6cf1102c1012e02587cc8bcf179c92389d0a4ff484483689d08ff7012c3fd504988a2412293ec9d923f62742307c0fd144a2ba428bc1f514dd116e30785170976116a929c40724a549ee20281e880bb0d1402e5279848e3a8293accd9033e326210fc03b043d49ce0fd8a70847f01b411f4dd78032375a92fc0c70551494e3d48776a0630c2481852398cbe0e9c3b1522f85f610d2916c4070f4e2eda90fc399086946be2168790a2db0874001490f8d92173c274462f875a3ec21e9c79d055d08a63b2827510622432039c073203504661138229001a17b486f40f98c5e102c08c80f90dee1ee207cc62f0816046407c86f30f7103e631780f907a5041603081048e230764487431986321c428b5c3f1012a19e41f282aa914316ec45051438b6645b2320cc790c810cae1fd832a9ebb170c7ae512f883e45aa88dc3fb22853ad6038908c9adb106c8d743d38dfa1a542e883d3094242f424d4d0584ba091475a476783b6) (ReplayFast.packedGroup 6 0x2514919894b0c0e427449b85fd0e7e1c5c4ab893312ba0c143938f0ca46748cc3d4893aa4770d1c1e352339296229c2d98013004a48cc6a48dcd8886225c6e65233929648cc453509d8bea181c84e52338bea181c84a909da3521c7a670c98512e21aa44c4494b9b8e1ea484e4925927623a410289509247252c48949199232248c3548924997732ec1258ce092970fe41598ddb129625748eac3b71f6137be2168deea3a307e4474402d805a486a74bc56b0bc937be35f82d49bcf17043c249378f36229a1aec5bb03d5090e121842712ba181c1218427084617f439f91d1084a24dc39382151d3e08cc495435b9bde0d741ad8de686bb0d8c1ae8e969bdf3b4c1ae8deea3a3474412151d3842a084c71f92791da947462118932a3371bc471c501d8eca3e9c40f80a306ca160c80e50d5843a0b7c71f47e78fce3502121c013042e006c10c8021080e1e541f9802b21aa035c121801b0056046c04a86790b3e48fc24388b6a2ff084c10a824722eb17f42fa8664a03f32d41278e288487084c10a8242995f08541098cae9d1b09446584e1da03e3872712c2150426389471d4e89842a084c7464e259d1209447125161998a092474b51119d32092c77350d58026006c01081d9019e00aa867c2170432100c90d802d07e542be3b689509bef06c40cd8df6a13b427449d4e75842a086473a509d83f2244a6cacd291b3609146ca50638836257280ec2b50f0d1e560ec84131f9510ce0098021019e10cc06946778f5a1de20b1c1630399165e342901d0f2a16342cb877907c619da80ec3df07d21de42c8867689cf27c480e43178e6a3a1216cc42904f20b640ec840f07e60c5418b84e7016e032401450618d7e1e5a80ac2d909aa0b4a7fec5cb08ea428a317c3f50c5d3fee17088c69fc31c5c7ae4fc19ac61e4a7b1c7170a453d0639a872f0c113b0e23a859489cf09e4273431b84f20c6c273c2d31f92139c15240ef84f202dc07791749d0b17343c74e6d881a1dda6efc5c90b661e4c6b1879485431b24361860885370a6c15083f286bb0d741ac8e9e86b737bc1ad8dde9cd3023c04480289bab3e6c8564dd189fa41447fd4015812e011400a4d778f9e280c1374d638c9a1de433681649aaf09e47eb83df054d349630c85190075193e336864f0c11228e13788a300051d0e28585bf0a6913be2e784af0d8613ba39ec7431cf21cf24fec04901c211a4314877a802b00544fe4d21802a495a344c0150d11321e00a8c86976300545d84b0d802a2c325c2c0151709056600a81589a2f00548bf4cc1802a4582638c01518e11b1e00a86c68d8b00543624c17802a305a1f5c01507d525b600a896c9833005460c4ba7802a2e9a5c1c015170506de00a81b693e300544f84693802a1a4a320c0150c81135600a84d49143005445046b5802a1ad265fc01523a51a1e00a8686993300548e84961802a3a124adc0151cd11f4600a87d092ab0054867494f802a4182443c015110d059600a81648c1300543044029802a00a24a1cffd25010e3e103838f047524fe1168aac8387070c1e5493792560b7c493492f8bda1cf248ed09d07e524161f683e306951a9e12c8aac852708741494605802a02d49194601802a02f473645fb9aee32440ca8c988be70384353877a89cf005431384d481ef005407b802a87270044857432f865e0e4c69084bb1a2d0e4e25f84c11e710cbe7b18d25097a3d02189d22b15e5096652f81fd154908b652f81f71429009e1fa8ec2802b0cbc00a40238e4a35b200ec56f0931005600a8313129d00564aa84e70a520e4c12c822d0bf6009c00e80150c0a008c00290d501da24bc9468dd10e7a06f40e4839120c5139e1c98259045a139c30085f31aae46f42dd84131c362412116c22d127d0e4e197822d072524163508fc088a74054002445190e6217a227c7ad0c250c6e13c82d886270c6c228845317e90966116832f120a2552116c44f04b2109c1898cbf0bf617cc00a89611ac63f44497895b045a199417580911835113e189832f12aa4b6448e4313889e0cbc18d89491ac60c4a48ec961128632fc4ad89371239250e1978955197e113c12c8091024e031c4a1491d865e25544b08259123a4a5a4b0c32f0627255418982591c36113a49bc88f1f4e2584486892e923b0964227832f12aa168c2d485a708c63f8448e479185e210846ea4259998209643c8844f1f3a0cbc4aa8e15126e25822ccc4230b31440e1de900ea20317044864d63889e0c6c2fd8d63084a09e493b84aa9ac7009c00e8015004637424a4c4251fad24de88889371efa358c4a450d586361144276506392c24aa449b4ea581860a926b5d2991ef932fe227831b0d2e1e9c37f4c3d877a23fa46cc79d1ad516661de845c84b30cbc2cc424791b2091c12c825d048a3a92123ccbf048e30f2825cf7d1f8b358c89d494992c225242e0913a8f2323fc3ce83c10f213f0686a877a8453108411447918636109c3ca9103084e1e4269cc0ed05ad2c7e17b8c1a889f2c7c9168fc11f8a3f0458f85fb0be6114422790631a7216e420281ed2516071c8255063a45a2c7a7e0c32f12aa4b2c58f832f12aa44d41894e15880a10e2490c67f1241330619792d29917332412c8cd6858f0b1c6454b1f88a20c6c83a8cc11c2a114c5fb8b1f22020cbc95f4cc19c2a114419789550bf6)))) (q (q (ReplayFast.packedGroup 6 0x554472866512021e9447d43df805a0b54048911c805b00b43b683df0866085410982d5048e038c2fe85f504320d2c1a6813b02aa1c4c33287a70f4a1e64048891b12f626045e58989132a3d742b0897f0ade32ba1efc40d07be24c43b6c97508660b5404883b112ad10ce016890111e900b6016824285ab0b5421980e322ea1ee448c4363a28625bc4b842d58eda085410982d52286306c0488362886746f43b64363805a10cc49242d58f721e2c4c282d505ee257216ac7b90eda0efc47480e312f21e2c4c2865f12ce25c42168215042e0b543c4821318363a7477e81bf06c637aa4b3c21520891e2e3dc876d077e23a44bc80e30026085c00d80210f3e258c4b8823312de259c3c58b85215d25be16f895c92cf08541098c1b1d3e3a740e5874d1d3523a64bc85fd042a181c4c4873f0e4e23a44b38efd04963a7a4b3c8e9042a091412e8ebe91d308541098e3d1d160944713476d842608543dc876d01c6450c4ae82f7130a0b7c4b888e9206e25d410e83c508523f2c3b789751c4a1c5c4bd48e98f72038c37a83c5085231e23dcc0e3086e24c23b6c21504261db48ba8c1b012223a23b6c9670f72038c3d387a5130200143b6496781c617f410a8213038a306c8ba828b0f4e259a3dcc0e30bfa085410984310f72306c8ba828b12cf038c2fa86070f4a42bc38f87728f73071421880e3000a1ee448cc7a5215d1ee621881c5000a072c0718973086243b4071c0e30bfa17d448c40e392de090c071890111ea259c80f809112160eec3dc82df1b4e34944b847b981c625bc121901f120223d4048890b0f723bd42b2897a81c7407c4b789010026006c8a580931ca6474c0e280e2a297407c4b7824300260094048914323a6038c1e68347114e05723dcd01f092a1ee28a1c2f312b944761db8956a03f08541098c05042a407c122906384b6330a80fc2150426407a65ac24f1969394e12188f505e623ba6d3c2150426394c1228ea89a4b004c10b801b00420f2c1e68429170a0aca1d0c3a112f20e9448540e39b4e08541098c0523a61ee47508e3f003600942498495091a3b7477a8ee31a4a019c3218843207e038c23990d71be214a478781bf22393ebe2108fae92a32624485909512fd24ee21090948f2b254449d42b5856a1e52472c90111c9249648089249797418c49d495197962542881c40b0c7526562d485ad1329310e13a8c4292130ec485243a187420ed44844d298ae240a2219c40b02aa10cc8b94957842a084c694895722c1433e2db877aa13b39bc8cb878ea12b1c9472a855f1a9d41861108bb086ff0e0c1bf83f2a06b17fc3504c478976311c36b915aa06318b40254773882649721b6c61d0c361dca09cc37906da04e2803c1db12c245aa7e3d28300050b4e214827905a608dc2088fc712c2076c8034fc7882210a413c916b0637404418d4c71885231c2160c41d05811d0e2aa87429f5317047d44fc1828a4aea11ac03904693e361ce90308b2f1e642cb4f0d885a4182760c42322051fee0dd87fa843f186410f41b787d206da75ec6211f8d0c961fd8324857f0ffc15f4a758852480a1eac41d14e90e361ea838c86c31d941b04ea5880e450a473c1db11cd35361fd8d4c98e331e46384c0b885a302a160c2e705810ce60ab83389a43102c690468992da1a225f7c3ef17dd3a5620e9182998310ac66043d187a240d2744d1cb23f530662158c189d0f17347a087929c47108c3484def8b9a377e20384271b231e747e088d89b131e645db4ce18f36377a65cc4110d3e36424aec927005b25bc208802d12b925be2088d8892bb085c10c82b52399248e21683f2923b16d46ed4913881e3a92159c93b0566244a15ac5fd0bea0ad448cc6650f73085474486031d42092c77f4603848a097476042b587be23a430185f50c0e45fc15a85bb1c3618ec350877b0f721c7a15ac2b5197224743d685b3124624ea15ac2150bfa17d4332896f197245fc48e86031bde0efc21486d1056a257412e8ebd19c20acc48c4def923a1eb42d985fd0bea199410983cb1c46093c12282511bde32c2711c5b3042608547118e1f04d237bc6524e238b66085448b8def839640a265cc91d12e71e6c857496fa2fe24748a5917f123a23a42fe85f5042a19941e283cd08520ad44ae8091122d0ad630185fd0da2084c12282511d0e338415a830112e5257630185fd0da208541098e231c3e338436e82e712e5255e10a82131a52091412d8cb8923b17f42fa8215042624743328931086e091a498d0cf048524762038217043224744ab8d73084e257421384230c0617f436885f5042a181c109873f0cca24c43938e951d8a092c7c6493192de1aa48c248fb83fa23ea492d1d111c923a64748901920224c407a892485771c9c15d4dd587320c248f54d898d2e486a4b1c215042e37ba495c41112c5240649880f5004224046ea87a7245a101c2dd92ad113d24064988f0d0f2a25442128427082a16ec20385f50c0e08044ae892b12ae24042e086a909f60bc48de8d890cf21c7c3bd4f0d926237564a881fb1225252e2e08790926303d401085b31296104c4988e5b0f4a2edc44f494588ea3752498d233126210c484a49338ad640a2498c94b235224c4919894b213a24dc49986030bfa1b444ab892b060225744a286a90e2e3c1a499c94b0f2a10a44a591a91262) (ReplayFast.packedGroup 6 0x7f449e88f712be113422591d911b63df449a83c10846101c21f88bf0f4e24b4880895891ef03744a881fd221e24f2475c0a10cf24432440c0a117bd21fe3cc8d591751217e21587310f2d216e2878b8e8d63104439a86c504261a7411189ae8b2f1ac42cb482d88ea12a45fa40dd92de03744a947a19f86375235ac647088f114433240dd888e0372065c17f1fba02e40658028898718047ee44538f121ad2228c61d0c361dca223c561128d0f6613a8fae81bb03742298951122a0f647ee80a10b821d94223844b1206080447591351282169c22887a712b213d426144519fba02840028447089a112c45390d9053e19e462c845087b303744a8893d0406240a06ec7a108a6254448a83d9129a1704002813b01ba111c22689470b4a148443888910bb213dc43f47a188a6254448a83d9040a253406ec5c10eca111c4758005234e04ec4a3862501ba15bc625445388a6254226ec73909ba2f52229c7a1122a114c2dd878b12bd114e3d08915127a081410188eb000a3f748d3895f1206250448c894708a613d44ac86bd2391137626e85508f430f644a647958b76112229ac4270f423fd2263c0db1ff9114e2d3844708962e14223844d10be21cc22943d987b22452224c5cf0f290f664a883d91282112447585bf088e112c27b85a71fba02842614451905a216c26344498a6a0f64312844912a2251c0028fdd1232021409d80a1088e1134225852110ea21844a08451098e13d433c895901d6436423c8b87093511264b78449132e16ac4c844498b4a169c4c643d9a34e14d41ec88f681bb111c226844b0b4a03721ecd22d0b723ed4002813b07b216fc21884b3088e11344a385a50a4221c4448887f22750f664b78447089223f445a899712ee1e744cc871711020f6247bc951171223dc4be85a512d20f644c549698b4a16fc2098447089a11246c4898709f617644478891112a21ec43887bd2416147c3898773029619e44b482fd0e8e1bba5c4c20511d514d629a890292e71c4c0a544c38bb24b1c26145358a6a251a43fc941127a44d491688eb09f625623a1c5cf0f7114d64b7853512a5189620985bb13fa0d74026829f08d218943b945358a6a111c224887f12e6312c622848b0e862e224b9c53510fe11245c687438b4a111c22684490336069c4b98742971b2e4c62f849117192e4e2418487172521fe2d2887e947743042ec453592de111c2258953122a257c10085bf04061694475893d226a250429a8a3b170b430c2614a3b92de254c27a8c3712b114d6223844d0892216c42f887b10e614d40ca852086d308cc1b4495192de254a228c447089a112c22848818a4a21bc43d895087b3155c43f83d9110127c62e385e090ff1d9422684490896170c392887e88a316ac26184510a4126563d4913293131e948a340dd81ba14824c2c67913031c4c3b9497b885a1a4a4b7c96f234a25fc4af894d12f6155c4a3497f8b6624ca4bdc41b1103113422487251caa170c4404769861e0efc3b44979905642e24bac58f1d8525ce43e88710a4125c63d590fa92df372c49e496d88261a4a4b3c5b50bbd258e048811e8aef10ac349452788024172292c5250aee149a4b0ceb91c39257614c833c92b71c4c3b1454f861e153c1a949578d2e1e6486c49518aee15d4392853292631a2c016492787460ea41cf8a3a924b16cc3bd491ba4ce301a48cc14d0c01242e03390d721a606b2483c3f7245d24062e08afe8fdb16d43f648fb8826494247ac6bd0d2e1bfa3dcc427080e16dc3dc48f399a6094c75048ef849e096c71348e987ce3f3a472c42d1fad228670d91a70bee4362446c5c721990b4e08d8bfe8027004c16948878026401a3dcc0131b211e560098dde8f17004c6f7476d80263a1a00ac0130029139e00984e68d8f004c734464f8026193a150c01305411b160098f408d6b004c6b146938026338216cc01305b1180600986008c0b004c302468980263482343c0130d1118260098c8688ab004c22a415980260562303c013179117f600990488beb004c68b458580263302219c0130d8d0fae00986c487bf004c60b43a180260faa1b1c01312d90b560098c18856b004c5d342b3802627c2146c0130d25090e00988a08433004c35a4217802632fa10ac0130d0d084e0098c98830f004c4b041658026256a071c0130b09033e00988868127004c0b2402d80261822014c0130051008614d822a803722343bb401381c6006c3d282b5002600843dc82b2804b1b5c3708ef88037008400987b90f29004e04982150426091c32c802101c617f42fa801b004a199401686f70dea258c73a8c791aae105421283a1030e249c4ab801305e6123424a854d12a1024e10a8213048e038c2fe85f50c0e199437a802d12c631e4214873e805b0854109824701c617f42fa86650dee008410b809300260edc1d883bb120e00b4485409392ba0d8c142824280270084009801b12ae024c07a82150426091c2fe85f50926038c33286f50dee38ac7678ec91da2311c763402d9f46090a010c02d076e008416a809112ad0086480821901c600b48a182d50026084c01087710826103420888f3019e23bc1d5828c843324041098217042a0b5412380e30bfa17d433286f7054e08641ef802d228623cc47783b7207508661ef80e3005a085410982d5048e17f42fa82190696)) (q (ReplayFast.packedGroup 6 0x13dc5ae4c59861e0e52625c67d0ee5311e3eb855092ef143c856417f82fe25da588c0b71621311634b8fc894af15842b38a56987f42f42a84315862a473260bc56115c9302e2d285a715dd25ce1e188fe929325cc4db48ad8e4e0f522a4c5d10a9249f42f388ad181649dc4a44c0b981617442a4927d115a173421385e717fe274c4e1879d11fe0f4c8c58793139a0e5c4e389c50e42158441248ad981617442a4927d0bce2ffc4e9926d13aa305c6c3916f24ee0e5c4e289c70cbe22b438b89cc982f302c4ea926d0ba215242f3927d1386305c1e183c1138a378c4e34c17981627542e8854924fa179c5ff89d31386440446f87bd0d52270c175865f0dda1ba427a8679139616dc2b7910d1ffa40e483e4c0b83f617442a4927d0bce302c6c3916f24ee0e5c5318a65182e29c432f910f14e617044568c2d8e2e29aa60bc5490ba249f47388c0b83f615242e8927d14c22ffc53884fb181629cc2e688ff0f3a0f4c6168a6504663ada412c717061248e44128e0c981707ec5308bff14e213ec2e0910111c221dc5d94bff88061a4434b87a7256e0fa41538443068a3ba25d9d13b14d517ae8b482b5209915262f58549242225f66c3842504f2076400291db239a04c488a81608a9317ac5d98c1717fe25f42f582791f3a07644e489cb13a6273427a80051fba46f409d814d014202dc4e28029075a1c5c60589d50b9a10b42a491cd10f20c1c3e091ea982f17ac60b8bb3a4ee45bc6c3842512fa09e40ec80051fba47340a681bb0392457c05b8bb30051305e1028bff0bd609e47ce81d915d62b9457184fb000a3f748de813b01422b1c38b8c0b15da10b48e688d121c2457a2a4c17f123e14242a44c0b8b4a17443be85c10f5a44ec86c88910cf245da5ffc40f0bd609e48de86971dd21dca4bbc17b005121862b392988bd725dc2f5886088fb11f424c4985a276224c1d88d8c92df1c5c4a5cf7d0e4e0e7c6a848619f3a27dc4e689cb138615844818e4313a649b45ff89d48bd725dc7ce85d1040217ac8de8a17143e288427b922110c241e40028fdd1c8604ec0508a29182e26144a54861a52a33fc514896f143517ae10089771f3a17442f58a17143e13dc4818e4320f228a42e0910111c221dc89d8a208bd725dc7ce85eb1fba18944818e43016e218455c8af715de2bd42e08bc997924402430c4f710c22bfc57e8abb0d5244041788fbb11bd218627b8005029a00a40bf813b181621845698ab30b8230667e2910090c300140a68861005130562b78c1490c3169c27b817f1fba0284002814d02761c5c2408c1910ea21c44308891227615fc26286790ee615bc3638dd3224e127260cc91f0a1215bc2ca4c178b4e17046189101204a2382605c4f716162b0456884210b96302a60ac0290d8e46c24bbd211237a3e744bb89f7182a27344e589c3138a0fd42b083ad0e2e305c00289570276274c27a87cb106e20f44388f74982f48444bb8c15139a15844e2897d24da27546b687210e4e271c0c080051fba053405b8029090215bc2a64c1592ee27222a4c56f08fa15224bbd211237a0814908897715da17347ce8ae30b4e2b944be8ac7000a3f740a680b7005205fc2b0871709020ec409d856f0a92153428487210a46399c3af49779f3a081457185a709ee2b9455b897d0842172c4bb8ac7000a3f7409d814d016e00a40bf8c0b8902170489d8717111e22447d388710f06437448f49778b9617044be8fb505a245cc2c780b7005205fc240855112ee1652603c3c9259d2ffe88084f525310d9e39383671ef92f7e8318e28971b261c3d48b0112a3251c4cb4905920a39041a84947930e101c4e785bb12a23ed47f18005014204ec5ef918d14b219e45c68e71255e251c56d8aab22aa2b325c6cbdf114e261c2dd918d12a23ed44e78b8d17fe44cc42a4bff930e273c4a88bdf1b9e2e322f0c4430b8e07242f04b8d914e16ec8c68005080e296419d8fe303b2352c1a083f3084e2e325efc951130e38544c387a70f3a1ea45c689ce9307227c04c83f30676260c3b98bcb8be240d25c6cb0124de2c0c5c68af9179313ec7e24951930e101c4a884410886108c61983c892a3261c4e787a912a22c025d3c2b30a012e4e00c800d02c12e369388b048f9b00fc3e6484f803e04c4427436ba37e0dac3b94b898b6634a24c3c9870b66273c57381ff1a52288a5c2c7a525652dd638d821306c634bc6068477216e01a4274835d096205625aac67f236d2d2640183d08ceb200c1fa841904ea19d48f24b11819200a2226c56508992a6e054867f05291bbe38681370a2919f634e868d0059197632e867d0ddd2a065b38727169126be5ba872716a9266661f8782932f273c4c8c1fb14d9252613c89488e1f0e143878c7a931b20fc4c5c3a30f95261e5808ae7040a273a4bec40f191125de3908553253525be2e0904a92d312a446885cf22c616824a4c6cf181625224afca811535256632f83b10ec525364a68b048bd7054c064927a81bb03742f547b381ba1eca4a9c4570a3d25461008a22929b1c9c56d494785d20bd458849418e4e08cc762493d815634d249ac65f22f20ec47e9492d800a00547ee4915843a0a3a481c5bb255d23f63d388f79866110a349c4110d251a1e34f910c889b050c7b1444ba56e1a5c60a871b06c61a1c33086f881bb03744a881f71206) (q (ReplayFast.packedGroup 6 0x16ec21085c1080a0a9c2b184750b961544351908b0ff21e1446e87bb148e2b7c1d487270ebe1c4c3bd90d10d41291e002840503b2108c29387f723bd15462e584751fba02c470d800523b610140ec91c9176a3e543128159005224b408d849b109e114421186a10aa121861538861145217042d38a2709ea291c880486183ee21826efc4f5124121862d38a7114e613d488085c110c10a9e0c182a7207a001409d87a7114e1c4c4818a9f15863fd42218423072e30cc55a8ab307f60c241968f851025373e50b8201138513ce0fb8a6088ff172c47990270b4232241b1847f09e50a9e15381830c0e1e9c221869107d201742e8893f0d22108c3d38dcf1435374e7308f7c854f060c30381f70f4e110c34883e9084601741cb84070ba224fc5328a7304ea3df439385670b8223743dd920d0ebe196438987010eee1a8c4b080db05be3eba02ec7a7080e4adc34b82ab00ba0a9a6e7c17705be2c526d3c2df1e1d1dfe2e092990efd244e20280c31226393493d4d91874a0da26c6c4210eca48226b8c3e90d2135ae2dd878a994b32bc5514c87815248d2634c1f714e1311635186790dfd310e6578ab4973319445cc4225830e19f415582a904fa253c112802c9727198438046078f4e16ec89591db0c0d2e3e6348964970f159c50b420789ea13dc4d54183840e060c1018a1e86cf107c1b34a9b85fa2a6a010c6270041060e25981828c9f432432748f58dca32921b5c04706d505ee1728c42819705ec06545278846149a375c79911e918562da8d288b17104462242d380d20b4a09ec13d0b1508d630a8234854b361c13c842522d6100c152454b8842407215dc41d0575060e2a582070406175c2ea85d1242203f450b85bb08261bac0028e1b1fba10645108a290276285405083f710ca09d41708a1b0306236c4708803052a19e48599024928b2ed4399864d12892dd620c841b15851d1609d8c5a8e131e642cb840d1912084c2c787750d1e085c3628b8e840f03f4643921123b60014103860788ea172c20988a721b22dd42fc8829042e41fc3038708840f11d431285cb1fba02c42dd81d9040e03ac496811b0d12180424d85110dee114462387450ee5081e23a91db1fba001470d8d6b170e0dac83f8b9318be0f34103824698bf172c62f4b75a1b21a1434785bb1b8a229c2e5862516e935ae7ee80b1000a0564682c0870249322620682130eed321e2a58c3f95c613d45754a358b4e169452749a985c228d22ffc7ad21b2229c31186a10bfe19c44d44bd5881a1c743ba4b5b8cfe321a2a5c54b0406484407e8a1f0b4e285c7ee8e1b142a1bac51485c1083217444328a1b0306291e470887711cf48842ec486587463df47d0880a8dd7285c3758a1b1c362854170827507ee3f740508a1f19120e8c3cc880b144e20dc33f8e3090170fdc7fd47e7907e1f2a0f4c40f018607a409180e701d605622bfc3ff03ae0c243f3454b8afe03f490885d11fba1bac8e78a47156e2b8c57685a7084217644478fa70307172c3c287830d461c848e486010306144461f854a8dd7386c7ee84130b9607642158bd511ce1fe473c91de8aff2d6c90885d1143a183c2dd8fdd1c362adc5718aed014202c455285670b4e32243cc8aeb0cfe0b9468285d90afe1314432885d101622c487386eb07f61a8c56391c90d113416448889510ba1ef426286eb09461a8c5fb4c899fba02c470d85bb21b2229c3118c890d4212bc36188290d1203ac16d4c89a1521cbc6444c8785ca1baa5adcb5b19ba321c51f4cdd95aa32fe2b38caf8b8235aa643c5c11efa238443b8a470bb12eb60ac835c8aa3172c2dd877308a223cc2cd84df190e1542479c5cb1ae1193e845864e8e77107c39d48b7916e3b54754824f19b922de4798265195d15362a680028e7710844f1473388ea22dc23a85cb176a25847cd8cbe803743642dd801a8de31b8c7bb43718e661cec1b846d188f61992364c17f0d91006e00d867c8c8b19b432286f10da11536682911085b3413411b82d8854b0cf4152437186e22eb223dc47b0c8e15326b1c58d219535662e68bd49983127c24c861f208d137623a88b709ba330268bc4751f3622dc7fe85cb1a2d355e1e4843a81e705cc0794d358be23f52697c26704d63322692d07f000934862e58bd50e7225dc1504d1792c213b44fe8cbf0c8a126a26ec5cb12c213b42758f9b0aa2137439d8cbe9983172c2768f9b20e615424b0c47521e519ce0ec85cb09da43cc33981ed20fe1544326905e849725847198e9b04963bc263ccc79249e09946604ce19d423bfc1258e3e8dab1b546528f6b0dba3dca652c6d90dc63db23fbc1db0fed2f660408ca482ef05dc8c48e6f0476465c5ec4ca59836245c7468ca499873bd4677824f1d7533061268cbc997f19cc3684caf849a330a64cd129001e05825d6cbad005932262cb86c5005a1adc74246c98ade3b0a18bc6c9062d2e0e2e691aa8d1b1734346869d17061b148104c878c8e42c2329c6530c8e127a5bfc47516fd31ee2db860898cb076c6324563944e158c57e47098e121542491c49f0932187c23441f184f2248a0a9c40f00522c440a981f098f3335c751824f1d91317e7cd855089bb173426e4b3d8d1a20a43b94a3997061902493cb3d124e28e20c2c185030600a251cc3b9075a28e259ec927147e0ecc59e4b5d89f6) (ReplayFast.packedGroup 6 0x17644478fa7111644044e389c3084609e416c87f70569278e3968f9092272b7c88089e29143491c061c9131142030c0358e1b161649bc27a85a7160a15742ec88950f7a2c8455842a59c4a2252061c91300d60a9406185c10b4e2bac27a8ae70aba176456a8c01111d030e15288a1122601ac2e085a715d613d4573855d0bb2223c44a8fa70f7a440455b80ed01862a9433f8a768b270fec17b83af043a463c14880a107b6164a53bc0ed018629dc55242a59142244c5d285c10b4e01ac68284f5197e15742ec888f112a3e9c3de910111162ad41528aa30cfe317a65fc06b0b4e341427a8cbe9a0b2b7c581888b0e5a05a446e8fe70d062bf25d2c8a1122601ac70d84050b82169c68284f51a2e15742ec888f11263e9c3dd91011a4a22fc1cb8ba49a4b13d42d385d9112a1ef45908a9e9a2f13d42028aab19fe2b34902916c9a0b386c2028aaf1a0a33fc5689205043a3372682cb030aba2abc56082df084207643928e550776236c46e88030f761d7c7ee871301421dcc33c83410526149c5684cbf997e2b6a5d2c725253d25361fd87251caa21041d9920d07ae1b7414a48a1914201ac93789131472169c2ae81f714e213d42ec888f1f4e440468b8a60922701ac4a68ba515ce2bb42ae891301da1b0495e812502460b5c7f484ed154a02c4036868909162b1c1e690a70766087472349138b4e244c46d88710b763f7400280b106d604ec3448ae522fa2b1a5d2c0fd129b2e940358e71129933760768bad801204924a6c94d0aba1744711874103162eb457081690e5632962b98e06975b062c2ae84050b4e17440ac88db10e216ec3d380050eee04ec3898573238a38240b48ad882b3222c0ac494d960a159c7118adb129a3df41d488dd0f761d7c38987a7114d2e960358e71147207dc5398a6117da23744118ba514c63e347118a64974b07dc539872519fe29940b48d90947307dc536495ba3b63492489cbed156d0dae0758d0482b32fb455a406b8a9e287c101806b0a9e2b8a09ec0ed0d8213b473b813d05ad01ae2a7855100d6153c4ad8913054a2a9c57a91db000a3f7405880ed08ea04947cd808702b241fc564836b1d8612547ed49138a9e19ca473c3a907f60c240a190828a9f153c9088a3911cd23663518d588a9f01ac2a785cd0d9e23622a7c06b0a9e169c51488e70a92267427b81fb141610142dd889f04fe48845238caf1435239e2a7806b1226239c2a78a15144e2eb47ee80a117492eb62a78a15141602ac5d2d221172719fc27a88b9906622e453b48e7944e13d451485c10b4e239c4478fa71efa310c50d4b878bee0a2a4adc06b1226256a51cc35500d51a3663291de8ac71a8c346454f8a9e28e42b19210947328e42a78b5b0a92080427a9247242227542d3806b197e271c7ee91db01a609fc5234a398a9e01ac4adce7124211cce214905c8d771aec5c9454f8406153a346c0ed119d153e2a787330b4e01ac4898aeb09ea33741aa8aec8bff1fdc0b0454f8406153a2c9d13f06b9153e65287330b261b4c03585d10a9d164e399806b170e2baa18dc95b0ee5030e21481d9081e09e4061831a8a9f10a40ec80ed21c2004c2ff43eb83b2104c214830f07e609fc87485bb047208dc3048213175a0564347854e86ab1b3c6f54223882210b413c8ba506aa164c04a916b0cf202fc7d1877b0c82088c38d83ea86ab10b413c868d06aa3e8c05f82231471329639980fc98db1e645c14c07875e4292399c06b0e663f742dd80b1180e1a240748d0498bf29dc6524c0780d61ccc4898c5f084a301a62fc06b054a10949678397080a33fc90291db000a35ac09d8a4723be41fc28880ed21d611d47618bb518be125435182c90e42389c5858ad1155e2bf463683fb043a1c5c46d88150661389e27a854c9c4b1ef453b4e1d89ea2c82489cb8700d50a9613c82a5122537be3518deb81da2ed2152c0c30549377e07686c1119d1cce035873303ee29c468b910f14e5345e2b384f50b4e170465f85d914ca22543de80ed0026297c590c67f14ef0bdc7c74325902a200c17b83252235281e5d28a070cf21a7404a8a771642061c0749014988703b40094b8781da1b045da48a183ee29ca399c06b0e66109407686c123ae21860918125007a035a399c42504f246ea339ca1f03ee29a22b1cd6b248d13761ff80ab030719fc26e406b80d6443c0c144dd89ea20cc40490e6854f107426e406b854e158c0358ab88ac70a9c57b406b854e01ac2a8c9cb0402287a26ec2331e1501ae03582a7143d01ae0c182a703ee29a4202855115ea440446f881123b600147ee8e1b154e05ec06d84750e662ed47cd88a10ff219cc26e8d17148e05440354551854e07dc53481830f4e240c0028691114e110c553813b08461c4c1cb8c3315ae2b2418483fb065a0aec40942a78ac62b0c2b18dcf0ac6285c0c182a70ac62b040fb8a611c363f7427a85a7170e310c52387f90aa1158e2b18a290b82158c15388610a9228546ef8b5b8ba2295e83c89d290c3170443085a71c3637ac2b182a7144d158e2b1820113aa0a9c585818310c2386c558867f1fba028427a8a57106622e45ad86a30aa120ce2d38877106645122b1c5c104020a9c2b1854913a6377c4e045638b8221842d38e1b0ac637ae27a91010d52237c47087bd10ee2d6c73585d88ac7060c4308e1b1fba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb745848f03006112966c88fdf1825089621682790822004c0748887062a404411282390d962392018cabf17aa2e6425287cb07f216bc14282ef15ba2b3c1d1898b106a20dc41d8839103e1f843ff87bb0cbe08cc1368271006201fc28d8b0102ee185c33d81e3096a1cd63908b208cf7028433d46178276055c0f180a104f62f0c0bf807d81d601f228dc3a30e5648643b0875d061a155c30b44b58746486428d84b50eb919ee048856f08ea2c8466087350cf52c86048856f08ea448c5904b7f8ade2dfa3e5cabf0b9e0fe456783b70cbe0efc3b4845d0f962bec58087211072155c92144a5894a2afc1fc8d25106e205456e8afb1b23051442d48d99f822bea252c301157e0fe4692883710761f8443887bd15f6304c7e084a511b22c025ccce1b14dd1176215900f08ba2e643cb42dd85ba2c1a6c7c81519110e061d6890685bb363c5ea8d911612077c353867f01560fe42d78ff91c522b3c20682dd076e385c48381e316fa04ec1df8e7f061e31843b58d1085bb234436780ed0cfe0bec055842d07f216bc41b87e11006078c727813b04e60b744ed8963181a269c86f838118c138a633f80ab075a385c713cd4115f5385e17d87e50fc2201c41b8e4f07ae241a6c8cd91153a2cb42dd8fdd000a3ed433f80a102762d1c5b88e0985f642426c8cd9114dd37561fb8a409b233f7400289db1231363e6c783f903be1a9c55f80ab0cfe46dc4018837083229026c7ca6f17aa16ec7ee8fb501422ab455f8acf07ee19fc8db8803106e34961d687ca9a2f127c891861f0d8934168db904f1ba92fa641b8a409787053c0ab802894ff200c43889f91786148a42dc7171ba921562dd8fb50d63436442a88a68d4b1b0c1ef82a10d8a216a13dc27b1d0119ee39786b10cfa2fa2335c4af1f2d129632f8a7e84ef1294352867b04ee19aa65fc6a91159317e2d98d8e980711d483a893297ab28946e5838497570b9c8ea4385870a3fcc5124a4185e63a4a516c72714810e165128385145926ae2d58fbe870b0e1450e491ba19214521c2ca1f18be26ac5d5899d060a13e41c2884a91af395446b8bd4870b28a420d85b5081e07b409d8c0303b240a44bf8553130e288439285c31caa16ac7ae8d6d11ba1c4c50c8fe70ee614dc77682a3053a059c3a08385212e246a5d5c99d060a212c2da840f03da05943cd8937143648ec5d54c5f944e28748d28cbf142e16cc72880ed0026286c1d18a0b07f228a41808c5e997f16cc7288a0b07f228a41db82ef18bd1e4627c879098ef20fc4054c5198ee439a4d5d093135528b65138a25145a2872526c5ab1fc128b62d98c51142a0edc17d83f718bd26a651689a9149928b617782e51459322641b880a8fcf0fd41d687e698ef06bc4054c5f9f6224cc5114c51a34a28a261fcfdd0cf202847274bf197e2078a2f5cd8704f210948e68fdd23b6001409883350bd62c42456c8df1022237441188ac8fcf1f9c4714c318e4a2842600c3e304fe227a4bcc2730e65085e20687770ef21c7438d8219042e1c0432582d683df102c4b581510c0207ba45dc7650a1625e21b6c79906d90a4e17e8e4511760a4a5eec3fd225d2f562ab8e16974f0c3c1a94b618fee18044edc0e90d9e276a5a1c7a91ae51e463c8857518612c866608bf694ff1ba425f8cca862b09e4214831487ab0bac1ea49dd83b2103c0f848fd818623f4339c3cf0f2a19ca273c7990b2e32242f684e6872b10ac3cb89dd07290e36390838c94ef1cc4159821717a929d653a8a7f02862a3a53ac13f02822d0a273c6b709cd0f3e0618af701860f3c47ec20315c50f3e061806b079e2bc42e080c314e90f3e47e867314ee030c57a85511fba386c0508aa70e4a0bdc1dd865f212a48341eb83cf118a200c1478cff043a2b2253bc0c300d62bc253acad7111605a439688dd1fce2f74577431b8cb21bdc18d49e3911605a44f148fd81862bdc33980c3040629d447e8ae294eb01ac0618af10406030c5718ac91f1a1a442118ad68ce7030c33944e3808a138a37dc7c106590db62cb86bf23562e9c2c6868f06da1bea45cc2df18a121fe1f4914c90bb0bcc5574809882616ec3cc86bd10fe1de48548707042e17f632387008b272b0417d8a9e898b165c3cc8ba70d1e1de225ac30d0c2d030e10180c285ab29d45b040c384022c84061806b0ba2300407e8aa515ce15740028fdd0276028416a8ae50c4a15cc25a8aeb187e19fc45c44b58b7615742df81d90b4e165c3cc8c89114e436463a8c771e8617b438986791e2212d426242d59642300407e8fdd014201ac573855d154a2b1c16a8aeb187e19fc419881b1012164a16ac0fd00d62b9c2ae80c30ba21e6445390d90c460b5453b83c70ae63ca2262c5a70bb2224442e84c50946173c35e90a90bfa13a2600d10f01852e9612d8e8296432c8407e8e1b13912c8672180c294ef0ecc5634a758e2e47a24a6c27f0e65030e10180c28a4f0f6c19440c38402030c29389c8914341fc88581608a4f030c293820113a9149e0618527114123362118a75250d149e100806b128e157453b806b128e2c847ee85bb080a227c04c80a10aba07644e989c109ea19fc41988e1119a202444589c70a4e25344e24b219fba49946a3806b128e17442b987a70aba06247118e0902d2271a53bc06b128e240c8ed8005080a17042d389d309ea) (ReplayFast.packedGroup 6 0x9541ca8431006219b453c8b09004e2b7417d80ed172e1ac47fe8b00804f0e545848f93144a095421880310cda29bc2db8a7901da009c56783bf061e362c38e871b086617a41db8680804f0bec1d5821d004e20dc4018815058a0f6c194814515f50b164fc88eb051d09561ca8431006216dc17d866d14f22afc13a82dd159e2bec12a8b01058a20d47c98a4084ab103413a8b090d523e4c17d843117c2237446f88e30f76204441f82c3086a2c243d687770e4a155c38982550eb50b7655f827516123e4c6b2843100620bec53c82dd16020b1441a8d24858b2afc58486a91f263e9c4068785058a16f406d83d1895213ba16ec2750eca0bec2e18be10452236c4718803107e10d416e88eb07a10e5621880310ce20e521cccfc11cfa1b2a1cac43100621a2c026866d14f20bec5128a6f157e09d4345839515ba2b3c1848399131620dc40a86a58d962bea1cac5cd0832060439c8769159e2bec1d68d25106a20dc4068815072a0c1c365468b957e19b453c8b010d162b745cb872b131620e43dd8afb0aae39ea345ca25086200c417d868b061e0efc2db85cf08ba362c32f83b7224e3b32345cacf157e10641c08acf0cda29bc41b887111b22c02277cc6509af172c2f490a30c9e12043b6404d881a17342db84a9015a319407380eb0c0a00a488684d3109a0134345804f0d4a1b1474287970ed648da056c5cd0b6e12a488990a318ca13bc240860509ae213415086c50a1e02b494946718b9e03b433847758d161a6c159476d8c0a4432336c4130c7619b457947338d3631ea338c6cf222519b65838aad086212cc01881930ce2290c1fb82fb0e6619b40fa90f1086a20d47d38a83153a1c9c5e886b10f0229f46f78a968cdb1ccc21887ad05f60fdc25980310ce2436445386230d4219b40c98a4321e210d441a8fa716122b743588bd1160237ac55f4733886212cc0188517086212cc01882fb0cfe0fdc0c986711486104c5be8435106e200c0028fdd01421c2414a8abf04e610b45b04671955a2c1c33f876d08621eb4259803103260ee430782fb03b2104c86c88a7000a3f743898623027602843508709201219c455f8733159d1db65838aad0cfe10c4259803103ea29bc0028fdd23b60ee40508709157e1b3c3b6815118e11db67ee80a1000a04ec5678e0915f51c261fb8c508d5b104c902433987f21a5c3758acf157e2c241df833906d20b9c1db82d11d923b3c25f8d0301663052355c0911745129618e92b71052104434b8add15f63644252881b0142218c15482ab1f8218ac1f4876d160117f615986170c56356a198c03102322e641d683f50d2e2afc17388c7106e1f8440a8afb028a1c5c6098e650661158e3928d5117d90da655f8bab160108466a081451f650466556803104220da408c85fd08360fdc56e8727148220d47d385630f011a061fb8b0105e63ec22a0c1cd0a8207522fecacf1612140620687990d7e14042fe86748233046455646758b2e14048d5858d0125046618e8b4b078a4ad431a8c97023232da1b4cbd5006208441858a7906d219d434086a706da3e4c1db80ab0eca16bc567840d077e0bcc5208775184a25e2340c30b0d4e0da41858a7906da3e4c52088370fc2389a33ac36d16110da6537830b8b76104c0f68fdd1232021480c421184222afa15fca4105773f0c8bc4211955a2f540188675057e1c24584878f15ba0edc400852905c202ac13a83f90e4e202c41a8837103e0aec1b0880304220c3418586ad0d5646dc34080dd0fb60b0485a836890030b841fc8fb116011dd60eb8835106e028c3f08803060e2fc215fc67517aa00c438482bf165a2c6c1cc830907ea0aec41a82e7118d0afe33a841917aa00c438482e104ea1dd42d780ab057e2d5c05584a516e11dd63ba83f5075a202c41a8d4315b91dd654e8b570b76104c0f6839916e204ec6c7885a8ceb2f5401887090eea19d455680ab04ea0b841fc85af08322b3c206830f077e290441b87e110062fc23ffcbc3039919d655685af08320b8413a80ab16120afe3b282bf19120b841fc81d70fc219d40f1477597aa2ab43ba878f94de46f4567477594de3f74050827505c20fd41d6880b0ffe20da37cc799081a165c3bc87750b1a084c3c786470df11c2655f8bbb0f321c244008aad172e0c5c3cc840d101620dc41c88030f7629bc05591b70cf21dd43898add15f646045804801959e1e645dd870914f22ab453780ab100220dc5a5880a900309d417087ff90062452384c5bb237a104c86c81ed114e3f745568add159e19e409d87130142341218bc799062e1c22273c5970f32139c0c7873714ed00c60188af28fd3427458a41af81d600a2018cae900622f5458381af060303b494241af876e06bc70d83008f9729f454187b78d521cd64568bd086030c0420d8abf14de1aa41fc84351f6220d45808fa70e6a1e02358c41b23f106be583877d035e1ac453c83b70602106c21a883b0f7a2ab433f865f1f621ba46f78b008ebb1dac62b41af8eba106c7ee91bd01422afc5568acf07ee19fc01381af23711d7653c841b157e2ab453782ef0d5219fc05590e71002200c7d3883711621e048fa89068d6346f43d686b0806300c457446cb87fa423a33dc3fd18261c5c7d6461798261fa47e0451b84fa2f3a25ac1c919d90b761fa88030f6e0c7c4fc4031960e)) (q (ReplayFast.packedGroup 6 0xbcc16b431b804e04649168211081a362431d8b090c1e314c38d871d06360bcc54b431b8422103408c863b004e2a4c20d8c530e261c942ab8e5511ba1eec1db875e85e70b4463383632392181216bc1d715f62c042d682bf8b860a9e2ab850b1caa22ec46d84a310e2254c91f411982322ab20a0c7a72365046657d82bf07fe009c08c82110f4e46cc5ea82b70b5a050456e8af31ae602ac55f81e30fbe1f944068807054e31148dc42bf8422009c08c87a711ee29ba10bc6750caa0b5a08ccae90422085c0c991bd0231085e30782bf070a084420680270b760cb41b081ef1fba2afc57d80e913fa159410b8add0e4e290c5be83f707961a041798a411d963b4c41c853d0f76021c18d849a86c308440138b090a022afa196c3eb05c209d42dd83f704220cb441a8fa717da07bc56e8b0123921a8c1b043eb804e202458442bf8c1e0afc1088027157e0fac3608d38857f183c15f80270422307c2c487730e3a1c6c34085bb06c647240f74589870a0cb441b880305c209d461f436d881a2f1a196c2e107ee0ee446342bf804e08442738b08847b3eac1534211955a0cb4013823d057e1e9c2038443245a352c8878439072e0844567430b9d42465c78742119aca29bc108830b166a2cc459b80ab061219ea185c30b0612363439388211c190c2e5a7917b16a108461fd8b5716e22db4184821d04210afe5678ae9057e08f45378b7d07f62b7457d8d91102a2fa215fcacf061608f4196802706da0afc5af8a890e2e05148bc881b0f7e304c050854b8122049a15fcf9307f629bc57d8717028a0afa1b6c36d157d0c2e11e830b15d111366328604861729bc57d81450e2e0eb415dc2bb1015046608c8312847b0cb401385bb08261ab40028fdd02762464050808506161e9c29a918d1a9610e445386790e2617e482c823d089a2cfc5978b470e4e08cc16f8e9e889b11345988b3b0e4e08748aa88ef196511361fd9179209e46e2185c32d03be1e3c1858abf089a0cb2185c30b065911368d3819305622bcc1988ae8865b0cb449f80270b1248b45ea832d1652159437487a70a6a16ec89588a723be2cb482c812f0c0d0cb639f80270b121ba4196922d080e1e9c61b8b09159e107c3b28d6517aa0fec1ce83091a962afc13a80a310261a94537432da45a2f543d385351fea16ec8958113114e436482c84431fba476c20a813b0e2619e483f839701421134196873516890cb61fd8309065a204c40c8807157e09d414a87270a9511365a38b3b16e22db41fd830904ea239c2d5856508991cfe3748adc8e6b1594303c6070ae62d4c63e8e068b13183c55686e9078e290c356858915d11ba60138e2315d22ab430783cd183e1ab42c4d2b5159d009e0138b06887f15bc25042918c8e0a2a013c02706020a42136d0a70c6a0472013c291004e101c13683c311fe215c21d83e70b1210fc5988b3b2402197c1d387271d9a3b4c9269124887f009c148826d078623fc42b82e50b0e1aa4203844308760f9c3ae91bd0f9610fc2db910d016a31841b58bc28b0f2d5c32f8bf9074e2ef221fc65f087e161c37486b08a2f12a491f426d8522009c28b83c1221e162455f8027221e0a4428b83c105ca09b459f87b7168d09b60138517221e0b941cb8735046609b474a8b0884db087440787fd0cbe09b239ac0270522145c1e08adc8a2f0a44013840711fe10e428b858996262cb4175873e8a2f1cd45978589043a480428b473585ca1fe435487db0e6a2cfa3fccb470fb70ec410e85178cbe145a39fcb130f6e2c6a366c5b722191626597839f1661161e21f867f16261cd458d443f966a1cd45a742918522009c20380f5087e35cc8878cff0b0e24fc58485890cbe0bdc56e87270d9a1cfc8678a3d224e002c77686d71e111cfe259869b0516449445286491dda3a7c8a78ee08d9b2b7439385b7185e3bf43a086cd219e1c741ca46cd985e16dc34d839581da172c1ca4589961224fc5798add0cfe197c17b87270b122e1c5f5800a8b133bdc77e85f717961cfa21fc027087e161c49f910f16120bdc56e87b7157d161e14885bb06d607ba21fc291004e101c1de88ff0b0e10fc5198b13127e2cb43548fdd148e1fe4366443f804e101c14883bd061e108c21f875d0b1216dc8869135077a0c3c21180c118c236140ae838b00320e3a2c4c027080e0a442c383bd061e108c21f875d0b122892366c3bb25551626579867f0776197c7954587877a0c3c9268665114a191c7604291804e0a4489a893f004e161c1488acf0b6e101c89b821d01da3ff45d64587804e0a4489a8587127d13be1ce84ee8b0f009c14885b7080e44dc567910f16120bdc10e8fdb1a7a38e43548abe85232ab40138291080e22fc36683c8889b206c2c488630b0e1132366c0270522101c3668af30cfe03b404a88cd04fe2182366c2910d5a03b436684471fb62b3a148c7db155a2b3c55f8af316120fec17282750cfe1aa410e8291100622c479946e9900622c437447db9852009a190c27505ca3ebc06d91b506411db60a287171cbe3f02358c3ff230d009e0138ae88d170eec33bc65f212919b62af85628bd333c40e645179d9a325c715438d8eca3e9c40680a3071a1e02277c3b3167d0f6e6be88de804f2c1c013866d08621a9a1cac4a90bd20b762d0850f0865009e013866d0a2d09562068676804f) (q (ReplayFast.packedGroup 6 0x96418b81fd01b90c5e0618a2284b30134573418f809a09dc578411d81f2112a026c65b04ee01343e5806b05a20c5c2ea89d903fa29cc12c8697031e017408e425983fa1064035825907ee21945328181148220d47d38de70d462dfa32dc277009a2b8c60b85d514ce196c32e80ab08962a9232ec5d124fa01ac23a856f0122127c6938bcd0cc62c5a32dc5d124fa01ac04880f88bab46f4035450d84ea0b7c8a8427784ee0132189c1fd14d909de13b8ae703fa0c4c53643d18ade0f42179c561155109de2e8840d18a61c7438d827705e61be2273c5a90b4a29aa1a8c8fd14450c4e8818276861b11d44a28091093203ac073886717860d4213bd211087a2762026c7cb24aa0c3410181fd009a288c06ed1bd14d9013618681fd0406013453891bd144d013618682ef03fa17443f280fd14d616942b0804d062613d406e85d90b8229cc3b4827714c9037627a85611222223c06e8fa714ca4404400404d8ba202b402684e701b629cc52f85c1101d0c365758ae7182e1f9407e850d239e17543b48ad504ef05dc119856f1d650376447889510ee09dc3de830d01b914363f280fd15ca299c2d489390ba2204c18984f50bb2223c44a88771f4e09dc3de910115da1da456a830d05d6037632e865b01ba214423684750ade3d3a186c7150a1a1c8c1868704902702b402684e701b62bb43ed8aa5101f1aa41ec446781ce13aa1e8c47501223ff424c80eb01ce119a056c5cb0b6e02b41e848018ed229ca273c04d09cd1fe62e591928fcb46f4881806a8fb71f6c17782e1155d1f6e57582e515491f2e26b8ab288b3116401785208f7f20cc470446788ce00a23c7c13b0e7f15bc95244d78e7e1e3c0a084d68f6f29840fd89c289af0f0c47f91bd08021edc5308ac3158216a40fd89c309ae10e455a8fd1195e0fa427a8cb91571135e8de8a61153e0ffc0fd89c3078623fc26b88571569135e55d8ac30b8216a45608f7d195e236c46e84f50fc23f9c55c85b70122135c55e91ad02ce0b9c050812689af024416884d70ade03ac0738bc303a917a618781810bd11e3e39f8ab703fa1e3a3dbc5611575082e09d820a8f1f46f4530468d8952172c346473f95661cfc50b8dcf0ce644d42794681884e1e74340473fa4221cd447e8a168e6b174437cd1030c1d1ba617d8a2a8d7310345db46b78ab61ace27a8cae8d4b156c65746878e823e02340c401088119d6119830a8c0f1c94540435f86be0b0a29ec2e50a7917f62b08a868b170ea460e458984663aea1c2c14b0d3e0e1492f44ef8e4a13ba2c3c55b0e4a1dfa29ec5c10d5219fc8b845018746374a277c6a909ea1dfa273c5b70d3e0952252c7130ac511f627d84f714a1113e01e909887d71c4c4a943d58612107440b43319c7e325c31a8c811dfe47cc60443298006454c451411f9d0206bc08f400d802200340c8421180f2062208ccaad043a2b3a018c08d010e00a2013c027065a00c202ec0bf145d00c601880270822046402e827924821094503405d80ba0464194802717fe0842194ce43004d084655f8b0915ba0abc583405d806233fc08c4013802620bc07488868063084408c805d084a009c01881930822355a108c05d1886009a02ec1190662084456787a7004e4adc0188193252a416470d815f09de00c40138e1b1612448456e872700ba36ba108cacf04220cc40138e1b006210441ea84ef14de2afc620813f07fa35943b28add15e60c246a185af160e1f7c4098bd103c63ef419443d584222c22198c0270232108c19883698f4e43ea198cacf004e386c108803103262c2455f8a6f027e2c1c354865f05d6057c6d28d3d1b4108460138e43023104f68e087e2823300c40c982110c1d00c601380310d2e0ce4013803108222f5408c87a7028221fc2204119804e00c434b813d02310c6e042856f08f9046608c8ae885cf078c09d8221812207320c7c69705a2061c0758481239243cc35986b90c1104665ea8331063604641fc8027076e063c56e8369044202fc03e4221831e009c0188727157e1a5c20882a9055608841b482d105ce253c4638085106a0b0406d81208663009c0188697066204f6495858b008e04f2198cae915e60cc4567431b804e386c574831b14dd0e161a292868063009c196803080fb0b4403e8085030d0d8e46f881111ba208c1ea407d81660b440bf817700fa061a16bc4110ed62e841a6834f0546053c08ec27b00520214075811c8063009c208803117aa10e416b8279084a03b48268c2300da049216bcb070062009c2088bd50872063c56e8abf055f2f44112c2eb197d00c60c7877d004e113c018418f85ae0894013818f055e2ffc5b5405d9ae20172157c6eb004d063e0c78bd50062443c5bb836322de0aba1b1c027221e152c0508e1b153a2d5c5a38309073e19ec5b8436184f23ba2157c3c316760bac2c3418f804e2f5470d8225082210e45b580311512165c27386970f322d7c5a092b71b8a0abc0c785fd16c50ce606386cc844b009c196822502322c242188031004e1e6495b85970d2e129456782130d6e1be2112c027044a0cb606386ae844b0464013831b044a2c2218dcbd5086200c40138af306620ce216bc5b7004e031c34342119c36009a08ccb99004f0464013922d15d2009c08c922d042210346c4863b1612183c629871b0e3a1c4c34a841b0636) (ReplayFast.packedGroup 6 0x2044161823315b100de42b831d22de02c428585bf09ae03d41e1807d14e22c2c56f83ff0e4a05642108caf11b623743f08fe70a6e482c0b3816d04420b9c09d803711ad01f618e916f09ae08f4532807d14e508f618e916f09ae02c42df83c30802075c1ff84dd047a0f9c1af84210d5208a4183809117160c843898679054d0d7e294874115c2197c1d382330e563cbc4528ea6847b2bdc56b807d8d5208f201ac55d0786100418e88ff006a45bc3d3922d0162296406a85290e8201f40fd89d513961c9449e407d80fa29a201ac035055727340fd8a6a806b0fbc1e188ff05560c742b08035132e135426b8cff05ca09d42b08589135a27544e3873b03ae0ffc39287830d5208a446e88df1fce20441af853689ab0f0c47f83ef0ac20aac200843108860a942cc84f1061e12942db875d18c2443201ac31d0a52017401a859885571704155926c806b0f0c20084d5094a06042a080348b33197c2c489d5138e1c9c7be83a71a9d16260fd84fb14ca32bc539455d95520f0c200831d05e623fc55885c122de050426b80b1155e243435487250a16236c46f877f10e21ef427a8aa707d619e432f904282ff027c0bf80e90c0a3ee401443eb8b6e1dec1f585168a9f19c491542dd863a23fc3ce83c31ae6030a16dc5cb05ba0b6a152c67f09ea0a942ec42838b3e0a0a110c3c3044113c68b78ae2842f1afc3cc8217235d06de3b485cd1e1a1cbc32982150b9a3c345c186bf0dfa198c0db44ad861e0efc25644d58786100418784ad894a33c2255c7d521be192c24f44a5861e30845e1847d83ba2532225cd2f1dce09946724351945a297213fc72b143502d6035855b06a1027e13f80e5095a02d404f43958b6e0f9c1ca80ed07e210f65f28124836f10b43c4872f036d10ee0768ffc87cf17b42f78732879f16e43888688874733846a9860319c10e1624f84a10faa1f3c91241b7836e12aa18bc3171de90db69268b8a869714a43a08a450ba215cc9138f80862f2e9467742d79bfe14c47a74207840e11f44d2412d84f2102442240c38162030c3e540fd8b7e13ec94c8be08187030c16b80fd0a521744514855b0e4a0c5c09687a719fe15cc343412d9452108472a88e110ee16fc2ad8a0b0b52176451384f5143e16dc2e885e711ba3f9c07e8529144246b40b3834b08460c3c1de838b0b320e146c5865502590d2e51484211caa1c94354836314350c5e16b80c31452108472a88dd1fce1c942ad80fd0b7e14a42e88fdd000a15cc510813b0b4a142c46b8f5d0a66115c389846b114e1dcc3d38341092e289c52386450d521d047bf40fd81fa001409d92111c36174437c8a29143a302c5108a15084239547ae827505c20fdc43288db0e263ec450d8803114e1dcc1cb830f06d90b5e06182d70ab614a421385d10f3a30f45f385730b12286a16bc55b0b7e14a42e8921101fa287437c8c0b143e15cc16b8a27062e2eec50d431787461e646198f2885af13d42ec88911fba386c40180a116aa2852061c0c305ae0f3c91682d7079e030c2ae81f7062e108c18783bd0b6e0d2c89a83851b1629cc1dd84a486970b5c0618317079e0804923818f148e3f940028421139a0d0409d85a513023d7218bc3cf018607dc186913514e229cc53284211caa1c943548362861b14a43a0818b0aba08042e8818f138e1c940b48ca485af030c3a188fc8187080c2e892110df2030c57140dd8b9e13c2058c0dd00ba022c0a080b0853f28e451140b1a45a0d42045c05d01ba1f2c581808b15e2169c18b84f51fa2109c9378b052202238443b92450bb1022e5818951226a29b40fb8a230116031c2a5408b95560b942008951226a29b41ff8275078616a40eb88ff24de2c1411486a922020c1c7d788db01b61f844b180a101821d140f1405d81ba1f2c045805d096605042a7407d8b4e26b4539833714ca13dc657405d80fa12cc2a783c3080202c421c844300ba10ea058c4b30a9e0f0c47f80b104b20a7c2e082d7155e2aa427a8c1885af12cc2a783c311fe02c412c829f084217042d384010a7a02ac1ff82d715be06042f4859902761c844cc81e285af12cc2a785a71efa236c3f0878f03c50a7e5858ab115fe158426e407d8966153c1e1854900fa23fc14f42ab83f629ca14fc3ef09ea09640fd926d138224844ea407d896646f42a7405d87ce0fa416b805d00fa0aaa12cca5f14e629c4210853c82ff049409180850c0902c6168815522e602c405e860102fe02140e6424b85c6427a045c0dd04b2092c045814112e60f0c39f856f01220a7c186408b87860b44200808b069508f6210823d1bcd0d2e20083c30695092e12589cb03f646f4534424ba45a10f41e186810b6e15242b78ffd105a11d462790c92116443426a909b0c8a193424f900d1aee175c12543efa4e6274a14fc29f1799022e8d9843b07d203e4045808500521814740434b89520b442db80ad01d6039c30280291786134c045804f039a07541a583ef0a750d6e2b08afc84b303743e58259245a01aa0d2c1a506b5096612c806b226a16dc3c585d5089608b465c83e9070917566348a26889709d416585c100d60b943548faf01b602b212cc259248d09de50a8201138109662a4806b1ad6063c12c89d32202237c40889c1098e05ea12cc5c10ba2080483c8bc91441063e4ea8201145103760268277031e)))) (q (q (ReplayFast.packedGroup 6 0x5fc1878a6105c209d47d786a310ca18bc0e8827f064706045bf430f81da0a52161c2c314d229c427a8a5f0cfe0fdc0068a63052a03b45308d251c4a20ea162cd25107a21dc18685d88587276416182c502fd0b0e16185d10d4e0fdc00681c3052a036c1d680ed14c2106417088c7106a203484f86a30d2a1e6437f42c585861744353800d03860a5407584a901da2984170862f04fe172c2db844d18cd0b0e2e886a707ee00340e182e705f60b0c2ba857d0b02160c1af85d30ce22984535841904ea349438b8835106e16dc051880310e20b1419185228587174435382e707ee00340e1829501b603b4530830d1a4a20f443b8bb308320bec1fb83ad1a4a20d441c880d0f76427c36d8c2d0ec50a5694289d884ab05bc3278f9a8437197c1d88760843335045cd86b0842f0eac95a420b8fb6164a0e6ca67182605e20e1cac703fa298a0dece031ece14b47ab41b7873e0c241b341a590e24ae20cbd0c1257103a638b80e882db02ac184839f0cf505ae392872b150903a61cf9180811f051446d87e110e2476460985210946028422b84d2806b0c241cf8398801b00342d285a7006a023c074910302a3288410089cc81d3139c006408f91fa293a01ac00d0b463ed4273400d806a0034908831d001a030c01a85d1011e23f40358151143a2854511860f081616ec0f780e9042e28a420d8fa911c620fc6ea4151801a023c03588fd142a289c51180b505ba287a047c00d006a1cd2006d1bd011e054421592c1063a0034058803502a2174435384d701ca0b9c3ed816b2456023c29483e70b6e10341df830f0b9e05b415984530e621dd4335910d0a2a04cc630416d8b9e0efc22e416b877e0c3c2df827509ba13d433f8a670bb2103444881791006142c4fc8a7f0436082a0a8c03503a20c7400680b10e56054426b808f0f32483c33a415182a2024401a831d001a135c17381d1011e02c407285bf0a521744353816b2456065c0b681d303aa053c0c8807900e21e320cbc31d01621cac26b841d0ba21a9c1cb865f024a1d8406d88c3101a14320b6c0350ba21a9c18e800d09ae02c40a880e503a20b9c0bc85bf02d648ac3ed808f0b6e1034285872b0a52173c2548bef02da059c0de8537069e21f41ef889910e2065c1f5416d8952173c2db840d012207340a7816d09d2428c22981a482db120c23c8605200505ae26e84f514ce17641fb898d1135023e01a817f063a003405880e5011e0c3c1df8179063a003426b80b117da23747f388db10e21c940a88091006a03942df850b0d0614cc0b3846b039a04ec290852308ae1c4c206836d093503962949230811f0c7400680b10b7e00d404f88e110ee176404788dd1fce236c0bf81d10e5a054404887650a52135c2e886a701ea064c3a081790a161a0c0b6816b01ca48ac07c86b881cb21c440180f919ea321422c882b0106129c25b84b90f8a46dc49c87b2811f00d418e800d0162027c46f881111ba3f9c46d880302fe074439684d708421744353827502a20b9c3ed86a902f614f416180db2456258c2db80a102f20954341867906b21c2414a83ff14cd00360e1800d077e023a006c1c3001a174401a86a702a202441aa812501d2039410c81b724610d561c2835524610e162a782e706aa09fc16ec5bf0549070e006842d2582070a0e8cad503fa29920e1c00d0ba200d4353815105ce154c2b7827f0b7e0a942a7417f85ba2bb20bcca6b03fa2b9204fc99303fa2e52006c151001a027c0e18385061e0efc6108bc303a205e40bf4385838600340a8803502fe00641689231043302442a584ab070a2dec91241c3801a05442e880350d4e0e541cb83bf038610040bf92230b36144c1f3869504321342200c55305ce197c17b84010ade09fa200c40103fa2e7a200caed15aa1c946a7888a872b00340a8817f00220c440a782a7881a316a006c151006a1744353800d077e0a9c072c091024a049c07480e50956035c02392250bae24a2153c2a724550d7e2e091cf05bb07f453942a78aa615bc93782a51bbe0b9a006c2dd001a023e20684a5095a0752006c00d02a20b741688091011e0a9c60a43139ed20c3619b81fd182d0b760a882dd061e0244093812501ca103474742e794e20b960fe8aea85bb15bc006c1510122049409380e901ca1ffc00680172002035a153c0e5024909fe1898ae684ef2b8c10289ca82af08144e0408f82ae023c0ea4151a37a054212cd21d040a305a11ecaed040a27520a8c03513b101f603e89bf03fa27d203ec1fb040a2a3201ac31d006a030c73882dd006a01f40a891a70fca48843398a1f24de28541528a2682a30c7401a80c3080201f445f839719fe10942ea82cb2452054414f888b0e5a23743dd855b1cf5054618e80c3072a01aa03ec035063a030c738803504ee174452b82f702a20b741de92472442174403e8573128e1d04186827f1de501f603e924682a30c7401a9241018501f6002815123b616ec0ec831d018601ac1e783e709520ad416d4037874e2ff201ad1bd02820b7401a831d22de02c403e80370ab901f62949244806f00dc57e8037063a45bc26b8221063a45bc05885bf09ae0f0c200807d061e296457f8aef0eba1c94486865f219e23743898b8080fb0c748b784d705ca09d403e422189ba096203ec31d22de02c42df84d715fe108448686a911be) (ReplayFast.packedGroup 6 0x2b4c393823305be0c2a047c085011e04f489a8294827b023c042800d02ae173421388ff07a61e743dc8793072e35cc390823d04b204f438b875f118a232c3f087bd1a823874538425995ae2bd45778825157108f65318ad1159213743e5415789ce0214047800d057609640ab816d047a2bf43598ad8847b170438b894b047a2b7a0b6ca7315fe05b45704157811e003404284e70576055c5358aef15fe2b6448081d717ba09d421d8aba82af0b040ab8ad685831c5c1cf830912962bdc53985b7028a1b2c33d881b0142218c292845720050aee5688ad304b22b1465784f51592055e2db815684b30f040c086aa82af172c198408f810a0034203808f1ce21e9c0d08439088647b41cb8157039b00140e481c5062d055e006815724de0a3c38b825903990a3e57f8abb1bc62b6212cc71704b229cc2b18a6082af1d043e58ac5159a1cac6d3408f810a023c0068157000a04ec3ca926f0b4e0a3c11e8b0323422bf2147c5a70581055e047800d02ae0a3c5368b0301562e4a147c5a70b7e0a3c1528afc851f0a3c64d861714e10a3e2df823c82af169c56882dd159904f65358afd09ba2aea047c085011e1e540ab813c843723743dd821a82af44d45778af70e2e252c70a8ad6827b003404291351591023e042800d011e48b45648a6915e2468c577408f827a021420384e702ae10e4042808f15fa2be457785b7051e112457f428f95b216fc0eb8bdd1a9a09cc55d842501da10f2047c1d707f60214203800d028a023c47f879d072e35cc8f6825915b62af410e8275181e0f5212cc3fb043a1db2047c717011e073656d894b1609023e38b8407006a142c7e08ad715c221c42db8725011e23143af8159072e22fa0abc40714da29ac53487170b6e055c53283c111fe22fc5398a610762158a0abc71712961124539413d810a003420384e715a22b24565874308722b34562850b0b7e298c1ff840715a63df446d887107d619e4048813d21d61f2a09ec6a90641038e1d8821d05ea0caa042c0e3010a073409e88fb1fba16ec209889f0136001409d800d02ae11d496a415795ca2b8c4c38157242e169c56389c9257213dc51d423d8b4e0a920cbc5a702ae2b1c5738aeb15ca13d40cb913a82af16fc5734085810a055c042823d155604f40718294847b02140718aa7027a156c2df85a7001a2a840028aa902764ae401188711562224489d84f510122aba10cc25d04b63392042c219040a00344e28085027a16ec20980051fba273409d80a10e2e0c8c4e9800d040a27141fb8b9d051e096420c841b138e270c262823c851f0fdc5ce821d075610d441b8803102a149c1474219827a038c10c8295800a3f7448c862506350216071827701c60034564813d000a2bbc09d83ad0e2e021415d8ab8810b038c0068ac9027a2bbc10c800502763f7448c80850e2e485405084130d5a16ec1fb829518da2bd442a82fb1c1219e43bd825915ae356439c8237240e28f425a42598f42096214acac915de1c5c90a8fdd000a246404286ad15ee17046b685010e422b5c90382370392489210cc00d027a038c10c8295248a0c3c57c8acd000a3f7409d80a10646202458143238cfe3822187c20501c6302c09e800d000a04ec18789c5139a4ae41d6887910e220fc462880b064e2efc4e1430f800a053409d84c3061e13d4191880909ea2bf44ed83ad25722b0463b887886472024568430f800a3f74050813b0b7e1764448830f101216fc2ec889b107e2244438880307ee4ae457e82fb0cfe3e7c1c0430f90e2001409d85bf15963efc38988a70f320b061528ad0852b2b245778af118161c5c002813b233d096620b921e843308140e6898724de0034500823d138a008c4e641e795a64ae457f41cd827a00147ee8919010a1fca08fc4131b11038e08f80e302ae2a92071c219001a04f408f81cd158e12a42dc81d918ce1a540028413247e2b94867813b029a079c6c485f308ca169438b80e3123e473c11e870b0e0e23cc4378ae71f4e21ec7ae91ad17da264c20a816718fe2ada10cc11f001a04f40e684a9040a16e40ec8695000a104c91f89cd219e04ec6c4845708ca169411e88f30836235c4c341cd827a073400686ad15d6047c4e484fb22da2b1a0f3c5090a16079c2e58986839b047c09e8205000a003435689c5040a274c17d821d07564ad40e482591c65047e09e863b07c646740a690f5018a3a04363811e827b276410c829501da04f41a782c1001a174435381c3156e48ac0558179039a1e6460b865d0c2e09fa0e6c0ab039a1f8444887e310e61f7c7d38179028a09d42d481d7239e05fc3b284210afe1e1456a86a3064609fc2aa850b0af2176209ec5d10d4e0b041a783ff001a070c10c8179028a12a42d48c670d2a48fc0508c1708ae078c38b813c84330a54160834f05ce27640768ab70ba21a9c00681c3061e48ac10c8ae4861f0a5406d82c105ce27640768ab70fb61744353827506b200340e1830d061d0d668e78c4915d90d567b58f3b0982348a1a7c2c114cd0c3e048830e866312a463283d0861f12a400691f101e608741989225163e1224247890f051648fa170c5fd0bb10b060fe82c085872b4456991010f950b064ec82c3001a298c52f829501b60b840768a61075a202c41a8799175242a4215872105820742170c00d14c6297c14a80db06be)) (q (ReplayFast.packedGroup 6 0x8cc1df81d080bb021401a808b006e024400981df0386027c1b58409016201743cc92c103b6053c11d855b17b642a445b83e919861984413815b0e79022e35e85cf051a217c28d86fd0cc6161201bc035010a390c01a8013006e0ff404881df04fe15bc23a8bcd02f20c3424f84570c3e051438b8d210a4a074443c839f06121bea01bc529006e0c7400981df03fa05e40a28197011d00de01a80910026077c01b85cf0d7a09fc2b78475179a2fdc7ca8d16806f024400981df024e028407c4035806a1f2c042811d051e02cc0728ad316162b8404583c300ba1d04175803681cb021401a823d013e0044072815901622b320acc085023a0a3c0598035047a027c00880e50e82152c06385c10f96004c2d4855b02b21c9447088770bb205dc35484f506c62b5a0bbc28f15a22b7c1e18bd7254d00d601a808502ee08f404f8b05002203920bbc035010a047414785c1047a027c00880e5157a378c56d4035810a0474147801302ee2b8401a8afe82ef021408e828f02ee108420f8ab482ef02142ad85bf002602cc04885a91caa236c470887110ee3f042ec8127018e2bf427a8aee823b02cc00981df011e17443d6811d05ce09fc27a856f0625047600981fd0b52077c2ad817f05ce13bc55b40b3810a024400981df17fe02cc08e81c2816702140488127016602fc0508bff0026077c04f80e504fe03e630b81788027021400987d12425004e04280130dd602140098091024e02fc059809f01ca06bc0bb8a6314ce03e48d94177802602440428177024e02fc059809f01ca06bc9378a6114e6378c0c341af810a06bc08e8a62835f49bc5398a6d004629aa0c3ca67051e29920bbc2790d8203b48dd8429119d04b611e81ae81cb14443644013810a386c53880850026386c887828f01ca04b45398a6514c217046f1412d9c36443c1478279197229cc532924914d213d419b8cae81cb386c887828f14c629cc532916f04b208948804013810a386c009409f8a9601361b581868027299c00982f32456169c17384f5013e29b402680e514c20bbc1558837107621c43de812d0afa174c0bb8d5914d61a8c38b86ed0a3e196422b8091087d05de179922b05ce13d4009809f009a03945308a6d075a0c740e883c502ee08cc751412d87ea0b12072c2df00250136536808514c6088c026409f85ce004c04282f324563c0c53085cf0b7e13d42d380e50bb2225444987bd0f76332c1db865f0d461d84390872b0f2e10ac532401385e648ac2d380131516473c54684f5060229ec88088e110ee0b82009c2f324560b9c539835f0026027c53087e72201027e19b8085083613d42d385d9111e3e9c62187830e4e0742009c085047a0b9c179922b14c6004c536804d05a204b41b58028802713d41af8a730b4e021407285d9111e3e9c04f890d00262982179c08509663e7404742df9e060212011c55700450b763be86068583170c4f1401b881e006a103c20717a90aee2e191ac85570fd4692412d817e04b214aca3517a90176294805c852703ac3fc428f880610e213dc1db0629030e18e80c281630c740584259863a135a11ec0b304f508860c988fc839b172c62341b7882245320d2c37706e1006e0ec801a83030fb4387411388222412071c1db109d023e042832d245502160478aa9011e0034550871705e600345508085080e443c21c8ab112962a8a047c181010a044c20281d901c6023c00685bb000a3f743d38e710ef205344538a592566188c1a088c101361c7c1f99027084e16f41478aca8303044c00686ad0302038c57e84fb15fa2b2c7ee80a1052619e43b981578bf2055a0c0c0e3011e27320abc4471fb5044e04780e3055503f60a6896881d312c44b240e3811e0214006840701c61e9c91680e903b200147ee81132566229c52c88fb0276351c11d809901360cec1f9842701fa076445385bb001a436434790590d0a06042b0815709ee05b423f894683031f2c562894115a503f63d390d90cf23f7405080050276101c52c8113138a270c8ca89c681d3023c07180fd010a48b406a87a7030245245e08bc50ac2349c2b783fb0f4e101c0fd89911ce229645308a6504ea0c24074841d0f760f720c0c08f01c603f4042922d01aa1e9c4d689ff243a349c30b856f139d03f6006813c81c7023c042800d030203f400291db1fba04ec0a68795034a06dc05085a506b62c2c38b85c112962b7c1e081cd09ee2bd405c8c15128e4ae443a8879100e1f0407141cd8e2e44ec4488803102a038a0dbc181001a021407e81b7034b2b443ca84fb0ac216945698caf1c2a2b1207ec08f07de06040068085011e04f420385a50ac207ec0d28a61220e09d40fd82fd14e608842e080fd189229a42638990834b39cc27d856103f61c5c53985c113090606047800d0302001409d81a4836f1584002813b0341069690e89c513a6068638b89348303023c006921d138a274c4d68717028a24d20b6c5a50b7e069494e413d938a07ec531408f82da04f40478085034206048878afe830302441fd855303021aac0e78397078204ec56c83091efa08747ec418182ce06040db8ad883431584047416da48a023a09ec08f001a1584565408f810a0034203808f245a39c43d381a10872110c8f681cd027a055c0b685c1051e1c5c4a590d51569055e57b8aef12de2b5a09ec7cb158a) (q (ReplayFast.packedGroup 6 0x2142a489cf0b52077c0eb80cd0ba21f2c93e813d13aa10841e18fa507de1aa42c384f51396052c34f8713057e273200dc00d010a0c7400d805d1c4249dc3d3806b810a09e48ae81fb002602142a489cf0b52077c06689d5138e0fbc35b89ca80bb003400981df13b1006e006801b002602140ef87b7015a03340fd801313aa077c1f7910111b621c40428549139e3f044e6401b810a004c00681fb13ca077c066807d0a92273c5f688db10e23f044f7400d831e006c006805d1ad20034042806b015b1e9c08e406b8036063c00691cb00bb080407a85d11fba16ec20980a100ba02b49168e710f4e240c03590d9164a251c2b98679016a35bc2a88a1717da040c3df40ad81ea484402ec005027603d404291bd1f3a240c2a49217128e2b8c5728ac709ee05b2006c01b031e02b40068d6901ea02142a483ef14da13ec02e87b724ee09e48b78a6522ba4924352405d89f603d4042854914da1aa42738586801b02b400d818f016e0404006805d036e0804080800d1432001407a8b5b09f604ec4a3855b02da054202ec101040203d42e0806b128e2d6c2a8805d02f104060ec85eb01ea15244a38f9d01ea08041038b5b0aa2285c35485a70b0d02de0028fdd01ea02140a68549162202dc21282791b0e491461381c901e2040205bc00502d646f409d80f5010a15244a385c1019a051460592450bb2223c7d382c317da05b455d40ad803603d44ec80ad01ea4842056c005027603d404291bd1f3a02142a4819715c5006e0c7801b015a02dc91687a7044200dc4cd8085023b05040ac40b7831e006c05b80ad8eca174404580ad120648b473887a7001a0214356822100d6229c4d089a3133e251c3898573228210841fd82750ac63a0c63a8bed063e20c2056c08b1391006e0c7801b023a070c0568013006e027c11680c3801a05dc20385b7226e030c21d829e818708742948cdc815b063c2038013018600dc2db85c1019a17540bb81d1053e0cb4116913705ee02b427986a904ea3f6c7d78d3d01b62ed2056c013015a283a0e8c0c302ee156c0e884f3075e47da0e8c529141e30c410d8bec8387491c4de89b9010a15244e781c324ee09e48b789b322ba1adc4db41c3936226f488088dd0f761aa40428549139e26e42ad87250b0e197c27a89490eb504760c7801b016f17444da80130c1d006e00d808b023a273c2a4800d016e2d6c002813b138a26744e08567126a1c5c0a8411d811602dc0e18f9d001a2d6c7ee80a10e4a197c4e2899d13820ecc08e920d07f60bdc84a88c507ae28c20e1c221133902de0428fdd000a0534588816b0c4a46f48ed81d91c2a02dc21282791b0e47343208c27039223043b98171056a41343ea849c816f022c0428549128e156c7ee8005029a2c4431280b7237a070c46e87bb0e4a11e4363849b0cb241543b041c39116244a00dc08b2422022c4f985c1010a3e742a489ef13ee27b44a3855509ea17644478fa72202222c4f2801b13d5063e06681c3031e29cc10080cd03a2240c0428a28831f033453981c301ea03340f4894700d605ac0c741e98386080406681eb038608040668a29000a04ec8de8529019a2dbc0f441eb82d628a20f4caff028a05b456941d1819a2bb20e1c1c30026033404582ca838703344ea415389622ec2077c4a920f5006e04280ef0b7609e406685d1085209ec0e181530bda03c400d82d90f59070e07785bb04f2103c0ec842904f640448e68153086608dc07888e882f70ecc33640ad806e004c5098a1122020cb405688df141a036c408817a836f16dc34641afa37a49f2066c0cd221e17440d780130df200da0d7c0cd221e4952066c1af002603340db8203143106de066910f158d06be066910f158e061e10289c4830707642db88d122ce03720b5cf9d01090336887816b00261744066860e82d7033488789d8819b022c8879211010a15244c38fdd019a255c20985bb03da04ec0b582050ab609dc4e989cd09ea05b20b5c4130b7607b409d8fdd221e484460b8ae5010a15244ab80cd130e2b8c0b68b5d09ea27ca064c8d10e621cdc367841303b22cf40f8827b0bea312c159816b056a18ac06482a8830304cc0b0417f865a00da0bcc085142901ae0358549010905de50c81f714c505ae0c088e882b343ec1f481b6829f05ac4af414589f613dc57a411d843a270207cd0a719e607aa079c035043a2852072c7250e562d32059c13f02862a1a058d15f0009027e063869f08223f22047c5d1245a183a045d1a7006d01762d3855b054900de01b808f00ba004c110806b144616fc5298a1f052a285c0458a2709ea176444787951f4e4404514408b802608840358a230a6a004c045408f806e004c110829500d6287c5118a2114a6282c2df808f144e13d42ec888f1122443c7d387e11452222c4868a1b142e33fc6218a191a822852047c013044201ac5118037221e022e34887a708460d2a01bc0130ba2183c01b805d8026088402e8a1903d2003202ec013044201ac18e80ed024a4af450a826d258900de009822100d6294c50e8a1f006a285c1fa8037144e3f7470d80a10306285201bc013044201ac5118a1d144200dc4048a28806f004c01a85bf004500d60618a1880270c0404280351c8600dc0428035002601743e5809103be07f40e182e5250a152c06380f315c60bac27a8e9918f2) (ReplayFast.packedGroup 6 0x86e2d985de842f3c243728f7882fb142c160416380521b1c0be8162840f19ec0bf420598e62102101c1c5222d05a60b48ade84031eac6a541d1805603dc1f883e5012a19e428140938126388c1e44093880a16ec3d387790d0a1ddc31181d1245a07640098fdd0126251a0e8c7a70b76009c7fa912b1cb2108c0e483c8823b0bc4171811c835f368c0d38cce829b06c40d48c948297009c0a5916f1f3a179a0a5c14b0d3e100c1b04035806a49f2044c3b703a205340d7808883a3064c0e841f188120fcc5869061017e07c20aac02702aa050493e41fd91ea1b5436f86e71f0507ee70f824f196107de3329047181907c61f08bf2831f1834441818e801b00345ea41ed801a37420f5c00d128507a600688b483cf00346b241d1801a307a0e1c00d1875041600681048373003451241b7801a2c4a0d0c00d09fd065e00689fa831f00342b44187801a141a0c1c00d0a0905fe0068afa82f3003452a4177801a2c020b6c00d14dd05ae0068af282b3003456e4151801a2c1a0a6c00d149505160068b18827b003458d411f801a2c8a08ec00d165504660068b288203003454840fd801a26ea079c00d09f9034604b811b01a1034e2da8fb5017103362b585c51e95032e0068bd5031608cc1d28de102d22b9a064c5b512d5009e0068026818700345c480268173004c4a3891d006901ae33f8ae2806b00d40358013128e00140e381b90186114406486f701721dca064c4510da101ae01a8451082616ec00989470ade032445385f9105201aa064c013128e15bc01a845101921eb437b86611f321dcc016850f0e0e42b2064c013128e15bc002803508a23f7400e85cd01921dcc06581bb08f603343b984cb048503363b984130b7623ec3ec8b8e8197004c4a3856f000a05348ed8fdd03a63054065892d01361f644b240c98ade20a438f86c512ed024e95988fb013611fa035c09312ee1c7a01ac013128e15bc00280cd1fba00140a691db003a1ab40098947182a025c044803501920bfc03540cd838a44b2064c00d13d2085c4f040c388a2229c20985bb0026251c0ec85f91052024c14b88f281731c7c287870721b502c60068118811300341db91fc80d735540818ec8803b00140a68fdd16223e743128013128e1204044801c802746f430a801280bb15c42f2403780d62c2a011c00d0f3a22d2009c0b50026008c73880b100ba0034294803715ba2c2457d839f0e2e155c2e18d92816f0034556408b8116001202ec013004614a40ec805d0b7203f489540b19c2a008e0588035001a170c0118afa816300340588b09016e004c2168529000a2ee40c1808a816f1ab400984130b761314468800d155a2c1c35a8fda8163003458480b70026277405888d0816f004c29480c88027185400991bd016b0034567409f873e350a047cbcb0a29022e7ee84130b7607644c1406b8b86008a01bc00d16e5004e01b807d002600de7f9806a802701ac009808505da18bc0068b0912ae047c3cc8aad15e6229c86c80a90e2619e48db880510e60034002803715f5021600689d080d7004c035807d234a2b0c2e18023157501f60068abe80d7004c035807d05da18ba03ec5c300462732035c01300d600140a6813b23b6104c52d85bb03b201f41768085114e469457f83ad0aae3b5444b8ef4810b0c74294879b15fe2c2c155883710e2079c2d5808b15ed01f68d289d480d700340098b07055620e43dd8afb0e2e155c4ac4013810a004c2028fdd000a1e9c48180a10276436452c867900d6360c00689e716262cc417a915480d7360c0068005080a1e9c52c8fdd1206436433c813b014227445568add05d24552009c085002601ac03e85b9225605347f2877d0a520764045407d810a01ac009800d0b7244ac09d8f9d011e2ce459b807d1625023e00684210b7244ac09d8fe501423e742e18afb13a22c1c55682f1121a155c38b8fe107f6236c2b1857b169208a2035c085011e1ea4035408f8026003455f800d000a04ec2108af3149a2bea042c6150069004e00980850f2a3f942dc912b029a14a40ec922d0116006a042c00d002616e429481d9082602145b58a5b000a02e40a68b85001a2dac045c4a90b8e168448d859c810b003408f8f9d234a00145af8b1d16d204ec03ec557034101ae002814d23b6229c2dd8dcc80bb390c02e4037827626aa009c013006e01ac20281d91fba00148ed87a701a6229c52c809906760fcc2138d83003501ae006806b1fe62daa035c7ed006900de481800d1cb6255c5b54013863a004c01b806b001a01747528b7080d70c74002813b00ba3a940068a0916ee2db459d8b2d0b560fec13a8a9b100a21cc95c405d8f3a215201bc01315da00d43cd8854806b0034574401380260014721801b0f52178200dc00d1611004e0068ae9234a2bb2006c01b0026003421885d10116183a00dc013001a080c102899c802700340098205010a10c42e8927d139a03344ea8549139e16fc8de8023030d003600681df0036017401b808f001a006c01a805d03be00dc04f822d0ba2030c3074035801a006c0fb81df006a0ff402e803703ae03342e8860f142e28a42ea84070b6e10843b285c12202236c401817f045a09d41148d8d060e48a4211828301e60ec41928881117101760ef924680370034042801b00fa017493b916f1ce201aa03ec1fb0026))))) (q (q (q (ReplayFast.packedGroup 6 0x25434e8dcb047a3944113841102be03640ae92631bae0c44055834d024a03b40e681a5085d0066013822721560a8c0618113044e009c0a5879b0ed60cb415181e70186003414e8dcb1ca21044026801903c6081c08d893302b619f406884770166126c32583cd180e3652103c1e300321dac013879b065a003414e82a31b9639441138411126640a4092815b092a0f34603867d01a202cc6cd8dab0dce36b20f1c0271b961e6c3b58ac7053a0a8c1138411003224cc0ad867d01a3009c3cd832d1b96394472d822720520344621800d180e0a52068c00d078e249c0f180d1092a3034635824683c7062c2fd403795a204fc01b41138ed6009c6e5829f0796044a01bc0370b5e0ff40f187e310e607d416a8b6482b70c643b3815b070e1d020f8cdc7004d079e0138dcb065a394472d822704fe34a4006414b865a052c34e846883871b6c768414b8822009c196907112490276013809c8283089c2d9809c822343640f3400181e607b44348001022103c61dd83b7074e28fa06ac2f91f6102b613b8d0b0976343204ec085013a024c03e927f0bce076400280ad084a4a1c19a8fb701e102b684380930da607a43ce81410035027603e8cff24fd01f603e8085237a49f404e83c303e223fc171801b015a056404986d30d5207a45c688ad111502b604291bd24fa0f0c47f801b013a07c413a82e300fa108c15b80d5171a05445f687250b861aa446e80ad1fce08c40bf838b02ce0aea03ec085237a081c10b807d24fa23fc00d81c319fe02740ac80930d522f4446f88110f7a092c0a580db1ffa05aa10bc3c31d11081e158927d078607c205cc0b924fd05de2e187250abe4562078c20700fa10949678fd103720e5c67f815903b216ec0028fdd004e443c92591150036300420f867707ce0f3c265817701e20b6a103ccff02b2443c157801a83e3490403e4163883e058a0f3cfed02bd05d623e91e082c70ea4393858b22b223142ba8c3482ab372c013414b8cfe13e4476414583ea26b209ec6e71f0d02ee05d8d44823f0aa42a340bb8176195c32a865118dd046637e8150817732b405d40fb80ee31ac46991af22ad02ee1668175093d027607a80b70bce003e08f816d0232085c0138085028a02d41d8800f00fa49dc0a5815902d60c240538206801f046400786a903e1003e013811f010a051405a83b10da6197c158813d02b20f04201842306060ff40f38119001e055408180fb199622bc45987fd04e20af415c879d071a006a007c0850cbe02d41d89129001e027478f84f9021e05ac68780bb02c502767fb8163013a025c15681711a26043c79141559aba35843ce8d3c827b0abc09e4145823205540a8814503e31e7400d4155804e02148b7807d05d20a3c0aa8158828b45bc03e828f02830abc0ac413d80361e7408c411f804e007208cc2e103d2100c52c92951a96006c03e82e902b2028e3938674813f1c9c20f8765073e0c247d3881f013e028c3c0836500fa09cc8cc40d5880e3132056c42107b61e1a055c88703e1024e0a8811f05c2024c006922d20d9024e1708151058a024c056815105c20b1404980f5003a3a22049c1410156050404980a501aa04f40a2839b028a024c52f813d061219ec08c40d58282024c05280f501aa1e9c20391ed05ea02c467e40938f4e024c2214141828246f474442c585c203d40a8922d058a0544170922d1d11029607a80a482ab0f0c92081551d222fe2172ce8b04d232ca08fc027010a0b9483540a5990e029408f42e582a21e9c1728150815302a40b542e5804e0214172819305ce101c6a5922d03e602dc0b680b502b205ac03e827505c602a41fd90d9114e0014184839d0cf21c4c09d906485cb0b840f982e485cf009c48185e685cb23dc0b642e1804e021210bc7a702a1002e00582170db21b5c77642df8336325216ec5f1125d0b6677d86db1e0d0b465a1802685973bdc36b8ef8844f16cc0134197859630141228cb48203089c85380418082049a07ec5b109524a3a055c0f501723a22052c0a5032e02ac07e40a58152029408042259d9206a46cf413f95a204fc11242cb97be3a82162d1bd0171063e28c818e85871a6c49841659b42069c66640cb801a0eec32f8ab70a52032c49d8aec81972adc2e4879b02ca427456a83cb0195095e20a869316e9092612b8eaf0492398a12bc26304ae3862160c055057f23240d042b3800649ac8f78cbc85572b940fa8a6a84f709ec0fa865f14e10aa62c78638854b0a5414b429f88122e9a14acb7503ea0a54141429795ce2bb42b18ab6852b197c01b427b8cbe09ea146cae7212a2bb2141c1f514da4254539427b84f62a2a13fca7104f707d4575414f829e039213bcf131e4212f4688426d95c607d4534414f83ea053a102c6a9040909662c887d284871644863423b86fe455a11bc4bf0976346201bca8b006e2a62119c3bd0315075e23e882f113d00de01b815115fa29c4285855703ae16b41fc91a51616106c2e187251caa22ec46e84a31fce14cc23585c709d603b45d58ac0845b00dc51381f514e100de0a88afd01ea077c0be822915a2469401b4229a352440c006417d82a208a456f855f15fa46940be8b0a8453274c5388e51077208a45578b0b07ee21747d84229885625b2112cad102862a52111c5b31cd9088678291ff1dfd039616e80e516cd) (ReplayFast.packedGroup 6 0x466709806708e1040e085815708d6126c7168003023234fc0138103010904662b7852902ae38d431b82d319fa3f34421903f08d9042e24884831c5e055c71a8119021604840ab81731835048665380031a7e03fc04281eb02421b840708e368217124465384831c5e016c0ab8e350c6e14a4239885310d6000c14081510dfa060c070810b19f904662b98491194e120c717805b02ae38d431b8003032615bc08c81c91afe0454017845e8233000c71a8e2b0e9e1d5471f8e3d1c7644e43b582810231055e0ab8495194d055e001815719fa042c2448e2f091e38b425e815b02ba199431887eb20a206820aec15719fa042c2478e2d097a00cc305904102ba211a040c86b0102060a0abc4891c5e055c2b8815b091e38b408a817f033606c40d38dc91c5635fc16680151c2634fc32182c1097638dc30d81f682ff00cc02d8083001a1f1c259815d90d606820abc4891c5e123c716803300b601fc08a8085024a055c0ae845e82b71224717848f1c5a04540ad415d8c7a190c71c81731c25056e36981c302b638dc31e919a82b71b4c0c190510fd5055e6538125024e069c0cd8d7f002a3722067ca4506a1029e3e7913d02122072051c5b5002615b44a3407d82b62734051817f014e28840ae807d14d5029e051815b139a07fc57240a382fe028c55492530f52073457e80a71a921fbc2218c3302ae2b2a053c15b139a07140678a208147028c0538afc819f07cc53540a782b627340bf85b3019e23c43d4861315fe19e47108aef15761e4405080a71fc629aa051c17f0f56100c0ad89cd252a25c41008aff08462aec56c82e9014507160e28afd039b3fcc0bf41c582fe1b4c32f81c5155207348d98acb043a16cc067925311e234dc8c88aff0bf2416456c90f70e4e3a2a0e6c7a902fd07160bf87a902fe38840e28abb15b20abc0678afe82b7056c0aa8ae482b705fc0058aa902b62bf417d81e315fe0734565862f12fe2be20f1d1a502fd07360ad8afd02fe002c55482f7039a17243cd840d12f615dc55d87e915b107360ad8afd02fe2bfc0f18ae505a21ea455d82b70399078e57f815b15fa002c55482f702fe0fdc0f18a6b04520ed44bf8fb115f1078e0ad8afd00162aa41fb843105ee05fc0ef85b3055628841db8fb11bb62be20e6c2af15b1056e0bf85c702b507162018a58825325d4814405d8f3e0172058c961205101f603e89cc80db01b40e590e2814b171c233407d83f22b92036c06d006b0f0401383bf006901b6170807d078a01b4181809280db0f0c007863501ea01b405880a5007a426409440a5801e18d467e810f06520292058c1c5000901b61e1800f016100fe036803e81ab0fdc06a41c3806648f20d2c193180d05be08d844e82bb03d4069415ba142009a0a6ce59004d052e2a186ee80fb009c03e4145844602720a0c14124d104c67648ecf0dc23b32096c7db04162ada078c1e90109027e05a8159003604b400780b707f6027c078412d8f5a044e369809281e3230c0ac80b5073e006c39380931bb21c5c0bf409f883e1c9c7d38bd3013d03964ca800c819726a437440bf824a0212028c1fd0daa014416540b3a0de24ca028c6d50db61b847804041a0ce05144e4403f9e5a3c7c36f8ecc804b27c4013400b801602fc012803f024d009600580bf004a010c0934025801602fc012808d00a1009605f80408017002c012812280db01b40e18ec880db1b9c36e8f22809b0954219816e804b009c1138d2901da009c72d8e511b960cb4006827f234a089c49983bb052a032c5734019897e2eba005c14b004e089c20880a1003224943bc800b009a03b408d8d291266009424d8a3d09361964196800d004e372c7288e5b04fe009c11390290aa610443bc879b124a1c4c6e5803701660344372806c81a3339c0d38dba8167009c11390290aa610443bc879b124a1c4c6e586d900db05340364037835e00dc36b8cc9034e367a01bccd1034e3692012c32d044e009c694800d126640a46e58e511cb611dc24484df09ca277c304803703fa1b5401281ae80db009c72880b3052d013601382271a52049401382272052104400c87790f36249472d804d1dd209e413e848b211213b2026c027044e00644998227004e40a409284110ef2249424584ed0e361c74219832d001a154c3cd87131b96394472d83bb054900de01b8af48017009c113841100322494036800b1ca240a409281c702be0d1c1a48495048d002e01382271a5201340138227082200643bc879b124a052c08d80eb110e04b409987d7093643e432c85c70b42138400a80ed00da372c1968e51001a057c1a3839101e2079c013822708221de43cd8dcb1ca2002c07280b384ae0a0a036c02708220064492814b0b8e3944113806d01d604b408d8887026616843eb84af0936192c694821302bd01b60268027044e104400c89251ca240a409281c700da23e40af8889068e0d247d183e904f20e3a026c2271266009a00cc027044e0a8c14e80c3003207c43b5804d1266009c3cd80270822396c728832d047a372c006803102621fdc0af8415069a0e5c13d80b2809b07c43b580270f36006419682a3018619e404a829d0296372c11e8e51044e104402680d108f200a409987d702490346006849b06d61964014815f02621fdc1a68415072e02ce141828c809b009c3b5879b0cf2)) (q (ReplayFast.packedGroup 6 0x46a400685b5139224cc4a383b5234a275420d81770d161c4c4e987a50289048604e85b5126602748d4800d00fa07fc2da91a502422624849412195da2b9c1dd840b03b2197c146855908422b540eb8ab6823f33540d38da8823b04740d881a9191d047666281a71b350466070849a822b3d144c78f6a81a3034436c8036821f0554085cae7234e2bc42da84631556042c002867f1fba028409d836b015a01f47048acc82173fcc581410395ce07d4536406b84da19fc52f81f500d503fe7a684bf1e7d02b62da81ee80d72a940358aea804f009c4d7401984ee006405640b7816e069c0ca8ca0816f0b7c6bd408580a209fa036c58d0b1e41a42a340338066027405a8151016e0274356806c80670074042908721b21dcc13c809d006502a605480f30d9902a605b82fd02d602a433f8d0701e702dc18e90a700d903962b28162819703940dc40bf8b62049409380710c0a171c25481db238d0246372813c811326a40658a36810709e4214882f0bfd02068018491024d01be0068f9d109501b617b821d0049017e08b86e50385016631e86df0059015e0de82d70a5e14ac6fd40558ad602c2029c2b501fa22342898432807b03d42b8856f002649f42b8800f05ea02da009c013128d00ce208876b1dd100be0a8811d05fa06da013c72b0e4a2d62012c02f004a009a017c03d21c500b60858470804b00b401e8e33005e00cc01284931c6a00f471987530e9a38ec5248e3c806700b401e8e33036a38aa016c025092638d401e8e3300be00b46e48025090e38bc2498e35000600f4719806d0176003470984b300ce040c3a98e3f1c761d3471e837d210100b601284871c5e124c71a8043000600f471980650ea638fc71d876b20e238dc25986e103d9009601e8e330066123471a87531c761d3471e87591c5600b471685451b92014c6bf806d00de080c01287b080a706640c740339c5a00b4001803d1c6638bc24b805308da21447f580331c761d2422d8e3d1c7e0a4471b40339c5e00f424b8053005a000c0198e3908da214c4358e2d00aa38ac03680570dae38fc3b58e3680af000c0798183097a048445540558c3a00f471987511c7a38fc89387a500a900ce717803d092e014c716802d000638cc0b88e37006638ec3ab874908b638ac71e88431cae40fc709806708e500ce01e8033092d014e01e8e330c7e18f43218e3d1c72384c72b8e2b0eae38ec019ca3d1c7d00be0d58d7e805b14a401e8e330abe00b471a8e3f00ae1d343a987591c7a38ec715802f00da22147099139001a12cc0018009006638bc03381028067121c1699004805f00f40168e331c6a1d3471e855f0aae00cc0bc402d807a38cc2af85570a5200b4013848d001238bc001852d1b9205e404881bf00260214715810f011233f4007816e805b00f47198529010200bc0298dc90a5a38bc246802d194d014e323803d1c66014c65381bf1c5617943ab8e3b0f4a405a017c081007a38cc2af8e3d226214ac3a887491b9238bc7158e3b0376123432482cd1afe329c0018e13005e045402c80830f8e21ac0c186d3202d020601e8e330abe017683b800c804f009c6534057807a38cc2948e350e9a1d4c3ac8e3d1c7638ac4428c1a806700f47198e350a521d4c3ac8e3b1c5622140368c1a805b0174717802d090a38b2016c0531b92015c02e8e2f0c92064c01e8e33006600b40018e3b022a414c872402d8e0e43e430e90170b2e00b2029c08100ba38bc2428e2d0066000c0c9803d1c66014c08a80830f8a1f1c7f5886b21ca060c8b28e3a80a704bc02980591c260e240c8408180ba38bc2428e2d0066000c324807f032600f471981d5022a404c1668e3b1c26439402c905280bb01fc01e8e33010238b405f80ff0a5214b46e488d31c26306c129861f1c5644941be86d30e82017404940ff817e016c0c980030232234c70982530c8638ac23980ff10b235fc3e4802f022a020a08cc07f007a074c0e780ff817e0204716803d1c66292471d80270ea638d430f8e592249009e01380fe821741440c140ff810a045400140558e0e015205fc003017e009c08a8084817f02047168e3d007a38cc3a68e35000614ac44e87491c761874429886b1c7e11ac05f8b8d01ea152c02484690966068205fc5c5023d0206235807f007a115c24c4055813a1c7a01ec1571c6a197c08c8ca70216000c0ab8e35007a34fc07f805503d638bc2418e2d006602040c1886d0f9232b487e8dc88103055c60d403d807a02fc717403d82ae38d408c8c1b02e6042c5bc8633194e00f42b8800300b6040c2598471001a020442940bf8232055c60d8ca7021600f42b880031c6a120c6568e2d1b9200cc05f84b3205e42fc079412185a633f208cc1571c6a122c7178637007a15ac00484911c5a15c400182d319fa12f47e68843207e056c0b98118821700f42b585710006055c71a810b0922122c0048e2d1c5e091c169817319fa0a0425e8000821738ac0ab8e3504d6329a081c28103d902fe0cd800c807b00f4717848b194e000c0ab8e3517f6306c1358e2b020634fc07f80be82071f54106800302e60b1c14081510e021dc437e403d821638b4001815708d6126c0818009024233f401e82d30236072c0e38e2b0112003c85b911f213104860ab8e35097a04840b9815b85020002090c1571c6a3f34421903f0c6e) (q (ReplayFast.packedGroup 6 0x1bf40748173079a304208fc187024a01cc00c86d3000e051407980f5025a070c09e8fa51212066c08f8eb51be504f60928127079a0f2407484230dfe07241b4844102e648fc26c81a7049e365a096c125024e030407486ff0e06042e0b98fff125103061e68909017a3ad40cd8df4817b069c0d88daa80e7049c09280bd05a203a43818fff00e6065a05ec12701e602f4022810b02c102f60968187024e001c079813d009202f4060890919ae324408f84bb14e904f60968187027a06942fd413d824e049404b80710052042e078813d021504b607983cc803303cc00c815f01e206da00cc6d3000e03d400c8c8f0223367c0e18d9d091e3684131871900490066369800701e603d400c8703091e044409681c3035e069c06541af879a2424764412d834e032c1e689091d8d044607a8cc9198e12ec30880390cd1006607980e9030e0f3408e4007803205140798187022202dc1c98019024a061c08880b700e2001409380970016001c01480d7026e03f2088c0f30032049c0c381af024a002c0b68091022203c4076812c835f333c0cd81af03f237b20c3c0f303bd006607980f509161254248816d00160f3448486351e423c647898ecf1e56392c3738105030e357c08d801883fb197c06f41f9808a41fa0f9c0ed1a79077e0c08074805b019c016403d944e00f44e941c1838214e40f9410b8022007c00590d901ad040e085810282fb03cc0a2800d02be4784048816d21b21dbc0ef889f01ea043c0be8aea83ef12c4270800b10c107d60e085a10a7607ce09b902283df06a464941ed9b7206a478f41eb8db61b9c76d41e99db21b7c7a341e79c0206546dc41638122058a0f1c1a91b6d075e60d88ef122e32ca020c0411095075618282ef1385074e0ab80a1038a125c0b58d350a8d061e0c390bf0f85056e00582a6801f056c00740d381a6003a085c10b001d043e087800e815b02b4007413d827a003a051c0a3001d015602a800e825304a400740a7814e003a058c0b1001d014e029800e814b029400740bf817e003a0e7d057001d03f607e800e839b259c00740b38166003a0e5ce97001d072612c800e838f25b400741c58552003a0dfc243001d06f610d800e8193032400741bb9806003a0dccc5f001d06de8a3800e834325fc0074199924a003a0c8c88d001d063e45e800e830724cc00741819fe6003a0bfc937001d05e6899800e82ef3524007416fa34a003a0b6c8f1001d05ae837800e82c740a4007415da142003a0acd005001d055e2e2800e82a3176c00741458ad6003a089c5c7001d03ce2b8800e81e31e9400740ef8f36003a074c7ab001d03763d4800e819b1e8c00740b98bca003a05ac5e3001d02862ef800e813f1774007409d8b6a003a048c5b3001d02262d8800e80eb01d45134081844202443788f7080eb003c040800d019a032c0508127018e049406d80750b8e41dc07680eb111a027c5118a1701121814351849b185602d423284cd0a260a82040c00f001a020424490768103032c0508127024a01d407680890cbe3b9a03ac00f001a16c403a80c5024e400c040907680eb003c00680a1024e056c065800d0142049c063812501b603b45118a17011201d451486a9016901d6007800d013a028409280b909361394065812701da022489980750c0a076c02880c10b6212cc07a80dd0ed6498c0d082d910d2197c7f58ed9046a368205cc00f0196003404e80a1024e031c09280db0b62133c26480510d46139407680eb1446285c044860503b602d406e890f0d86144c22a40b59452170c1ec8a14815341dc00740a1801a0174248848b001e16c4801811b1179020600785b1090e22f408d8080813b003c00685b12052027404fc12501da003c00685b12266123c24490c5111a1e6c322405d80ba003a04ec00f001a171c24a8f4a81131b4c00680c70111024e007800d0486029c92c408b8046126a026c00f008a04bc81189330b6a0362021c1810b4100d6855800e802700d4009401d8fea1182009c013003900d60da801324e900ce123902b196d00be58786bb17c5003e00782e08047010c0ab400f805e003c3698e230125003e017800f004600cc01a81588067003c019831d03d20d5c04f4023804600ba007c00f019600ba019c09d016900be07a80b8801f07cc0b6800f20d500760a28c9e8037067466b4013836637da007c5bb080a003c07a8441084642ac08980f0801f03d400780f3003a25f2007c7a90f4e0544009876b013a01343d480f50066003a009c7a901ea003c20285bb0ef600cc3d387a9005e19e407a800f02a21e742dd84051fba2c9483e84a9099e01d4034849b0cb219145fa8b8d0026006c10290868067001404e801d1931003e07a87a90f4e003c019879d02a20ac4045877300363e740b584f90d520bc4775809d21164772045c7a90f4e003c0a8809d009b02a405a400f8f5202743ce87a70b7603d40ec80a10026003c02680350115013634d80ef0a1e0132045c4050bee227c04580e9084a426a01ac423006a4a1a050c6790f521e9c0a8879d01e63e7400d8fdd12fa05ac0508791210d03ce7ee87a90f4e054404e80f30169056e2d884a90b8e0a4c22641578092049a0a6c0410019034e3d480d2828b067466c413d8f4a053434a90a10e06123c6b140b9813a02e493e413b922e4412090c121013a) (ReplayFast.packedGroup 6 0xae1aa82370229009e25e8040803b007418e83cc801302e40618495028a00bc0158eef1ee200246b38eb5030e408c6e081a91e4e017c1288eb6801300bc06180db02460134248802b1e7e370406d84951ee23bbc0138145030e06a4793802d108622a47bd844504ba0022016c0610c6e1eba015c48b00e6021c015802f004e12440a28495011a030c0e481870246408c9688eb500b60d740168f491a5a370c25e81a903c22a3c798851d00be3e2c22283a2805b030c0918eb5026a03d431b804b00b23b746d886e703523c5402f802d1d55017e09b80c30272062a02cc0f503f9012e06181231d6a342467b81a91a2a09746808029004100be0138491092a03d4000806500be046c0e4818725a200bc02d804b1a1201640ca819d1a6601a40358d14809701ec0e492d100b6020476e8195033a01a478a804b04ba3972040c63700ca03d425e82be80f70724968805b00ca03d477f8059032a06747c48dc31e6201ae0b9804b0745016e07a870301022bd403584bd00b63d22035cd1b097634c2034cdb11b860cfc67b402f830e3bbc7b8802f032a370412e80030686001c025c6270095017e245812c805f06747934027891612440a28495010e030c7ac8c631dc63cdc7ad833f0dce347c0c382511d62009c0008195033a36d478d8e571ebe017c380802f11aa43bc1b982c903ca034202fc09d1606470c3928b0a804f122c24a8f5b1dc6124479b8f59067e347c1288eb1030e1b9c0a280c3009a070481188d31b6a3d7c0d48f1b027203ec017802680b709bc57a80ff01be13047bb40019c0a02e4079806b1bf2016c24a848b1c1637f402f8001097a33ec6f8810505a634ea02dc05b091201a4705405f8dce37c202dc06b1be2126c6518dfd00b637e402f811700b2383c0b88e1080d712442478e0b194605e443382631bb901a665182691be1018e022817501062c9a029c27f001601aa024c14f019d01066958cf90a623472019c3cd006500f60f581e880530dd40c5400f8226003c014808909060282014c00f02260224014848b014100a6020807b023e128407985170cf2025400784770052469c0c38c1b017e03f448b813b022206540cd8c8c8053003c02084a101e611e403d811f1872145c33c8095011205e42548113183600a407e803d01d21a6410a83cb079a275c813870d063210a40758c5880830224007811309120282007c191023a003c28b81710279003e054849102f2003c070812703221bcc247807b095204344e980290d5e029a014c2b31836245c37381fa801f05e40c880a9091e1244014807b09520224259910d008203d40078339017e029c07e80630566031460d9109057e245c31f82e48083063c0548133032205e401480fd01520224886804908ca02cc8848b8d031e014c04b811d092201ec25480690e32029c14c903101920cf421b804080d3031460d81d70a62041c09d40298226022401480f3014100a60c781db03ba025433c851701124434024802900d201c40d19033019602240ec80950cf2443425481db03ba145c02480290156010209ec18f0112400c169849a826703cc03d8089221a145c169848f196d00f660d89d317b200f205ac1db005618140e8407b8112044c05081330906044c04480b501ba04cc32b851705860224089813300f604f480180a101e6145c33c809501fa0f341d085130c0a010209ec13d02661224054413d827a04c4099848b015104f6099874b023d04c60988c83004a097c1308ccc826304c4654802504d23922099c18f02e60642098c13119b60974662413184b63fc2096c1c9039d047e28b810902b1047607980a8821f043c4a341118266498c82d804502b1042e2b28af881d714e40c440ab81d6073a00bc0f3028a0124055862908ca005c00a8124802f062c064829f01ae005c80540ab872602fc2344079824e064c1c9807924b6031c11540798326062c1c9848300f214fc10880ad003e145c06b882f08120a64055823b06ea32da07cc145000e0e4c14d822e81a344540af401d8c32007410f40c584920312060c0c10005031665d8caa8183086466482631dcd02760b48b0280e7072408d81ce800f03cc0038019092a01cc0b683cd121204c437186e51e3d01ce00c849500e603c4381407381e605140b6803795d608b4581401981e600640038145024e0494039803702be079470d80c502fa386c04e80f901a201d40b6877301820f3448485f90dc2405c76640d18dca496201bc07301e6006403a800701ea00dc002813f022201d409f826504b605b400583cd0202360201bc073024a03cc00c8075000e051401b80c1079a047201bc073024e049404b80f3003201d4003814502ee034437286e1023e00dc1c98165091e07cc28b8e4301ad0346092812701e6006403a800701a213940b9810b09361c64494407381e6006403a800700e604b409e8177024a049c0b08cc901a2042c0cb4161824a1b9401b816119a603340f9413d879a242409e86e5198904b6002812c80e7049409380f30032001c0af804503ca076404e8e1b018a01cc0bec17d033101ce0d786e50dae334c0398cd0835f332436c8ceb00e6339a0cbc6e30dca33920b0cc8f19923334370813e823b1b9408e413d83de335a096c16d04fd047e0cd81a71ae901ce0a884e100850066079801900e6049408f848f0e06)))) (q (q (ReplayFast.packedGroup 6 0x30c007800d06d600043b58007015a0054258886109c2021200ac36b015a030c007800d022613ac08d826d04f600aa000c113037a00040a080068003044c06e81bd09221254245808d00160244007836b0bee280c3b890d1015e1a8416e80150002054c5f7400186d602b40078001018600340898353211a498c27185a103ee09fc081826d04f6009c01e4015815e0234061800f001a0dac0d283cd006e00cc01f823f21be0b3c1648173048222841bf81cf1f36026c4aa4009811e1682001c01b093e126430f8003004605aa001c0030306030c1c98922800704940a58071016a03f2000c017002a067c0048001092e005400b8ee51ec206740ca8f1d003236da000c009038a00540b38595003a019400b8001003e338c7728493033a065479c8f1d1b6e0dbc001802100ae395c1228eb28043000c061810f08de21447f587f10f8612cc0af831d043e0a142718286803f00540cf8016802b00240e28017000200b400a8c9d0b2a37fc0c081ab1af200841b78003003e379472b8057021500860168015002e00246ff81ab1af237a424b8e01003340c41074015801202ec00a8ee51d6640b400a800901860004671808d030200bc811812f1b6e007405d8eb300ce190c23888511fd63b9400c84930052008408d91e71e7211140128ebd06663d94197823480433b94091802123cd005600b81ab002900be0e280b90186060c26d806d079603345f581d2802b00040178125024e0054649402f818600bc097804d217600c2017c181001202ec6cf8d99048a09440018db90c4211148928dbd0e9236fa016c009002e0004017803919ae3c7401690848073002400b80010072338c01681e2807306d400b402f9bea06d46ff402d811a021c061908d02ae073406c4025940a1f3c24c401f803a124c00b801f0aca242c1228ed6803f007c00e80170aca019c321847310a23fac2498025035a3cf2012c0670c8611cc4288feb09264494305824500763b5a00fc55f002d006e0e284da802f0024061805c8013061c00e8001002e002464e801b003e335c0a2802d01860654649802500b100b600e8001002e002464e801b003e335c0a280190186054404f8127032a324c0228025000e057c02184cb0232186c70d866f0dee1a82012c195192605541a181030a6233a41bd892880370e5c00d8186803f061c66b8c9d018604940ca8c9307920d0c0608b331251002600b801f004a00240a88187092a021c0a2802d015a00e40c380c3030203341e5802e80731d040208f251dda380c7b7819504ba00e46df402d892a030c00383c90059010606180ad0372012201cc343000500961dd8186803f061c1dd80170012061c0008019003e009424a8087007202b4078827b03cd00e624a80c3000e0f34016d02b1f8d007e0128009011a054404f8187092a021c061800b01e200b4056840d18aa498c00f85a1005e080c1a181410a9a19bc72b837301c60c64163823905862182017c27b1e3d00b606183cd02023f1a012c00902a206e200bc017000200940018fc7092a322a012c017028a000400c80c3004a00b40468187204623e409a822503da099c1288ea303160e0c0ad80f8805b112c66b4025828a030c24a8c7907261ca200bc145000200640618017092a0b340148929024e008602d8ffe802f005c0a280c303160de42a64017830e1fec0a280010032030c0148017024e048c1ae8009010e02340a8809f031a00840fa800709c2014437e823304fd005e061814500521fec09590ff002d00660ee81db00622e4200bc109000e011c4ae833d0132003c06b400180fe009401780010032049c0168039002e126a01cc07f024a01c409380c3059a00e402382091ffe03dc4ae84370ccd00e603f8928805b00bc01280391bd2069c6bc802d06de4962016c0391bd209a47004019805e00e400c81b31bfd0066012807f093e126403f80bb0c3e24a4027800f08d1000600c8025007201040008155005a030c1e583cd00fe0dd475b8929049e30ac02dc95d16f501660db815e800300e40128019059a0002020c07f024d00b66f4824f1bc9006677782691ee1005e0708019028a005c3168078804b030c0208075001a009402c802d1e4d0166020807f00b10096020807f004a01660c3849e804b01040c3805900fe126463c826504be01dc61587dd0049016601c8de904ca37d2020c1b10081012e00591e30281010601c8df500fe04940938015017900e60cd802f830e02e40618075001a01fc24f802d8dea064200ec01d19be3b7c0618125024e00b40c3800d018e024a016c19b034e37ec00a8db2803b3b7c00e84951ea200b478b825104ba3ab40018e57088a3d5c3a38f54805b00740c38145035206746d988f91bf5007600e8f511e9e00b43a68f56805b00747a88f4f010e00b47aa802f134e11142a6402f8eb23c5a016c01d1ea21d4c7a7401d9e9e002406184931e6a00bc0258db3003a3ab4020802d000621243108ebd068a3fbc18e8f55029237ec3a48f57224a0df407483ca803b3d3c2498f35009636cc28c8039005e023404380091dbe3174061901b0c961ed4168828b00063d4c144801c809700bc7a7808706de000c0208e5720363d5c16882030e923d52020cedf048a3ab2017cf170012030c07883bb00e900b676f8245049a000c78b8ebd06de0d146d991191ea9) (ReplayFast.packedGroup 3 0x754002923b1da9000e0c080010012003c00689d30862000c4ea80070d16273a003c001000a003c006843102420f343e68007028a004a004c001001e10c40a6400792b6000406980a2800700044e4841b13a90006089815d000605bc0004003828a072c23a81bb025202c40e281bf0006136c05280ed011a0614839400183e2003c08980c301ba06f400580010012001c1e68101028e04c2004c12501ce049c00580c3001e00341b580ad0012138c06b839300a602da004c00f0186044c093800b06d602b4271800d024a039c06b839320660044048876b0012137c025861b0115000608980dd037a124424a848b0016)) (q (ReplayFast.packedGroup 2 0x39456a800f082607640c98fdd000a00040068ab702f60154087401583260022000c00100c5004e000812080230004037400381aa000a006c0011931002e00089868013419c001400783fe000e08981b900022724001811301e606f2001c1810002000c004800f001a0ee44e98431038e05fc077842b085a) (q (ReplayFast.packedGroup 1 0x2c0088a1d145228541db800280030004002c09101ba00d2000c00f0002004c00a4001832600240038091000203bc01a400180fa2b1c38b814315da) (ReplayFast.packedGroup 0 0x16f000200140b181a101e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33232 : (runProg 6 (evenMask 217) (s33232,get4 s33232 0) p33232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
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
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h79 h80 h84 h88 h100 h103 h104 h106 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33232 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3527,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z795 16),(R Z4883 u106 106),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1527 93),Z6366,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),(R Z7371 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u20 Z158 20),Z3722,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u93 Z1083 93),Z5132,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1809 103),Z6682,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2753,Z7550,Z2753,Z2753⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4054 u15 15) u79 79),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u20 Z1219 20),(R (R Z5298 u15 15) u79 79),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R (R Z2053 u36 36) u39 39),(R Z6958 u64 64),(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7678 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z548,Z4534,Z548,Z548⟩,⟨Z1401,Z5974,Z1401,Z1401⟩,⟨(R u45 Z2304 45),Z7204,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3233 u64 64),(R Z7832 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R (R (R Z4930 u15 15) u79 79) u106 106),Z926,Z926⟩,⟨(R u29 Z1568 29),Z6434,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),Z7496,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3810,Z247,Z247⟩,⟨Z1139,(R (R Z5209 u15 15) u79 79),Z1139,Z1139⟩,⟨(R (R u100 Z1870 100) u104 104),Z6774,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2783,(R (R Z7577 u64 64) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4170,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1310,Z5475,Z1310,Z1310⟩,⟨Z2158,(R Z7009 u104 104),Z2158,Z2158⟩,⟨Z2999,(R Z7707 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z573,Z4737,Z573,Z573⟩,⟨(R u20 Z1418 20),(R Z6026 u64 64),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7232 u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z986 u84 84),Z4996,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6518,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),Z7512,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z286,Z3854,Z286,Z286⟩,⟨Z1169,(R (R Z5231 u15 15) u79 79),Z1169,Z1169⟩,⟨Z1943,Z6812,Z1943,Z1943⟩,⟨(R u103 Z2823 103),(R Z7622 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z472,(R (R Z4219 u15 15) u79 79),Z472,Z472⟩,⟨Z1346,Z5603,Z1346,Z1346⟩,⟨Z2225,Z7084,Z2225,Z2225⟩,⟨(R Z3048 u124 124),Z7749,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z600,(R (R Z4769 u15 15) u79 79),Z600,Z600⟩,⟨Z1445,(R Z6097 u64 64),Z1445,Z1445⟩,⟨(R u45 Z2385 45),(R (R Z7271 u64 64) u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1004 20),(R (R Z5059 u15 15) u79 79),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1736 u36 36),Z6578,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2660 100),Z7532,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R Z323 u39 39),Z3885,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1203,(R (R Z5257 u15 15) u79 79),Z1203,Z1203⟩,⟨(R u103 Z2019 103),Z6850,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2852,(R Z7658 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4252 u15 15) u79 79),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1375,(R Z5734 u106 106),Z1375,Z1375⟩,⟨(R u60 Z2254 60),Z7124,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7797 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 Z682 16),Z4808,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1485 93),Z6210,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2484 u80 80),Z7321,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3533,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 (R Z799 u15 15) 16),Z4897,(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨(R u93 Z1531 93),Z6382,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),(R Z7382 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3735,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1108,Z5143,Z1108,Z1108⟩,⟨(R u100 Z1852 100),(R Z6723 u104 104),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2764,Z7554,Z2764,Z2764⟩⟩,⟨⟨Z365,Z4074,Z365,Z365⟩,⟨(R u29 Z1255 29),(R (R Z5306 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,(R (R Z6981 u64 64) u88 88),Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R Z7683 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z560 u79 79),Z4550,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1406,Z5989,Z1406,Z1406⟩,⟨(R u45 Z2308 45),Z7209,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3242,(R Z7839 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z931 u84 84),(R (R Z4936 u15 15) u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1590 93),(R Z6458 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R Z7500 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,Z3821,Z263,Z263⟩,⟨(R Z1144 u88 88),(R (R (R Z5215 u15 15) u79 79) u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6795,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2796,(R Z7587 u64 64),Z2796,Z2796⟩⟩,⟨⟨Z406,(R (R Z4196 u15 15) u79 79),Z406,Z406⟩,⟨Z1328,(R Z5489 u106 106),Z1328,Z1328⟩,⟨Z2189,Z7022,Z2189,Z2189⟩,⟨(R u60 Z3007 60),(R Z7717 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4745,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u60 Z1423 60),Z6046,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2333 45),Z7238,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z992 20),Z5006,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6538 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),Z7516,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,Z3861,Z290,Z290⟩,⟨Z1187,(R (R Z5238 u15 15) u79 79),Z1187,Z1187⟩,⟨Z1957,(R (R Z6821 u88 88) u104 104),Z1957,Z1957⟩,⟨(R u103 Z2830 103),(R (R Z7635 u88 88) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z483,(R (R (R Z4228 u15 15) u79 79) u106 106),Z483,Z483⟩,⟨Z1353,Z5657,Z1353,Z1353⟩,⟨Z2237,Z7089,Z2237,Z2237⟩,⟨(R u60 Z3055 60),(R Z7758 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z607,(R (R Z4773 u15 15) u79 79),Z607,Z607⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6122 u88 88),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2411 109),(R Z7308 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1008 20),(R (R Z5064 u15 15) u79 79),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1763 u106 106),(R Z6614 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2682 49),(R Z7538 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z332,(R (R Z3982 u15 15) u79 79),Z332,Z332⟩,⟨(R u20 Z1207 20),(R (R Z5263 u15 15) u79 79),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6861 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2862 u64 64),(R (R Z7662 u88 88) u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z522,Z4327,Z522,Z522⟩,⟨Z1384,Z5743,Z1384,Z1384⟩,⟨(R Z2264 u36 36),Z7152,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7802 u64 64) u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z718 u80 80),Z4833,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1490 93),Z6238,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2490 49),(R (R Z7335 u88 88) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4915,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6402 u88 88),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2528 49),(R Z7394 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3759,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1117,Z5160,Z1117,Z1117⟩,⟨(R u100 Z1859 100),Z6753,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2772,(R Z7560 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z369,(R (R Z4121 u15 15) u79 79),Z369,Z369⟩,⟨(R u93 Z1286 93),Z5425,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6987,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2942 u125 125),(R Z7689 u104 104),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z564 u79 79),Z4603,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1410,(R Z5998 u104 104),Z1410,Z1410⟩,⟨(R u109 Z2315 109),Z7213,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3259 u125 125),Z7846,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,Z4960,Z936,Z936⟩,⟨Z1606,(R Z6474 u88 88),Z1606,Z1606⟩,⟨Z2575,(R (R Z7504 u88 88) u104 104),Z2575,Z2575⟩⟩,⟨⟨Z275,Z3827,Z275,Z275⟩,⟨Z1148,(R (R Z5221 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6800,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2815,(R Z7604 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4202 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1333,Z5527,Z1333,Z1333⟩,⟨Z2209,(R Z7030 u64 64),Z2209,Z2209⟩,⟨Z3038,(R Z7722 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u16 Z582 16),Z4754,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6062,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2357 109),(R Z7256 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3319⟩⟩,⟨⟨⟨Z87,Z3644,Z87,Z87⟩,⟨(R u20 Z996 20),Z5025,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6550,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2614 113),Z7520,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z295,Z3866,Z295,Z295⟩,⟨Z1193,(R (R Z5243 u15 15) u79 79),Z1193,Z1193⟩,⟨(R Z1971 u104 104),(R Z6825 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2835,(R Z7639 u88 88),Z2835,Z2835⟩⟩,⟨⟨Z491,(R (R Z4234 u15 15) u79 79),Z491,Z491⟩,⟨Z1357,(R Z5688 u106 106),Z1357,Z1357⟩,⟨Z2241,Z7093,Z2241,Z2241⟩,⟨(R u60 Z3062 60),(R Z7770 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4779 u15 15) u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1469 29),Z6150,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2435,(R Z7312 u104 104),Z2435,Z2435⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1014 20),(R (R Z5069 u15 15) u79 79),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6630,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u113 Z2714 113),(R Z7542 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3991,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1211,(R (R Z5279 u15 15) u79 79),Z1211,Z1211⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6873 u64 64),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2867,(R Z7667 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R Z534 u15 15),Z4378,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1390,(R Z5846 u106 106),Z1390,Z1390⟩,⟨(R u100 Z2286 100),Z7165,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u126 Z3199 126),(R (R Z7807 u64 64) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z722,Z4854,Z722,Z722⟩,⟨(R u93 Z1496 93),(R Z6262 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4924 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R Z6418 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2532 49),Z7492,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1127,Z5179,Z1127,Z1127⟩,⟨(R (R u100 Z1866 100) u104 104),Z6768,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2776,(R (R Z7570 u88 88) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u16 Z373 16),Z4134,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u93 Z1299 93),Z5438,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,Z6995,Z2151,Z2151⟩,⟨(R Z2971 u62 62),Z7700,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z569,Z4707,Z569,Z569⟩,⟨Z1414,Z6010,Z1414,Z1414⟩,⟨(R u109 Z2321 109),(R Z7219 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,Z4979,Z980,Z980⟩,⟨Z1645,Z6494,Z1645,Z1645⟩,⟨(R u49 Z2579 49),(R Z7508 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z282,Z3831,Z282,Z282⟩,⟨Z1160,(R (R Z5226 u15 15) u79 79),Z1160,Z1160⟩,⟨Z1928,Z6807,Z1928,Z1928⟩,⟨(R u103 Z2819 103),Z7612,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z455,(R (R Z4209 u15 15) u79 79),Z455,Z455⟩,⟨Z1342,Z5577,Z1342,Z1342⟩,⟨Z2219,Z7054,Z2219,Z2219⟩,⟨Z3044,(R Z7741 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z593,(R Z4761 u106 106),Z593,Z593⟩,⟨(R u60 Z1432 60),Z6078,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2364 109),(R Z7266 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1000 20),Z5042,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1730,(R Z6565 u64 64),Z1730,Z1730⟩,⟨Z2628,Z7524,Z2628,Z2628⟩⟩,⟨⟨Z299,Z3881,Z299,Z299⟩,⟨(R Z1198 u88 88),(R (R (R Z5251 u15 15) u79 79) u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1975,Z6832,Z1975,Z1975⟩,⟨Z2844,(R Z7646 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z502,(R (R Z4239 u15 15) u79 79),Z502,Z502⟩,⟨Z1368,Z5704,Z1368,Z1368⟩,⟨Z2246,(R (R Z7117 u64 64) u88 88),Z2246,Z2246⟩,⟨(R u60 Z3072 60),(R (R Z7775 u64 64) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4802,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1475 29),(R Z6186 u88 88),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2456 u64 64),Z7317,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3715,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),Z5097,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R u100 Z1798 100) 103),Z6654,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨Z2734,Z7546,Z2734,Z2734⟩⟩,⟨⟨Z356,Z4016,Z356,Z356⟩,⟨Z1215,(R (R (R Z5292 u15 15) u79 79) u106 106),Z1215,Z1215⟩,⟨Z2046,Z6926,Z2046,Z2046⟩,⟨(R Z2887 u104 104),(R Z7674 u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z541,Z4470,Z541,Z541⟩,⟨Z1394,Z5954,Z1394,Z1394⟩,⟨(R u45 Z2299 45),(R Z7180 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7813 u104 104),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨(R u16 Z791 16),Z4870,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1503 29),Z6350,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2512 113),(R Z7361 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z796 16),(R Z4885 u106 106),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1528 93),(R Z6370 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),(R Z7375 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3726,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1091,Z5133,Z1091,Z1091⟩,⟨(R u100 Z1846 100),Z6694,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2757,(R Z7551 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u16 Z362 16),(R (R Z4055 u15 15) u79 79),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u20 Z1220 20),(R (R Z5299 u15 15) u79 79),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R Z2054 u39 39),(R Z6971 u88 88),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7680 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z554,Z4536,Z554,Z554⟩,⟨Z1403,Z5978,Z1403,Z1403⟩,⟨(R u45 Z2305 45),Z7205,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3234 u64 64),Z7833,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z927,(R (R Z4931 u15 15) u79 79),Z927,Z927⟩,⟨(R u93 Z1580 93),Z6438,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),Z7497,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z256,Z3816,Z256,Z256⟩,⟨Z1140,(R (R Z5210 u15 15) u79 79),Z1140,Z1140⟩,⟨Z1871,(R Z6778 u64 64),Z1871,Z1871⟩,⟨Z2787,(R Z7580 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4174,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1315,Z5476,Z1315,Z1315⟩,⟨Z2159,(R Z7010 u104 104),Z2159,Z2159⟩,⟨(R u60 Z3003 60),(R Z7708 u104 104),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z574,Z4738,Z574,Z574⟩,⟨(R u60 Z1420 60),Z6030,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2329,(R Z7233 u88 88),Z2329,Z2329⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z988,Z4997,Z988,Z988⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6530 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),Z7513,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z287,Z3858,Z287,Z287⟩,⟨Z1170,(R (R Z5234 u15 15) u79 79),Z1170,Z1170⟩,⟨Z1946,(R Z6817 u64 64),Z1946,Z1946⟩,⟨(R u103 Z2827 103),Z7625,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z475,(R (R Z4220 u15 15) u79 79),Z475,Z475⟩,⟨Z1347,(R Z5618 u106 106),Z1347,Z1347⟩,⟨Z2231,Z7086,Z2231,Z2231⟩,⟨(R Z3049 u124 124),(R Z7753 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z601,(R (R Z4770 u15 15) u79 79),Z601,Z601⟩,⟨Z1451,(R Z6098 u64 64),Z1451,Z1451⟩,⟨(R u45 Z2394 45),(R Z7282 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1005 20),(R (R Z5060 u15 15) u79 79),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1737,(R Z6598 u64 64),Z1737,Z1737⟩,⟨(R u100 Z2666 100),Z7533,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3886,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1204,(R (R Z5259 u15 15) u79 79),Z1204,Z1204⟩,⟨(R u103 Z2021 103),(R Z6856 u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2853,(R (R Z7659 u64 64) u88 88),Z2853,Z2853⟩⟩,⟨⟨(R Z510 u106 106),Z4314,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1380,Z5738,Z1380,Z1380⟩,⟨Z2255,Z7125,Z2255,Z2255⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7798 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z696,Z4814,Z696,Z696⟩,⟨(R u93 Z1486 93),Z6214,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7323,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3534,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 (R Z802 u15 15) 16),(R (R Z4904 u15 15) u79 79),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u93 Z1532 93),Z6386,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2522,(R Z7387 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z178,Z3737,Z178,Z178⟩,⟨Z1111,Z5144,Z1111,Z1111⟩,⟨(R u100 Z1853 100),Z6741,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z2768 126),Z7555,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z366,Z4078,Z366,Z366⟩,⟨(R u29 Z1266 29),(R (R Z5309 u15 15) u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2084 45),Z6982,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z561 u79 79),Z4551,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1407,Z5990,Z1407,Z1407⟩,⟨(R u45 Z2312 45),Z7210,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3244,(R Z7841 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z35,Z35⟩,⟨(R Z932 u84 84),Z4952,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1592 93),(R (R Z6462 u88 88) u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),(R Z7501 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z267,Z3823,Z267,Z267⟩,⟨(R Z1145 u88 88),(R (R Z5216 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),Z6797,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2802,(R Z7596 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4198 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,Z5499,Z1329,Z1329⟩,⟨Z2197,Z7025,Z2197,Z2197⟩,⟨(R u60 Z3009 60),Z7718,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z578 16),Z4747,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u20 Z1424 20),Z6050,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2334 45),(R Z7240 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z993 20),Z5007,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6541,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),Z7517,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z291,Z3862,Z291,Z291⟩,⟨Z1190,(R (R (R Z5240 u15 15) u79 79) u106 106),Z1190,Z1190⟩,⟨Z1960,(R Z6822 u88 88),Z1960,Z1960⟩,⟨Z2831,(R Z7636 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z485,(R (R Z4230 u15 15) u79 79),Z485,Z485⟩,⟨Z1354,Z5658,Z1354,Z1354⟩,⟨Z2238,Z7090,Z2238,Z2238⟩,⟨(R u60 Z3056 60),Z7761,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z611,(R (R Z4775 u15 15) u79 79),Z611,Z611⟩,⟨(R (R Z1464 u84 84) u124 124),Z6126,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7309,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1009 20),(R (R (R Z5066 u15 15) u79 79) u106 106),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1765,(R Z6618 u104 104),Z1765,Z1765⟩,⟨Z2705,(R Z7539 u104 104),Z2705,Z2705⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z3983 u15 15) u79 79),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u20 Z1208 20),(R (R Z5264 u15 15) u79 79),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6862 u64 64) u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2864 u64 64),(R (R Z7663 u88 88) u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z528,Z4334,Z528,Z528⟩,⟨Z1385,Z5746,Z1385,Z1385⟩,⟨(R u100 Z2273 100),Z7155,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3195 126),(R Z7803 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z719 u80 80),Z4838,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1491 93),Z6242,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2505 49),(R Z7337 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4917,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6406,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u49 Z2529 49),(R Z7489 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3760,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1118,(R Z5173 u106 106),Z1118,Z1118⟩,⟨(R u100 Z1860 100),(R Z6756 u104 104),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2773,Z7564,Z2773,Z2773⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4122 u15 15) u79 79),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u93 Z1287 93),Z5426,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z6988,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,Z7692,Z2946,Z2946⟩⟩,⟨⟨Z565,(R Z4650 u106 106),Z565,Z565⟩,⟨Z1411,Z6001,Z1411,Z1411⟩,⟨(R u109 Z2317 109),(R Z7214 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3260 u125 125),(R Z7848 u64 64),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z941 20),Z4961,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u16 Z1623 16),(R Z6482 u88 88),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2576 49),(R Z7505 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z276,Z3828,Z276,Z276⟩,⟨Z1154,(R (R Z5222 u15 15) u79 79),Z1154,Z1154⟩,⟨Z1924,Z6804,Z1924,Z1924⟩,⟨(R u103 Z2816 103),(R Z7605 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4206 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1335,(R Z5552 u106 106),Z1335,Z1335⟩,⟨Z2210,(R Z7033 u64 64),Z2210,Z2210⟩,⟨Z3041,Z7725,Z3041,Z3041⟩⟩,⟨⟨(R u16 Z583 16),Z4756,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u60 Z1429 60),Z6066,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7257 u104 104),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3320⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨(R u20 Z997 20),(R Z5036 u106 106),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6554,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2615 113),(R Z7521 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z296,Z3868,Z296,Z296⟩,⟨(R Z1195 u88 88),(R (R Z5246 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1972 u104 104),(R (R Z6828 u64 64) u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2840,(R Z7641 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z496,(R (R Z4235 u15 15) u79 79),Z496,Z496⟩,⟨Z1358,Z5693,Z1358,Z1358⟩,⟨Z2242,(R Z7094 u64 64),Z2242,Z2242⟩,⟨(R u60 Z3066 60),(R Z7771 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4780 u15 15) u79 79),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1470 29),Z6170,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u16 Z2442 16),Z7313,(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1042,(R (R Z5072 u15 15) u79 79),Z1042,Z1042⟩,⟨(R Z1789 u36 36),Z6646,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2719 113),(R Z7543 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3998,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u20 Z1212 20),(R (R Z5280 u15 15) u79 79),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2029 103),Z6876,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2868,(R Z7671 u88 88),Z2868,Z2868⟩⟩,⟨⟨Z536,Z4406,Z536,Z536⟩,⟨Z1391,Z5856,Z1391,Z1391⟩,⟨(R (R Z2291 u106 106) u124 124),Z7174,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z7808 u104 104),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨(R u16 Z788 16),Z4855,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6266,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2509 113),Z7343,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,(R (R Z4925 u15 15) u79 79),Z883,Z883⟩,⟨(R u29 Z1557 29),Z6422,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2549 113),(R Z7493 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1128,Z5182,Z1128,Z1128⟩,⟨(R (R u100 Z1867 100) u104 104),Z6770,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u126 Z2777 126),(R Z7571 u88 88),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z380,Z4146,Z380,Z380⟩,⟨Z1304,Z5449,Z1304,Z1304⟩,⟨Z2152,(R Z7000 u64 64),Z2152,Z2152⟩,⟨(R u126 Z2979 126),(R Z7704 u64 64),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u16 Z570 16),Z4733,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u20 Z1415 20),Z6014,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2322 109),(R Z7227 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z983 u84 84),Z4980,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6502 u104 104),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),(R Z7509 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z283,Z3832,Z283,Z283⟩,⟨Z1161,(R (R (R Z5228 u15 15) u79 79) u106 106),Z1161,Z1161⟩,⟨Z1936,Z6809,Z1936,Z1936⟩,⟨Z2820,(R Z7617 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z459,(R (R Z4210 u15 15) u79 79),Z459,Z459⟩,⟨Z1343,Z5580,Z1343,Z1343⟩,⟨Z2222,(R Z7067 u64 64),Z2222,Z2222⟩,⟨Z3045,(R Z7742 u104 104),Z3045,Z3045⟩⟩,⟨⟨Z594,Z4763,Z594,Z594⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6082,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7268 u104 104),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3671,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1001 20),Z5043,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1733 u36 36),(R Z6566 u64 64),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u60 Z2633 60),Z7525,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨(R Z1199 u88 88),(R (R Z5252 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1976 u104 104),Z6833,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2846,(R Z7648 u88 88),Z2846,Z2846⟩⟩,⟨⟨Z506,(R (R Z4240 u15 15) u79 79),Z506,Z506⟩,⟨Z1369,(R Z5718 u106 106),Z1369,Z1369⟩,⟨(R u60 Z2248 60),Z7121,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7786 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4804,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),Z6190,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2467,Z7318,Z2467,Z2467⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),Z5104,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1799 100),Z6658,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2737,Z7547,Z2737,Z2737⟩⟩,⟨⟨(R u16 Z358 16),Z4030,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1216,(R (R (R Z5293 u15 15) u79 79) u106 106),Z1216,Z1216⟩,⟨Z2050,(R Z6931 u64 64),Z2050,Z2050⟩,⟨(R Z2888 u88 88),(R Z7675 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z542,(R Z4526 u106 106),Z542,Z542⟩,⟨Z1395,Z5958,Z1395,Z1395⟩,⟨(R u45 Z2301 45),Z7183,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7816 u64 64) u104 104),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R u16 Z792 16),Z4871,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1505 29),(R Z6354 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),(R Z7362 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3530,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z797 16),Z4889,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1529 93),Z6374,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2518 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z172,Z3729,Z172,Z172⟩,⟨Z1095,Z5137,Z1095,Z1095⟩,⟨(R u100 Z1847 100),(R Z6709 u64 64),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u126 Z2762 126),Z7552,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z363,(R (R Z4056 u15 15) u79 79),Z363,Z363⟩,⟨Z1221,(R (R Z5302 u15 15) u79 79),Z1221,Z1221⟩,⟨(R (R Z2055 u36 36) u39 39),(R (R Z6974 u88 88) u104 104),(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨Z2916,(R (R Z7681 u64 64) u88 88),Z2916,Z2916⟩⟩,⟨⟨Z558,Z4538,Z558,Z558⟩,⟨Z1404,(R Z5982 u88 88),Z1404,Z1404⟩,⟨(R u45 Z2306 45),Z7206,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3235 u64 64),Z7835,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,(R (R Z4932 u15 15) u79 79),Z928,Z928⟩,⟨(R u93 Z1581 93),(R Z6450 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),Z7498,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z261,Z3817,Z261,Z261⟩,⟨(R Z1142 u88 88),(R (R Z5211 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1879 45),Z6793,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2791,Z7582,Z2791,Z2791⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4186,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1316,Z5477,Z1316,Z1316⟩,⟨Z2160,Z7017,Z2160,Z2160⟩,⟨(R u60 Z3005 60),(R Z7710 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z575,Z4742,Z575,Z575⟩,⟨(R u20 Z1421 20),Z6034,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2330 45),(R Z7234 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z990 20),Z5001,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6533,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),(R Z7514 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z288,Z3859,Z288,Z288⟩,⟨Z1172,(R (R Z5235 u15 15) u79 79),Z1172,Z1172⟩,⟨Z1948,(R Z6818 u88 88),Z1948,Z1948⟩,⟨Z2828,(R Z7632 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z478,(R (R (R Z4226 u15 15) u79 79) u106 106),Z478,Z478⟩,⟨Z1348,(R Z5633 u106 106),Z1348,Z1348⟩,⟨Z2235,(R Z7087 u104 104),Z2235,Z2235⟩,⟨(R Z3050 u124 124),Z7754,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z605,(R (R Z4771 u15 15) u79 79),Z605,Z605⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6099 u64 64),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2409 109),Z7285,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3679,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1006 20),(R (R Z5061 u15 15) u79 79),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u100 Z1750 100),(R Z6606 u104 104),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7536,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z329,Z3978,Z329,Z329⟩,⟨Z1205,(R (R (R Z5261 u15 15) u79 79) u106 106),Z1205,Z1205⟩,⟨(R u103 Z2022 103),(R Z6857 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2856,(R (R Z7660 u88 88) u104 104),Z2856,Z2856⟩⟩,⟨⟨(R Z511 u106 106),Z4316,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1382,Z5739,Z1382,Z1382⟩,⟨(R u60 Z2258 60),Z7126,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7800 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z714,Z4815,Z714,Z714⟩,⟨(R u93 Z1487 93),Z6218,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7324 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4906,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z6398 u64 64),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2525 49),Z7390,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3756,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1114,Z5147,Z1114,Z1114⟩,⟨(R u100 Z1854 100),Z6750,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u126 Z2769 126),(R Z7556 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4094 u106 106),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u29 Z1267 29),Z5420,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2089 45),(R Z6984 u104 104),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2933 113),(R Z7685 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z562,(R Z4595 u106 106),Z562,Z562⟩,⟨Z1408,Z5993,Z1408,Z1408⟩,⟨(R u109 Z2313 109),Z7211,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3245,(R Z7842 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3594,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z933 u84 84),Z4955,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1594 93),(R Z6466 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),(R Z7502 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z269,Z3824,Z269,Z269⟩,⟨Z1146,(R (R Z5217 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u109 Z1906 109),(R Z6798 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2805,(R Z7597 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4199 u15 15) u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1330,Z5502,Z1330,Z1330⟩,⟨Z2198,(R Z7026 u64 64),Z2198,Z2198⟩,⟨Z3018,Z7719,Z3018,Z3018⟩⟩,⟨⟨Z579,(R (R Z4751 u15 15) u79 79),Z579,Z579⟩,⟨(R u60 Z1426 60),(R Z6054 u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2336 45),Z7242,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z994 20),Z5008,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6542,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),Z7518,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z293,Z3863,Z293,Z293⟩,⟨Z1191,(R (R Z5241 u15 15) u79 79),Z1191,Z1191⟩,⟨Z1968,(R Z6823 u88 88),Z1968,Z1968⟩,⟨(R u103 Z2832 103),(R Z7637 u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z486,(R (R Z4231 u15 15) u79 79),Z486,Z486⟩,⟨Z1355,Z5662,Z1355,Z1355⟩,⟨Z2239,Z7091,Z2239,Z2239⟩,⟨(R u60 Z3060 60),(R Z7762 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4777 u15 15) u79 79) u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6130,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2420 109),Z7310,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3696,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1011 20),(R (R Z5067 u15 15) u79 79),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z6622 u104 104),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u113 Z2708 113),(R Z7540 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z3984 u15 15) u79 79),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1209,(R (R Z5267 u15 15) u79 79),Z1209,Z1209⟩,⟨(R (R u103 Z2026 103) u104 104),Z6863,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2865 u64 64),(R (R Z7665 u88 88) u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z532,Z4336,Z532,Z532⟩,⟨Z1388,Z5810,Z1388,Z1388⟩,⟨Z2275,Z7156,Z2275,Z2275⟩,⟨(R u126 Z3196 126),(R Z7804 u104 104),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨(R Z720 u80 80),Z4850,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1493 93),(R Z6246 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R Z7338 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4922 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,Z6410,Z1553,Z1553⟩,⟨(R u49 Z2530 49),Z7490,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3761,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1119,(R Z5174 u106 106),Z1119,Z1119⟩,⟨(R u100 Z1864 100),Z6759,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u126 Z2774 126),(R Z7566 u64 64),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4123 u15 15) u79 79),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u93 Z1292 93),Z5434,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2133 u106 106),(R Z6991 u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z2949 60),(R Z7696 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4654 u106 106),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1412,Z6002,Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z7216,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z962,Z4962,Z962,Z962⟩,⟨(R Z1628 u64 64),(R Z6486 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2577 49),(R Z7506 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z277,Z3829,Z277,Z277⟩,⟨Z1155,(R (R Z5223 u15 15) u79 79),Z1155,Z1155⟩,⟨Z1925,(R Z6805 u64 64),Z1925,Z1925⟩,⟨Z2817,(R Z7606 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4207 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,Z5554,Z1336,Z1336⟩,⟨Z2211,(R Z7036 u64 64),Z2211,Z2211⟩,⟨Z3042,(R Z7733 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u16 Z584 16),Z4757,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u20 Z1430 20),(R Z6070 u104 104),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2359 109),(R Z7264 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z998 20),(R Z5037 u106 106),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6558,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),Z7522,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z297,Z3875,Z297,Z297⟩,⟨(R Z1196 u88 88),(R (R Z5247 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1973 u104 104),Z6829,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2841,(R (R Z7642 u64 64) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z497,(R (R Z4236 u15 15) u79 79),Z497,Z497⟩,⟨Z1359,Z5694,Z1359,Z1359⟩,⟨Z2243,(R Z7107 u88 88),Z2243,Z2243⟩,⟨(R u60 Z3067 60),(R Z7773 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4783 u15 15) u79 79),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1473 29),Z6178,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u16 Z2444 16),Z7314,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),Z5093,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R u100 Z1796 100) 103),(R Z6649 u64 64),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u113 Z2720 113),(R Z7544 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z353,Z4006,Z353,Z353⟩,⟨(R u20 Z1213 20),(R (R Z5281 u15 15) u79 79),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2044,(R Z6883 u64 64),Z2044,Z2044⟩,⟨Z2871,(R (R Z7672 u64 64) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z537 u15 15),Z4426,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1392,Z5859,Z1392,Z1392⟩,⟨(R u45 Z2297 45),(R Z7176 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7810 u104 104),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R u16 Z789 16),Z4858,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1501 29),Z6270,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2510 113),(R Z7345 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z894 20),(R (R Z4926 u15 15) u79 79),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1564 29),Z6426,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),Z7494,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,Z5186,Z1131,Z1131⟩,⟨(R u100 Z1868 100),(R Z6771 u104 104),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u126 Z2778 126),(R Z7572 u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4156,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1307,Z5459,Z1307,Z1307⟩,⟨Z2156,Z7003,Z2156,Z2156⟩,⟨(R u126 Z2990 126),(R Z7705 u104 104),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4734 u15 15) u79 79),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1416,Z6018,Z1416,Z1416⟩,⟨(R u109 Z2324 109),(R Z7228 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z984 u84 84),Z4985,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1654 u88 88),Z6510,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2587 49),(R Z7510 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z284,Z3840,Z284,Z284⟩,⟨Z1165,(R (R Z5229 u15 15) u79 79),Z1165,Z1165⟩,⟨Z1937,(R Z6810 u104 104),Z1937,Z1937⟩,⟨(R u103 Z2821 103),Z7619,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z466,(R (R Z4211 u15 15) u79 79),Z466,Z466⟩,⟨Z1344,Z5587,Z1344,Z1344⟩,⟨Z2223,Z7082,Z2223,Z2223⟩,⟨(R Z3046 u124 124),(R Z7746 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z595,Z4764,Z595,Z595⟩,⟨Z1440,Z6086,Z1440,Z1440⟩,⟨Z2382,(R Z7269 u104 104),Z2382,Z2382⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1002 20),Z5046,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1734 u36 36),(R Z6570 u104 104),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u60 Z2639 60),(R Z7530 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z321 u15 15),Z3883,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1200,(R (R Z5253 u15 15) u79 79),Z1200,Z1200⟩,⟨(R u103 Z2015 103),(R Z6838 u64 64),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2847,(R (R Z7651 u64 64) u88 88),Z2847,Z2847⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4250 u15 15) u79 79),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1370,Z5721,Z1370,Z1370⟩,⟨Z2249,Z7122,Z2249,Z2249⟩,⟨(R (R u60 Z3074 60) u64 64),Z7789,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4806 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1483 29),Z6194,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2473,(R Z7319 u64 64),Z2473,Z2473⟩,Z3427⟩⟩,⟨⟨⟨Z139,Z3718,Z139,Z139⟩,⟨(R u93 Z1077 93),Z5110,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1800 100),(R Z6670 u64 64),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2746,Z7548,Z2746,Z2746⟩⟩,⟨⟨Z359,Z4031,Z359,Z359⟩,⟨Z1217,(R (R (R Z5294 u15 15) u79 79) u106 106),Z1217,Z1217⟩,⟨(R (R Z2051 u36 36) u39 39),(R Z6947 u88 88),(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7676 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z546,(R Z4527 u106 106),Z546,Z546⟩,⟨Z1396,Z5962,Z1396,Z1396⟩,⟨(R u45 Z2302 45),Z7202,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3211,Z7825,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z793 16),Z4872,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1506 29),Z6358,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2514 113),(R Z7369 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3531,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 (R Z798 u15 15) 16),Z4890,(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6378,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2519 113),Z7381,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3733,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1107,(R Z5141 u106 106),Z1107,Z1107⟩,⟨(R u100 Z1848 100),(R Z6719 u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2763,Z7553,Z2763,Z2763⟩⟩,⟨⟨(R u16 Z364 16),Z4070,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1254,(R (R Z5303 u15 15) u79 79),Z1254,Z1254⟩,⟨(R Z2056 u36 36),(R Z6977 u88 88),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u113 Z2921 113),(R Z7682 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z559 u79 79),Z4539,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1405,Z5986,Z1405,Z1405⟩,⟨(R u45 Z2307 45),(R Z7207 u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3237,(R Z7836 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z930 u84 84),(R (R Z4933 u15 15) u79 79),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1583 93),(R Z6454 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2555 113),Z7499,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z262,Z3818,Z262,Z262⟩,⟨(R Z1143 u88 88),(R (R Z5213 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1880 45),(R Z6794 u88 88),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2794,Z7586,Z2794,Z2794⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4194 u15 15) u79 79),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1321,(R Z5488 u106 106),Z1321,Z1321⟩,⟨Z2162,(R Z7021 u64 64),Z2162,Z2162⟩,⟨(R u60 Z3006 60),(R (R Z7711 u64 64) u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4744 u106 106),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6038,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2331 45),(R (R Z7237 u64 64) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z991 20),(R Z5005 u106 106),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6534,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2603 113),Z7515,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z289,Z3860,Z289,Z289⟩,⟨Z1186,(R (R Z5236 u15 15) u79 79),Z1186,Z1186⟩,⟨Z1949,(R Z6819 u88 88),Z1949,Z1949⟩,⟨(R u103 Z2829 103),(R Z7633 u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z481,(R (R (R Z4227 u15 15) u79 79) u106 106),Z481,Z481⟩,⟨Z1349,Z5646,Z1349,Z1349⟩,⟨Z2236,Z7088,Z2236,Z2236⟩,⟨(R u60 Z3054 60),Z7755,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z606,(R (R Z4772 u15 15) u79 79),Z606,Z606⟩,⟨(R Z1462 u124 124),Z6114,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7307,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1007 20),(R (R Z5062 u15 15) u79 79),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u100 Z1751 100),(R Z6610 u104 104),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2681,Z7537,Z2681,Z2681⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z3981 u15 15) u79 79),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u20 Z1206 20),(R (R Z5262 u15 15) u79 79),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2023 103),(R Z6859 u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2859,(R (R Z7661 u88 88) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z512,Z4326,Z512,Z512⟩,⟨Z1383,Z5742,Z1383,Z1383⟩,⟨(R u60 Z2261 60),(R (R Z7151 u64 64) u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7801 u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z715,Z4821,Z715,Z715⟩,⟨(R u93 Z1489 93),Z6226,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7332 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3539,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4907,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),(R Z6399 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2527 49),(R Z7391 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3758,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1116,(R Z5158 u106 106),Z1116,Z1116⟩,⟨(R u100 Z1858 100),(R Z6752 u88 88),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u126 Z2771 126),Z7559,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4096 u106 106),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1281 93),Z5422,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6986,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R (R Z7687 u64 64) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4596 u106 106),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1409,Z5994,Z1409,Z1409⟩,⟨(R u109 Z2314 109),Z7212,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3258 u125 125),Z7844,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,Z4957,Z934,Z934⟩,⟨(R Z1604 u79 79),(R Z6470 u88 88),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2574,(R Z7503 u88 88),Z2574,Z2574⟩⟩,⟨⟨Z270,Z3826,Z270,Z270⟩,⟨(R Z1147 u88 88),(R (R Z5218 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6799,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2810 u39 39),Z7599,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4200 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1331,Z5516,Z1331,Z1331⟩,⟨Z2199,Z7029,Z2199,Z2199⟩,⟨Z3037,Z7721,Z3037,Z3037⟩⟩,⟨⟨Z580,Z4753,Z580,Z580⟩,⟨(R u20 Z1427 20),Z6058,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2338 45),Z7246,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z995 20),(R Z5022 u106 106),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6546,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2613 113),Z7519,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z294,Z3864,Z294,Z294⟩,⟨Z1192,(R (R Z5242 u15 15) u79 79),Z1192,Z1192⟩,⟨Z1969,(R Z6824 u88 88),Z1969,Z1969⟩,⟨(R u103 Z2833 103),(R Z7638 u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z488,(R (R Z4232 u15 15) u79 79),Z488,Z488⟩,⟨Z1356,Z5675,Z1356,Z1356⟩,⟨Z2240,Z7092,Z2240,Z2240⟩,⟨(R u60 Z3061 60),(R Z7769 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4778 u15 15) u79 79),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1468 29),Z6146,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7311,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1013 20),(R (R Z5068 u15 15) u79 79),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z6626 u64 64) u104 104),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u113 Z2713 113),(R Z7541 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3990,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1210,(R (R (R Z5278 u15 15) u79 79) u106 106),Z1210,Z1210⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6868 u64 64),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2866 u64 64),(R (R (R Z7666 u64 64) u88 88) u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z533 u15 15),Z4374,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1389,(R Z5842 u106 106),Z1389,Z1389⟩,⟨(R u100 Z2277 100),(R Z7157 u64 64),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u126 Z3197 126),(R Z7806 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4852 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1494 93),Z6254,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),(R Z7341 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4923 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),Z6414,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2531 49),Z7491,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1121,Z5178,Z1121,Z1121⟩,⟨(R (R u100 Z1865 100) u104 104),Z6766,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u126 Z2775 126),(R Z7567 u88 88),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z372,(R (R Z4124 u15 15) u79 79),Z372,Z372⟩,⟨(R u93 Z1293 93),Z5437,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z6994,Z2150,Z2150⟩,⟨(R u60 Z2962 60),(R Z7697 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z567,(R Z4655 u106 106),Z567,Z567⟩,⟨Z1413,Z6006,Z1413,Z1413⟩,⟨(R u109 Z2319 109),Z7217,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,Z4968,Z979,Z979⟩,⟨Z1639,(R (R Z6490 u64 64) u88 88),Z1639,Z1639⟩,⟨(R u49 Z2578 49),(R Z7507 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z281,Z3830,Z281,Z281⟩,⟨Z1158,(R (R Z5224 u15 15) u79 79),Z1158,Z1158⟩,⟨Z1927,(R Z6806 u88 88),Z1927,Z1927⟩,⟨Z2818,(R (R Z7611 u64 64) u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4208 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1337,(R Z5567 u106 106),Z1337,Z1337⟩,⟨Z2212,Z7039,Z2212,Z2212⟩,⟨Z3043,(R Z7740 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z585,Z4759,Z585,Z585⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6074,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7265 u104 104),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z999 20),(R Z5041 u106 106),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1712,Z6562,Z1712,Z1712⟩,⟨(R u113 Z2617 113),(R Z7523 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z298,Z3880,Z298,Z298⟩,⟨(R Z1197 u88 88),(R (R Z5249 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1974 u104 104),(R Z6831 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2843,(R (R Z7644 u88 88) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z499,(R (R Z4238 u15 15) u79 79),Z499,Z499⟩,⟨Z1360,Z5701,Z1360,Z1360⟩,⟨(R u60 Z2245 60),(R Z7111 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3068 60),(R Z7774 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4799,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1474 29),Z6182,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u16 Z2453 16),Z7316,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3713,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1057 29),Z5096,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 (R u100 Z1797 100) 103),(R Z6651 u64 64),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R Z2731 u125 125),(R (R Z7545 u64 64) u104 104),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u16 Z355 16),Z4007,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u20 Z1214 20),(R (R Z5284 u15 15) u79 79),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2045,(R Z6916 u64 64),Z2045,Z2045⟩,⟨Z2877,(R Z7673 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R Z538 u15 15),Z4451,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1393,Z5865,Z1393,Z1393⟩,⟨(R u45 Z2298 45),Z7177,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R Z7811 u64 64) u104 104),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4869 u106 106),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1502 29),Z6286,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),Z7346,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,(R (R Z4928 u15 15) u79 79),Z908,Z908⟩,⟨(R u29 Z1566 29),Z6430,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2551 113),Z7495,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,Z3801,Z244,Z244⟩,⟨Z1138,(R (R Z5208 u15 15) u79 79),Z1138,Z1138⟩,⟨(R (R u100 Z1869 100) u104 104),Z6772,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u126 Z2780 126),(R Z7576 u88 88),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4164 u106 106),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1309,(R Z5474 u106 106),Z1309,Z1309⟩,⟨Z2157,(R Z7008 u64 64),Z2157,Z2157⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7706 u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z572 16),Z4736,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u60 Z1417 60),Z6022,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2326 109),(R (R Z7230 u88 88) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z985 u84 84),Z4991,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1655 u80 80),Z6514,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2589 49),(R (R Z7511 u64 64) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z285,Z3847,Z285,Z285⟩,⟨Z1167,(R (R Z5230 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1940,Z6811,Z1940,Z1940⟩,⟨Z2822,Z7621,Z2822,Z2822⟩⟩,⟨⟨Z471,(R (R Z4212 u15 15) u79 79),Z471,Z471⟩,⟨Z1345,Z5593,Z1345,Z1345⟩,⟨Z2224,(R Z7083 u88 88),Z2224,Z2224⟩,⟨(R Z3047 u124 124),(R (R Z7747 u64 64) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z599,Z4767,Z599,Z599⟩,⟨Z1442,Z6094,Z1442,Z1442⟩,⟨(R u45 Z2383 45),(R Z7270 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3674,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1003 20),(R (R Z5058 u15 15) u79 79),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1735 u36 36),Z6573,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z7531 u104 104),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3884,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨(R u20 Z1202 20),(R (R Z5254 u15 15) u79 79),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2016 103),(R Z6848 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2850,(R (R Z7652 u88 88) u104 104),Z2850,Z2850⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4251 u15 15) u79 79),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1374,(R Z5733 u106 106),Z1374,Z1374⟩,⟨(R u60 Z2252 60),Z7123,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7796 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z671,Z4807,Z671,Z671⟩,⟨(R u93 Z1484 93),(R Z6202 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7320 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3451⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨(R u93 Z1082 93),Z5118,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1808 103),Z6674,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2750,Z7549,Z2750,Z2750⟩⟩,⟨⟨Z360,Z4050,Z360,Z360⟩,⟨(R u20 Z1218 20),(R (R (R Z5297 u15 15) u79 79) u106 106),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R (R Z2052 u36 36) u39 39),(R Z6951 u104 104),(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7677 u64 64) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z547,Z4530,Z547,Z547⟩,⟨Z1400,Z5966,Z1400,Z1400⟩,⟨(R u45 Z2303 45),(R Z7203 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3232 u64 64),Z7828,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 Z794 16),Z4875,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1508 29),Z6362,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2515 113),(R Z7370 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33232 ok33232)
