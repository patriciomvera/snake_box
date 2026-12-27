import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s27037 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 10773348927599370608674) (lf 7896017195049270280216) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57730333745223) (lf 138002668650576) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234301610) (lf 129757942186040) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 40133852274697) (lf 1008892084880957468) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739076749) (lf 7379508371979579588652) (lf 130303739076749) (lf 130303739076749)) (node (lf 663569) (lf 1153003977374351372) (lf 663569) (lf 663569)) (lf 140204310323383)) (node (node (lf 783705509597364358) (lf 900825489529700416) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 30239992635415) (lf 8265006136212335362102) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 140753327259668) (lf 53332287332425) (lf 53332287332425)) (lf 3358995)) (node (node (lf 84023517546404981246148614) (lf 7895981161854204739600) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 532543) (lf 138004548206614) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 13154058308) (lf 1925349) (lf 1925349)) (lf 3391821))) (node (node (node (lf 1597579) (lf 963859940119330832) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 9371954879332323426328) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514274869385) (lf 1153002877594271752) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718439) (lf 1062977068562448452) (lf 17114718439) (lf 17114718439))) (node (node (lf 110511187435657) (lf 1008913530458210348) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403384971431) (lf 8265096202707324796972) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 7674728317161321299980) (lf 16309215443) (lf 16309215443)) (lf 3113076)) (node (node (lf 936828446616682632) (lf 954873085252239432) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953558581) (lf 8265105220901695832128) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 9076536757075279380502) (lf 1827027) (lf 1827027)) (lf 3490079)) (node (node (lf 31337759301653) (lf 9371756716550672252944) (lf 31337759301653) (lf 31337759301653)) (node (lf 1441187619047702584) (lf 16846225512) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 15839395920) (lf 7047258181) (lf 7047258181)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 819738699561877528) (lf 10000343173) (lf 10000343173)) (node (lf 1908901) (lf 9371729701549977747484) (lf 1908901) (lf 1908901)) (node (lf 1925323) (lf 1062939681140015112) (lf 1925323) (lf 1925323)) (node (lf 9224480056519836713138) (lf 1062977069367754832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740957921293) (lf 1008913530592428078) (lf 24740957921293) (lf 24740957921293)) (node (lf 92487031301390908245950482) (lf 9371765740242601426990) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330671253) (lf 127552879132686) (lf 121510330671253) (lf 121510330671253)) (lf 9445881521099197104318)) (node (node (lf 83417800140907063963435012) (lf 1008923977362178134) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1548459) (lf 1130537656016338952) (lf 1548459) (lf 1548459)) (node (lf 794719) (lf 140753327276054) (lf 794719) (lf 794719)) (lf 3408175)) (node (node (lf 10268868744) (lf 9371900831738748370960) (lf 10268868744) (lf 10268868744)) (node (lf 1728707) (lf 138004548321316) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 16510713974) (lf 1892455) (lf 1892455)) (lf 3309929))) (node (node (node (lf 2617434119) (lf 878296495806578716) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 7822320292945868685340) (lf 1417261) (lf 1417261)) (node (lf 16040730767) (lf 8560181037701221892104) (lf 16040730767) (lf 16040730767)) (lf 69826975162455)) (node (node (lf 702640716170477700) (lf 1144013272338382900) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 99517816152213) (lf 7379517383576880857140) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 107762072190996) (lf 118211661586583) (lf 118211661586583)) (lf 3416479)) (node (node (lf 6641530511650192507012) (lf 6346382602065745772560) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 532541) (lf 1130494775867523092) (lf 532541) (lf 532541)) (node (lf 141302345490641) (lf 15839051814) (lf 141302345490641) (lf 141302345490641)) (lf 3375425)) (node (node (lf 157236471185422) (lf 7084324427007554584600) (lf 157236471185422) (lf 157236471185422)) (node (lf 12027736542807803314182) (lf 138004682096696) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 7674728331454972461094) (lf 16577781927) (lf 16577781927)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 702640711203520528) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 7822239225953552613400) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874309) (lf 138005084799064) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906717868) (lf 891820484265033796) (lf 15906717868) (lf 15906717868))) (node (node (lf 9740205143286557491204) (lf 1144021518205829148) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026049810471) (lf 7084369473998944649260) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510223377) (lf 107761535320076) (lf 6510223377) (lf 6510223377)) (lf 16577896681)) (node (node (lf 44531361898505) (lf 954868679756505152) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855654) (lf 9371846809433940754486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438565912) (lf 107762206408726) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3326231)) (node (node (lf 118207768879239) (lf 6715398548333900709904) (lf 118207768879239) (lf 118207768879239)) (node (lf 8523341879) (lf 11007123492) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 134153572876356) (lf 1925351) (lf 1925351)) (lf 3391829))) (node (node (node (lf 1089541) (lf 1144003925214478352) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 7084324429206577840156) (lf 12282355879) (lf 12282355879)) (node (lf 128107132035269) (lf 1062931984558505992) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944145) (lf 8560226107782356140102) (lf 7449944145) (lf 7449944145))) (node (node (lf 1006739467) (lf 819750800632234030) (lf 1006739467) (lf 1006739467)) (node (lf 12953444525) (lf 9371954890327439704108) (lf 12953444525) (lf 12953444525)) (node (lf 64327403610181) (lf 129751768039436) (lf 64327403610181) (lf 64327403610181)) (lf 25502318652)) (node (node (lf 12013707411) (lf 1008916280780783688) (lf 12013707411) (lf 12013707411)) (node (lf 1405154423445291032) (lf 9371954905720602493000) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1728715) (lf 129752438865942) (lf 1728715) (lf 1728715)) (lf 3260709)) (node (node (lf 48932092846103) (lf 7896026197850478526480) (lf 48932092846103) (lf 48932092846103)) (node (lf 175926223028280) (lf 16510050422) (lf 175926223028280) (lf 175926223028280)) (node (lf 6778560549) (lf 15570108504) (lf 6778560549) (lf 6778560549)) (lf 3408225))) (node (node (node (lf 13221601413) (lf 878307490654584856) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8264952078723155656732) (lf 1400875) (lf 1400875)) (node (lf 5436383245) (lf 882780298319167496) (lf 5436383245) (lf 5436383245)) (node (lf 7852564565) (lf 130857722298456) (lf 7852564565) (lf 7852564565))) (node (node (lf 1946263557) (lf 864790095440904244) (lf 1946263557) (lf 1946263557)) (node (lf 12282388627) (lf 8265006131814288850990) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 17181032462) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141304358772929)) (node (node (lf 117108257235091) (lf 1144037459110920259) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564827) (lf 85221547114508) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 114360215797796) (lf 15101321431) (lf 15101321431)) (lf 3424565)) (node (node (lf 1286173) (lf 6346382606463792283672) (lf 1286173) (lf 1286173)) (node (lf 5704818693) (lf 91269867438118) (lf 5704818693) (lf 5704818693)) (node (lf 7047274535) (lf 135256305746036) (lf 7047274535) (lf 7047274535)) (lf 3408241))) (node (node (node (lf 10134560903) (lf 810733699330375708) (lf 10134560903) (lf 10134560903)) (node (lf 1351112876580225036) (lf 9371900838335818137628) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 16040648847) (lf 8560226073697495678984) (lf 16040648847) (lf 16040648847)) (lf 13798700558169410289718)) (node (node (lf 1171471) (lf 864791188510081078) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 7896071253637961613364) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 127553281785876) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3547567)) (node (node (lf 7822230220957683957892) (lf 7084252365015470014480) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094009373) (lf 137998642118676) (lf 4094009373) (lf 4094009373)) (node (lf 140752589668572) (lf 13153894456) (lf 140752589668572) (lf 140752589668572)) (lf 3547567)) (node (node (lf 303139) (lf 9371720692151699734552) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 138005219033144) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621353597059760200) (lf 1153035864956862502) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 810737552788455440) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 7822284261949826400280) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 138005085782132) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735147) (lf 8560226106682844512324) (lf 8523735147) (lf 8523735147))) (node (node (lf 9731907719) (lf 864785697394393132) (lf 9731907719) (lf 9731907719)) (node (lf 11142328842320922066958) (lf 9371765739143089799212) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 123709085524113) (lf 127552744914956) (lf 123709085524113) (lf 123709085524113)) (lf 140753999134952)) (node (node (lf 1225023080250851336) (lf 963877535526600768) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 105015642742935) (lf 9371954895824997842998) (lf 105015642742935) (lf 105015642742935)) (node (lf 778315) (lf 127553416003606) (lf 778315) (lf 778315)) (lf 3440925)) (node (node (lf 819738705199775878) (lf 8264925050528321617936) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953575607) (lf 13154607172) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 13288276038) (lf 1990891) (lf 1990891)) (lf 3408215))) (node (node (node (lf 4630585349) (lf 774708756306296856) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 8264916049926136627228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249747652) (lf 107761266884616) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 24696963152) (lf 140750776631366) (lf 24696963152) (lf 24696963152))) (node (node (lf 11476787339) (lf 864786790463569966) (lf 11476787339) (lf 11476787339)) (node (lf 12953444497) (lf 7896017207143898185774) (lf 12953444497) (lf 12953444497)) (node (lf 12544308436063486623812) (lf 82472901722126) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1720444884026638398)) (node (node (lf 7748434236364146507923) (lf 963886874261880899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499763) (lf 1130493675550572552) (lf 499763) (lf 499763)) (node (lf 9224371956932425629850) (lf 891795195497594902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211559)) (node (node (lf 48932092846089) (lf 7822284257551779889168) (lf 48932092846089) (lf 48932092846089)) (node (lf 140750441922748) (lf 747687708499165220) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241445) (lf 16509747288) (lf 15638241445) (lf 15638241445)) (lf 3514795))) (node (node (node (lf 1105927) (lf 963877532842246168) (lf 1105927) (lf 1105927)) (node (lf 7181033515) (lf 7822239228152575868956) (lf 7181033515) (lf 7181033515)) (node (lf 182523896823820) (lf 7305793433487435923464) (lf 182523896823820) (lf 182523896823820)) (node (lf 16443662549) (lf 1071986469256413288) (lf 16443662549) (lf 16443662549))) (node (node (lf 86321394720907) (lf 900818886352986164) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638579237) (lf 8265042160611307880494) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254343) (lf 1062977064938569742) (lf 65426915254343) (lf 65426915254343)) (lf 3187075)) (node (node (lf 99516339658901) (lf 6641512492847125954576) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056371) (lf 1130493675953225742) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 130852890460196) (lf 17114587351) (lf 17114587351)) (lf 3211577)) (node (node (lf 103914386137229) (lf 7084252369413516525592) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026937276696404162) (lf 138004548337702) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7986798631) (lf 9076545771971115532324) (lf 7986798631) (lf 7986798631)) (lf 3195253))) (node (node (node (lf 11208351879) (lf 878307490923020316) (lf 11208351879) (lf 11208351879)) (node (lf 11611234445) (lf 6641611587432091074604) (lf 11611234445) (lf 11611234445)) (node (lf 1071978771065159822) (lf 129751499603976) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16577880247)) (node (node (lf 3154239499) (lf 900827140072210486) (lf 3154239499) (lf 3154239499)) (node (lf 1098977826827436180) (lf 7896107282434980642868) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568553853078) (lf 17181081620) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3326217)) (node (node (lf 3691192343) (lf 8264843985735028801552) (lf 3691192343) (lf 3691192343)) (node (lf 12953559213) (lf 10403102742) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 15570108472) (lf 843877) (lf 843877)) (lf 3342661)) (node (node (lf 1351843) (lf 7822203197156533583896) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 138004548583492) (lf 1646665) (lf 1646665)) (node (lf 1908965) (lf 1153052357631524902) (lf 1908965) (lf 1908965)) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 864780748316999696) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 7822320290746845429784) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745161) (lf 78074452492296) (lf 57730333745161) (lf 57730333745161)) (node (lf 8523735087) (lf 1153035866970128452) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731907717) (lf 963864884029186092) (lf 9731907717) (lf 9731907717)) (node (lf 12819226791) (lf 8265006130714777223212) (lf 12819226791) (lf 12819226791)) (node (lf 5704933395) (lf 1062939681408450572) (lf 5704933395) (lf 5704933395)) (lf 17181868264)) (node (node (lf 9731956873) (lf 1008913531800387648) (lf 9731956873) (lf 9731956873)) (node (lf 1107989974220161174) (lf 9371846814931498893376) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810643) (lf 135249997512726) (lf 1810643) (lf 1810643)) (lf 3359007)) (node (node (lf 963870386017198214) (lf 7379508356586416799760) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 17114325175) (lf 13959913552) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 135253218738246) (lf 1990819) (lf 1990819)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 810737553325326360) (lf 2483200005) (lf 2483200005)) (node (lf 1368201) (lf 7379481341585722294300) (lf 1368201) (lf 1368201)) (node (lf 1044949476249731208) (lf 127552476479496) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577896691) (lf 129756331442256) (lf 16577896691) (lf 16577896691))) (node (node (lf 24740152582155) (lf 963877534318641198) (lf 24740152582155) (lf 24740152582155)) (node (lf 1581201) (lf 7379517380278345973806) (lf 1581201) (lf 1581201)) (node (lf 134704470319301) (lf 9529917454) (lf 134704470319301) (lf 134704470319301)) (lf 141304358887615)) (node (node (lf 29139004497941) (lf 1144030864524427348) (lf 29139004497941) (lf 29139004497941)) (node (lf 417835) (lf 1130512367248523272) (lf 417835) (lf 417835)) (node (lf 123160135106716) (lf 1153035863883120662) (lf 123160135106716) (lf 123160135106716)) (lf 3375405)) (node (node (lf 84122707067016) (lf 7822320286348798918672) (lf 84122707067016) (lf 84122707067016)) (node (lf 680003) (lf 1130511269615927332) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 135255500439656) (lf 16443547845) (lf 16443547845)) (lf 3342691))) (node (node (node (lf 4764803079) (lf 1144003925751349272) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 7822284264148849655836) (lf 11745452171) (lf 11745452171)) (node (lf 14966988999) (lf 1062957273326321672) (lf 14966988999) (lf 14966988999)) (lf 16443416757)) (node (node (lf 95117487743109) (lf 963869282075697204) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864357) (lf 8265105211006091182126) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151174) (lf 1153003977911222292) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3285391)) (node (node (lf 117110136316053) (lf 7822104113566684741648) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548349) (lf 10403086356) (lf 1548349) (lf 1548349)) (node (lf 1585320401457315920) (lf 107763280150566) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473723)) (node (node (lf 990895282651873428) (lf 9371648634557661675544) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026937276495052932) (lf 138001997414456) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 140748494929956) (lf 15638257831) (lf 15638257831)) (lf 3252619))) (node (node (node (lf 13356032135) (lf 954848888547205148) (lf 13356032135) (lf 13356032135)) (node (lf 15906218149) (lf 7895990184446622285868) (lf 15906218149) (lf 15906218149)) (node (lf 6510223433) (lf 1099008060578234376) (lf 6510223433) (lf 6510223433)) (lf 16577781975)) (node (node (lf 9731956871) (lf 1008906378532118582) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796967) (lf 9371954894725486215220) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106603545) (lf 936830092259754004) (lf 48934106603545) (lf 48934106603545)) (lf 3375377)) (node (node (lf 5838659603) (lf 6715389541134645952528) (lf 5838659603) (lf 5838659603)) (node (lf 12684992669) (lf 85222217941014) (lf 12684992669) (lf 12684992669)) (node (lf 942183) (lf 16509747256) (lf 942183) (lf 942183)) (lf 3293511)) (node (node (lf 1351717) (lf 6715425574329711493144) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 138001997561926) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 129755525972024) (lf 16040960235) (lf 16040960235)) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 734170311808974864) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 8264952076524132401176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964745) (lf 1130538760359821392) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906717924) (lf 17181802552) (lf 15906717924) (lf 15906717924))) (node (node (lf 9739988966106397196292) (lf 1008913529384468508) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709974640019669132) (lf 7822230229749414133804) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 90169349013516) (lf 6510223433) (lf 6510223433)) (lf 140204310192311)) (node (node (lf 1187857) (lf 900825483422752832) (lf 1187857) (lf 1187857)) (node (lf 65424633258023) (lf 9371810780636921724982) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287332377) (lf 1153055654958497812) (lf 53332287332377) (lf 53332287332377)) (lf 3424531)) (node (node (lf 100615582834835) (lf 8264916043329066860560) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523358271) (lf 1130534358420930582) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 127556503011396) (lf 1990885) (lf 1990885)) (lf 3440973))) (node (node (node (lf 1335443) (lf 963877532305375248) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109418018) (lf 6420241642551826022428) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128107132035271) (lf 82472499068936) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773452463) (lf 1153049061109858372) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13490069641) (lf 1144008874291871788) (lf 13490069641) (lf 13490069641)) (node (lf 131403384938639) (lf 9371900847131911159852) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 1062957273594757132) (lf 14430134419) (lf 14430134419)) (lf 25502318652)) (node (node (lf 1543675923) (lf 963880282359513160) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813337) (lf 9371909865326282195008) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 747680007421476886) (lf 1827019) (lf 1827019)) (lf 3522847)) (node (node (lf 48929945346069) (lf 7084369458605781860368) (lf 48929945346069) (lf 48929945346069)) (node (lf 1441187619047702584) (lf 1933467) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 130855843250256) (lf 7047258149) (lf 7047258149)) (lf 3539291))) (node (node (node (lf 13221568645) (lf 878301993096364056) (lf 13221568645) (lf 13221568645)) (node (lf 15637717129) (lf 7084360458003596869660) (lf 15637717129) (lf 15637717129)) (node (lf 1663115) (lf 1153011673687425032) (lf 1663115) (lf 1663115)) (node (lf 2007157) (lf 1153055658985029712) (lf 2007157) (lf 2007157))) (node (node (lf 1946296333) (lf 1144009973803499566) (lf 1946296333) (lf 1946296333)) (node (lf 12282405043) (lf 7379562416274619760686) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 15838855182) (lf 134704470204565) (lf 134704470204565)) (lf 9408965512754617893054)) (node (node (lf 83418980840614172431630340) (lf 1144031964036055126) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2056381) (lf 1130538755527983112) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 91270471270436) (lf 8523604055) (lf 8523604055)) (lf 3457327)) (node (node (lf 1286299) (lf 8265105194513416765456) (lf 1286299) (lf 1286299)) (node (lf 1613893) (lf 1130534359360454692) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 2097388) (lf 7449944167) (lf 7449944167)) (lf 3342697))) (node (node (node (lf 4764917767) (lf 783715955829489692) (lf 4764917767) (lf 4764917767)) (node (lf 24741897609229) (lf 7896107269240841109532) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040681671) (lf 1062958372837965832) (lf 16040681671) (lf 16040681671)) (lf 69826975031351)) (node (node (lf 774698310208405636) (lf 1144013269854871604) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322573461) (lf 8264961099116549947444) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164759) (lf 108861583835156) (lf 135804116164759) (lf 135804116164759)) (lf 3449251)) (node (node (lf 7822122132367603810436) (lf 6420169578360718196752) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074925) (lf 85222083723284) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474257) (lf 130853024677926) (lf 141302345474257) (lf 141302345474257)) (lf 3408193)) (node (node (lf 157236471513110) (lf 7822194189957278826520) (lf 157236471513110) (lf 157236471513110)) (node (lf 98531217821732469624815622) (lf 134150821412920) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 1153029267886997542) (lf 15503777959) (lf 15503777959)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 878287698908119056) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 8264961083723387158552) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 138005219033176) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307833233580) (lf 8560181070686570725444) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9740205143287027277830) (lf 783720896249823267) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 61026049777679) (lf 7379517379178834346028) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 108861046964236) (lf 15101206729) (lf 15101206729)) (lf 17249001705)) (node (node (lf 44531361882121) (lf 954870336271843392) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 9371900852629469298742) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691760790363645214744) (lf 108861718052886) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3424537)) (node (node (lf 118209782161559) (lf 7084333429808762830864) (lf 118209782161559) (lf 118209782161559)) (node (lf 516143) (lf 16845668388) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 135253084520516) (lf 1990887) (lf 1990887)) (lf 3424597))) (node (node (node (lf 872488965) (lf 1143993478645571600) (lf 872488965) (lf 872488965)) (node (lf 15503646887) (lf 7379472334386467536924) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 1153003977105915912) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317522337872) (lf 1153035867104346182) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 9597722763) (lf 878301994572759086) (lf 9597722763) (lf 9597722763)) (node (lf 11745468561) (lf 6715425586424339398702) (lf 11745468561) (lf 11745468561)) (node (lf 48933972254741) (lf 140746884317196) (lf 48933972254741) (lf 48933972254741)) (lf 2089087)) (node (node (lf 14161191059) (lf 1144024267454660680) (lf 14161191059) (lf 14161191059)) (node (lf 1405158271937331224) (lf 9371954912317672259668) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2056403) (lf 140747555143702) (lf 2056403) (lf 2056403)) (lf 3309861)) (node (node (lf 31337759285257) (lf 8264961079325340647440) (lf 31337759285257) (lf 31337759285257)) (node (lf 175926223011896) (lf 16846340214) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906709733) (lf 1933400) (lf 15906709733) (lf 15906709733)) (lf 3440993))) (node (node (node (lf 11074183301) (lf 900827138058944536) (lf 11074183301) (lf 11074183301)) (node (lf 3154485291) (lf 9371756723147742019612) (lf 3154485291) (lf 3154485291)) (node (lf 182524299526212) (lf 936823494652919816) (lf 182524299526212) (lf 182524299526212)) (node (lf 7852564533) (lf 134156257230936) (lf 7852564533) (lf 7852564533))) (node (node (lf 3020005381) (lf 864790088998453300) (lf 3020005381) (lf 3020005381)) (node (lf 16308953267) (lf 9371810776238875213870) (lf 16308953267) (lf 16308953267)) (node (lf 1098995421161226388) (lf 1153012773601722382) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17248821441)) (node (node (lf 99516339626131) (lf 1144037463741677664) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056383) (lf 137998105247756) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 11006574628) (lf 1843423) (lf 1843423)) (lf 3359031)) (node (node (lf 1279055281468375052) (lf 6420169582758764707864) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 97926681115941660810297348) (lf 1130511269750145062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 17181868148) (lf 7449927751) (lf 7449927751)) (lf 3457393))) (node (node (node (lf 11208302727) (lf 819744752848519196) (lf 11208302727) (lf 11208302727)) (node (lf 11068316684945203691532) (lf 8265105201110486532124) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1071978771065159878) (lf 1062963870396186632) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 13798732086115580952630)) (node (node (lf 1140973579) (lf 878307492667850806) (lf 1140973579) (lf 1140973579)) (node (lf 846776247694688404) (lf 8265006135112823734324) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 999917328870719638) (lf 15838904340) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178761)) (node (node (lf 7822230220957885309060) (lf 7379400270195359711248) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499757) (lf 138004548190228) (lf 499757) (lf 499757)) (node (lf 1153045214564942032) (lf 13288128568) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178821)) (node (node (lf 319523) (lf 6641611576436974796824) (lf 319523) (lf 319523)) (node (lf 15503909063) (lf 17181139000) (lf 15503909063) (lf 15503909063)) (node (lf 15638257865) (lf 129753512869926) (lf 15638257865) (lf 15638257865)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 819744752043212816) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 7896071238244798824472) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333810761) (lf 1130538762373087342) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449960495) (lf 1062963874422718532) (lf 7449960495) (lf 7449960495))) (node (node (lf 10268778631) (lf 878307491996762156) (lf 10268778631) (lf 10268778631)) (node (lf 11142328850567594852366) (lf 7379562415175108132908) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123159329702032) (lf 15838838796) (lf 123159329702032) (lf 123159329702032)) (lf 17181884660)) (node (node (lf 1225023080250834952) (lf 1008911876090232867) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 135801968320663) (lf 7822320312737077985344) (lf 135801968320663) (lf 135801968320663)) (node (lf 680011) (lf 15838920726) (lf 680011) (lf 680011)) (lf 3473693)) (node (node (lf 963853893275631750) (lf 9371729694952907980816) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953575599) (lf 16845930564) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 127556637229126) (lf 1925315) (lf 1925315)) (lf 3424599))) (node (node (node (lf 1409392645) (lf 783709901133471768) (lf 1409392645) (lf 1409392645)) (node (lf 1368229) (lf 9371720694350722990108) (lf 1368229) (lf 1368229)) (node (lf 936859236700815496) (lf 108860778528776) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 202317522337872) (lf 1062977068696666182) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 13624270987) (lf 878307492130979886) (lf 13624270987) (lf 13624270987)) (node (lf 1581229) (lf 8264952088618760306734) (lf 1581229) (lf 1581229)) (node (lf 12544182333624451366932) (lf 1153003977508569102) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 14093884494345342271550)) (node (node (lf 1220629) (lf 963886881576763476) (lf 1220629) (lf 1220629)) (node (lf 499755) (lf 1130494775062216712) (lf 499755) (lf 499755)) (node (lf 15101305045) (lf 1153030366324899862) (lf 15101305045) (lf 15101305045)) (lf 3260711)) (node (node (lf 10330573011789929414664) (lf 7896071233846752313360) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 565315) (lf 1130494776941264932) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 2097240) (lf 16443613413) (lf 16443613413)) (lf 3539297))) (node (node (node (lf 1006706695) (lf 1008889885857701912) (lf 1006706695) (lf 1006706695)) (node (lf 11745468587) (lf 7896026204447548293148) (lf 11745468587) (lf 11745468587)) (node (lf 182524299477004) (lf 7674728314962298044424) (lf 182524299477004) (lf 182524299477004)) (node (lf 16443662517) (lf 1099008067020685416) (lf 16443662517) (lf 16443662517))) (node (node (lf 95117487743115) (lf 900827139937992756) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864371) (lf 9371846805035894243374) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106488855) (lf 1153052356020912142) (lf 48934106488855) (lf 48934106488855)) (lf 3219847)) (node (node (lf 117108525703317) (lf 6715299469142098378768) (lf 117108525703317) (lf 117108525703317)) (node (lf 1400987) (lf 138004548141070) (lf 1400987) (lf 1400987)) (node (lf 2089183) (lf 135250937036836) (lf 2089183) (lf 2089183)) (lf 3277113)) (node (node (lf 121506572181645) (lf 7379400274593406222360) (lf 121506572181645) (lf 121506572181645)) (node (lf 954873085387358340) (lf 1130537658029604902) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6912794663) (lf 1153012775078117412) (lf 6912794663) (lf 6912794663)) (lf 3277173))) (node (node (node (lf 13355835527) (lf 900805692213452828) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 7084333445201925619756) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978771065127054) (lf 140746615881736) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 17114783975)) (node (node (lf 3154239495) (lf 954863187500105782) (lf 3154239495) (lf 3154239495)) (node (lf 9002857884217955877012) (lf 8265042163909842763828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 1153012774004375572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178765)) (node (node (lf 5838675991) (lf 9371648630159615164432) (lf 5838675991) (lf 5838675991)) (node (lf 12953559197) (lf 16845553686) (lf 12953559197) (lf 12953559197)) (node (lf 942181) (lf 1933368) (lf 942181) (lf 942181)) (lf 3162439)) (node (node (lf 1368227) (lf 7895990173451506008088) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 1130537660042870852) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908937) (lf 1153055656166457382) (lf 1908937) (lf 1908937)) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 954842291477176336) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 9371900836136794882072) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 81372987424776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114718443) (lf 1044942872669519940) (lf 17114718443) (lf 17114718443))) (node (node (lf 10268778629) (lf 1008900880973791267) (lf 10268778629) (lf 10268778629)) (node (lf 11745419407) (lf 9371810775139363586092) (lf 11745419407) (lf 11745419407)) (node (lf 14430150867) (lf 1153011673955860492) (lf 14430150867) (lf 14430150867)) (lf 2089211)) (node (node (lf 9731940489) (lf 1144019869408149568) (lf 9731940489) (lf 9731940489)) (node (lf 1107986125593821334) (lf 7896161332227578953792) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810635) (lf 17181098006) (lf 1810635) (lf 1810635)) (lf 3408159)) (node (node (lf 963870385950048390) (lf 7822230214356251344912) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325167) (lf 16846028880) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 17181491270) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 810731500307120152) (lf 4630683653) (lf 4630683653)) (node (lf 1908903) (lf 7822203199355556839452) (lf 1908903) (lf 1908903)) (node (lf 1663051) (lf 15838806024) (lf 1663051) (lf 1663051)) (node (lf 16443662515) (lf 1098992666073038928) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957195) (lf 1008901980485435427) (lf 1140957195) (lf 1140957195)) (node (lf 105564794618000) (lf 7822239238048180518958) (lf 105564794618000) (lf 105564794618000)) (node (lf 117112149942421) (lf 107761669537806) (lf 117112149942421) (lf 117112149942421)) (lf 140204310388927)) (node (node (lf 46731190542357) (lf 1144030862041055299) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414164371881738282) (lf 137997836812296) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1826911) (lf 140747555405846) (lf 1826911) (lf 1826911)) (lf 3391789)) (node (node (lf 10268885140) (lf 8265042144118633463824) (lf 10268885140) (lf 10268885140)) (node (lf 1614019) (lf 891802896575283236) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 17181769832) (lf 16443547813) (lf 16443547813)) (lf 3178857))) (node (node (node (lf 1543626759) (lf 1143997876692082712) (lf 1543626759) (lf 1543626759)) (node (lf 15772016811) (lf 7896071240443822080028) (lf 15772016811) (lf 15772016811)) (node (lf 16040730823) (lf 1153029265873731592) (lf 16040730823) (lf 16040730823)) (lf 1103514964915290292)) (node (node (lf 95118293082253) (lf 963877534721294388) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864341) (lf 9371909855430677545006) (lf 64325255864341) (lf 64325255864341)) (node (lf 103366625961301253300994070) (lf 90169885884436) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3293443)) (node (node (lf 99516339626117) (lf 7895891089861657165840) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575925) (lf 16845537300) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818520) (lf 108862791794726) (lf 193520556818520) (lf 193520556818520)) (lf 3506491)) (node (node (lf 990895282651873420) (lf 6420241640352802766872) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630279) (lf 138002668585016) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1062977066414964772) (lf 16577847527) (lf 16577847527)) (lf 3277175))) (node (node (node (lf 1122313) (lf 963859940924637212) (lf 1122313) (lf 1122313)) (node (lf 12684992653) (lf 8264925065921484406828) (lf 12684992653) (lf 12684992653)) (node (lf 663625) (lf 1153055654153191432) (lf 663625) (lf 663625)) (lf 16577781943)) (node (node (lf 11745239183) (lf 1008913531129298998) (lf 11745239183) (lf 11745239183)) (node (lf 31339772698647) (lf 7379562420672666271798) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 129752304910356) (lf 53332287348809) (lf 53332287348809)) (lf 3408145)) (node (node (lf 3691175943) (lf 7084324422609508073488) (lf 3691175943) (lf 3691175943)) (node (lf 1564735) (lf 137998776074262) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 2097208) (lf 843843) (lf 843843)) (lf 3342663)) (node (node (lf 29140078338053) (lf 7084360455804573614104) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933703852103) (lf 138004548599878) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726091) (lf 114355115524152) (lf 15906726091) (lf 15906726091)) (lf 3441023))))) (node (node (node (node (node (lf 286727) (lf 878285499884830736) (lf 286727) (lf 286727)) (node (lf 10773348927598900822020) (lf 9371756720948718764056) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259986953) (lf 138004279394392) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307833233580) (lf 140753461166136) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 79791760533807327459983364) (lf 1144003926019784732) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 8264952087519248678956) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 91268860657676) (lf 53331750363153) (lf 53331750363153)) (lf 9372058511608756486326)) (node (node (lf 9346855575561) (lf 900827140743299136) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 7822320307239519846454) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972287513) (lf 90170020102166) (lf 48933972287513) (lf 48933972287513)) (lf 3522835)) (node (node (lf 118207768879251) (lf 9371720687753653223440) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228309039) (lf 140747891458070) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 15839297604) (lf 1876163) (lf 1876163)) (lf 3457357))) (node (node (node (lf 1597587) (lf 1008885487811190800) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 6641602571436743295004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614601) (lf 7674521149379438624776) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718383) (lf 140753327652932) (lf 17114718383) (lf 17114718383))) (node (node (lf 13490135177) (lf 810743601377476654) (lf 13490135177) (lf 13490135177)) (node (lf 8781505959233624260750) (lf 8265105209906579554348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 936825694213242892) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 25502318652)) (node (node (lf 10109185075051545919507) (lf 963880284506996808) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 35737953558553) (lf 9371954901322555981888) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056415) (lf 1153012774138593302) (lf 2056415) (lf 2056415)) (lf 3178789)) (node (node (lf 31337759301641) (lf 7379517363785671557136) (lf 31337759301641) (lf 31337759301641)) (node (lf 1441187619047702584) (lf 2056428) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 135253889826896) (lf 7852564549) (lf 7852564549)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 864774695634100248) (lf 10000375941) (lf 10000375941)) (node (lf 1908873) (lf 7379508363183486566428) (lf 1908873) (lf 1908873)) (node (lf 15772246155) (lf 1062940780651659272) (lf 15772246155) (lf 15772246155)) (node (lf 7852679253) (lf 129757942186072) (lf 7852679253) (lf 7852679253))) (node (node (lf 3020038157) (lf 819754099167117364) (lf 3020038157) (lf 3020038157)) (node (lf 12148170899) (lf 7822284274044454305838) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364932) (lf 130851414065166) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17249067233)) (node (node (lf 86321931657363) (lf 1144031961552699459) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564851) (lf 10403020812) (lf 1564851) (lf 1564851)) (node (lf 778327) (lf 107763145932836) (lf 778327) (lf 778327)) (lf 3277107)) (node (node (lf 1269907) (lf 9371909838938003128336) (lf 1269907) (lf 1269907)) (node (lf 5704851525) (lf 1130537657895387172) (lf 5704851525) (lf 5704851525)) (node (lf 7986815079) (lf 135255903092846) (lf 7986815079) (lf 7986815079)) (lf 3285391))) (node (node (node (lf 4765048839) (lf 878297595318222876) (lf 4765048839) (lf 4765048839)) (node (lf 1351112876580225060) (lf 8265042150715703230492) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 13624729743) (lf 1153030365385375752) (lf 13624729743) (lf 13624729743)) (lf 65427854778423)) (node (node (lf 774704907479523466) (lf 864791188308672547) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 103915996881045) (lf 7379562419573154644020) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 114359142055956) (lf 135804653068487) (lf 135804653068487)) (lf 3482023)) (node (node (lf 7822230220957885309074) (lf 6641530507245635469328) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094074909) (lf 137998641856532) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942032) (lf 135251071254566) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506497)) (node (node (lf 157236471513102) (lf 7895981166252251250712) (lf 157236471513102) (lf 157236471513102)) (node (lf 14430052551) (lf 138005084799032) (lf 14430052551) (lf 14430052551)) (node (lf 1908841) (lf 1153030367398641702) (lf 1908841) (lf 1908841)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 774708755769425936) (lf 1138821) (lf 1138821)) (node (lf 15369347237) (lf 9371765728147973521432) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745221) (lf 138004548878440) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906668716) (lf 1062958376864497732) (lf 15906668716) (lf 15906668716))) (node (node (lf 9740205143287027277828) (lf 783720904101576748) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11142112669538808283150) (lf 7822239236948668891180) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14027399313) (lf 114358605185036) (lf 14027399313) (lf 14027399313)) (lf 17248985321)) (node (node (lf 1224988445433233416) (lf 963875884313002048) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730988573316399126) (lf 8265105215404137693238) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691792317210438467608) (lf 114359276273686) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3375389)) (node (node (lf 118209782145171) (lf 7822203192758487072784) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341871) (lf 16845684774) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 17181474884) (lf 1892547) (lf 1892547)) (lf 3539285))) (node (node (node (lf 1409359877) (lf 1144021517400522768) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 7822194192156302082076) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 91268592222216) (lf 128106595131529) (lf 128106595131529)) (node (lf 24696963176) (lf 1044943972181147718) (lf 24696963176) (lf 24696963176))) (node (node (lf 11476770955) (lf 864786790262095907) (lf 11476770955) (lf 11476770955)) (node (lf 1581231) (lf 7084360467899201519662) (lf 1581231) (lf 1581231)) (node (lf 64327403610133) (lf 1062977064804352012) (lf 64327403610133) (lf 64327403610133)) (lf 1720444884563640382)) (node (node (lf 12013723795) (lf 1144024264971190339) (lf 12013723795) (lf 12013723795)) (node (lf 1405158271937314840) (lf 9371954913417183887446) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1728667) (lf 882787996242837526) (lf 1728667) (lf 1728667)) (lf 3326245)) (node (node (lf 48929945329673) (lf 9371765723749927010320) (lf 48929945329673) (lf 48929945329673)) (node (lf 17248559295) (lf 2097307) (lf 17248559295) (lf 17248559295)) (node (lf 16443580645) (lf 15972810840) (lf 16443580645) (lf 16443580645)) (lf 3473761))) (node (node (node (lf 13221666949) (lf 954852741401444376) (lf 13221666949) (lf 13221666949)) (node (lf 3020251147) (lf 7084369465202851627036) (lf 3020251147) (lf 3020251147)) (node (lf 1495239061718728716) (lf 74772696727560) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 7852433461) (lf 17181802584) (lf 7852433461) (lf 7852433461))) (node (node (lf 3020136461) (lf 878307492533633076) (lf 3020136461) (lf 3020136461)) (node (lf 8929043885775664726162) (lf 7822320302841473335342) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653250196) (lf 140747018272782) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 141304291655872)) (node (node (lf 117108525670547) (lf 5756068777307456864272) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466539) (lf 10403037198) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 127554355527716) (lf 17114603743) (lf 17114603743)) (lf 3424567)) (node (node (lf 156134677913620) (lf 6641530511643681980440) (lf 156134677913620) (lf 156134677913620)) (node (lf 125907571875973) (lf 1130512369261789222) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 17181884534) (lf 7449927719) (lf 7449927719)) (lf 3482023))) (node (node (node (lf 13355786375) (lf 864780749122306076) (lf 13355786375) (lf 13355786375)) (node (lf 1351112876580175884) (lf 9371909845535072895004) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 999913480043151502) (lf 1153035862943596552) (lf 999913480043151502) (lf 999913480043151502)) (lf 17114783987)) (node (node (lf 1140973575) (lf 900819991971561526) (lf 1140973575) (lf 1140973575)) (node (lf 1098981675319574692) (lf 9371810779537410097204) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108007568553951382) (lf 134150351650836) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211529)) (node (node (lf 1237015) (lf 7822122127965194256400) (lf 1237015) (lf 1237015)) (node (lf 499741) (lf 1130537656821645332) (lf 499741) (lf 499741)) (node (lf 140752589668560) (lf 13959299128) (lf 140752589668560) (lf 140752589668560)) (lf 3195205)) (node (node (lf 352291) (lf 6715398552731947221016) (lf 352291) (lf 352291)) (node (lf 14430036103) (lf 1130512371275055172) (lf 14430036103) (lf 14430036103)) (node (lf 1908967) (lf 140748629147686) (lf 1908967) (lf 1908967)) (lf 3441021)))) (node (node (node (node (lf 1138823) (lf 878301992559493136) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 8265006119719660945432) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852041) (lf 1130538762775740532) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523735143) (lf 9002947964452679057476) (lf 8523735143) (lf 8523735143))) (node (node (lf 110511187370119) (lf 954857684640038947) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142328850567594819598) (lf 7822284272944942678060) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 135249326424076) (lf 1728595) (lf 1728595)) (lf 16510779624)) (node (node (lf 79724190736521) (lf 1008911880586788928) (lf 79724190736521) (lf 79724190736521)) (node (lf 855784546461073558) (lf 7896107289032050409536) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 190221820510282) (lf 130851950936086) (lf 190221820510282) (lf 190221820510282)) (lf 3490077)) (node (node (lf 963870386017198226) (lf 6715425569931664982032) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 17114341567) (lf 13288824902) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 15839313990) (lf 1925283) (lf 1925283)) (lf 3277145))) (node (node (node (lf 2483134469) (lf 783715955561054232) (lf 2483134469) (lf 2483134469)) (node (lf 11208532105) (lf 6715398554930970476572) (lf 11208532105) (lf 11208532105)) (node (lf 1044945627757707400) (lf 114358336749576) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 24696914000) (lf 140753327669318) (lf 24696914000) (lf 24696914000))) (node (node (lf 7453250302387237781643) (lf 900827139535339566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417361) (lf 9371756733043346669614) (lf 1417361) (lf 1417361)) (node (lf 12544308436063486623764) (lf 90169483231246) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 141304358953199)) (node (node (lf 29139004465171) (lf 1008922871206674499) (lf 29139004465171) (lf 29139004465171)) (node (lf 516147) (lf 137997836550152) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 936831191771381782) (lf 15101304989) (lf 15101304989)) (lf 3309863)) (node (node (lf 84122774184073) (lf 8265006115321614434320) (lf 84122774184073) (lf 84122774184073)) (node (lf 581699) (lf 90170355810340) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 15839592552) (lf 15906676933) (lf 15906676933)) (lf 3195235))) (node (node (node (lf 1543577607) (lf 1008913529116033048) (lf 1543577607) (lf 1543577607)) (node (lf 11611234443) (lf 8264961085922410414108) (lf 11611234443) (lf 11611234443)) (node (lf 14027415751) (lf 882780299661443080) (lf 14027415751) (lf 14027415751)) (node (lf 16443547861) (lf 140753462198382) (lf 16443547861) (lf 16443547861))) (node (node (lf 95118293049483) (lf 954862087988478004) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412517) (lf 8265096203806836424750) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254295) (lf 82473304375316) (lf 65426915254295) (lf 65426915254295)) (lf 3227907)) (node (node (lf 99516071190661) (lf 7084234350616960499728) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056363) (lf 698140415546802196) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 17181212708) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 846763051944411276) (lf 7822122132363240767512) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026930679425286276) (lf 1130538757541249062) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 140748494667812) (lf 16577798375) (lf 16577798375)) (lf 3162487))) (node (node (node (lf 11208417415) (lf 900827138327379996) (lf 11208417415) (lf 11208417415)) (node (lf 12684992677) (lf 7379481350381815316524) (lf 12684992677) (lf 12684992677)) (node (lf 1071978770662473870) (lf 1062977064535916552) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 17114783959)) (node (node (lf 9961448974183116652550) (lf 963870386754863158) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1098981675319459988) (lf 9371846808334429126708) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332287348821) (lf 936830091722686484) (lf 53332287348821) (lf 53332287348821)) (lf 3195149)) (node (node (lf 47832447000599) (lf 6420241635954756255760) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 738675561106538518) (lf 12685058221) (lf 12685058221)) (node (lf 827459) (lf 15972810808) (lf 827459) (lf 827459)) (lf 3211591)) (node (node (lf 1400995) (lf 8264925054926368129048) (lf 1400995) (lf 1400995)) (node (lf 48933166964805) (lf 1130538759554515012) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 936856480001851448) (lf 1925227) (lf 1925227)) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 954870333050617872) (lf 1204363) (lf 1204363)) (node (lf 30239724199943) (lf 8265105198911463276568) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912455614661) (lf 7674512142180183867400) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773485231) (lf 129755526135876) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 110511187370117) (lf 1008900885470511148) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040452263) (lf 7822320301741961707564) (lf 16040452263) (lf 16040452263)) (node (lf 16309199059) (lf 1153012773467504652) (lf 16309199059) (lf 16309199059)) (lf 2056435)) (node (node (lf 14026940557) (lf 1144019866924638272) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974220062870) (lf 8265096213702441074752) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056413) (lf 6125057705276382412822) (lf 2056413) (lf 2056413)) (lf 3440927)) (node (node (lf 1253401) (lf 7896017190651223769104) (lf 1253401) (lf 1253401)) (node (lf 1144019871287656622) (lf 1269848) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1876069) (lf 13959364688) (lf 1876069) (lf 1876069)) (lf 3440987))) (node (node (node (lf 4630814725) (lf 878300893584719896) (lf 4630814725) (lf 4630814725)) (node (lf 15637733513) (lf 7895990175650529263644) (lf 15637733513) (lf 15637733513)) (node (lf 876619) (lf 135249057988616) (lf 876619) (lf 876619)) (node (lf 16577880243) (lf 1107999865461997648) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559941) (lf 1008901984982138926) (lf 15944059559941) (lf 15944059559941)) (node (lf 1466419) (lf 7896026214343152943150) (lf 1466419) (lf 1466419)) (node (lf 134704470319253) (lf 108861181181966) (lf 134704470319253) (lf 134704470319253)) (lf 9445881521099734106334)) (node (node (lf 46732801155093) (lf 1144030866671910996) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564861) (lf 138004548091912) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 1062977065475440662) (lf 6510338135) (lf 6510338135)) (lf 3457325)) (node (node (lf 84122707067016) (lf 9371846788543219826704) (lf 84122707067016) (lf 84122707067016)) (node (lf 1630403) (lf 1130512369127571492) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 15973843054) (lf 15369543845) (lf 15369543845)) (lf 3211625))) (node (node (node (lf 2617368583) (lf 1144021517937393688) (lf 2617368583) (lf 2617368583)) (node (lf 15771984011) (lf 8265006121918684200988) (lf 15771984011) (lf 15771984011)) (node (lf 14027382927) (lf 7674737322161552801800) (lf 14027382927) (lf 14027382927)) (lf 2023543)) (node (node (lf 95118293049477) (lf 1008905279020490804) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 9371954891426951331886) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 91269397528596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326211)) (node (node (lf 117108525670533) (lf 8264825971336519286800) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575917) (lf 1130493676355878932) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818512) (lf 114360350015526) (lf 193520556818512) (lf 193520556818512)) (lf 3522875)) (node (node (lf 8117414155484147122316) (lf 6641602569237720039448) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736550504451858498) (lf 16845045816) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911015) (lf 140753327390756) (lf 16040911015) (lf 16040911015)) (lf 3309943))) (node (node (node (lf 13745036271623) (lf 963856087936163868) (lf 13745036271623) (lf 13745036271623)) (node (lf 15906349229) (lf 9371729710346070769708) (lf 15906349229) (lf 15906349229)) (node (lf 794705) (lf 78074720927756) (lf 794705) (lf 794705)) (lf 16577650871)) (node (node (lf 11745222795) (lf 1144014369366499382) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508519) (lf 7822284278442500816950) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348761) (lf 140747421188116) (lf 53332287348761) (lf 53332287348761)) (lf 3457297)) (node (node (lf 5838659591) (lf 7379472327789397770256) (lf 5838659591) (lf 5838659591)) (node (lf 4362592311) (lf 1130511268676403222) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 108864805060676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457353)) (node (node (lf 55528894341157) (lf 7379508360984463310872) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874311) (lf 1130537660177088582) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 129756331376696) (lf 15906726059) (lf 15906726059)) (lf 3473791))))) (node (node (node (node (node (lf 548871) (lf 734172510832263184) (lf 548871) (lf 548871)) (node (lf 88255274414894044026257412) (lf 7084369463003828371480) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852101) (lf 16846258264) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307833233580) (lf 7674737355146901635140) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9740205138888510980100) (lf 1144000075715338268) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 9371756731943835041836) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416017) (lf 9395699724) (lf 5436416017) (lf 5436416017)) (lf 17249001717)) (node (node (lf 44531361898509) (lf 954868685058244672) (lf 44531361898509) (lf 44531361898509)) (node (lf 93694038668630720082395158) (lf 8265042165009354391606) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287234073) (lf 10066788374) (lf 53332287234073) (lf 53332287234073)) (lf 3277077)) (node (node (lf 100615582834823) (lf 6641611572038928285712) (lf 100615582834823) (lf 100615582834823)) (node (lf 516151) (lf 140754333909014) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 130855037943876) (lf 1876131) (lf 1876131)) (lf 3490125))) (node (node (node (lf 7158066364012550996100) (lf 1008913528579162128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 6715389547731715719196) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147913) (lf 675614716802023432) (lf 128106595147913) (lf 128106595147913)) (node (lf 1144045712696983726) (lf 936857580050448454) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7379382255801213173892) (lf 878300895061114926) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433773) (lf 9371909854331165917228) (lf 1433773) (lf 1433773)) (node (lf 1744981) (lf 8560226075896518934540) (lf 1744981) (lf 1744981)) (lf 3113020)) (node (node (lf 10134659219) (lf 1008916274136809539) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 9371900862525073948744) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 936831191234314262) (lf 1826971) (lf 1826971)) (lf 3195173)) (node (node (lf 48929945346057) (lf 7822239221555506102288) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028284) (lf 16846323828) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564517) (lf 17181573200) (lf 7852564517) (lf 7852564517)) (lf 3375457))) (node (node (node (lf 11074117765) (lf 864780748853870616) (lf 11074117765) (lf 11074117765)) (node (lf 127554490237064) (lf 7896017197248293535772) (lf 127554490237064) (lf 127554490237064)) (node (lf 5033730061) (lf 1153012773199069192) (lf 5033730061) (lf 5033730061)) (node (lf 7852679221) (lf 140753058463832) (lf 7852679221) (lf 7852679221))) (node (node (lf 24740957888517) (lf 864790088797028387) (lf 24740957888517) (lf 24740957888517)) (node (lf 16308936883) (lf 7896071250339426730030) (lf 16308936883) (lf 16308936883)) (node (lf 990909030104334484) (lf 135249460641806) (lf 990909030104334484) (lf 990909030104334484)) (lf 17249067201)) (node (node (lf 99516071190675) (lf 1144031966183538774) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564843) (lf 16845471756) (lf 1564843) (lf 1564843)) (node (lf 1040479) (lf 108862657576996) (lf 1040479) (lf 1040479)) (lf 3391797)) (node (node (lf 1269899) (lf 9371954874934276915216) (lf 1269899) (lf 1269899)) (node (lf 6778691653) (lf 1130538757407031332) (lf 6778691653) (lf 6778691653)) (node (lf 7047274567) (lf 17181818990) (lf 7047274567) (lf 7047274567)) (lf 3375473))) (node (node (node (lf 9597689991) (lf 810737553593761820) (lf 9597689991) (lf 9597689991)) (node (lf 1351104630041640972) (lf 9371846795140289593372) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966907023) (lf 936823495189987336) (lf 14966907023) (lf 14966907023)) (lf 13798732086116386258998)) (node (node (lf 774704907479523460) (lf 864791194952532022) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 134702859460757) (lf 7822284277342989189172) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 9932832788) (lf 135804116066455) (lf 135804116066455)) (lf 3514795)) (node (node (lf 7822230218758660702340) (lf 6715317483540607893520) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499765) (lf 1130512368053829652) (lf 499765) (lf 499765)) (node (lf 123709958095056) (lf 17181229094) (lf 123709958095056) (lf 123709958095056)) (lf 3522881)) (node (node (lf 1288081174635397134) (lf 8264916047727113371672) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 13490512007) (lf 135250333057080) (lf 13490512007) (lf 13490512007)) (node (lf 7047274569) (lf 936839987864404006) (lf 7047274569) (lf 7047274569)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 783715955024183312) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 7379562404179991855128) (lf 12148056197) (lf 12148056197)) (node (lf 48933166948361) (lf 138004683128942) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 936856480538820676) (lf 1957999) (lf 1957999))) (node (node (lf 84122371432583) (lf 810742501865848876) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142328850567594852390) (lf 8264961094718503436332) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15101206673) (lf 9395961868) (lf 15101206673) (lf 15101206673)) (lf 140753999134952)) (node (node (lf 1225023080250851340) (lf 963875879145463872) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135801968418967) (lf 9371909859828724056118) (lf 135801968418967) (lf 135801968418967)) (node (lf 778323) (lf 10067050518) (lf 778323) (lf 778323)) (lf 3391773)) (node (node (lf 118209782145159) (lf 7895990169053459496976) (lf 118209782145159) (lf 118209782145159)) (node (lf 1040447) (lf 2056248) (lf 1040447) (lf 1040447)) (node (lf 1892515) (lf 114362497499206) (lf 1892515) (lf 1892515)) (lf 3359063))) (node (node (node (lf 2483101701) (lf 734172511369134104) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 7895981168451274506268) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035209) (lf 9127264264) (lf 128107132035209) (lf 128107132035209)) (node (lf 202317522337872) (lf 129755660353606) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 13624254603) (lf 864786796906020910) (lf 13624254603) (lf 13624254603)) (node (lf 1433745) (lf 7379508373079091216430) (lf 1433745) (lf 1433745)) (node (lf 64327135043605) (lf 1153055654421626892) (lf 64327135043605) (lf 64327135043605)) (lf 1720444884563509310)) (node (node (lf 14161207443) (lf 1144024269602144328) (lf 14161207443) (lf 14161207443)) (node (lf 516157) (lf 10402988040) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 1153029266813255702) (lf 2056395) (lf 2056395)) (lf 3162407)) (node (node (lf 48932092846101) (lf 7379562399781945344016) (lf 48932092846101) (lf 48932092846101)) (node (lf 17248559293) (lf 2097403) (lf 17248559293) (lf 17248559293)) (node (lf 15638241477) (lf 16375513176) (lf 15638241477) (lf 15638241477)) (lf 3490145))) (node (node (node (lf 13221798021) (lf 954870333587488792) (lf 13221798021) (lf 13221798021)) (node (lf 3154468875) (lf 7379517370382741323804) (lf 3154468875) (lf 3154468875)) (node (lf 182524299526156) (lf 129751499341832) (lf 182524299526156) (lf 182524299526156)) (node (lf 13724904574675183108148) (lf 140753863868504) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 80999653353768227677749252) (lf 900818892459933748) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 7896107279136445759534) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 129751902257166) (lf 1761367) (lf 1761367)) (lf 3162371)) (node (node (lf 86321931657349) (lf 6346364587667236257808) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466523) (lf 16845488142) (lf 1466523) (lf 1466523)) (node (lf 1827031) (lf 15839035428) (lf 1827031) (lf 1827031)) (lf 3178809)) (node (node (lf 156134677913612) (lf 6715317487938654404632) (lf 156134677913612) (lf 156134677913612)) (node (lf 125908377182341) (lf 137999850078246) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986798663) (lf 9002758795676143108132) (lf 7986798663) (lf 7986798663)) (lf 3539313))) (node (node (node (lf 10134610055) (lf 864776894858919964) (lf 10134610055) (lf 10134610055)) (node (lf 11611234469) (lf 9371954881531346681884) (lf 11611234469) (lf 11611234469)) (node (lf 1071971074081079438) (lf 1044909887320686600) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 16577880279)) (node (node (lf 3154255887) (lf 900819985864613942) (lf 3154255887) (lf 3154255887)) (node (lf 1098981675319574676) (lf 7822320306140008218676) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108003719927611542) (lf 135249863294996) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293449)) (node (node (lf 1677910035) (lf 7895909104260166680592) (lf 1677910035) (lf 1677910035)) (node (lf 12953559221) (lf 1130538756333289492) (lf 12953559221) (lf 12953559221)) (node (lf 140752589652176) (lf 720952) (lf 140752589652176) (lf 140752589652176)) (lf 3293509)) (node (node (lf 417827) (lf 7084333434206809341976) (lf 417827) (lf 417827)) (node (lf 8486466154191170060422) (lf 138001863344196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 1062977066549182502) (lf 15638241481) (lf 15638241481)) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 864770297587589136) (lf 1204359) (lf 1204359)) (node (lf 125906229436549) (lf 9371810764144247308312) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874249) (lf 76974940848136) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927727) (lf 9076734940747651481668) (lf 7449927727) (lf 7449927727))) (node (node (lf 84122371432581) (lf 963864889196724268) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745452199) (lf 7896071249239915102252) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 17181016076) (lf 5839167571) (lf 5839167571)) (lf 17181884648)) (node (node (lf 9731956877) (lf 1008911876090257472) (lf 9731956877) (lf 9731956877)) (node (lf 1107989974220161190) (lf 8265042170506912530496) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827037) (lf 134150485868566) (lf 1827037) (lf 1827037)) (lf 3522845)) (node (node (lf 7896026202252887867526) (lf 7084360451406527102992) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819292335) (lf 16845946950) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 134153707094086) (lf 1990851) (lf 1990851)) (lf 3293529))) (node (node (node (lf 4630618117) (lf 878297595049787416) (lf 4630618117) (lf 4630618117)) (node (lf 15637733541) (lf 7084333436405832597532) (lf 15637733541) (lf 15637733541)) (node (lf 1044949476249747592) (lf 9127526408) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986913395) (lf 1044949469739286608) (lf 7986913395) (lf 7986913395))) (node (node (lf 1155085) (lf 963865988708352046) (lf 1155085) (lf 1155085)) (node (lf 12953428113) (lf 7084369475098456277038) (lf 12953428113) (lf 12953428113)) (node (lf 12544308434414017740820) (lf 91268994875406) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 141304358953151)) (node (node (lf 46732801122323) (lf 1008922877850550356) (lf 46732801122323) (lf 46732801122323)) (node (lf 516139) (lf 1130511267736879112) (lf 516139) (lf 516139)) (node (lf 14832803997) (lf 1062963871335710742) (lf 14832803997) (lf 14832803997)) (lf 3326247)) (node (node (lf 84122707067016) (lf 9371810759746200797200) (lf 84122707067016) (lf 84122707067016)) (node (lf 614467) (lf 137999715598372) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 130857453863016) (lf 15906676901) (lf 15906676901)) (lf 3309923))) (node (node (node (lf 2617319431) (lf 1143997876691820568) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 7379562406379015110684) (lf 15772000427) (lf 15772000427)) (node (lf 16040730827) (lf 8560172030501967134728) (lf 16040730827) (lf 16040730827)) (lf 16443547829)) (node (node (lf 86321394720901) (lf 963869287243235380) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638464533) (lf 9371900848231422787630) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 7674521155976508391444) (lf 65426780905495) (lf 65426780905495)) (lf 3260675)) (node (node (lf 117108257235077) (lf 7379382255796850196496) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227824150015983770) (lf 1130485979774369812) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457315920) (lf 11140530214) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391803)) (node (node (lf 990878240020267148) (lf 7895909108658213191704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670170696942895236) (lf 138001863180344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 129753378652196) (lf 15638257863) (lf 15638257863)) (lf 3211639))) (node (node (node (lf 13355901063) (lf 954852741669879836) (lf 13355901063) (lf 13355901063)) (node (lf 11611185293) (lf 7822203208151649861676) (lf 11611185293) (lf 11611185293)) (node (lf 1712209) (lf 1153049057083326472) (lf 1712209) (lf 1712209)) (lf 17114783927)) (node (node (lf 9731956875) (lf 963877534855512118) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 8265105214304626065460) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 140747420925972) (lf 48934106603593) (lf 48934106603593)) (lf 3244303)) (node (node (lf 3691175955) (lf 6641602564839673528336) (lf 3691175955) (lf 3691175955)) (node (lf 12685058205) (lf 1130493676490096662) (lf 12685058205) (lf 12685058205)) (node (lf 827427) (lf 16375513144) (lf 827427) (lf 827427)) (lf 3260743)) (node (node (lf 1466531) (lf 9371729699350954491928) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 1130517868967493702) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960523) (lf 107758045659192) (lf 7449960523) (lf 7449960523)) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 963849490866135056) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 9371909843336049639448) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147973) (lf 1062930885046861832) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943791) (lf 140750642413636) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268844169) (lf 1008900880973979692) (lf 10268844169) (lf 10268844169)) (node (lf 16040583343) (lf 8265042159511796252716) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 129751767777292) (lf 14295916691) (lf 14295916691)) (lf 2056427)) (node (node (lf 14026940553) (lf 1144021520621748288) (lf 14026940553) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 9371900858127027437632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 9002749780780306956310) (lf 1810587) (lf 1810587)) (lf 3473695)) (node (node (lf 13745439023113) (lf 8264952072126085890064) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 2056280) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 127557308317776) (lf 7852597349) (lf 7852597349)) (lf 3473755))) (node (node (node (lf 9463472261) (lf 819744752580083736) (lf 9463472261) (lf 9463472261)) (node (lf 1351817) (lf 8264925057125391384604) (lf 1351817) (lf 1351817)) (node (lf 614411) (lf 17180983304) (lf 614411) (lf 614411)) (node (lf 16309182643) (lf 140751447720016) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140957189) (lf 1008901980485607470) (lf 1140957189) (lf 1140957189)) (node (lf 3691421747) (lf 8264961095818015064110) (lf 3691421747) (lf 3691421747)) (node (lf 134705007206597) (lf 114358739402766) (lf 134705007206597) (lf 134705007206597)) (lf 9445881521099733975230)) (node (node (lf 46732801187861) (lf 1008923970718318659) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548467) (lf 1130534357481406472) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 1153049058022850582) (lf 8523620447) (lf 8523620447)) (lf 3359023)) (node (node (lf 10268885128) (lf 8265096187314162008080) (lf 10268885128) (lf 10268885128)) (node (lf 1663171) (lf 137999715860516) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 16376496244) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260777))) (node (node (node (lf 4764852231) (lf 774708756574732316) (lf 4764852231) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 9371810766343270563868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845521) (lf 891787498916200456) (lf 16040845521) (lf 16040845521)) (lf 69826975260759)) (node (node (lf 6346382602072256233604) (lf 1008913530995081268) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93091568025198314593337364) (lf 7084369478396991160372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164807) (lf 9932570644) (lf 135804116164807) (lf 135804116164807)) (lf 3350935)) (node (node (lf 117110136348821) (lf 9371630615761105649680) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575901) (lf 747682760227078164) (lf 4362575901) (lf 4362575901)) (node (lf 193520556769360) (lf 11140792358) (lf 193520556769360) (lf 193520556769360)) (lf 3350935)) (node (node (lf 157234323701774) (lf 6715389545532692463640) (lf 157234323701774) (lf 157234323701774)) (node (lf 12027664485213765386246) (lf 16846258232) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781959) (lf 140748628885542) (lf 16577781959) (lf 16577781959)) (lf 3342711))) (node (node (node (lf 40133315338247) (lf 1008895937198424092) (lf 40133315338247) (lf 40133315338247)) (node (lf 15906218125) (lf 7084360466799689891884) (lf 15906218125) (lf 15906218125)) (node (lf 6510223377) (lf 81373255860236) (lf 6510223377) (lf 6510223377)) (lf 140204310421687)) (node (node (lf 11745222791) (lf 1144021519950659638) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508503) (lf 7896071254737473241142) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106505241) (lf 1062977065341222932) (lf 48934106505241) (lf 48934106505241)) (lf 3522833)) (node (node (lf 5838921751) (lf 7822194185559232315408) (lf 5838921751) (lf 5838921751)) (node (lf 4362592303) (lf 137998776336406) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 114362363281476) (lf 1892581) (lf 1892581)) (lf 3375437)) (node (node (lf 10773132750418740527108) (lf 7822230218754297856024) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453641) (lf 1130538759688732742) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 15838412856) (lf 16040943787) (lf 16040943787)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p27037 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d9e1c085411da93d967b28ce71ade06846874f659eca337c0d48cd49ecb06bc0d18d068c1b049c0b046098a66159a2c0c60d0b0218227b1c0c51ec33bb41348f5f8fde1cf63e6873c816711cc23580b302013d762e385e89eb7092c1494f598b7a086225dc4bb0a613d5e1cb83149eab049c0c94f538afe16043134f518d9615b273ace7505253d3e2da8e9c9e9b057c1774f4b815604027a4c54f0a613d1e05580e29e7b053479e4f4583e608c62f082308adf145c28d846a87b30eec29983d88adb15bc28b856c9e8720043aec33b0ed21d727a0c30b1e7f1fec3a6c7e10e993cf629b83aa93ff12b44ff41db8386076a35cc6b91e770e4c3134f398156038279bc1c7038603823e8c7e50fa13cd60fa8255004d3cce35a86269e630bf41134f2f8dd61b46368877307c13cb600c859a9e57174c1f0c3b507c13ca614f86b90c4d3c9e1da806507c51f4e39487c50fa53c9616183569e4707cc2ee859a9e4339ec3754f1f810e1c9e3938f1d8fca1bb278dce7b0f753c663b987e30dd53c5e5f282d716d93c562588f138fda1e2e3f0878a9e231894080846c9e1f07a401a85a3040d3c3600487250fc61b3a3f4c37f07451b863f486e10f52156a785c3610d453c262e28f07876a0f72782c7e30ee5080e0f482029e0701a40534f0192b605fc4a94eff86ce1a8a77ec54b0acd3bee16b85a30072081277cc5a1081a17a277bc3290e5e1f8c3a740e7824e058a072c0e5001a039a76aced50ab53bd634d85510d061afa779c38702e2078a778c3950d3619b436386be9ddf0dfc7704eed86d61a9a775c55d1dab0e9c761c7af0f621d92662c54d19893ad62808556998b1a6c3648cbb872a1b025a7c4dd0dc61c723cac55b095a07320b5c4410d3e154c30d86c1068e18020b2c165001e05aa3a9c04d07a51cb605780e28e17157436cc6b10d87397c3d342998fc21c2a03fc39b1db501f62d783d0800b015402b805900a6040c03f807d1d860a6465e8d0b1ab60a6c36185c100091b4e2d18202800b08ec6c98005000208cc6a386d31ad51b0e028823b1b2607cc0028001046235ac11983131a8e36642d185c50d850a66085805500a60a64686845d19610a66085805900a60a6436c8cbf1d6a368a36cc29900a6117422d8cc485333b0c085807d00fe040c02b8053000a000414c8cbf1aba0a6c11d8d9f0466170c6b68d490da7168c361c5e90f7a1efc36986d90e4e1d4c101832b04c20c461cf82ba8533015c02982991daa08ec22e8cc085333b0c03e807f00ae014c14c8ed50b86179430783bd00a2178c7578313062211745a78b4d1972331c39683ef08aa116426784e10d8614c214ccec300fa01fc02b80531daa0a6c5a68b4f0532178c2e185e50c1e0ef40288cb90e5a0fbc22a8459099e139c2708531198e1b0e361879506560e7c34b85630d991cb620e8cbb0e5a08cc65a44bf863213b4161849b02d112e625c84bf0a611e563a787530da21b643ea87bf0cd215cc2f44007800e00043ca4ee985960d5a773c6590d293b9616183169dc701340b34ee186c20e9a76fcec70ea13b763f187ba9db71a6c3614ed98f8a1d4a761cec305ee01fc02b805900a601440028001197a356c14d81f3046215fc2c485c10bb208cc6c98d470b4617a43de86d30e4e080c13086071b293b0e085805700a63b0c6ae8ed588ba32da761c2f70216014c0288eaf1d860a6c65f4ec380a20bdc757805700a63b54761845d054e330c76bc5b50c193b5617b80511d5e01fc029829d053608ec1198cc519821cb465a4ed387760f62768c5b507a13b3e2da83d89d973b2c2f44ecd88aa116427085309d973b1c3de4ec98b7a013c1ea4ec78fca1c9a762c4ab14311f0e02582e902cd1cb62e185a1000a00042f480c50f86080c36fc6df0e5902d60e380b48f2b16842f48e9f07951e4e3e287948e331e4c38c46e98e46157437487b29d733ae438c4ec399760a6c6ac4ec18d3608c42ee85e10d853afe0f982309d7b049c0c847158a6a1c5275dc37903b13ae63fb87a69d6f05740a6802682af05240ab802683b314dc0ec4eb588c211a46c74eb39d4e1572758c69b0aa618943604eaf83e6178c1184ead86e20ec2752c1c31d491c1e3e287069d571f943b6478f8fee1e3a754c70f0f511cee3f5873a9d4f39a43d447938fee1f9a371c6e30f253a961b981da8edf1dbc3d2872a9d4717cc21c4ea18be61a5a74fc76d0fca1ef274ec5f90c091f2e3e586308e931d243f087ec8feb1b9c3f847cb8fea1fdc3e346e58dca1f2a74dc3690d4d3a6672f87e6863f0c7c74bc34d05493a560fa81f706ad3a4e3b1870f8fd61c3a748ce8707451d1e3b187eb0e8d3a3e1df83c10a613a3624b84dc9cd739ac31a4e8b85863a26129837506ad3a1e73487629d0b0ddc0a883aa9d07076c0eb837702cd3a060ac81c09cff16e41eb4e7d8e4a39ee3f1872e9cf30e8c3b3c6e90ecd39d673a86b09cef024c0c381be9ceb1ff43a1c7cd0e8539ce14987c70e7f1fdc39f4e71824e009a737c49b099139b631886a71cd71f24734c7eb0fd1399e1c083a703ca39963b08e638fee1c62730c7ff0e431ec43904e5f8fee1fd272ec7f50fee1d8238ac37903b51b9e373871483b3070c0a981d88757070c0ec43a987560cbc1d44e5b86be073272cc5410702078a72bc0a503810d4e30083530a61) (q (ReplayFast.packedGroup 6 0x3d0c35650198b923b2e77d85a31d95405e2a784e8a02b3b1c10250038e0e1ca27fbc5c91fed1cde01e83cb040a129c39b42a38546177475f4fd5a0063c1a031c0631fa9404e2ad87450f51404616182eaa01f096c2cd500d8a4214a4238500b8cb2195c76945f98b5617e2804c4c31da5401e2c48602a00b0e641ab50038f261dda800cfe91ed53ffe3878e5a9f7301847dc4ffd84fe16027fdc533098d3fe62aa86cc9fef16842f44ff58b42089a6e8cdd30d0e374236ac59f0bd103d636a80f49fe7010c37b4fd386e60eaa37bc5af07a91b5637b86d49f93148c2b34fc787aa0f4c2dc84c89f4f351c6a584d31a0939fe2618e7e9f3301b43f04bbb97762ef4298431f872e0c7a690c2fb05fa34827c6c5c9044918e634c86390d2d3e262da83d49eff1484294846c9ec70e5c18b40d181a2009a76ece691d353b0629a837703b53a0e362856c8fef14d40eb47eb9dfa152c7f547e58e0e00223f1c5e307dd1f862eb83ee8fb73bf42a58edc8f9b0eec7e447c580ae3dfa3dcc4051f111ede0e18e82811b172404647b180ae3f1a3d7c0651f311e961b58f628f4707cc76043538d3e0d4a3d0c36b04d11e7e2008fd28ed30bf47d3457780c215da369c3bb1f1908860f486d2840307a4100420783d2081a0ffc1e903fd08160f4820483d707ac11043e3876a0f8a112c1eb0449088e0f582228e071da438147238ed21c8a38bc7690e2d1bfe3b486fe8eaf1ec43ab47878f621eba3afc7b10f0d1b763af86dc8de31d7c37846db8f4a1b6a3cbc7a50f2d1de63d287788f0b1f343c2477d8f9a1df237ec7cd0df91b5e3f086d68e8b1fac3a247018fd61c023c0c7eb0f011d663fb8758824b1fdc092474b8fee1d2a160c7c505811e763e287da8deb1f9437a46cf8fc61b3a2bec7b90af91e6e3db857c8a2b1e8c28a47998f3a14523adc79f0a291d663cc85148eaf1e8428a47458f36145219dc75b06751c163ac833a8e031d5c19d42c18e8a0b02092c70102491c0e38281248daf1c0c09240098dae002236ac6d500111b3e36780088db71b6c00446dd8dba00227dec1c31f793e960328fa4863b0ef418e4f5983e23d62795c0651e551d4e1dd875299771a6c65d4ed187763b42767c3bb1d9d01f61dd807c8e2b070c38a4131838a04c2320c69d0c81097e0fa825e8d7b1a6c35e46bf8d361afa360c69b0d8107560e181d483af070c0eb41dd8386077210cc1f104310f4e1dd83d28c031a7c30043ef877a0fba166c1f7059912961e084a49fe30db435243d587760f521e8c3bb07a13f462a98fd09f9b177c7e64ef587323bd2757c0791d5d3b261dd8ec89f2b0d341a3831687bb171c1da8f9507b93fbe24d84e89f1710347c542278b9207ac78d82269fdb110c2984feb8a3611c27f4c5171dbb146c23641978b8e065c76e8f5c9d1716d47da4773872e3a2a39bc2cf02cd1cbe3af8736832f07ac1da872f0ee6089c1f182f7099e065a791c6531e4501fe2a8807e9f1700ec77c8e9f1f1502360468f1b9e3617a27f3c52909e51e263f587889f170ecc2d08f8a9fcb07cc1234fd5876a3f527f1c5530a61130609585308977130425d4fe183d60a2c11243cb87660f2a7efc1eb044d3ee60f585c91f713f7614e82309e5f171c797423180ea07cc18982309fb7171c1f04fd9805a06b40444fd781fa009a7eac4d307c53f4e2cf8f5c8bf717ec29845f98bf2180a7e8c62500fd19ae335808889cb048c0d1818089bf139426f4fcf88ce14c27e6c3bd00ee139c1f74fcb8fb61f14399808c9f9301341ea4fa780ae3e9a385c53f0e1511ce1c8831888df11bc29184729f8f0bf477b808c8eab1fdc3aa833a9f8b17c42cd4f9989a63e62384c75f0e113f0e2d58e9c87bf0ed41ef4f99876a174c7cc82fb1f493f0602080a69f4301947d08fa49f4f174404686370cd23e9c39b44cd8cfa0c6a265c4cb0a3213327d9c0651f653e867d087369f7f19f42774f9b9f363e421ebc3bb07ad3e667cc83e29f7b14dc0eb4fbb8a52148c27445778aee15c47dcc2fb044d3ede29484e89f6b0eec02483d49f673e7c7cc808c9f6301647d1cfa3011102360f5808c9f5f16342c780269f333e643bc44df89be14c27d6c18b037d3eae336859a9f53154c76d4fa78ebe1f7a3dac7e50f6a15f23eac7e30fa93cc60f58057011b1744798408b811600040464f1d8e1e1c6a3b6c25b06ad19ae78e876c8ccf19ac2bc86669f4b07ac2e982269f471bc47d0c75f0ef63caa7cfc3b50b9e13441f14f9d809a06f23ecc7c10bd109ee77b87d884e309ec13883569f373aac3ba4f998f4a1cd2368c6d10ed53e5e13f80e29f2b17a47c9cf050f753e461d985a509520f2a278c5f3086d13be277852109e13e3e24d84ec9f1b18e42dc859a9f1712ac1e54e7f877639fa7c4cf5d00b23e1e3e08f8581121bbe3d286ee863b177c03683ee86370c6c1a2831c9efb00fc08a8f469df707a477d47d983d63df237bc7d90ded3e0e007800b03213e0600581929eff07ac1128f2101113df62e48061044d3dee2478efc85eb19d433b819485e30bd419f82f09ef314fc1c78f778d5e3dd673081e29ee7153c1f284e89ee314cc7b7c5490acd3db60a9853709913dae2a5856a9d630e6c7584f6986c20dac53f41998332337c0d68d6e833306ac0d88ce6832b066400b81949aab372c6aa82dd19e1) (ReplayFast.packedGroup 6 0x15341cd8ac3135e03bc1bd85190a6a295c061836d039e1c3473181e503be15140b68b150cea13b28ccc7170fe61a9a8cbc6c50a9a465633a86bc9e8b01c47a25193872a26bc244839506f60e6c56189af232303bc8c7c541231b1ba40f2518b8c36166a8c4c36d039d461e06181ce9f5719cc7d5518585f20a323dcc0310b421ee42e385a11eba00c43de87bb1d563c141e584f922cd18ee01785a30f7104a6094863a8e6f3aac7638736a01301348044427884e3fca8c1c2dd0409460617d8226a05f01bc0cd4b9597222e741fa8b9496e305c45b84203807a16a41014f2d80363cb27c2d02f03563e143954ec5835a3b12817c5a9205d45fe8bf8951027625928bfc13f027a25328bec41d1d913ace75986a6a2f73a9c353429b80e20a6a8bcc27f01c945de0c581ba8537071c14d8100a2df07140e3916ea007169c16e900287c30fe41f04f1f9e3e080a8bac54703c91f9673283a482871f940a151738f4e15628b8c67509d13c660d384d31e3145be2c28587004d45b62da804308560f528b4c58722d145ae4b580cd12f945a62ca860a8b6f16dc3015151809645428b3c05907c545961dd83bd0869458e2e285e88da31b441e55161974616142c98602a2bf01648ad515d89a224ca8adc1b101113ebe0e281c71f5d451e2a09146a2b30e041d25157819a073a8aac1590379454e2da85b3098945461748218a29f14f429f8b22a29b4504754855aa2974504754855ca29314a429184eca28f0794136ceb90ab5099e136833304cd451672f8e63071e44140f2860f01d211d27f3c54f1fce11d28a1c49b0a9e0f947b984eb1ef319740b68f78a2830da406081ce896b125c27c84b4a27f19dc1cc913d8aa61afa89dc15105e144e61ae90e4a26f16cc30291358b22196a10cc5bb043144ce2a783ed08e944c61cd912f8cea154435f512d8a9e0614276512b82a63ef284fc377213d44a633a8fd0a24f423477651258266432a891c2290635430e86186a6a20f1a0c883512182a6131a88fc189037d44762a686c507361b0288dc5351d09397672e86aea2330e5436490f8a22f1cfc146511584961e92889c6cb20dd44461c98373221f1b2c1d850f78a8e0e3c33190f6a21b092c0668268a2173f343f18316a1bf437c3f651098c324412883c18b063144161c785470d61440e2a68568a2030b443aa50ff8c1e39b287ec4430169427e0a881d4a0db04cc84f503d86d241b43268717207943ee29a8f7aa09f092c82750f986de0ec287bc17f0d6639840f350f58eaa1ce413250f38a6a3daa878c393076132ee2a98cbaa1df19dc35f50ed818a113a0e5c7f5039543ae299906ea1d31b1c75850e786e60ec2872c24b04d1438e2a686c50ad14386326874881b314d4362854d01b1437e3c584b481ef110c07b50dd8436197418d50db845a3d5a86cc3830d5d435e1b390d58c9a1a92869c6191cd90366247856a81a7036406950d184120baa867c6190d61034e0698026a19b1b1484e40f781ee02d2865c09f0381432616182eea18f3a1c35250c58b6a0f5a861c7570fe1430674886a4a17f19740b6831aa17b0e8c85dce870d4d42e63af844a9e7f0c2c79f86aea16f14cc7bd50b58a6a4242859c159099142c629a87150756011406a8145004d1d261b38748a15f1d3438e50ad8b720f5224fc379215904c624f8130a15b14d483450ab812606fa854c36d0d4d429e0a882eea14b082417650a3893613aa850c3eb0b35427e32182eea13b123c2b64f6b891e3daa84dc13305e142660ac82eea12f18643e55095894a415a832c58320c9424e29a86cb2123152c2b4508f890239b2846c7f10f0e155a3a4c7490d4d422e03b8ebc8f971f2c35850899d36421e7af8264a10b0e3c3578e6103c9420e09c81cc8e931d2416f50818a22113a83fc15f075541f674c86a4a0f71d5c3ff50798f1612c283bc5351fa541d633186aea0e71b2c8355071857e1d52837c5490ad11d6e3ad844aa0db0d8c066813f039541ae29985688ebf1d7c3f8506981b6076a833c04d1f1141962c88602a0c705b432e83189d4b14d475250618a6a076a82fc3910761417637e871e9e33015c20185d301123c641f1505b836a3d527ccc4271f31416681d82d9206d1dbe01e903b0ede3e4282bc04502d2070c0e98530a0ab16bc3e64e7180de39c212fc25f06ad0a8e03882a29f1b168c01786ed0dd63b1c73d8221040a3e341b1824b0b92015c7c68fdf057e0e14382c2930e861c12829c54d0d7d19ae01881b10cd63e42828c5c90bd1413e3aa873904d141363aa87e70d45410e16b81fe8b7b16f4821504b8e4e081239bc5a90e6d18ee31d82cc89b31e4426c504980920f4a823c5bd009e3b4a12fc5ff04bd41160188088825704ac2525043809e0f5a801d00304091f6637787d8a0830a2c7c6503f8b5e10a47da4e7f809a39fa3adc7850eb540c62d790309f9f11947e7503b85b240ea81ec7f30d5140ee2d38204a0730b0c18c50379dbe0ca2801d003028540d62e68224a067173402b81090516021c7908224a063107c1ea502f80760b5c102502d80c20bec7ef502b8f161e62810c03d07ee40841025029a02a1ef2813c2c3072e0c62812c51709d9408e0c28130a0433b1c3de8f5c9e93126c7a4501f8a42159a3b8c03d0b52407416b87710dbe081280ec4ab0795406e32c84ca9e87))) (q (q (ReplayFast.packedGroup 6 0x244e9108b17090e245c4898261059e040c89d86430926352435087e70fde398c37e86e503be043c31a817702f602ec786528da4422b24077838b041228548f8871f0dfa1b94240811100f6091c2f28634a51717cc123525d86da497237fc1110c661bfc3e752898cba1aca926c395076142be07791dd0c32493438f4e619cc2433a186d0af06194a16161904306ea08543299284a50f18648ee8e6122094a1612b859b0ce208ac18b525f8a86433a787c36124bd3a3627c8e8c9e1b3c3c01a8f0c861705c418552078a6e481a941c5471de54a067bf84eaa4f30b0c10a87730d3a49e293fc37d064a0e9293ec7d30c9d49ee3418eda8d5b05b48e9430986121ab293cc2c30ee60e5c34f91dea4ef19640ac82f0a4eb195c10882f0a4272a942a2921284b7096c90c527387ca10ca733c5451ccd49c60fc82eca4df19747e8430181de0c02936c0ef15a1431e86383a6a4d747bc554526987ca11ba933c18907d213ba932c3c508a5418e8de906303c5498e0fb9216a1a30b0c868525187064942930c7f52311497e1c191eaa4bb39a438781cd1fe204cc3219222a4b73bbc92cc76324af39a492ac3610d4d494e0a890d084af1a7c12b8356842b0dd410a865705d948ee91d86a48603398c39f83010ea947762a391dca4a31f9c3f98e79a36639e2927c24b04c949363a18294a497085432b82f0a477190c821416b82d63eaa8fec6431e47126c7b6430986720a24184467ba44247f433d923b1e462a6488a91fb1591491e1c581e4a477491c312924724763f42924d1e50e3548ee580924707363c8c54c869b0cba0e1c03f8b210a8a05fc0f1871b0e3a1c3c91d874d2282092419c8a5d061a070c1bb815104360d5c15282c5014a40bc0de52479e46491654c9115159148ee1b5873b23ad3c8e79191fb220f0b0c8838b210a8a0e6456480ef0716079438f87430cee0c5c10d829523ff183c7d44f23854e3c8a7ebc0ff1fad3a260e282c51d113c8e48c923b0c3647fc1048f22a4870db491981cc9e4702942f98695048e195c791523b8aa60dd491d8edb068a029410490430be60bac32c8657048e05547578ed3086948ee5808ac90aa603bc1c3837524761b041a280a504120bac099815114ba0db40e6870d1cc6077c920c16d037d48ee32e83870cea1a2c590854502fe079438f871d0e861d34920821b247549061468339061947fe48a89190d6a47fc7d5523f8bde48f632b8694a3ff195c8ff523b814a08241235239857a48de0fc82eaa46b03bc1c591f4a4671fd47f852318e7a1c4a917c26f05d948b67a5800b1e8d48ae29c85308297052c0ad8026a45339941d34f4d86ee3d3289cc0b72271489e2f98694a44b0d848f5522384120bc2909ca8f24262a92910c361243f0e048f5521d88821604300521b82fe2872505c34d06820bb2320ca0b02e62c32163c2c70c81228644e88a10b3501fe33a807ea43311043005217858a009a90ac6570d210c06146830103bd1a0605b81dc8cff1a0433f521382fe078a908c3ab2422076a807ce95201e0d5a907c37f241d484602280e2a41f0df455f51dd81de0792179d1dd05e548363f28ef2a417154c35e52098c1e3b6a903c15f03b94816311859aa3fb47f433d467f8cfe166a8e1c5372385480e2f98434a3fb2bac1b091fd1566480685d8eeea3fb47f457551ff8d321a4c2f78faaa3fb0d8435387f30ece0e9c1be8ae323f719dc7e851f986fa3a428fbce7d1fbd47d62a281e4a3e71c3c8c351f181de05c40ef51ef86c23bb43d287f3066e1d9c1d351ed8d9a370a8f5d0bb074d41fe1bb907ea3d305fc2a281e29cd7120473586a6a3cf0564265467b964a1b3433d91d8a3cb39a435351e39d361fd48a0467b86c219ec3f9876723c30e041d351df8b3619c41178316a3bb0d3414151db8586410a8ecc5f30d3119ee32186a48ce319c433d859aa3af031413451d58a9e11c28e9c3e509dd47461c69096a1130db484447b987ee1ee2762c40f1d89473e1b090bca2b7015c8ad515f8806457a810c5a920413fd62068ff4a38319648e051cd8b720f42867c38d219d46be29b91aea33714f48cd51838b4e460a1f0c05907c1441e1cc9106a25b128c89650a789364482842c547210942961bb90a6a1070d94841504386ea4292820c0392085407602b9040807700ec80e4f9780923e5a160c1ef0581472e1b49156a37b151c8de5075871241d2339c5530ce545e608e9178a0b701a482d506986f241a283fc53720fd47267488efe85c70dcc0ec412985c604a2804c5b920113fce2168ff28fc701e43f14f59809e3d628e3c38f1cc6397c2a391bd03c619740b684eca38b11f42ae51c38756076c0558eb682bb05740ee51c185863d328dfc7671ddd46f61c786aea0db0db43878e69039a41b47f851bb827646e61b681cca36f08a47ab50758a8641d28dac54d07321afa8d9c5471cc6397c0f182ff0d5d46c629f855aa35f057c32c84c8a1630de485851ad81b6427a8d5c67706312d2e29e855a96932d2c5a48530969f2d3c0f143039cbe1ab41818754a353079482e8110a34f11c428d8564a34b0ddc0ec4143815200cc0a151a38a8a05cc0f151a181d207928cfc55b233b1b0c357519b89ea3a32859c5170a42196485946738c4219cc35e5193872a464c58b86c523360e548c99103162d466e1ca9193162e) (ReplayFast.packedGroup 6 0x3e3c550413586da1c348c340bda3c60c4453d829b150a0db495c80bd262a47ca05ec39501de0a6c5428a8f057e0e1c44f889b06da1b1c883912f24261c6c38f870f1cd21c043a19189039a093c1288291017a04d410f821d0db61aa432586470f350c468f1931706220e041cf829b150a0db41d391fb0ec61b349868d7a8623040c1885317a3c62a6498b82ad15314c5e8f192b9227b0e6433b86c722794c56547832115314c361b6930ca5d70b248db51f3a5d60ea48f98762a6270c5c10d828e9e830e243318f4120e90a5e1b39186852b0a5c7ca4291852a0cdc14853118c861a4a987c54f1f1d4c363878e69039a0b6c7f8530b85ba3fc2984c6550d314c1e1b2813f0399438609f90e0a60b0df41d251e9870e47a2981c70f03994c066598af8a5ff19542cd52fd8a8e078a97dc01f0022038297cc3c107761312023c047008a0baa97bca1502e22c0297ac35d04c9481630e9204a5e711d41f28492a5e3002c0b152ef85de012c17652ed802a002c07152e78a8e0e3c0f15175871e46ca180c38f22e90a6e180829b23f64b9a975d1e315313dde1cb82291eed4b861b5870d0ec245049608a5c8cf71d848948e6324250a6e14d92e10cf62a3c580921f86d6487a33dd2eb06d64b8433d830125ce0e1c8f5838706d6285435387e71cc6468c8948b20a5d74b8414d9221153119ee97092e70d560a6c1678103244219ec58b84870b02124c6d0475f88a61d7c77652e9874a399494152e785364b84972c6cd25c716046e152e1855a0c0296fd1e314b9426e321909aa5bb16c42d682f0a5b70f94940c54f2501417682e81dea5b316cc302421782b6085c17842a18d6a0a8296bc25921f94b562208f48a59f198c35952c58586195c32991de8edb1a7c3b642a185420c5a938c60f220949262518530a30b0d741d351179cc61cfc0ef828d02da32d610d831486034b3c18086c71969303e30c8c0ea14311c4237844121413d3632c8f4c999b196429b92d4860332d4962837705361b3495c8ccd07160dac18082c307221a9c3f387ef1cc61cf488b924f0c8649c2180c24b07160dac1809184999b0a6c95c8cb50d9a2b741b58ccd05860e448319184999b2b7414d92b906d64b14666854f25b2492496b52d99d0a1a9c28c91c70fcd4b5e56e89f525062afa831c547071e398c72f9062a1df0e6487752d385d616ec1774cb5996a4b3e14d810305754b2e32e84f2a50b0ddc0ad82f1008e07528f8c36b04d23d7e7af86a8996b4b141bb924d196946163f386a6996b4b141bb9185259647c41c59285053632d495c51f185364b141bb92b906d6461496589f515ba151c96792d323e14b560af8e6ea5a70b0c7bb823305d94b3e1c891f1957e49247795185a58a0ddc92692cf05364b141bb92b90c864b4c65accb50761445e1b580ef0496077c0b692a10d52086c88b87e6996b0e2c1c891f101de092c0ce810306d632d40b891851972341c0378f4b1d7a0752969cadd06d6151c1c786a30fce398c72f928303c646f455f92d182da197423952cfa59e27d41c59284a59f4b141bb815121f20d14175823f03814ae695c8a7a86771c8419d52cd818a099a965d0a5068a43e28f8d1dd23e22c42964d05d02194b1e9188268a58b4af414d92c3947e445451852c187060e9a95fc06f03210c261c28e5f0e960c243aa52bd86da461c95dc36d23311e861ca86c721f11c4e060824b0e250c06731830123ba2c42239c2c308e51c4e8a087130e7a1e8295cccb31551461638d871f0e021d0c8c252b78a56147426352b59d260e92959c4931b4d2d3e2a28b4ea5630d7c957c13b03994a460fc9290a55b061c86d5285a50a27d2919c5dd0c4d3dde2a3838f05860c5c95085d98cba05b47bb429b853617641c99221072e2c041cd8b25068a0dd4104904305d6190c9198a1525061c6c955ce690d414a3606a80b49a0b0db48c345d9a4420a6c9558395159203bc1cc8b01068a0dd41678103251a3abc104904305d6190c9568a1502e2490475f8ebd0afe17646588d0b1a2234140809021001a342432c8ed2a51b488414d92ab072a0e64580834506ea082482182eb0c864a34956d22105364aac1ca923382a24ab49198a5ca55b04cc0a891b914b94aae91082b3164a32cc56452a9894219bc32982c685370a9c14d52a78c4a0a927bac38f0a8e3dd488252a59ace0bf46bd52a386da4792950c2c306294a7e240844ea53b068c610529b86ea056c06e81d4a5331f9c72f9074a52f145c28d8474969b01a40c842f985f22d3294ac3e52527153c235529182660baa947c00d020132d665a8abea50b4a1c510518b894a14c2883c60f197542be25681428ce7154c339918b0d813d0e8de83051aad333655f8ad915ba33062a2838f20ea05fc7ba4cb5962232ce1c5928685c30b841ab4b4d870a0bf41438f429227333417d8cb28f470dd4109815b05d50a6e91082b304122b24489821b047608e41c580ef215e2c9414d819d220e3abc2a987a300e2330465e8cb50c76306214dc2b324422b241c58913043642bc59280ef122a24640818a15251e4a1414d8b4ca51f2b240778b0102e2154c3d1924180e201d46584913a4420acc564838b250e2c944898b011e1b0b0c33b831692274884564838b250e03bc10482cf251a19ec58b84871226297492e86fb0e3604440ef807b2481)) (q (ReplayFast.packedGroup 6 0x1b642ad536f98aa1024637536d9cfe0baa0e7c369039d4dae0c58fbea6d34da449284f512414da627d85011265408e0a39022a6cf16e4769531f81de4c7a9b2c38123454d8e55b8acb19822b1a923c0ef248d4c6e2a784ea9417402450545218a424c6a9a5c07707dd31f663e855c8bc7178c2cd46019512330454b4485a696121212ec25d0c010bce17983d2a6a34d3c9a853618a7e3baa9a8cc5526a231ba9afc57f07dd4d761b481cca33b46742ae535b868a0cf4176535982a207027dbcfb708e94d5e00e800f01c54d5626883dca40f0ddc90353538822383a242c48512ad4d3e9a78e1b07f238b29a8c3f718bd4d3e20284111c114d367e68694a5830d84960534b8a0e14044ac534992aa140c4d850238946408a38bd1cb0e2e1fcc77653479d920f443a985b905e116c62d685b105d94d162d783d6841f083c02682f0a687297c06189b6a6834d0450884fd16354d0628184f51425431e1c190c6a67f3abc12342f3809e0bca8cfc53f233d012602481d4a4c70ddc93182ef05da07c40a54231846213a299ec38b04d93f960f88fe4a677150437481e0a0470b14811533981c2041a99bc00d0016040260cce271c6e101463341079832041c64681051869041e0838109182d31f675c81e2983332fc63e810b183109b62a0826d03c5401634d82c320094cd6030918085e70dd4024804d05e54cce1f7858b09494cc624d8f4908aa13aa90bc37703863a5490b8356a65f1e1c2ae532d868a3b6a995c643218f0d84863532987160e1c55b518d8a820e048c6531f8716451a98dc52908e94c363c3855e890b140c4dc441b8a0e0204242841aa5ff0dac539528fa60e49b678e91e8a437005c0058168850f0e2c14350dd8a8a05fc0f346518ca24bfa7eed1cb1d264612359c5471cc6397c39f81e30d660a3c0b690dc84a303341284f418716468a756c1570381345615c8fdd0aa63ac4059899121de26ac4cf8395264e25c4756898304960d941c282bf0eaa43d438687e71e811d2e85390ce860f186468a42879cc61d2c3aa81df050e0c1a89ac49b238d429e74c86a69fbb0ae415982ad0166271c4c88619130629243fc91049f0b16cc7a2d1350c053a860c3822d06352afe0a981dc8c83486c32046a38a6e429a323c0311f0918f629b81da861f32d498d859a841b019c94780a682d717b434b40b38d463ac405940bd805e191a059c0b3017a3a847a240bd8d4602f42a980b30d7a183c31e8cc91b9a0a8c952931e81671a8c05e81030576154c1878675157e0834059860f0c364c347d5816b0be23d1405282471fba06fa7a2c103265249b2059c103016630fc0828c97161b09fc6e14abf8d4619d405e81030c7a35ec6648abf1e8a2c346b382fb1a3540be0968356841b03bc45e416b83e2083413c816a8167024c052831d092602ca586d31d205d2afe580836116190c3e05e863d061e2afa994c48725650c3e307829b061d4bde98e92be957f1a8c905829b0d460bd468d8d7b25ee496c55f40bd817a1a8c993c3732499486e0b8921a84bf0074164825ea64b14dc263470584961c12991c0dd029e0752986d30d12314c861f88fa0a63f4c34580430fa11e0d9c1b08aea825b0c3c096531d803a005c080531b9e5a0084080531988d211842184c998b72196a096c12d059918f689f86a2859b18f416641cb99320b6416b81cb1dfd4c5e28c8f72a62b0d9c7354e19878a3862975c18325d54bce1b0832121ae3a1e74387e8a4d7196484c52018312019c0df415d8a6e0de406e815ca20f0e2488351dd81de46a2826c38d23b90b7e1b8905e84c70d8c13182d905a24132134c67d032509361ad82de8173093405c82688d471a8c979829b15f20d6c93582a724022b72989c0e923c94c462a791c6957f2acc1908abea61b0d84847530ba1760ea2979cf0f0d454ba61c1835b23d54b8633784a109d14b7e09e84b4a59f092c1b1870086170afc191830aa3cb153c97991d49ccf003400e81668d471a8c5928cb315920a9c97145d9872e08a41c78547236e176418b46a385664b8a16ace690d461cec38082d504c929261b591e4817b02f41538a48961b399c58652c39cca4c127a0d30b039929267a092bd14ba28fc14d8a4906b6480265ac01f0032040233fc3990aa619fc30d8eda851b0ce415e8cb505194ae633a8f8ea4f719dc76d467f8aa6166c33f86211db518fe31f84a3059948c61c792e8a4270b2c18b4feb8a2e3faa212c425014d47ce00e800f01c11d26326813d0e91455e249846ca20f150c9674f41856602f2552c3e5086d2a3e1b3908e94d73fc432e931094ab0d9c35347f5a60e1fd486b489b864e4ad484147c58cfa1a5a354c339057a4c4a33dc1751e81192e164831886130c243f343119cc6397c180910501d20c42323c4030ba61f12188c60f05490a861cc927a8523175c2cd4251a1ca48c48ab424f84520c7a10fc34d054102f614d80bd14920d9c51892c3043e29541c38251049e4b7c1d387612252398c8f48a6a849f02f41274251a5ca093e15692c2843f28c410f91fb14dd087e2a3838f055a4b847318e5f03c646f40b6865d224508761cc8677026b1b1c35f40bd817a478c1888a8f070e0db409a821d153219ec1d3421d855a02f209ac29b150a0afc1c38aa90a8e3304552854f026a398c72f91b303c646f4870816d0cba) (ReplayFast.packedGroup 6 0x37cc40e89370fea378c74f884f126e07241de802500260eec21980a110aa058c09d8cf8909f4e1c40e8df3126e1fd474f848d1c6120767938e31103a12446ce8d6d1be6072401280131c6220741de83bb092210cc05081631fb63c9c00d8de3109e159c67285490346064c6864d6d9be6072401280131c6220741de83bb092210cc05081631fb63c9c9c78de3109e33940d78d6c903b37cc7ed8f271dee4e3c6f1881ca71f36742b18db29def3f6c77b8de3173e2e742a58e8e9def37cc40ed2bd103937ce6f98ef6a7170b0c8364ef7a70e3bdc7938e310b26161424686031b4145c61de83c122e124ce1de83c1126645c449e53879bda3c9c2a0855ca08b4af44164fdb9e4e38c43e99045091a3f6c77b5261877a0eec919c5f3014a10d27edc36d0fa21a9c28890b88fa73f6c3e983bb0ac2158c5c98b911d1d46463738133237141167938fdb877635fa793cf271c613e4695187a90a82156a7a3c38307493c9e23b83bb077a3c7e2f984309def4af44134e9f904e0a6c46f4e319c6224a4721c36d1c7f15043e84e319be624842c985850776180c6d58de31b0937ce1dd83c10a6637cc2638e2b8c8604cc9214df387760f049c54deda5461ea26f4d17b0abd379693090a89bc712a425592428fa70eec6c645a58b4e00f43e985a4810704140414dd380aa374a6ecc059005e3c7a6e9c02f034a0222679ccf31b5236741fe8d909a17374c68584d51b31374e26984d11a3133866e98ce1095233b26e9c4ad09563622692c4c7215a1322679ccf31b3e10046c74cf388260fec6c94ccb807a0f2a5bdc06316f532be0d88b9e99570db474890a8993b3e4474f8ef89937017c7ed43e18f763c142e383e09903016401681ab0111301634f869b053a48ca4ffcbf913fe301263dc055034a310a2f1c69f0d3a0ef42f14c658d3a1a6c2f083130d090a4634f869d077a0a42623c1171e8d16de5d2869f0b6d310e2089044984330142028b3a97372e7c2098b9a980319e427449ff87fa27fa5f6cbed07ee10045f74bed97f210345f64bf797f645b45fb4bdb97be45b45ed49ff980e45b4600483b8b724dfa3e8c47d1d65193e1b981d48b4b12a42d2864e8f2b13442e7866885270dfc1d3833305251d9630c870a8ea312248c8474f87021504775457986d63aca2bbc5411d65109e3b187650e1e39a43c387951fe104d61ca8134841f1a2c213820f047a359a107c68b041e109c2bb823b1bda103c62345778476378a213c68b041e363434586891e4e083c21383f107ea15dc7e68d9a8aef1a2c3448f27041e109c20785790aee090c61f45798d161a24793820f084e103c1228c7a8aef1a2c3448f27041e109c254840f0af20b642bb8245185515e634582451885109e1f88e1f1c9e09149c78c731c6200c49c38fcd1a760bec82c82411bb1083e79386890d1620ec2bc820f047637b2107c74f07e20fec20a84270fa21d447e68c9d0352083a3a8c243046e311a213cc65047a3792107c427082a0fc46238c430fc640c416c820f009a326c61081bd26fe27fa3a7c23b1bd115e641d868b0af2369a2bbc1a90aed15e63458db30d1615e41fd8d9a8af31a2c344883b0fa21d441f88fcd193a3c9c213857918e637640d285bd094e15dc16d905519f915e6345868910761f443a883f11f9a327479381a90af210547648d488af3109c345868910761f443a883f11f9a32747938c430b7a129c2bb82db20aa30822bbc2fb06521d3c2bc8e7b0aed1f467278e43082a109c63d47518d1620ec1f88fcd190232722bcc7510e9e1f4473d8578993b34e469d8415084e30aa640cf2705f6320264dd393037a120c5014c819e4e0fc42f8868b084e0f54014804d27264162489c01107a920ee1f88e2b08ba3f3479386890baa1a2c21386f70016083c026804f10760fbc9c981bd0cfa19d403e937f09260abc15a82b91aaa27e450289eb1ed2244c17cc61905f120ee715842719020fc422e8fcd1e4e1a24345820f009a013c9c981bd0476311c6f98ded1a4a332c6798dd300aa0b6c09181e9107642ba640d03f0d16320411d8c9c990340fc3458cab1e4e0fc47158fcd190206a43448caf05f61bdc014804f20b2326a715cff31c561a2c6d984031b3538ae3458c3e98db3bdc7d24c6598ca31b471883ff1c7d31b620184151c5531966398c6d07f631929c9d39318e606bc6105393836206ac67e5391805e41629c7d38f18e60fe470f538f87ea100c62d4087805e021a793c68b1af5174e2e98f268af3193c2bc902c8fa71f4c1024207807a081a9c6c4f5169539761c185431cba4b029c5c53309891b0e2a0855d0d8646f29c4c3730c79467629f919ca5e3005c978538787f206947188fcd1a754e161b7935b076147261ad91c8a70705c41c3826ca70314d40ee537f8a6639ba8a9c00d0016027475645fba2a6180c34f85faa6fb46e478e81e28cf70afc33d537b89163bf29bcc53f06c215743d387a91cbe39a486c86a50cba190c34a50998586426285dc361217646129bbd0d70c9a437a96bc38f03cd448629b9120a2bf00bc8af50dd870e43728e0c3772381460e01c91828c3f03f496b425b8c3e096a9bac02f1a91065e032819686070e2418150c386c2430a8a2c547228904060378100a21701dc8855373a6e62c4c2818a0ea6e7141c2808a10a6e319f427446d98a7e)))) (q (q (q (ReplayFast.packedGroup 6 0x23ec9b249339d860e92494cedd0f5124661c588aa91f73ae42ac48df87164772460c65923cd209e3268cec8027164c2c685850b2e004c1b0836706d6246474f82b71141004e2c9858d0b0a004c41386031b861b1c4a582b11182220e31386191b7921562a79144904f2464413893310aa0c9c985482780261a9c46f882710aa246410788830fe61d9c8ae88fb1252470449b492991be1fcc3b38919104e21548ae88fb05861fb43c5820f110624a446f8919104e21548ae88fb0b26161430191ed003646ac4058f5492530ddc49485930b0a0bbc30186431a0212d4366880b1281209e10788831252164c2c28151235a18146754013904e02cc74f82cf041e220c0e189290b2616141de80250036004c1df8603090233ac5d28da1092649840b385371e92250463e8dab0d0e064c685520382e23352670cce119cd4226125908892534d3c42a8929027a480c49b492992523a7a901c92926d24c944414929a406028c0328928a64b04cc9925203877a0eec032920312514da69a7885502723a7a992c3bb07824c9295dc36f219149fe35387ef0f0a114a0dbc09f036d46ae1618399235543061b090c09d230d9c74890d6a3ef02840e051b39d2607328aec36124fd44861618fe387220c526bbcea90abd234e1c686d88ed716142cb83bb078224cc3b582cf11a635dc10788712242242c32d864d1b9535de499811511a6074c107887103860efc1e086cd0d363f8a469d2610ed60b3c08a80650b0a0ef42cb892911a60b8c490865b0c9a35dc6d7936910164dac49788f1071e46cc3f390d691a701948ae476b80ca49848ae80651266498448288d305c6054449085930b0a0eec3018d850ed636aa499d2bb126601948fb4933a4c2045403283bb078224a4107893310ea44849b88921270f1ea473490d6a5774aec107806524c221d295dc933004a006c1e091af02a24aec9c38643214a0b0c9c7c19b03754aee167811500ca24a495d8e9ea70f24cc0328f0b0fe21e1c9309371924a4da45a54f0d87323c32499c933022a4d3e032926112514aee0509358a3ef498446951718d9a1a4a499c36112661a9a86cc47f0ab924ce1de936b101601943f387f30ece24cc86c917124c224ba8b8c37d2365436672f8e63077a4dac40588ff0a7e436432e84ef02da3962499d305074a0e0c47f44afa1b2197449941d3822a24641dd83c103a612bc48884f509fa242c42491210b4912be08a85171232074c2c985850c060ef41dd83c1101613a436886cd123e19744758e250a7e0e2435787f91cd21a8485484a910e214dc48541d3a2e2045448c85930b0a0eec3018e1d1c9a1b3440589110a7a155c3d387a91cd21a8485488710a6e242c24b84af0eb233ec22381d3195145c608a847d1231303e3138c0ea2cb149c2b45161818a324a8aec20f10e93f6e1b7865a9f37342c6874f398a9213aa718c4fb0a0e21422d2c20f10e10196718806508021692032c3bb00ca0ef46be40659c620fd420683bd00ca364a793c5350ad138c671880651b513bde3668db29c6338c41dd83f71b0138c61de8d9098fb009400983bb078231f40b34e0b805e40ea6f9d34f080610642078e0a9b130fd42008c5698fb131429b8160972b154c09a4933877a0f0480b480b8aa245c23e9c40d18c11bfe2a0838718f91b461de83c126e100de2c98585006e180c08a83cb0dfe14dc28b85850b2e196c34382cf1d3e36ac1e083bd09d20eec368850309ea21440a88d850ed712ac67546d1877a1b446ca46ff8b26161401b86031b5614dc28b8115077a0eec6c28d951b7e12a449b86d10cba1bfc29e853f12651bfe8e287d10f4e0cbc1b08e5f0d5e242c363893c8da30ef41e084e922ba37021e5c3bd077612340518432806f1bfc24683cb041e0454441847d22ca17941f885930b0a0ef400983bb0042180c0708d851b2a36ac64980370c6a08ec3e48d611cd23cac7cd86a0879704541f885930b0a0ef400983bb085e123436886030a723ce42538d851b2a36d464985a1006e0f2c3b582391e0a3cac6b046d187e204542c98585077a004c1dd80210c0614e407084a71b0a36546618db51926017c2d085c7006e1b4237fc20f022a220c23e83bd077610cc21885e500f60ef42b78fe90c1e03a405186ff1015045610785930b0a0ef41dd8b950fa6362429a8603086636146d084490902324c40581151fd136265ca8efc8fa71f4c43a8d598a6a3bf25cac48b0fa6083c8b088750a6a0efc1e08b950a9614c25cac5930b0a180c5d247d3877a0eec3e98d89172a35626c4c3bd172e0fdc0328ba09ab335646c483bd00ca33ca6c4c3bf078215842b185309ab31f4c40ec3bd1b360fd46d947d38fa60ef41dd8e30841f083c1dd83bd1afa20740328d8308023602107c81d041e0fdc2d2c0650b2616143018db4841f20741de80651b2610346c84065877a35640328d9b0d1a083c6cb8d991b2235ac31b840f1866090c6a382d90b4901966ac83f51b6635641fa83f9041e1a3461b8daf1b6235bc2e78243047a352c6af803d00ca0bf48fb903a9ab30ef41dd8d8d1afa1a341078d891b1636046b486370b9e100c618823d1ab2019417e8df31fbd38c66be83fb1b0137ce399879d0f29378e95d91b89adb07b40f7870099f322ac36391e9225e22e23a8c38b0ea1213e85c90a8903b38c47938fdb270e) (ReplayFast.packedGroup 6 0x2edc1aa834b06a2105420784031a922ee45de845d08b616bc345829116a20a945e18317178e0a2c17e88a88cd716dc5d98057176e14bc292851d0a5619ac5dc85af0f622eec7d9868b178d1ec62db8bb3176e0d2c1a8868b05220c5c5e382fd11d91da65d08baf047600bc3b488550d1622243d88c0b17d221c45ea47b1805e2174345888906a20d2c18b85b706860bb43d88bdd179e0b6417e8ae08f6316dc1a8834305da2e3c0d8887505b21ec2444cbe518122f4c60a915b1e423cc243acbd305b21dbc4678bcb0b5e0a4242ecb9f171e00bc42e8bfd179a21c681d872722b52176017805922be1bb43758ec71e0a40ec7cf868b182921565d0868d175d1da63b48b9f08062e5a3b4cba1175e08ec34585f10d3a175c34f8f2d0fc2133c3468b8f171a2e9c3b48baa90932f5c16c8bf290870c94918482d85b22e9a40ac5b7102a2edc5e282db16b9205678b82d905ba2d92405ca6715ea1fd4593479f8bda3f123c1c5b7178e0b5c5b7476b8b721a52368c069014e047c15c85670d99021e02b80868b4b16dc5c54593a59e1d8a2c6c5b70b46167c5e245858a3a14ac7e344d784c21602262cf930f3d12be0208069036a029a235c327102910ce24d84c4877f3bbc732904c81af122477540d18026035c068420fa682083a1dec00f1f010c1e71c8ca908923872107cb1d164213e450a41358a824712032c4d71b2100de23b932e80431e2c3c140138ed6202c10780650042004c43a8135006e2222009c01308660c1a1ddc5e50d290c1e0108307026a16142c680378be60ef41dd843108ee4de2009c643004204d400990c710b9004e09a80211e161f9c3f887f31cbe1e1c3b3915d002614ec29f88430da223fa009c021060e019400983bd0776157423b80371e3e169201bc135095e12244164021860e083c010884910e213f428181351222242c48f8ccd086614fc466864306ce1a943f387f11cc61e1c01b855c860f215409a85930f4e398c4498037806e0ef41df8477060e11aa449c855026a00842c987a71cbe247c29f8579219e224c15388b2860f153c183485586c23d9a425c361103b45ec8d84593806e0ef41df855b0abe14ec23b846a8b0b2174281893c87833ffc3d4411586b60452183c0211092247c4288910822b0c9c1d2401b8cfa448a009c115002604d400d80210d9a207200dc01b101500962a686bc8037008400d8905004204d448f838f109200dc1de83bf091a4a54237891101d213f48a3401b826a0ef41df85410782212c497801b08ee471447d87a710aa249200dc84b006e0ef4012801b077e11ac237854f01f6064c49288b502e60c1a1e0c037077a0f04246856e878304d42aa83c120d216121e0c3bd006e123423780fb01d215041e045858b261614305802123d921961af8f4687830f044328e61060123ae3018dc280430acc01048ab8a7e433a453c38d0ec921866b28dc50516331a402c1710dfd181e29f90d88043083c01081150026181c09a88888c0f0454009802110c2181c23b883c8b2f0da4957458d80ca2012010c2b9055a0dcc01085930b1a16142cb830e90a30e3c8d14021806e0ef401092972421210e29f853d128d181e2c985850c0e368408a847d002520f629f857890473a64776480b822a004a402c9210a06212a2b5c64d1a051186853910488bf1b142b543cb87024612128c36904a10f061078888806f0f0408a80130c1e164c1e5846108fa070c2c286031b42370c5d2845f006d0f2e1e081150026183c23083cb08fa183c4029045111120161c7870a88c304540098065125e0e3c23e870a886714dc97c43c1822a04d4009429387020d7c1d341d3a4ae1ea209ac76b004a006c0e981350866202c0c883c1052620f442442938aa615041de83bf08c21c7c73187430ec21e9c402846d08d603a407d860f1086208c47582931155210e4668293114d208e191882306b64c1241ec843107a2144190835b258647a240ad3651cca4562405c76b1016074c40a80650796212c0b98924902b150409a91fb102a23de73188f18f4e47122d2c5a5109520562a08e5903c60e2c45944338ed604d440a843311ed2056012801b2356202c0c944338ed6074c012801b03220f042a983bd077e0eec0328815091a10cc08c846c806f00dc747481591e2205449243c1877a0f042a8867509e523de42488db8a8222e61b087d0906f39947774823922223ac40ac4fd270511867798461070223aa09ac01b0ed600943638395225e064c3638eb1227a0e54897876b102a04d41c38918902b2144421817f1a3504d62a08553026a19743638395225e118438e8e630e9a1e9c87c881509fa156a40ac8f70616236a402c477091a156471885a589fa2492230cef3234623da0e9c76b0a823b742a9894b03a60e543638cbb043a44bc23088370b4a201440a882319623bca41bc1d30d8e3ac41ca912f1dba15043b58cf9106e22e4658ce6309fa45ca2d2cedd0a8203bc1c581e51cc61e9c00d802503220ef465e8cb10ab2134c428817111ed074e76e8eb90aa61a6c2d281c303a63a3a76ec47712953b0e1af874e9d730d843a74cf9872a44fc7588cf8903b0eec40e8d8c9d3f0d846dec53d0fa13406370925498fb0f146c24941872a2502432c20f10c9252e2a983bd00360efc0108f1108d5250636390e6926f1e143d648fb89fa)) (q (ReplayFast.packedGroup 6 0x162c2bf85e290bb19dc8da485580a600ac04141099b4a331c0848c3c909319dc34b4143a372050c8c4482d892e14f426d435186a20d0c2db82eb0cb51f662a48fee8027004c73847b98026454a3d8c01324c51e7e0098eac8f07004c90b414b8026052a328c0130ca119fe009867e8ee3004c962476f802648123b4c013214119ce00986728e6f004c7eb472b8026403a369c01324f11b4600991c28ce3004c7d5466b802642c22f1c01323bd1786009867082af004c0ab45c580263ada069c01301a517060098f348b37004c2cd40278026009a2d2c5c900ae168c01785a51fbe17040448323205241422e0c5a30fb116962e485a31e3509fe13f8c46810f015c7c680868b0b15448ca452f808610841ea44d189a230cc1fa8c3089a3103c2018d7c86ab125c9bb427b80860f4a115c2ad0d9901462e2827b03e60d542f280510bc616e434a85c504f607cc02885e30b7216dc1a8834305da1f8c2c285250d3614ac1158af50cfa3abc1538a81238e0f8e3f38eec845707cc2f185b90cd61692028c0130da217142c2827b03e60d542f285b70d3e14bc34e85250a3a14ac1158bbb0b8e13442e082cf0e5617842cd86d30b3a20547ae87bb1e0a018c8b383e316ee2cc40288313036a3af2395c52b0a5e16dc292851d177613445db869d0d2a16e473f865b16ba129c0d78fd50a15170613d86d1045614ac29785b70a4a14745dd84d106aa17142c285e506860d442e0865d09d22bc49b686948b83004c13d86d1045614ac29785b70a4a14745dd84d106aa16140f9869f0d3a2f1c2f0859b0b3a0f72268c5b7099e13442698bc718ca2dda115c01306aa09ec2e2858503e616dc34f869d0686149434d83510a56168c39585b91cfe166c17585c10bc217a427487bd1d8e1cdc57a8af1040a08ac01c8ae10cc62dba39bc01306aa168c13d85850d3a1a7c0f985c50e5616e42cd8e7f0bc21b4439b935517b20b5c5b347378f062fa2395c01306aa09ec2e281f30bca1a7c34e872b0b6a166c2f086948e570d542d1827b0da216142f28bdf17f630442e38f5d05b21ef43dd8ec71e0a1a54102806300022e041f184cf18c91b462e2858506aa16dc29785250a3a14ac5df8bdd0b461b445fc8f5d0f7a3b1c77d8b691cfe302481d803516923a2c60346d18b8a09ec0f986d08b8b161413d81f306aa16dc3958bbf17ba2fbc3b785e30e6e1bb43de87691f9a2dfc6e985c48ed316dc5df85a322c6302a39bc5b7177e00f42d18ec7040a1cdc3b4476f8b6e2efc2d1869d17f240847ae82cf0ed21ef47558ccb094e196c39bc5b3180d1cae2c28355175e1cac2d28b930ede2f642e385a30f723d747c58b350f7a1eec5b287371e0a2dea3b7c5a30ede1dc43d887b917fa1e7c01e85a30d3a3aac7638ccb040a129c167865b0b662fea3d8c5a30d3a2ce45a090211eba0b3c3de8eab1996129c32d85b316791dc63b88b968f3f1ef48b1868717fd1dc63b8876f0b461a742e390211eba0b3c3de87bb1d563c146658063094e1e7c5b6865b0b662daa3cfcb730e6f049c0da80410e6d1cae2c2827b06aa16dc3958bb90b6e07cc2f18239166200c42db8c051786170c64e8bc10b662f12395c27b03e6178c2c2835504721e7c6028b930b3a1ec4101872b1d8e1bbc3de8ef922c6170c59f8c1318f63f345c147b184c216045d2479f97ae00f46028be10b8632745ef85b317c9161613d83550b0a1e7c20c840d04722cda3cfcbef0822171611c8b3a8b0b0d5413d81f30b0a1714368c5e30b6a301a2e2c5e517f227fc610458588321004209858517ee2ce22c2c1f30bc616d420c8239167909ee1aa85e50b6e09ec123430386424c1213dc355175e149428e869b04f60c0c3688b9f0d0e1e7c5ea8b610b8a3e2c5e580430b091e7e5c7851d0d36149418186d10b4a2e7c5ad85c90b463bec0d782d71f161ca47638ed90f7a0ca482882fd08261a1c6018bf50b1b45b46e043038b4a1a7c1818bdd179e2dfc7dc87311d8e3bec5b48e7f17de080c13092d9180d0c0e5c68b8f16e60bec0308ff51726010c73f858484f70d545d785b70a4a147434d858d06062edc5df8bb304f620543688b7705f601847fa91811772104c6a4916d178109ee2db8bb717662efc3cf8b7703520bec13d479f8b6e2f145df835106860bb42f2852f0a4a147434d852b0da213245ae84ad15de100434a8fcd17750c0e1aa85e5175e149428e869b0f3e20b436888150f621a547e6830317a612b45b047b18a3a14ac1a8869b0a4a1b4426488150b6e0d0c17685e515de4d343d846d1808206d4368430386aa17245d7879f0b1a16dc1a8834305da1a6c3d8905115ea1ef43dd8ec71cf60814100803506d60004112822721ca092c30c83030e711ec6292851d0d361ec45f6482d8bca149428e869b0ed21a547e68bf920422fbc3d8c0430da206d42c2479f86aa2e3c3cf858d171a4cd45b9479f973611dc5cf840d0f3e2f6c5eb479f8f3e2f2c8b68bd08f3f1e7c5be916d17011e7e2e481a905f640b43998ed90652212416c916d18210d565d0824506a91da65ee82d9181119ae4168b8e86ab2e845d78355047619ac3468b408cd72ccc2db8b31166a1a7c34e834306960d4432182d905da19ac3458b428cd7004c32e82fd062e23143cf435597422ebc11d85b70ed22efc1aa88550cd62f121aac5b71766) (ReplayFast.packedGroup 6 0x219a17dc4d111920d7c95883810e1a1c3c731876326ca235c17d88c505b60e8217dc38105f5134632685870b32129c32d8d0286a320e43fa882e865704ec09e88668613062c26642fb83e6217426688e102da4bf2113c54b091615920f5c1e103d620e41138023003206440b88d0683d70c2417d8227004600440f0816103d607d40fb835106ae0cac09c8cde86570cac44282bf09a21d2443b44d18cf621ec1bd82bf0b0e004424d84d11cde132c9bf851710fe0f5429f84eb083e14bc7f244eb89d213ac32e816d1e7d134624d85870032008c343868d1fca134429784c70a2e064427644d18032008c0c884ee86a3161c2cc852b0d3614945b2881500a204e41a88687110a2f7495b867b035a21ec59a842109d10bee1138023002207840b081eb03e20bec423837d09a23a545b28bb705ba4302268c2fb044e0c241958859108e0df4417836503e6151c8ac87e50ec2397c7a1432b83e6006401186b70322341c6ab83051af10c562a892b88613089c6bd42fb905e089c011801103c2058400c82fb07260e540c8883510b20c541b282bf03e607c467b8ddf1baa34ac16e830506123fc218ac39510b20e4c41a85950b1e1ae430c8d7485f7008c00881e102c207ac2c385991d2a14ac28e8525102a0d442fd8bde844f008c00c8191044d0b6e16d83230642211a16dc839064a2322113c023002207840b081eb03e607d40fb822705b60d5c17d920310710bee011801102c233541918321108e0e4c17d82b9112e200a16dcb6105f62d5a113c1e103e607c411382fb05fe068441c82db05ae37446e7422783c207cc0f882271a3a0b5c41c81af1a45089e0f081f1044e0c8c19082db05ae20bc4238d1f1a421a1c87882b3106a4224441422783c220e40d78d0e83d7004400c8023038607840b081eb0322089c18a8b7110710c56011801903d606440f981f1062a2f245da8b7916c60c1416e8be717c61a1c5f5431583e607c418a82d716ea0bec5d8431596be0bec5aa4227804607ac00881c303c2058441f886b118a04e45ac41eb869204320f0c011004607dc0f882ed05d619640b1410d83e6006401181f7065502f62d1810d20a1001e08185950b0e004400c801f03d6001c32180bd0f62037c3028c92821b089c3de8001202902f649184d1017a01ec0f5888f03e607dc18a816d062e07d408681e101d20a9431285d911c10786964830103c223842a2868311ad04360fb88a5111a092c1c5810d222e1be2491c4d1017a01ec003864303d607c41cc839726b6238444688a525924132268c00703d6040c00881f1003e038c64182d9190d02f600381eb020607c40f9824703ee0bdc2f9892b05760a141cb91b7062e3f3432e867d0cee02f44918b2709a230b46af84031ab52c9e6b78d6b080630ba268c1f109a230cc6a38d9103624e42268c58703e23e943988ec709a2352c7058c3689a33ed426840bd83e607c46418c85190e323c60b8c8b036202f2495c1f3002207dc0f8801f05ee0e4418b83150d163f3482f837301be320c6428c87191e305c64582d9036231b244bc103196a07cc0f88d571a8632dc44b8cdc800f040c0038391072e0aea44bc2d71119001e44b81eb020607cc00881f503ee007c17b8317062a001c06f8b47168a0d5c64381f1190600443448c8f1fca32443c18c7f05ce06d4306478385ae3bec0d79036800f07cc0fb8315062e07ac0818587002207d400c8599003e0bdc0e186891fca2c9c3c183570cb614dc00380e303ad248e49589011cba248a003c4a703e6004400c81d1036a130c6428c8f1922029c64485c907e2001c7fa4b27803e14741a19210912f16542c38b26911b03bc4524883911e20c409c885e8e67041461f41eb83d616542c386051ae507ae8b481ea86570c54134c269062d07ae06281f303ee2cc40f9888303e207ac111c0a5251507ae0f98d61018a07cc0fb81f5111a0e5c0f580e9054a18942ec88a283d707dc06282f7110600642c7867d07de22348db816d050a225c2a2819d03e20784731876106563e9411181eb1a8e17240008d9320b21a246cb432b8b0e004417b87310e663b1c76c832b167200d41019041207636146758dbf09860f5a59cc1f117120e5c5c58e9506b24782446c103111a32d459bc0ef19852cce61181a9186d220e06281f303ee220c598c31706f60e641cb88a3250e2232441c0c516620ab444685950b1e19dc44188a29663197441881f311220c9c4478f0d0cfa228c72e8896964f18146df4af5905e03044184af195e2309469381ab19ad2bc65788c1d034a33d2578c1a1033e312a540c29b137527fe6c48c509297005400580e08fcb1f940f1494791823b2493b493d8586436a497d0730cb524961bf8fdc92430e049149246919f1b142a686bd8cea1af4871856d0a32233a48fc17309fa09b248cd28108de05b43078f7488bf153422f491194921ea2485c65d169d241627e8b4a91ff152c27784ed08b614642b248fb8a7e1b8637090d691db0f9498d40fd84a6035407e90fc919f116c27448cd8a9a1b241ca86be90cb0d7c8d98864916b17cc77348b39cc6396244dc0b70e291af62a886bc91270e0c1ad889a9113122c2b648758a6a440a3eac6210c36166a392d03b0c6e1c943ea866890e3154c7784095813a025401345e39efe3dca009c0ab008a004a2c4c5890586))) (q (q (ReplayFast.packedGroup 6 0x4b5a359c6c510b90cd61c686b2851b0cd414646a9866a1aa212fc1c504bd1dc61cb87708ed3153c3b442f39da20bca413c36b249d0c2e1c3830a90430e54363912e8d7724cc2ad46b788fe1bfa0fbc1f503ee1a6c1ca83568bb316542c388ea853f14fc3e840bd853e371c1d6829f03e6358c19e80bd07321adc6e285d905fa35d22ecc37b244a239a05ec6cd018202f400385d8817b030429a83ab059e07c46a881f31ac607dc6ba82ed0d1a1a1c6db8dad1b8a0bf405e83f1081a39fc6c3429f8b2a163c794829e8c4f14d47bd92108bb31764436460b8b2a163c1ca8f3a853f16542c7829f0c4e0e6435d81f3104232d4664860b102603bc45448218b2a161c15a88158c0a370a403c35d06be217a401c3ef08dd093619082bf04991d261c193608d7b1ea48e245e387ca178a35cc38306fe230a297c8af0c32246a1cfc28b1b45004627a826c800f00440f0839f000e152429786c50d7914be1c081f10d7214ba0b1c6c5225d008e1bf90ba80331d9c8ac40118e921b142a6801907020e7c0038011004607c4835816326560bc200cc7490d8a15340f0880300460064877819b0d36201c1cf8007037e06ec17382450d31201e74a851f22c9200e1cf8007067a17623a4c39f000e07843a483810a5f42ec29785d88e9307841cf800703e21ae6863864305e204cc8dc870f0ec64b022ecc1f703e20bb471582ea8a5f0dd445141e18a5e0e7c2ec81e1000d17661b08e3f10fd07861b0930b105e07cc0fb832503c221ac19e83171e1a197433e88851cba21ea297c5d910d60df41b081f10a5e49dc2fd88668c4b0c841b091f90d49182e9528dcc8a5f21dc2ec886b06fa07dc0f8852f0c86193443382ed06ea42ec42f452f86c21a943f987670a5d17660f9830910f615141b0860b02da1762305c1f303ee3d5c92d88628bb30e042b5d22903c5159626a81e289a345a46e144cb857e1d221ecc35f256a4ac21d2cc731a76067c67e43518a9215921a5c5030ab50d0e71f89148657150418fc36b0fa10b6e83e90ce84d30dac2418eb283d7150492341cb89163d4206fc54b20e5030600382b9000e030413481cb0022007c00381eb06e6037c01180c102c200640f881911eca20e44018af5190631fc16b8c8683d7001c36580c100220064011905f05b605840c88f6503d50b6e00386cb0c49072e00386cb0396127c31241cb800e0dc40e585950b0e07d40f892fb0c060a0a0e5c2b9000f030400382db103242dc42388c90b0e004401185990cb6059c0e5890685b703042ca85870022008c2cc81f105b614d418f832b0cb6059c1d583790c1633ac6a782dd1b7d0cae18f82db0a6a0d8400380c121c60d0c4018829064e45642358761065620821a1d0fb05b50cae2a49134863f0b6c29a80071ef6204216dc0c10b0e0044011859902c20c7c32d83510656219c46a813b05b50cae195813d027221da195c019004633b432683a50d8a21740c8920311e50c7e00380c10a66438c85b88111006201c4498828839704f4413410d8a6a4dea003c5870022001c1ec937b000e161c4894007800e072c36281030022007c086891b196622bc15380e2821b03040e586c50656001c081831f0a921b1406085950b1e004400c8023003e03840718f370a6a0de41d581671ede10cc24d868709da3af42b5810d0c4e32d41a585d8863f0c7c268432b9072211c9748858800f072c36280c10022008c2a5832b038614d43db871520c23bf41a185950b0e180c08180190046001c0c8933122c220c4447831f11210cae0e586c502060304008801900460584195853309964dec34686b88657008c060801102c2161c2cc832a8d73029c7f2432b8cb60d4419586b88397040c0e586258a9614d483781c301820044011859920d6059c3db84a507560d0c1bc872d0a61072e31281cb0046030400881610b0e166432d83510d723b4c19546b9920e0e9446a46258182153483583510b0e166432d8023002205840f88ed30656355446a432b865633821a8c0c106a22132060d221018117ee19090bc8bb33b347db456b83e607dc7b141cb8a9641aa060c56b119217640608481039614d487182a7123622bc1c78547212d072e4368367020616542c3801103e2007c30180e10186072c64f40c18bb216542c386051122040c2c38011003e030429a937b07aa038c48080c52256328c1e28906818322440818011003e21b406f80c1192515ae2c385990d9615ac12286990a9624ba2b5c6cb038215ac84845d98b2a163c2c392210bf607042b590e30bb220a440c86cb05660ab4302880f0c4e186472a45d98bb217ee04f92210b0e166440c86cb1ea20ab41228477101e1a64497853b0a9a474441445d983823dec2b5c011004614cc29a81688a5f0e0477045258a66438a134c1f30032008c0fb839104d214920f5c1eb107d14960f981f71fc50e9643b889312710c7e0ce80230032064c0f9835b064e0e041d287611cc6397c2758943220a0c0491891bd0c1e03a447a865d063e20841df88b689d70d6c23544d1833a008c00c819303e607dc40888c911ae23841df8cc1114a3d5c46243a1857e438217dc5330ac90b6e0f9835105f61b141d087f5119223841c0854710ca4df416d816d02e6231426688d68743219c43688850c9a431a17dc3510b0e1664253865b004600440b082fb0ad6) (ReplayFast.packedGroup 6 0x8ae0038736844b001c36941f7800e1b420fac0070ce107ce00385e082af001c0ab41f1800e1712069c00701a50786003866a8357001c2cd4027800e009a0cbc4ad0072119208bc7272305042e1c68e7482131224060cded0ab902ae2998f6a803f11f43b240078bb2007c15c801f056a007c00380ab244222441b586c5068502ae87d86cc800f007c15a801f022e042400386cd01560302084c01f02160abc0844117803e155436680ab022e201c23e874e822f045c43640ab81f602aa08bc89104a222ba085c891019a21b2084c8af112203d6125836b1ec103062ca858f0b0e166448a88a1117a249443f40bd86d6421c77640ab83e607d41cd92a681531504490408b891215e2042d08d21ad020e0b692ca803f007c0418085257a0782042c01f010a022c041401f803e021404185950b1e161c2cc81c306f2180c0548ba51d2a02f4055839b061e2cdc45740ab854e14ba054c01f06f2070c1b080a901561ae48f540ab86c21a6c74a837b23d502a6153801e81174af4436401f89a2022c0e180850576020c00f822b0d360e6c74a83592442224448a84891cda183c03f890d0a7a15e200fc08b003e03041bb862681170214041808b000e02a2045c08b015322448f1886c811707848f1889d010f12247614085810a0dc41d784d0810b02142ca85870c062e945d18e94810b161c2ca83ad05662052041c08324422062041c083075e0eb42ca858f0b0e0ab4159880f0c0a2e8c0fb8e95181e20a2041c5950b1e161c0f9859901060dbc1d8860b07220e541c9881310520c3c40786191be2334c70282f906d60acc40640838b2a161c0f8881106ce0ab4159880f0c0a20341258eed1c0637743f382d107161d52038ce631cbe4b9c85f91bc809f1944027406799921ccc64b406389760f3c8b740578936153c1f58c00809f14dc2e28e6e8063048c02d86ce805b016c05480f4805700c40158d8b005a36e42068db0806300c46d2802b1b16112464a8ffd1b8100c66bc802b1b1600c461e802d1b72013c3e083e11b321bbc22e8cc700a602ac621404f8056362c0168db90b423d742f48d99005a36e42e18858806301c4018823f1aa500c60168db9009e1ef4018404f8056362c01e802d1b723b1c26b8220806300ac7fb8d8a805b013c6bc802d0482354a016c23b1aca015c0158d8b006200b43238cef00c61bb43758ec71e0a080c81d826100ce3694041845d1e563662041cdc90b5a098473d823b01063a746e040839aca3714430903480cf00ac6c5823b1aca00c42248c951b8201147e1827f1b8a40cc6634063847635940158d8b005a00c408b402d8056362c2078db0805700b46dc802b009d00b60168d53005630f4041842b1b4a019c6cc80630f763c142d48cc7010e01c2031c02d1aa6168c04183f100ce3d746cc402d805a021404183f100ce36642e38db1011634642628062811700ac61e808b046a3592045c02b187a020c0168127036a022c6e4859f00d20fc403381971b31022e26187c280cf00ac42f8c3c8057019c6a9802b048236e2033c02d005636e46d8804d206236648048dc91af2169c017915f05b2412a015c02b00ce3592015c08307e200b46bc85a51aa607c4085802b192a09dc7ac91511b92167c99a8d190026022c08e904720fe0392045c3f100f60424055808a8217172404183f1021600b2015c02b07e2045e8ad8db082171bbc80487c10daa3722033c0671b3236c46bc81b10c7608cc6a94067810610746d280671af236c401681b104660a746a98eaf005e0bdc82c8085a0123722041c5e5005a39fc34a407184723592033c6291b8900b66bc80711b3200b46dc8db100ce30f420c8cef0106354c2d28ecb0f0635942e182f71b8a0a747574083805a36e40388d991b8209e48be8da50c523d3c6e2407199de36c40338c3d005a36e420c80591af23cbc64040679b6208fc6a98067005a36e467782391aca40646bc4067805a36e4209858d1b4900b6016804f848a30f2016cdb1009e331c677807b005a06b4120823b1af207046a982d700e23694084841500ce366420f8957109a0482038cd65198e014c81f8c9501061bb43758ec71cf607fc10282610ae237041128f4f10c1019e02980850dd63c147958116809f33bc027806f00ce01cc0388d19187a36646b2802d1e3236c2027cdb10216354c02781ab1b31013e02790308357042c6a98243187a08dc6b28cef035a00b402b84031f45042e677810b022f08ec6b2410b848a30f40d58d99083e1f8422e8da51af2045c08541ab848a30f401c81ab1f62100c6d841ab835635e2232c1232005045e20a8db08217091461e802f00ae02ac04486ed1d8e40ec6e486eb1e0a16bc5d48bab099e174c6cc841f08ce119425c83d0815706c46d84087810e325405581171f2e3702043c0e90f5e30f420b810b0c52021a3d7c5c90b46019c08c885f1b320ff442e8db1014a35e43d78ecb1a3233bc093819690bb010c0538d791b6217243d78ecb10b9217e02184211f12370242eccef036a346242cc45b1b89135e26b8dc0909b3a2c6e048478be24c2202ac055034e3e1c8b1483f81d211dc96d483986be1d843b18e630e1e39640d181cc843f0e6410f482d89ea20b241ac4031b1119ee191867a86a314cc1a848318a66089a219c533086516a61fe8c9a840f16a4103482f8a8e)) (q (ReplayFast.packedGroup 6 0x237419184d911f2171449a45759ade037c14d8ccd104a24d42ba8917070642ec15a889e8aeb037c15888bf071a151c28a81a107720edc81583b3077212ca2b2c3d901be16642ba8565127e208448b457581be0ecc1da85e1127e15d423b847b124e14341f2852909424a4c7048e2f0b6a0ec22f0c47d0ae9114605b84508ba70c948e745c982a206ea2cdce871dd9166606f85651291165606f88810acb150422643d987b2037c2ca88808a5f0ecc1db852f24a913161bc81d487b30f64262912b016e0ecc1dc83b70a8a15922cac53d0899136e0c1818701a113161ec854507660ee41db84c5213e02dc2b244c58a8a113406f893511ba0ecc1dc83b70c9a13121ecc3d901be214c29e84da8b1f190c86444db81be214c226c3b9076e404a1ecc5450bd10c660f88fbc83931b3405940df839216542e485d30632037c4a2932710f9037e26d83190ba616640e480df07b2221c29a8ea51fa602dc09983b307720edc22643d98b9207241ca90e70392166418c80df07b221cc2cd864d223221a226dc3190ba6172406f83d909b613dc496887510e5136e18c85d30b9216544a2887510f90c662e981c901be165418c8945072a446488788d906e240f444c4467827e12ca18cc1c90ba61784233854509b605fc47e839102da172482f833f0b1e0c622f0c1c901be0f6427b892d22321acc468928f11dd174e2a385990bb1172636581c88b3317240e444678392233432e854508cd163e32e8466839348842c7891d0b2a243c2a180df07b2240c27b83b9076e1d1426c85d308ce16643fc88cb02da197447490cf204e22c206fc0df2442072448e85251211037e06f85e08bd305cc26d446787720ed423345e18b2a24c47a884770a8a17622b8c6c92499072691081c91212152c2ca9221121e150c304853b88ee17620e4c6cb216a072406f8878839316540e485710a76150c83989308ae307241c786cb07720edc3a287570ff21fc453586ae839307242ca922107720edc48785430eae1fc491085708ba7150c26d444d889a008601084b28b5b0e140b880ef0b5916562e9922107b21654481854708f617661d983b9076e1d6a2e9d2210b2a24742ca858fa4420f6448190e30a6a163c43745958a9216543658f268b2b0ecc1ec85950d9636cc6c690eb00fa0f4c6dd8043083230fa2cac5c907b2165443945c988ee3d4202ac41900a9136e1dc83b509b5171e28a84d589aa46f22e2c67d0985170e02885308b5b417408845a987aa10ca26cc3b30772435c3268f1488cf119c26c45a58a8e1d622d0c3d307a2002c9af459b87660ee41db84f708960084258457587660edc2ba459987720edc2a1907b20e916561d983b7109d163e1d983b708f6213a2c6d2570ff1161e2488e828aeb0d842ba457b80260eaa2bad0b90d4d136e233879109b514be3f7878508a114561dc83b70a2a1c8c0f143d987b2222226bc50f01d2079484287210cba1ffc938848b08430f947dd929487b31b2c26b86c50842151c2a28945021a221c1f2891d070214bc49d83d902760c9492188fd0c8619f4913452f928a32ac3ec83250cfa23f2210c6cb09ae1b142978421021a21ba210c3b9076e0db43ac87450e1a1d843f3871b23724abc84186a51de604cc32184210aea05cc0d0915912124dfc4874575a5ce078c1c0891c884304cc21092e711c64aec47e442187660ed40d1819f1b0236442108c368a1b19d47b944d789ae152c28645658eb21dfc228450d8a1a12442b283b9076e159c29a87590fce3d442b8d0a910dd1596248856d0a7615142b385190a3615d424885471ea22472286c48b26f615b428c851b0a6a15942a385450ae214342bac48b0d92161c487450d86da0ecc41584810a1915961d983b9076e1d643bf87e721522024240844a89af135c444450d818649fa26bc4d707e215542b286c50a1a1e5c3e0858d26f614641f8857b0aea0ed41f28f730d1617a46c94587a52a1ad47b94565a6f614d42a5848b0c120ee41db85450eb21c343f38f0b0aca1b1449d8887095a46e22b2c3b7077215143a2871b0ff20e042b291bc89af135c2c34589814204822c3c48b0b0e16247a8890e8b130f941da8d908b0f0ed42c385888b1b25142a3852e8b130ee41db8db30d8a25142a390c28b0f0f946c8457190de1b24443452f87720edc861450f87ca246226bc4d70a8a0ee41da83b70a1e136c0bf88410d66216c1c785150eae1c8c3ff91050c1e122c8d087ea8a1f0ee41db87450f21135e2a283b9076a0edc3cc86e309b605b4268c0a5037d131683c8798852b0dbc792427384520e5c14a82a481c709cc07142979d520a5a003c0570a6e070c1f280068987015c2a785370386126c2748f73000f0fb40288f490882110c0034467876e0ee43a2434b8a06435c9bb87f10a1e1e1c1a544659ade0bfc687407380e61f82224d35b254110ae1ae83a2883f46ec2818d76883b2a045794161804e05840b380d50c790f861bc81da879f0d1474b40258d8a0092102c205079e274c09f8a18879f04e409e8a60840b29144fe813b15dd013e16e927d0409001e003804e8027001c0094095800e02521d8c0070fa90ebe003858881a3001c0684343800e1ee2148c00705210c3e003879e8297001c0a542f9800e194216cc0070cfd09fe003877084f3001c3b74277800e1da211ac0070ce5) (ReplayFast.packedGroup 6 0x2ac4973816d0b924af451e46278c4e2cb234ec9410d8e02cc95e8751147918a63148b2087b31a7477440d1a4420f62018c0d1006100b6068802c828703440a146d381a242ba004c0d100111b4606886dc8d9f03443cd46c981a21ed22bec0d10af91b0606886da8d7f0d842d6d08f244a183c1bd86c087b316b41ec82ad14250f662d683d9142627cc10d86bf13ae120406186ae8d7f0e9c07786cf143d16b62d686bf0c7a0f6410d86d30da21b2453646d3843628bc2c080e522c11b4665982a914791b2666286c91d62183c51e80ef06651b3e30c8333890239b43188333065e39ca35fc5ad0d73086c323d2bd14b516b632385ac8d6b069c68d464787b2444410d83a706e61b2c82f81951a3605c455e8cb3161d16b61ec821b0b5a191c086853b1646120458a80810d6a02042a3838f09021f2c8d486b90c1e03a41b3900d235e2ba235acb1516360f146bf8ed107a6010c635464789161ad410d848b162a14ec59186b906ce191a35cc547071e120404091a901d21f2c30786a70fce398c72f92e7250646f40b68aff0cba093a35acb15163614141e28d810d6341243a987f68b5b086c5638cb3164612042d646af81de043c37c86fb1cc61e0484092468b5b1acc362819515fe05c42d68d390102122c58a46a59e1e48941bf8ada8cff022c77685110fde1e14876467388864a3231ed2bd0435042629f81088b7f07e42df43d984360f6431e8b21143a0a6c57b8671864e0d84985466b864a4832328c5410115191e83f8ae88c7b086c2a0863304360f6431dc63b0a82022c1538a968c77086c2a086290c670e041b080d68c531d44563460b86c202a21ecc3d9055a086c56c8cb3165a086c36380b287b30ab410d860b0a8218a41ec81c306e618ec24486330aba1e9c3d48e631cd21f4477986a106ce2af43218ab1058648bc802463b8ea2086a1ecc6290a821d4451e848906da15743d387a91cc61c3c7348ef3039a420c7f88abd02660f64558460b8a82189c31486070f4e398c72f904d25ce182c8de816d0cba1f442398367156118ce2a08751011629e2314c75113e5189e3a88ada8c1741349418abc8c0b14d487145e99cee07822f0ce870d4d08d62a986bf0cda08d22d2d30d0fe115c61c6801e843715c42a0821a8ae3169410dc21b13850e9e1ca86c921cd086e10d92211365086e10d83a706e215c22d2c5a5117226ca2d2c21b128225bc2b2c36d0fa114ee3628eb0874f26041d3921f13650e9e4c0821b074e0cac4e143a78d924b8a10dc3a7131e271488487f91cd2086c52a899c843727141d3898f0c323dd488487f91cd21ffc854896f10021d9c77789b302da1e1c3fe87430a8e0e3c35391c50666270c147911b0436256c890817113511456411910889d70dbc26cc2c320da0b1a228c5c121f90e9e4e283a7055a267497489b2874f27141d384511386446c4ad84d913664b041b088430ec226a41cb82c320c5136688d895b0a8e0aa44c0836b0d4e1f9c7348e63058e3bcc4d44451938a114478789b288a3151c154831f13010e9e4e2896f074e1c5c4c043b9925247121d3c0d1050a0e3c40f82a913660d7c1d387610ec6398c38792e70602462472d80c9024600b2163c71b0ff246f496892e681bf0b1c0d540d181a2037a1dbc5af07610ed632c92ba876721c44238234843b19e433781aa83af126c98840df81be114406f83b51292151c0eb83b9076e08743ab87e70ffe433c74d83b2843b037c1da821d12910b1e25082c6876b037c1da8450896f1f9c85443b581be1b1c1ca90f909d50ece44f82a9117d075e06f80d111020ed41dc83b703ae24d41d9893f09ee13e42a2892710a61d643f390d711ba054472b43b381be03441d989491042114648b838101be489448b43b381a2037c1da81d7126a0ecc4298505124e0ee41db8547071e1d143fc853b08410ece06f80d103ae24d444083b3076e12dc4a4821d0efe1f9c86b88dd08a2427a25bc0df01a2075c49a8821122e136446e84b7026644a445f92f322ee23e226cc0df01a22204047829b104908761dc83b70b49075e06f80d1110214dc10e8fd3122e13640eb446b81364bac143c093004d087606880df1102057c46e836702a6214c23588bf0a2a252410e88f902e20afc19182870ec213ac777891689d71b1c68a421d8aa6037c068888102be23740a988530cee087448b84c309d624fa28ac0df01a211ac45f888102a6214c28a856511f114562a3838b02e21452235c0df01a222040af88dd06ce054c42985e111f205c41c3846b1292151c28a446b81be3ac489486c7127e11ac48b45e181a2037c2b291fb1291159606880df0a8e0e3c28a816d11020ed42b2893f000e3efa126c747049903462a080d08bb345248ea45c787da4c6a2e2c4c3000e3de498d45998cea130a2cac7a90f5a39a43728f0b0c660eee32183ba8aeb0d9c71f44b787660ee432690d71e2612da14fc367053d15961dc83b720f60e3c2e3444d86c20e0c29f80d681a311f42ec408f82a2408c84f80d10312023c0dc44218d5e1ac432e860f08410ed62b2844d076914be1b387d0889b14fc22643d98c864aea1dac5650b2a0f641da44d9816e14ba1dac0df127e1aac1d983b50aea214c2cc893509b2237414d9023104a46b484f858101a236146ca83e9268d166606f82e31ded15d606f8d6f0aea))))) (q (q (q (ReplayFast.packedGroup 6 0x44a48e98f731f764b8409792f70bc647940c884770c360ec403485eb0b3a1d5c179904703ba336c6718dd918350bce33a91d302da0f947dd91290aaa4794307854126761bfc2ae80ef0b2a2ada0a6c01902ca05342428ce703bb45fc4b689590272266a0a6c019029905862de90c5050505362aa912902ca11f42498ce5040a367428085070ea227c201bc07d07ea35fa00cc379006e006424d853702ba054c3be81dd01aa037636e88ec81530f9494a9273076e10da03cc38b1315006601b80190cea154403c92a902a2492c1d88edb068a191a03cc0a908fa15042ae87a91cd249543cc40378032053401b80a90032154433a80dd02c20f9428692e11f7614641f08425002601e423a41618152058206ec0dd0a323dcc0b0c555090a124c23e8d9c815300641bc80a90a6e057418a814d02a61b7406a81dc829b0c5433a8551093613a403b8537199a05741bc80dd029a058206ec379075502a600c8675015244b406e84ef0f060fb43cb40dd803219d4054912d031207f40b680dd029e1b742e090fd08fa041e074933a81bb006433a80a9225a06240fe84c48153006433a85510aaa00dc0548107092611f4179807707d2037482480a719ca367461a8ec51afd0fa600c80370152041c26242f386f213a40ea84a31efe01bc0fe41078aa2155409384af05e601dc0fe84931d7a041c23482a085e719d42a884e90ee2004c2498f7e815319d41bc8f730a320f84212857b0aa20f9497086751f7615548f280798c360ec42f5923c806f006433a855109de1e0c27683ed09461e5a00cc0a9006e0bcc03c89b7137a26841b0847907d205743be895f0a0e0c9c2af80190f650fa64d089c10a021504042407985e600dc05486ad08d60fa4287867d03164dac184878300f244b43cb450f8c4a143c1b0853f24a21afc2ae84791372435c4cc46bf87061e9c73c87b28c4b0d841c1853f23621aec31289a711f62652356c53f05e600dc05489af08f215743d48e6908d61e62179c0370152333417989b7138226f41b0850108f237a2312d1750f4d0bce179858d8a7e22e2287c9a70a022692179c037199a0bcc05489b1135e0f142aa86cd1b190fa6242884a806f0de41f481d907d202a401b89b7138215041c0850f1342435c32687e70fe218947318787135a07942ae818b107d143e35f83e8806f02a401b858d0ed100de1f480370cba499c98b8704806f14fc84291bd01d21ffc01b850e87d302a41bc86ad0a6e0574666879b136e257c4d08361064e150479e83ab070205843f283e902da05c47df89ac8f3711ac356c0a90f364d243cf858d8b1a1974356855525ce1c6c7348f0b0c8645c22c6c58d23791e7e4af850313811e6e2aa8ef68f3326c486b89968f2f07f41f0477d8efa1a8a382c37902a2408c38247838a3240923bed0ad1e451dc628c83e08edf126c98d4769936e0a7c4cb42f3a39a0bca3b2c68705dd1d6e12b860285c316dc17045ef9dc6010421a45eb8bd617bc0d5467987d619e4277434b827a0d2a250c4a109d91d5e7dd843522ad1d3e290931a8e8f035436e47438316409a39bc3e524651cce33e818b22451c9e2508f72800f126c003931a8dbb062436e470583ba07f606a81fc8b8b1c9c3d341d78a9e2b1430385010f4e1c9c56140a98152075c91085c48ddb28143758a1a8b8b15040e18a1708fe15743d387a91cc639a40f58ef315962c0c33e822509862bb486b8b1e88d7126c2e241d7889a075a212c3790a32128c1f083ab01ba059a20dc47f1d71075e20d847f0a8215740eb87a68837181c3d38e631cbe4b9c8de865d08350a1e30387a71cbe441430791bd0cba398c973816d060203a43d6877d0f5239a452a8286883705b4054855509de3bdc1f2937287b701b4212428795ce27ec7f383e507b62b941e2841a81531bb438286bf08fe0d84054869d06f207642a0855d0f4e1ea43d98e631cd21d9c72c83a902da1b6c0df846b156a03f4143446ba1ae0c8456b8b0b01fa11aa382c6ed0d7e0de40ec854115da2c7c375c47f0dd51bb622685551dee1afc1bc81d90dda4b9c0b687048e4f0f948e3852922891c1630387a70f52397c73491bd0cba13bc52a8ae70a020f9457246ed9cc61e9c30346eba70e1572374c18921551b8e1f684ee8dbf11e475a46dd830a009a36dc185028a06ea35fd29b0d7d1b560138095223d1afe0a89023213e1a9606a8027031206ea265c323099519b630783328c8f0de4929463d8dbe15f2228c5410dd207aa0f8c14d08a207c2313c501078a156449b845283fb037401341fb83f607f431d42d78cda09e2133c2290621034631e80d1055a189c068821b04ce086c8498a3d196629b2133c3a7223228f45238367071603bc1d39119148e331430783950d66443c5298371057e1c1451740d181a2189c352821b2442191c88d8ae906ce14d424086a71cd61fbc39e937b162a0a9c54b8581018a099c93f840d078a37fc58d82d702a633ea35cd00908711a9635f86a50d711afe31386b90d8a153435f821a8d731ae436a862701a2446c10d9221158e2ba45918619151d1b563028627a442189a34ec3792645042e30c810a8c533a6486b46278c4e0ab4314463b8d821b3a314c21b0c762c8213acf1d228109be137827506ad189e10d862904360344240869d0c4e151c6598ad90aba1f443d383671cc6) (q (ReplayFast.packedGroup 6 0x15042ae87a71cc61ea473484ed1de6033e7768a88806309840b685410aba1ea43c487810f4e398c08181411de62394951852f149a2b7c06d920715fa140c33a91d315f60a4c313844b0a2612cc01980310de6033a0a0c16d0a8215743d487890f02211450392a302ee14bc4e889fb01b6481c508867523a6283c9b983c50c4e112c28984b30066050438380088a171234934450792ea20f44c944ed8af22782272c8a715d9138e2bc897a89c304ec57344c586c21d2a25fc35d0fd112be1b0859a892b0dac7364485a22a27ba222d2a90cae06aa12ec44504b911be8c7918d265111b610e84638b0236821a5cb1306962b9222bc54f04633abc118931a8883010c76944258c32234a118ceaf0461106e34f92d487d3154415043dfa08e282a1eec49b07be0f7405343df8086010426343dd80d201b485143cd8a9e0a84341872707610ede1f28fe88743153c237846d1f7611042ed8f32873f10c421b804326cd0c1632186a08333066460d8c2f035e30da17ac57f200d01e6296807885e706c461a42cd88ae14c2145cf4b00de1b8a12bc5190f06422c274421d8566000a0eec49b0849075e116818f099902762978a0480f314ac31f835680cf009c0fe80b480c30954339403b843a0b3412b401d88321034629401994be4d0c8c4400391b6006414581dd0006126c46d8489007615042ae801d11da1e9c0b68e630dfe07ac04e8eb1156d000e030800303ba44c446d89b70a9e14fc01d85c52389000e001806103ba00645d78bad0ee644c446d803b0a8212242ae87a90e1e1e9c731809d02da474c32e86c300cd018646d806100f205364c58571136d01e646d806103ba01e46d98cb303ad01860ee8019000600ec33a8061029907760ee8ff8813b4b9c04e41dda2520772149cafd078a2bea0eec8db00320774145ce4312d10816307931283bb236c24480190a8215743d38e6303d64af451b414d8cea4aa40ee867523a61544954820502990a1e161867d072e1d0c81c82ef25de039a102cf8301cd0776161821505b1060624d84e900ee3e3a0a6c375041249d417583b12659030695492750761027637f8b0280f31d4456540679a0a297a01bc0371381017e0218f88803b0f946cd83f105ee3dcc47683131f42359a001c0030936129c00c84cf003a00ec1f883e51ee623b433e8db31b36017c3bb87930a1606747c180670c1a33c202fc3df1e563c1c02f8d670b9633241518dc680cf1ddc3c9850b035e35ea01dc55502990076001849b0aaa007428686cc803b1554001803b02da006400e818b08fa1b3489481810a824cec37f855d01de1ecc55b8a350ece0a4a01dc3150d9900762aa847d0936153c0b686cd05ea44a4274801d0a8215743d38e6303c6396403c401d80ee05b42aa849308fa00741508469197e03bc2a0855d0f4e1ea4731870f03c639641979187146d00767c192f70322029c00e9338806f25cc3fa89a08007006401b803b013a00ec01b83e50032000c6cd8db3099e06140334037800600dc00c8db30a8203020a6c47d256503060a6850112da120c0604003807600dc00183e526d6153c97085550d9a19d48e98fbb02da060423b92950c360ec42f5876b086106062a0855d0dfe1e9c45989a2829b25ac4dc87f51331000e2aa847d0926006401b85410aba1ea4734870f0f4e398c2aa803b1b3a06742a78261099e1b343cc86ab0cea44a48c68e59225a00ac074805b02da4a04276814d092a199c3ac87d70fbe10fc37a870909ca06046728e5b000605a402280cf1919053617b83051d5e3572083c1c5249102260218f9c80cf0fc40ce80a5187e01641ef877b0de202247ec802902d233c201bc03700760064033809d91da128c0df81bb013a05a2033c0370a9e019c01d80190aaa2eb45d7810709c648ac0c283e50a9e4b842208443043a17ac04a86dd079a10d2083c03b00c200da033c5550d9a00ec01b867500c3029439b85f30382402434a40378aaa124c23e8da70aaa00ec00c86cd0aaa124c23e854f099e1aac33a9129005644b401b8d0d09de01846ae8eaf073206fc0dd809b097d018603085d1060a199c3ef872f1fbd00de2aa8539092611f46ce80510316019c2808107029a33cc01b8d8e829b2e642a784e11d5e14c47e78d5d08c60e7c65f4107a57a28ea033c16d0aaa14e4028854f00ce3eec083846c80cf2e642a784e11d5e14c47e78d5d08c632fc76d8da30516464c5578acd14722ae419083a0807700642aa8165029a077400c855500ce08141f2814d02ca153c267867d25c20bcc01582f707e23fe46d98d9b0b9e3c1c3ba87771d561e7401d879480cf00642aa814d0d9a05946788db300ce346c0d185410dda106c14340678032155429c820507ca05343668d9b175a2ebc2a792e107e2133c0338191094613a42988441043a17ac2ce83dd1b75019e4a5806f00d2019a01dc5730c6e00ec6e58c991b1908160a6801902ca155410281dd83ba0bce3668cf0840b053400c81650aaa1b342448db319e24dcc10285010a0e275450d836d0e91053600c82f3029a0f941f886830056153c150861b05ee1aac0b284cf25c2199c2f583b10fae1f743ce8eab1d8e1de43df83b719d23c2467143b78b3a0fc401586950b7616e41db8da91a963bec6b743b7a2c600ec6c142f3829a0f941f8801902ca15542a782610cea) (ReplayFast.packedGroup 6 0x1a6c001847901b60aa43b981c3055605be06883cb12d1036e23c801900060d3420f80db056a075c4c540db84362b1c06d9207268205bc99e441f869a11e4001841f09fa14f42ad87a91cd2118a2abd0a903ae28da20fca5b08fa42a41b6841f0fe21f4458d86e70a2246e442781330786406a295c55b25561ea21a6c3c100060d3223cc479055214ac29e82ab0aad14ae00182ab043511e600184790a55155e29789968a57155c276c4ed0a55155e1a6847e8a57075c55644ed8a7a13f42ad87a909c739a452a447f8aea2ba223cd13d00310d3615b821a840b09640a04019803208140018103069a0342102c2050032000c23c834d055e086a23cc479069a2a9c0118ada88f30d3415a821a869b14f427e855b0f4e398c9b2424f869a0d0417742058a7e22e400cc003049e11e4068914f040a13f44db847f0ab21eac14c87a91cd21c3c3d3878f0aaa1b3400c912714aa2a6c57686a10c86476c581817504120bc4099815f03662c7c74680810cba2c642f9869088f3093c00180d109fa0acc236c5811b55118e161830520850d2e7768960840b093c102432f80060342102c003040a0342127c003049e0d2c8a7832f16450d2e00182b70562150423e846309fa155c3d48e690695118e23e85410af22a9a127c00308c6093c23e820508d7201457f424f88c6000c102847d0a7e0e3c36191c5114e463c385865d0f4e2b1c074860f1cc64b9c0b6824e88c7000c15882b7040a14fc23e88a70af229e21e5cded12090f062a0832f89fa156c3d48e69123e0cbc35343a98c1e3faa1a5c1d70abd087e7768a28842f1c5c54b4205871e247a0ebc38b123d04d633e839703860ddc1d782c32552409c0eb876d0356063413f92d3042e009c176825905c104561c0866a821f0d7c2a083810b2a156c35d83c104d903ee244914a81970d741ad897680af0d747ee83370a55006e02b82f88007006c001847d043a0d2c08a40038036000c410847d0b360452001c01b021e000c23e821d0229000e08785410036000c45c8a16800711f400d81350f4e397c8de865d220a183c731830101d24b9c3d98767071e040c087854100060a142cd820504e6087c8c28845140e05dc23580fb1422283c0658626843f27844ef9175075108163d987670f521c3c1c7820513c23b0c4e44205a39646144e8410f8a82006c2aa857d043a11f42ae82050f521eb44af89e90f021bf4372810e840b15f410e85410aaa15743d3821f08c5074e2bc89e8822b15042ae81d309d9006e00d91290005006e23e8541022a0874001855d0f4e1ea47318e69040a0d2c77685411de62a4400d8a9a86970ab400142058a8215743d38555022a087c236410f818a113c08786310876081210fc539092505061cb8f24822b15048e287a91cd2495408a847d0afa166c0a041158a82471408a80030f4e398c00dce5902da006a065c0cb0059045608a857d00060d2c23e8541038615e415583cb15360ddc8029131043e01fa1a5c541022a15f400191c50cfa15043d38e6305564b9c0b6846b23a6409c1a58479079715e42978a7e822b15f4001859b0a8216748e285410f4e1ea43d98e630e1e1d9c7798e5902da138c08a85a50796289a2d2c67d204d16762a091c50a8237b418f8a288b370aac001459586be165441c91590e1a06a445945959cb60d7c41c81af22b104561c081150796289207dc0fb0a1515f615880028af711f4893410b8496042a2b9c47d0c321252295d1cb019a4b1a283c24b20e1114624485a51dd9000e23e85730cfe1144295821d00062084283457388a214ac10e8003099e25d44ed888b257a288c4108a7d0a7e181c3e8852f0f4e1ea41978a711cc639a48ce870b199a1a8431b86110c2a29dc32486c90fae4a0c33444518a56000c22888a7043a20844c285410af1157e7768a7c8a730f94041452d891a4b6a295c2b90005144e22d83e889431e9c041ce5f1cc6153c8a292e7237a14a404143c183420f02033c5c100cd0b9633784a085c30b94170429587220a52287c21d01a10ebe1cb83ae89e7153c998442786da109a272c54b234d13363fc871b237a441497383010cba183c0b680e90bb10e7e2a783e525c219d42868fbb09364a5430d85eb073e489a018c38f0061000e23e800280630f942a78e631cbe07940f180e902da49a47bf860f251213ca001ceb9099a00c4565854113de15743d387a91cc639a47798ab7215228dc0018a551559000e2bc8a730006036c1c7855d0f4e398c0f1816d0f5239a48ce865d0e16183c8c780e9058640e43d183470d423f9c07b864307da1ec2266d25b099900ee33e803a89c70d7c72d81a122b1133645380310a8215743d38e6309c60e2c77981e3160605b433e855d0f5239a42aa86cd0fa214bc350835909ca190c1618691099a08dc176450387920f1c31d44e39d7200c44538a1680633ae401842a1824600b2018c03113de15042ae87a71cc63bcc55b85410fa214bc1978aad03c605be0b691aa806300c410e854108a2138a018c031071615048c7855d01e603c43d38e6303c605b418a868323a64dcc8d585410aa20a84307846f02de0d2c2ae87ad0dca1ea473487890f0214bc350862b118e2b9c32286490bce0f14313844b0a2610f4259857d00661b42237c52f13f500c61c5854108de157407980f10f4e398c0f180310283))) (q (q (ReplayFast.packedGroup 6 0xc94048811f0132154c6b981490746023204cc48d0699024602b83250242028c07c8091047202646b98149073219dc7ca8317059203dc013414982920c8c57540f987e2015c0ad80f90432154c54c8aeb066202341b190fe84330c9c5428023156503e602b819d01f1056e7008dfd082e313a07cc3510cea1a540ad82471d5e115c1d084ef094603e40c8415b8aa208642dd8f83062a0b9432d40a3869a028c0ad434d953e2b440118b1682b7015c0af815a854701dc0c9415f8cee1a5421c90090331048602b819d064a0484048823905460e6433b8ef502bd0a8e0ce834d0cea1a5a090c3c1064a44fc1f88057033a0d442c286750d220484123821922a23e0c1cf8af082430a8c09043c1a27e056e0ad80a302b60f047ac8ea28783091c75784368747116c6da8c3b080a36521cfc47b02b50d4632081951a6e34f420b8c28869b19040ca8d4086832b24199c24b01790cc623d8b1682b72a7c5798b0715a2056c58b4325856a16020a4c325064e2b8a098c2c9029204c2185d1bd0ff61d34185432f86d24432186c17f061a47a2191c32316010c162f681aa85df0e8c3f4838315b9015e02b82b50d564b92079c49708cd015e0028057056a2c9415780f2851f136c0dd40f3959203cc58083851532092c1b586a70fce1fbc39e90e5016e07bc84f907115d503ce54c8ac904960dac1cc838b0aa619dc046860f0d4e1f9c39f86a90ea9015e15a8056811b0e6493d4057800a015c554808d055e2b72046c3610d4e1fbc39e87e706fe092c25790e5104e1d5405b80cd05a229bc84f8af880af0abc02b920f2449015e02b8581000a027c04680f3004628fc9ac8ab281e728c49ac8a84811b0d6c002809f0cee0e64177808d24aa1fbc37291ff1cda18b423b847b0bca2b440798e56811b001404f86771b820e648ff835b011a39b423b847b153e395c2f980f38d72489a046c38106b6092c18287410f923d6c14786a90c6218b407990f508f6168c046430586b61cec38082d125e90bbe1c082ef14f6496421542ef86b61782160c94701423a0214cc47b24c909ce0a38155004d099e246858884b3495412ac71923d1015e02b925b14f5094612a80f683df2a640668a5c83db07b40f7875480af094402b8ac8842f122c10b42498a6a444a114c36d08c1085e1f2856f1edd084e109802680130b0400441f3a5323bb20ebd1010fcd06ce22e827282f7151c3a5407380e611c20bbc397045207cc909416f8a6613220b0c34104b248420adc37f06420afc2c984be80b347a430c80588297115426f40d99c2238dc2078c6881934d446f989fe81772744508813f13f5001600280bb0192279c15c895d222a0ab44fa40c98176001406c895d0536120450183670192288415490d313e9036615b80048193001436380bb000a02cc15c895c8177001405d80bf8b021b2c6e140bb8d960ae415480bb161a3a9205dc0bf0176272c659894c81774af405d40bf817e27644e5894d198a03bc33640bfa57a42a44af87e71cc61acc410895323d2086a05dc54706da42a46f2874b0fce1fc406488331cc61b9c9738301054246e2003c123028500169108007142a00144e886b3257a255485487e70e2e27842478e631bca02dc50391e914261b1433a9197073e44bc1a888ff141e0cf41a38a111f0611ec0b08e18800b036405d89e10d66001205dc9550a761212002c379140e2554240853b13de03bc3578333016e183c3098617270204cc0028e6323d2465c5094005817602fc05b83870902211437c87c70fce044431a86a714aa1a84002859f066227ec9038a110c8a1b3c360849902ee077c36b871c800f001c9108a16800f06cc0eb8f0f142a085c5038955090205bc00389e1018a0dac776875f1cd61f9c3f780830dfa0f940898411141d001e503816f12aa32cc4f78547071212041bc80fd04921dfc3f38a550d4227ec0ad87ff0e424b9c180816d02ee05ec07480eb0f96183c30a86110a6a2114003874f14220fb4322850302961a04229415b8a92151c50383890a6a46f4882865d0c1e130c508826700a2283c1e28453089602dc21d9381020e056c0a5822b2265099e24584208493152404183ed238e128c0fe8714842f255465989ef072e085c4f08eed0f4a1f9c1248266842f255465982a713dd075e0d98f0f21f628520d9c1b3142e276485492bd0fe6257c3b38eef055e27da0d9c1d71e1e06ca0ebcf0f13a242a438b87e713c2397c155910913dd06ce4aa92bd13a105be6608a1306c2494492a404f8b4e013a0afc31b062e0b240c940db8c9a4b7a02cc7210ffe441a00cc8db0032040c1e0832e803305bc0af80590032000c06d837703ae14f427e855b0f5239a40d982c323563c3403a8f55060a0bba0ebc32b152d036e1e080da82df0f2c0afc16f0a7a13f42ad87a91cd201640af801909da47ec0d9d383019d05be0af800308fd057e00182b90782086a06dc21714b5016600180db069a0f2c0b782b501a2268c29e84fd0ab61e9c3d487ab0f661e2473482990d4e1a84198864324461e3c0ba84fd0a7a205c099815f036626c424b882d2336191425987590e060164332843d087e140a0b7c0db069a0f2c001816f00060aac0eb853d09fa156c3d48e690aad0f2e3d08018869b036c00182b303ae13f41a6938313450d3615584ec83af11f423540db8032) (ReplayFast.packedGroup 6 0xdbc16389e51392330426c89de858f0b3c02c8eed01161f9c7348e63058e4b9c1588f00871b1504776835f871a15e2168ca691982294215bc01900060cac4f2427fa6061ea2064d351019237cc41a87d283a700640e9426587fe38b2107c6530e5507ae3b6827e8287160c2bf868480b306dc047820f00321e8429e81eb00b20e4416182b704ca129c1c581430a7a4712132c36f04ca0b1c212938b05a109964ec82651f210ade02c91c1056e15c404bc53d04ca15ec4f440598a7a025c2b28058812f41fc04b84f506bd07ae3d081eb07220b0c1cf870d0f4e4e341d083b5238204cc8dc8751129907ae29e88f703d5050e3d387a91cc6418c38781e323ea215c4ec817d02f2050a1d0c9591966286a1cfce6320c648d44af435f871614f42ad826d0f4e05fc72f925f141907ae8f481eb12a5083e04781b70032496c29e820f0aca2742107c38b099e155483f820f04da10940b6817f142e46ac503434da3d2281a123c31f13c101664ec8059139d025e5048cc11435023e04b8247011e15041a6858101a211f48e287a91cd20c7c8548da1145e047484f434d8a82006418f89e4839b0da4125838b1d361f9c3f787f10eaa1cf437382bd104e4a440e643318a8215ea128ceed06d60942047c1b7012e0d7c04782b70439023e001834d011e0cc21c6c4771cd21332198c38b0a8211f42b891c5231e1e9c3d480e91cc639a40f1816d0a5a42a4198434d8b021d442a080030aaa0d3474282e302a2427c28d8ceb245a47943078f53037636ac0e0816d08823dd46c284ab13810d7e4108096869b087435e83419cd242a41a54331946609a453343278ea225b44e082298c3208a2164c2c912e50bbe00981be84d70d7c2a0837f1dde12dc3b184271cc61c3c1988e5884a31f9c3f787550e7a0af491b826a81a70d844904097812e06dc1c580d3244a15042b28a5a81a70e2c2a0922501a20bbc23e91ad213e469454b80b71636092c1b5912724fe12a48f84097836e496c0db80030a820c9c04780970ae2159452f4097864e000c811838b0a8219d423e855d0f4e398c0f1816d0cf213bc1f6834101a609441398097004d0d0633a92a90b020d0430d83b1088a17c434a43418cea153c9548edb068a0cf41a39219088a06ac2d88694864f150410e8751063e25ea054c50d091a14a405442ef8032284a0dbc0eb11b62ab415981b6848f0adc28741b781d6150418f8a7081d7091c075834d036e0adc17781b706de143c19384d919824af44c443278a1e33041b78327071a0d0451d82c324d50e36171826f15750c9e660838f09ea09b48cf816d0cba11cc2e48a3485df06dc2a082ef0aca2902177d1ad04de143c1cf8ac0836f150419381b705de0e8416083a314ed0bbe193854105de1c5c0848974836f1504193838d07420e3c1b683a9233246e409981b723ee398c53a87a70dbd0ea62a08327071a0e841d1c38f06da150474d91990fce46e47318133036d0e8653e82691d362b4c3f8919123ed0e3638b836d12ea12242bb43278a820c9c1c682c1063e29da1c6c3270a820e8c7428151011e0f041c783a108ee47dc1c691470db203a41d443c1863e29f21d1c54114462904134836b0af23bb451c881d08ee1f9c01884f514790c9e2a0832705de054423e83a18a8215743d38e6325ce05b40dd438d89ea1404567434d8f4203aa18ac48906290c9e1938a2281d7091c1a6838d11b603aa1cfccc102fe1adc4c940eb86ea150456580eb158a42cc32c909926c6333424d8a37238e12da075c0eb235a159451b40eb95960e3c45683751316143c10e84f5271a125c9b1919f0db209b48a387a920260b0c32f86610bee05f40bc80eb0f124e2c51b90a50c86140c258438d848e0d3446d838d235a390c51b438d8a1e0e344c585410912157437f87a9156e49741618647146d0e360b6817f23562ada1a8c1591cae251a147c151051e427a1a6c8db0a824bfc3e840a9814202a21a0ca41198228d2137ce850a3a05440e1836f07220b0c13790108663001c0f243278116258a003c05b000e07320dbc1e302da06da191c4770061038e23e8314808f011c05680e2848f091c1918019000627cc2a091c50f4e398c8f489ed07220b0c83187a113ed0c8e00c8541117227ba18ac17f0dfd0bbe4c9808b14f90b9683a898885b3022c51242d59452296452d8eed1d4e4e32169c451144d0b4627a89d4859315cc4b0426589fa13d450d426386d22072123c01913d5025e04b81b88433198c8ce40d786be035a0ebc08d0c1e3d6a0afc363071602420adc36705a905263f387410eaa154c7ad82bf0c1e0234580411b8306192a07cc3670c9a435424b84f721bd0246125809105a2098c8274091a1ea0b4c7af826480af0ae4048805715d63c3c57c4057855e024402b82b502360c9c54c8ac9164a03e41b18eed04960e340eb411b86ce1a9c3f387f31cbe1d9c1778ac922122c9207cc3411531026600e8098812302443638d150123015c19280910be208ec10c814881230ad419282af00ae024408d811d0292056c07c815f0699056e89f8148803b056c00e80d882b7101c209841518ad024604883250be208ec0ad8219873219dc90982d882b7015c0a4c1491ae504866d58c3b035a33aa048c2b5012103de6738cd5034e306a051cc691832100462e4099a6de319a048c2af00ae)) (q (ReplayFast.packedGroup 6 0x9ae0998e568263060c09841cf8ff21c6c3d482470ab5031e15f833b23d100b62a0855b084a1e9c73192e70f521c3c1b4935d039e031c0918e63071e07b40164187830e06f2131c1890b8d09461cc86771f51093e7318e5f048f1354973421f82d20714260420f9d420e5c08d8026839b054c29b8f6d098e19547da40f5800e03d41dc8a8681eb122414b855c81e30ee44c240e3811628ca069c0d100b74e1c9c6401189ea0d52004d09f25da4d5c0a880cf00fe4e3a003c2cf00b2001c0a8837700b603ac1c580090496427c05b82508013002400382cf00b2016c047801101a613ec27a80e3234a4d640508a9c81c70b3c02d808f09ea01640038151099e03ac0718659216649dc46091af1e9a093c108849d068a3b5c1d8921903ea3b6a071c2ab0c1625fa069c01100120b3c02d80eb0716023c136816d23560c02008c007059e016c04780590022034c8d2828f058d034e167805b011e004427a8009000e133c07580d32382091c3058985198225e2069c2b705560efc4bf4011864600261678059000e054402d80eb1282193c05b81c1001203d4107400982a20ddc11f9010800f0b3c02d80eb07160164047853d01c6001c16084f5001203c400882d502da078c524871a802342ec52c4009859e016c04782c109ea13ec00380e30a7a03ac02c80090022056472b896b0c16295a008ca5901a625b2004c2cf00b2067413a800902b2395c90f89ae801326c440d826a800f1e8407182cf00b603ac0478059033a073400882f7000e13ec27a80f1004629640048a5681e30b3c02d808f09ea03ac1c5853d00b206741b682791dd9002632c8ff923b1001e29e855b0f521ecc73487671dde087c29e855b0f5239a438787a7071609b40bc914701e2092c1b69189000e031c7f8864500110046167805b011e03ac07181cd04c613d402c819d0aaa1b3415d831f06da004432c91d9128d00460088eef1d260b4a131c38b0a7a09b42ad817f0f661d9c7778b0304c629320e6c2cf00b6023c0e682d109ea0dbc1678059058649ac02d80eb05720c9a168c39105860dbc16780eb011e14f498f855b0f4e1ea483182b9271625ca0e6c2cf00b6023c16084f506de038c02c80eb039a49dc93581f9057a092c1c5836b0eaa1ce441341cd86de073416842c1859e016c047853d0ab61ea452480e3859e016c075838b011e14f426780e3058246ac33b816d04da078c27d8e630ec20cc477082ab116a2a4a198cf0d0d8e08ec42442c181c60b3c02d80eb011e133c160833109f61554366925b05562a4c32c91d88663038c1608323859e016c075808f0a7a156c3d38e5f07160c8c1b08ed48647433c54d42c185860b3c02c805b011e133c1b7926b05822d2c9c682b709d628b2160c39106de0b0c3d387a920c64e2c51940e3841e0b3c02d80eb0716023c29e84cf00b21e8418084fb06460564071836112420b0416a816d0ad50c8e27a84cf055609645464301871614f4136855b02fe1ecc8df8a888583395c4be420f859e016c04780eb00b2083c1608301198232cc4bc43018ea22612107c38b099e0b1c1078300863f0b3c02d80eb0716023c29e805905a20b540b681e31cc61c843b087ff1dde22ac52f401180222bf2163c4cf058e0ada180c4251521001e1b6800684eb09d491a42d5813e455213cc7e70fe2398c373827885a70e042a084b7000e22ca13cc1e3000f398c0f281ed000d016e02c835100b500461c38cc102fe004458f420f998205fc15b826c80b7236c02d40cf82a20ddc0e182c3072e07ac864405b80b2016c0a890cb019d038e54480e3152d033e02c805b0a82054413c894100fe034410782d3019e13d404589b0819f15042ad87a70f52398c73491e9019d0b4e4bd83151511083e1cd869b02a20ddc0e182c3075e4324969820e84f309e406882d30a820ab4488938d0aba12244d842d381a20ab454d8cc11eee2a2213cc32b08da0ab42a08a9b152a25ec24485010aba09e454942c789ea330454642b7954613d455342ab952a13d454b427987ca1282123c6011535020e2f5869480b7150412380831c86258415888b9145100262a0855b0f521e9c13691471ada1d5402d800880ff4aa433a807f0c46187413c844525ba1a52123c331048e1c5c04182ab0562487c15b42ab8a8225b413484f505550ade16a838d14bd0aae2a080d112e60d2c4b5857906461f9a123c71721d2487c89482d4810719442a080830ab61e9c7318247055628cc1c7919f25ce19740b6902708ca289a155c5410ab61e9c7318103225203448f491fb05a5091e7c880838a8219441558a2d09ea14045178a2b048e28cc1f280830f4e4362155c103010e0aac89480d109ea43a454a42ab859e01640ce854106da12242ae87a70f52398c3878e6923723fc4256889515464b9c003830081af14fc1c180d6848f4aa433a824700fd0a7689480d0848f48fc13c402da5ce00b4180420581ca187a0e9c2c3255a09cc04bc1c70409016604b82cf00b20aac046c097059e01642aa82a903a608942938bad0d9a3c3414e808c83a70b3c02c80970552143c29e801908fa15743d387a91cc639a492a834c812f025c00c82b70a7a22e412340978f42074c83f82b70a7a0b3c02c83930032025c66082c70586418c47842c78a7a0c7c4ef41d380321e840018541058e11f40e942c78a82) (ReplayFast.packedGroup 6 0x4414038906301d21974307822d045e0b2c12d828f05f2020a04ec08500b2013c03582a913f501ae14f809480b7021404a853f0006040c06e855d0f5239a40c180d100b64954035405b810a000c081818301a204fc02d8176812b1504045808500b20272042c003010a163406a808519820e3c29e8011009e022c2aa809509121b0c154855d231e1c2c32e87a701d2183c12786cd0a5e2b7c2958643214a1a4489d8237079d025604280d5071e14f4027801104a6040c10e8555072e12242ae918f233a1c2c3d380e90cba183c731831125ce08b4117816d01fa0a3c08d820f012a053c0de4085a442035429e801106f2013c04580850912157429787a70f522bb47318e6902a247a4350858f16050216154801080d7016407889fa800703d403580850006086a042c06b01d6253c045895f14920212075c0eb027f0aa402740eb80d6022c4af8955070603ac85d894e81d70a9c027406b8386013c00880d50a7a0aa403580eb1172265c11281319982268a075c04f00220aa406a853d011622e44db406b81aa01ac0759257010901ae075801101aa01ac0e640eb859e035429e814c81ab0044071850e809f03d402740858a82073a035ccc106f204fc06a8153134604c40fe8187012a01ac12380710f4d013e0db804f0ea2013c2b88059010a150404587d106da0d844b982e301d50216042804f00b215040e990cf0c321fe43ff8f750f0e05b49c692a30b9225b20e9c08b1382022c042804f071613d4136817f135a016400385411a023e44075826f12e506de2a081d30ea206da0e9c54103a606de29781b683a715042b8814d811614bc4d040eb829a022e075808b054e001a0aec375012e074c1619011255a084a075c0f501d615d40ae850f1d3e03aa0aec019002227748f7895081d703d42ba815d0a82022c4cb84890ca2157453f87a70a1e398c8f491fb15bd022e045857501d5022e07a80190aea05dc12a853d036e05740f887510fa247141b687a712d2398c04542558aea0574042850f002227ea045c3790a1e15d40db815d0ea247a44cb89a302a2434202dc53d00b6022c4f141f1803225543a889ee839b016c4d841838006087400841778022001c4ee865112a1057600c82b30d8e44fc4108011000e15d44ee8a0113f20954776408d811a254209ec289027904fe29b8abe827b0afc1c3830c8273194c1d840bb8176138409ac139027a296207dc1cd225503d615c801901c6236c2a0805908dd03c602d8a1081d7496c0db40e3856a004206ec47d0009034e2c18176811f06dc5594085859e023a027c2cf01d500660ce8018807317bc0b340378a2e095a018c135050d00b60ae81f0803f00e40274011805a09e400882e3003e001c2a091c50f521c3c1a08d050a5e289200fc01104f2007c003802d04f200441718541006247142b887a91cd20ac48548a22806314bc543402d84f2004400f8085006e150415b802d2282452c8a6870d08ee00c407a402d810a004401b82b701a6450c0688eed058200b2069c085056e150407840858ca209e4008801f002209e415b82e306961f9c72f8037059225cc4b191bd0cba039430f8343041e259c83a80d10936037201bc717056e150413c801105c600dc2a08268806f022c4b5401f872a1b1c1d94011806e004400f897f000e2a0c24483670aed007e01b80110a82001c541827906ce007c4a082b115461d2c53b401f806e004451691251bc5004601b8541002214bc13c8007003e25dc3a880fa803f001c13c8941150e0e3c158801f036d004601b8279027e004406985410dd6038a008c037027e1fd413c8267104200dc09f8541000e060c51780850022120c09991f71455099e13c8037027e15043fa8a3321ae1f9c72f90cf0562288a09fc541000e159451240e392c22614071836505a9038e4b0897d06ca140409f40378ca2038c13c8037056e25044e08515055a263201bc0e3056e09e400386510a8209a477689b90fce1fc43c3855b04ce03444108539006d099e731824f23d200dc89e89a681c7150407182d3056e022c13f90d70fce397c731836b04f225042aa826b04361b6c05282ad1cae06fc7d6814f02da1b541339105105e183c074844323c9099e4c98267135909ae135801084ff09e44a080071342145407dc2ad036d038e15b827904fe03ec07180d39042034a071c2b704fe03ec3fa82b705a609fc07d854101c6435c02d87e70a72034207dc541000e03ec163427f85a60adc13c800704fe0b6441086c701a213d432682d085b3001c13c82b705a609fc1b1803705b20b5609f930709ea0b5438642d986961f9c02d82d58a72086a13fceed0fce1fc43c3938d0436208429c89a0827f04fc13f42d3856e0b4c16a84f501a209e44a080070ca214044cc8541137a0d7c86b42d585a609e415b80070a0213d40688821071a202a169c2b7000e0b4c228854104d22662169c5410dc10b4672791371c990b1e16c896485570bbc0e04267870e141a0c1c50109ea435c53187e701420aac8fb8e63037e05b40c18169008a44f4536882f01d2099a160c24f0fcd09fe2a0827f0ab50ade15c8278855747dc050921b037e0a5e093819a851f124c401427991b6001c195857514fd02a62a883e525c202a213ac153093607347de424d849a0c0a123c53d135e13ec2ad40318062398c72f824701a1)))) (q (q (q (ReplayFast.packedGroup 6 0x1ba40f040118006001c06880110cea0de40ec865d0392000c4cf89c7137e18a48de4011800e0344008869d002d008634e8379075607543a38782802f03f489686dd0dc6009a008c00701a2004433e8675073a001c06880110cfa19d41bc81c30042078400b803b1ea606242a783ed0b8e14a490084748043000c0e480208023000c00380d10022153c14583e10a3213a43c1818b08d211741bc81d5036a3dcc38a869d03b200840e48edb06f6011c2f2922500064c54575404787a61a547c2804700062c5c00e83068023001c068869d06f2018436e84ef22921e0c1d583ed0021011e99586948043000c4cf8991009e26d2008c14f028a019a004c35b0499001e00382ad0006011c008911b0042001c00481c88043000c0238011000e033c88d8983135600840f989c68043004400380470011004600380112222488402c80070022265c0108a7f018a3da43028aed0a6a160424084950d4e39ac0f9875f0c1e1f9c0868efd15be397c57291bd081a0fdc32e81b31c5d008629a83790e2a3aec1d580b715ce04cc24b810d15ca13dc1e280210531016600880072222004402c84cf008e01c404286b1010648842c08a550fce397c83a829315f62bf427b8e1c810b054c89592ed0115020e0088071008e01643028085010e14d400384cf0126026c2a58efd08ee022c0a2822b0105022e3fb81bb26ae066a041c051099e070c0a280270c3e02bc29893330a42183c041408786b614d40038161099e07040df814503360054037807524220cf41528efd0c1e11dc736408596322c7c4db8a9b090e0d9c1e280c524fd020e1ad8e6c80e3043400840598022001c1cb8535099e04342a58efd00a211dc02c807102a63aec0ec80fb0376070419f83590a523df488590ff08e901c6003801100b214d477e854b099e01c42c0825b010501663fb90610c3e053c0a280588107004429a800702c20e5c26781c326ae020c0e0814f03a21cb41ec9094810700fc39680d3231501c62a583970a6a070c1bc825303c20f641ab8017045a03fc25282cd079d0166013833f255900460018011000e0164571825915d60aa44a08a8503e62be202cc007055a000c0088059133d004600382ad002101ae00180b2802348840018047136a0d9c003801100062a640e48581018a1a9c2408e6b0ebe1fbc2f283c30e7a3f4412d92cd0d0e16fc0fa4059839247ec0034047854e001e0239093008e446c0038059130e2ab43028ab52236330455585e923de29c202cc0472126016465980590a86011c88d8007098a265a02cc0470c0a446c0038aed06c2011c3028007223601644d040478006001c023808f1322016e001829a808f001c023805b00062504035829b000626ac66089c680d7000c4cf8ae315f203bc30c90f680b7000c003805b0536001c02d8003136a05441bb81d9213e26fc05b800324aa1fbc3c282991cae26ea023c007008e0dcc4a0905f072201ac0a882c320221d94119831680d7000c980899e808f000c003805b06ee05448648643008e072400189b5138e15141b082da808f0ddc0a882c32022070c8028047213d016e001899f15d620dc91a404f80060dfc1b385fb1355001e910804f2126001c0278a550fde1e140868ac305761c5475d80b705322b12003c04f2126001c027860505763aec6598b1f0a6a0de41d5813301f2043458c4007809e001c4c5837305c60e9c4c6899321ae1b2c3f3905f1cbe0b92003c545009e424c02783670e96001a027c00300b615140278ac911760b8c4a08ad515ba435c1c787e70fde398c72f873d237a4414330865f0c220acc53d806b02fa03b40f3406b86ce02e424b91d7259a0ce40fd8179026e0492027c00300b603bc1c5804f05c6072475d8a990496056c38d87410aa64374038404f80060e2c02d80ef0a8a0d9c03580831282013c86b87e71cc6397c86e8085219e2c42042c3910109013e001804f16550216001838b0fce1fcc7318e5f0e7e079c0b6828d0eba092c8678aa88107000c1b381c9163a2a6486b824b02b60522038c1d7160101ae02d82b3000603bc1b381c9163a435c3f38e6321ba2c042408e6d0c1e094202dc00306ce26d44c882e30a8a25044df89c70c9a0b6a02cc5451241013e001810b154100660018d148023000c05989b4800f18144db40038022001c02c804f0552000c071805b00320354660858d02620424526405b809e0044003825305520dd404585550d9a2eb45d78140803300440038059009e0aa42aa80e301161b345d68baf0ee6006406a805b010e09644d6405b8022016406a80e3000e013c154808b136e0c5458140198022016406a853d01c6013c00382a90006022c4b9863314bd004607a805b00d60424008857500320232035c0110aea000c038405b802215d4001808b1342292c50291e3150e143c27e805a802301ac09f801080d715d404e806b012a0214041409d80d602541b68dbd01a902562ba800312ca1134521406b8aea000c04589a100d6292a042c01901ae27ea041c575011a043c4cb407180322732035c08715d9016e2878ded1695000e00c80030206016c035817680b7016c04a808500b2000c081850f091201ac4fc83890431016e04a853f010a03742ae87a91cd2495404e805b010a025400185810a7e040c06e855d0f4e397c0c1804f072e15541c7918f237a) (ReplayFast.packedGroup 6 0x8601d80550032208433a813f015603540a8807f029249543f7873d0042427c89c80ec8157053402a882103a204fa04cc14d01ae006400380d50132197405585d3027d02ae5ca80548133053400c800701aa05d404c811b0a8a3a3204cc01920fe00ea02ac0b900aa02560598515056603b202ac0b9027e01541b085470e960a9c0a44055827e0534076805501aa006401d815101220d84230860f213e3a140e0851b1efa479202ac13f0a8e0d7408a403b807604fc07d801900aa19c406a403b803205e41b980fb20be02cc363803b0171024600c80070435021e04a9221010e26bc07e8099219a2c62043d221012a03f404c8b19010e2c54081919302c5021e910809501322c6407e86b3012a488407e80991632024406c80ab0d8a021c84e89ae813b3a240ae4099a442024404a8099135e4af406c40998206024406c8033871e00ca04ac2b905660784048d221018a03f404c82cf02a6044c04a82b5012214543d0809c8227031491082ad01f90266062922101fa000c04c806b0d8e027465980b2818b42d43659221018a2b0c08991151526120444d86ae8227488408940c5a4420314089d0fb135d03160818063000a0a9c9108481152616040628eed0fce1fbc3d28e630dfa1e1419b8113253e14440f181a71b55083e120938483f703dc00241f58a4615a20f7d06f01a103660f78a632442295c06c81f5015633048f48a670e3639a488c8a55148907d606c86b314ce488452b8391221e0cfc1b8906307c602fa0f9c4d31b2d07be0f78a6703e625ac9108a57196628e415481e181ca16040f08c9283e7488415c8a5683df48844108a568023127c88d801082630e041b0922926c902ae055922115f502ae0f781310d9607cc58483a70f4202ac0fd8a4e83e704c40f782b1157243cc1148a4e83df07bc57d813103e6293c1d38b09134a32cc1568ab883e726940f98ab903ea1c4c54541fb95c21fd458241f583de0acc57d41f383de2bec0f982a9151507ce8f189a483df0d844d2813103de153436285ac83df07bc91241f187aa20ec1e941ef86fa0e0c58441ed80b600620a2c0b3056a033c90f814482f305e400c40d786fa0e14059813e8033006405c838f0066035a00cc1ed0032496c09f40198f4200620f6c14921d207b48fd814c83db04fc92b871b23d20a720e9c36106d603aa0e7c37703860b0c802868307d23e542ee85ff088a037c17641cd82a245da0e4c13f00c203e40e98367073204fc03086752412423a051c0a3039a07240e78c5e83cf05940cc41e583ca16a209ac5cd1fc102ee05d813514850796219804d26fd0786061916a83b3066400241d78a663d220eac48b00a100062e8800083a703e408784cb0249030e06180c5017d074692c915c82f74af409f403386da05ec2a38032839f07341fe8c6e839b028c0e4841307f631820e4c417082a09920dec6c5046904ee071810f0276378a051c0a3183210642018e28836f146480f41a38c6e18f20cfc1b11a1d03de07b81a3033e06b468741a3986e068c61141b3832a4afc251850c830f1a2c7b9418384fa1d6a0bec51b1f9103a63c18efc817f02fc9108a28817f02fc074408f8916023a0a0c30904723eb2059c2ad05660ae405f8145029205f40a4806b0d8e02cc0a280c5028a0dac0a4858109023bb484787e70fde183c7318785089e10ec649922d23ca03440038851028105f68f180d2817f0acc05f41059876324c0828cc282f305341c380fb06e60d9c0bc80d5008e0764076811b21ae0afc3f3875504960ab40a44179829a03ec265811b003202e4185867b0cba130c06840198d8e006206fc21101bd00ce1b690a91bc637943f380331cc607b40f182a103c905de22a853082c310b402183d680030bf431b87250cd200047e540579b52134c6c940038006015a002c0030009056e00181ee82a7000c20e414d800626aa0a4c003132105160018a7a8283000c4fa413f800626d209bc0030a1104c60018b06824b000c580411b800626fa087c0031639042e0018ad48213000c59040ff8006285207ec003162d03ee001899e81f3000c57540f580062be2078c003144103b6001898281d7000c54c40e9800628c2071c00314b903760018a6e81b3000c53240d7800625c206ac00312b9034e0018a3e819f000c56440cb80062c9205cc003138d02ce0018adc815f000c554409d80062ca204cc003137502560018ad08123000c54f401b803639ba047c54709ad023661f86b51b65018e29a8e85009d005600a844300c5022e259909b0961021e9368d04810b1b14042839b20a5021616b911c810701b41f74071808e001c323815101a20b1484f869d0d49019e70f8ed11c990196685806500550156001804f008e032c4cf89830702000c00380d100aa3a448e491fd137d01560018321012226ac3998990809f001c06881c3009e14dc00d8f22809f4884023800701a2015430286751fa2013a02ac003008e160491081c90a6a3bf423b810d0d62015454a8c7d152501560628eed0ebe36ac3f387ef1cc6397c37e86e500aa2c4c206863480ab03141e383c507922c6497391bd0c6a015408940618006072200dc41b003501660018af921ae2caa027c0032489007604c801d009e03642058e1a809f105c9a940478566004201dc36702f5005e0a281850371004600380d10022)) (q (ReplayFast.packedGroup 6 0x5cc267812f185206c4694412f833a0ef4278807705463d5409785f3003a402c178816f208d059626780a102e6015405081651a1e067403b8f5503310596001849109e1015603a80a102e6133c0ce8003026a074c09f803b02ca065416182410ada0664346868b1eaa4d6c02a41d38006123c0e9801d0bae4d2c6968d350292309a0e9c1f3000505966988d3501fe309a08ec2b50b02344a06dc0030a6a3b0408e845e80eb074415c82af0142000c15a813102e6133c03a848f0a96182406d80bf146e145452f40758142067415c80030d66074c0ca816500ea335206dc2b9014201d40b9854500064df48dc838f070e1c440ec878b01b62c7c3598afc83b3028415c82b50006290c53f8aed06d21acc0e98adf15ce3bcc78e92ae83a7149400140a1800a076400181d3216e028400141d3813e000c0f581ed091e074a0f5c003013e3eb473b90b70fc2027c04b832503d507d60fa81f90226046c63841f998c6035c71741f598ea391408a8e3283e742dc2d041eda16e000a0ecc1d9000a027c0f681bf012e01dc14b41ef987e363407d8d9a83db0764002809f000606fc04b8127033601bc09f87da83b3076400241eb8ea6078a0ecc13f03b1078e0f18c6318e2037c62c41e383c6387408a8e0c83c7021c07d8e2e83b30ad40018581013e025c2a484cf055e3dc42b681b7046202843a981d304821a2c3468dc103b231ac71c80871c2507660ec81e1188a31040008c7883c3052409d8e1c83b3313c0a48df883a7025c3a9801c83a343ec00141cf837238820e6cd4926ea00f4629413f891e000a071c0911b41037661b81131865032e0bc8563027e032a069c67d1dc901ae95e80dd017e01ac07182a724b6034a06ec06b243e038a035c06b055a034a035c1c900d632cc36380dc8393000c00c41b982a2037c719417b8c9e4e240b3415b98ee054462d41459866037c618410f9942329c0a88ca4800f001c068410b85c205a2084c1af0009010e02183d504f615fc03f40eb8d1600ea065cd8302f636a2050c5f3014102f66178d6f034e341a04ec535000e07ba04cc0a91899008e1cb809c80070ad4001810b057203ac087802304960e2c28a836b0d4e02f406587e70fda1fbc0fc87550f161cf415e832f21ca038c05b8377213e001404c82ed006e04cc32184b50211043e07582b9055e487c06740eb85720ad4075410b85720abc00182b5021641fc0a2810f01d74884075410f86d61a9c3f7873d21ca487c0ad410b8216496c08740f3804203ca0d5cdaf03e6345a0bac1751b2636a406f8d82827f06ac09f81b382a236720d5cd81019235fa0bdc0a91b3d05e66d98d8d02a236ea0bac175022605446be41759b2203b46c04163a6f6122c1db41618a6634920aec51b03e9015e02b8d1082b301940684087881e021a0a9c411010d05462068086829b121c04341498816021a09fc409010d04ee20a8086826b13fc043411f89ee021a08dc405010d045620180868227100404340ff87fe021a07ec3fb010d03ee1fc808681db0fdc04340df87ea021a06cc3f3010d035e20c808681ab105c04340c98826021a063c387018d017602e813480c7040c031404f8206013a062c5af02c1030629a87f700821eda05cc3bd0c1902a62038086806f233c91080a9003200dc2a888210172013c07f81c90b3202e641080e302f602a600180378cea02a42a88edb067a00dc1a280b905d502ee1048580817308fc04b40a9806e030204cc0eb03a63bb412587e7017a48e43aa4037919e00dc04c80a9119e00dc04c8675247e4aa41e683b10cea142c0d991d2806f44a406488cf0aa2208433a80b9006e03547c7849b030213a42898ebc806f233c0648099017619d40e7803720d2160406240d5800a488409d40bb8cea3b9c05c88cf010e1d4c2498325023e361461d84111b6902e633a80b90176188430d84450d2902ee33a80b901924aa434a86571cfe09dc00e8119041902e605c85510cea1a3405d8edb068a0d1c9ad90430bda487406f40bba55202ea064c8cf02a207b415a8159010e4aa42a886750ea6160406286950cae0ec476d8347243206ac1f58679036a0322062d2a90aa219d405d8edb068a0cf41a385b124320c1205dc5f1076102e695486750b0a44bc1a2833d076216c490a40ab8a0a021a051c06b0031028624880a1037e47dc2c3803b0872411c02690091da61a5427381430626088a04cc05b003101960328f9a8103020404340978382076204ac1b903f5007600e8439010d024623d808680ff01b422a81d707dd01d60ce80ba80ab01d418b403b886e028c04340318192021a010c3c5010d006601080190076024401891ab1e1a073c03a8f550076006401091c10236024406a807f0062073c10d8377027e43243218f0b00aa1f9a018c03b0032008403f813f05860ddc0e180310c863c2c3f98767012a05241cb81ea812b01fc777813e806302e403f813f012a03b4048838300760084161801906ee4a1417681f900620ccc0a440318076008400c837705860bb42db80d52382046c04b8031072e1ec410d893d045a13e424b816d12163b9204ac03b003200840e182250292151c03f84c5027d0246010803b00320734048407f807602543d080b880ab05cc2a28e630f1e3d04746926f0291008601d805500421e8409f40218042086c04c92570f21) (ReplayFast.packedGroup 6 0x29413d80990176012c052814d1c2502ee052814d03650266052814d1b3d01860a7815f0936040413188ed02ae014400a81d280b303ec02c814901310166624813b1bed012e0868059020a06c4025801d036a069447680ca8097041405e85810392051402c851f021a07542d5868b0c0603a42fe8185031601840258281021602ec36e4061817a1a2c074818500b204340ea806102d2000c2d586030b2217e42c08277054e4cda030c0bd0d1603a40c5818500b206d40d2810109d201dc2d586030b2217e42c0826105ea072408681b103aa06741678155056a0184939809104ee08ac0e68d491d7e07fc3948ed903ca00840b8896c80c304340d892730bca1604130814d039a352407d81ff0e523b6431a832d24ae1f2202cc0bd00c21a3408681c1037201620f2cdf51c2e378417e832880b3041402c80ca8177187c1ce406180c202ec1784061838209140868105038206e406581c1037604340dc843109ce1a540308f448363013476741618ede126c0da8160802706c400941838306004a02ac0550025032e0658012813b027400940438086004a0b0c1610025077e7fd801283bb400400941db9112004a0ecc2490025072e0e5801281830304009407f80fe004a0aec15d00250046008801283af07c400941d59ab2004a0e9c1e50025073e0eb801283933a0c00940e981d2004a0dec2fb002506de2928012811f023c00941a7837a004a0d2c1b7002505f60be8012834741bc0094085810a004a031c0630025067e3588012832b3c9c00941918a76004a012c0250025063e4188012831b1acc009418790ea004a0c0c7d9002505ee113801282cf1394009415f8866004a0a7d37f0025052e8398012828b3d440094131a236004a096d0eb0025049683580128223438c009410d9ee2004a082cefd0025040e30480128203152400940f78a96004a07ac533002503c6245801281df1b1400940cf8d96004a05ec56d002502de2b480128167159c00940b18ac6004a057c561002502b629a8012814704ec722407983aa004a035c4551f7501862d585b30d29016e273803080b30514009404f802614d40e1814a80930e94024929d185501260d681a719b1011e0868012808b35bc68384d31ad500e67668f54806310d4018402da6f6004a00cc1e90b4e068c81d40178fc2002c37b401380260722006c00d001600fc18c40138026040c00c8061002701ac0098103002e3a9405b803901a200b405940398492005a016c0ef259248d200bc01700b60b8c059838b009e004c659803903be05b4268814d022200b437d403985c61c6c016ce691282016200bc0b31966016c159804f050a040c051802d0d8e32e4057815f01e9004e081807b008a005c0038005010200e4059819901f2049c1de805b02f6065417b80ef002500e60818017000e001403d816d034a02f2009cf550026490403b8cb7264232f2016d337263a48b40bd4017808a01ec0818373002e00b401c819d055a066407c818f0202016c0fb8e668073005c03d8103019e0012016c017008a01ec081802d019e02cc05186c7196603c2016c0450206028c040819d002e011403d819901f2016c0c6818f008e07740fe802d07ca3dcc3458038808f16040278cc2802f040c0228017000a028c2a7807b03860eb404b80f9024e3e0c0c8812500b6059c0bd818125da04b41384017808e153c022807b02060dcc0e182e30566016c00b80a30926160402783ad1cae06fc0a786dd088601240ed81050a321474058902f1ee5012615580ad16a601e482b404780f60dcc02382e305661604024814d1b41012655292730b5e3b4c0a78048808f040c02280a300f600140408aa524e616bc0238ed31f06013407b40478936061a022c131000a040c03d80070a6a3bf404e80cf0ac23a9483b8045008e1cb488d8373038606fc36e80ad26f601541d6807882633d442458080824b32bc5c740f980f602f40d2819e819f3eb4003404f81de02ca00cc01900d6006402d804f000a00dc06881310032016c01b80d101f204948fd80cf039e48d2092c0f9024a47a40e7c4e30e3506e62da84408363128c79c41639ad235141948edf02c506be6c08d6f1a9640dc101415b81ae021c71140fd82b631ca054c13b01fa02a462841838d960dbc32c82c30d3209041764171806627020b7c11319150596351800682c7168c1004047a236011a0a2c1632632085a097c58101d904ae25e812a823b0a0c2d9818281db03b40dc81cf02263832076ce1d1c8a03b471741199d9a4d2a07dcdf51bf6021c62540e381c630dc6c080fb1b21038e0a28087022a35f206dcd6f185e021c6b440a18142383c62981151c0d0286050808701f6389a050cc5d01be319a02ac5630b85000e001854b091e182402a80e30572488458d81190142000c08e8b2301b61acc57484cb15fd047602a80e30572488415a8a970a2a0abc5634119a442015407182b914b6015415a80e305722a5c58d80a10b2e1c34731811916464a0c57f82af158e092c30c83348233000c02a80e3057202840ce86b315fe06540b8811c81d703540f0807d1c89038e0018f7b056a1604001848f00ea14640718003091e058c7b983e5023203aa03ac2b525c5015602a82b50b0236ac15a8581014205cc2678d1320b635cc0d78cea80ab02840b2800300aa124403a82b50b02))) (q (q (ReplayFast.packedGroup 6 0x2601f8d39002e10bc7f98d2f1a76037c699803d00123e6200bc03f1a7203c46158b85170e34ec04381151a5e34cc03e801701ea13ca01fc477017900f609f8d3b007a0f6c0208cd9021234aa01ecd3b1856021c06b8d2f1a7e41540248004801f003c01f80c0806b4bc47e0403187221f1411d80d2804f06d400a401d82fe268a00dc1bf002b029404f801b00a200540368009000e1f8c04187e1063a162c2bf80f7063603bc34a81bb00823ebc095801d0cb603d402a8102803b04a4009814705d20b9c13980bb05760e742e082710239005600d80150d16027c00e4015813e005400ec4ef02b1005600d800101ee014404f819d02ea02241e98ec907aa1dbc2dc80d1000e06ac02b8fa701de050c0dd804505ee005482c80e1006a05bc6d5401b80ea00240dd80d1014a009c18e801d01a2006c0528027063a01140dd82f7013602740ce85f10d12090c11e81ab1f4e112407b87cd20b2049401e803502d247cc644401b81a2006c013c6971f32019200ec1751cfe1a6200dc0d1014a0c740dd801b02861f340ba85d50d0a419402f401b803606dc18e827b004d006e05e920b08b60192009c14501e2004c122801a8027006c009801d02ea0c74074401d81ee006c0a5827a8037004c0018007003600c401680f10a3a147c07a801d00760f9c0e081bf024e01340b4819b07be0a52018c01b019e03a434c81c1037e40247e680308037013c00d80cf039607ba00dc1450852006a027c04f08460512027c5d700264d2c0df40138026072c02d80cf048a06fc02e804f09ce1a4c7c2800a809f004c12281cb00b6013c071405d819e43e41a39023034614640a2826302ba0764009805b038209cc0aa80610d12017422d901680c3033c107405d8d12405c22e85d7016a45e407d405b8202052a009c009037e070400981cb01d21d4c02d4013837e062402e810101ea126c009830e80bb147403c810480a701fc61c8da9022a364a017c07104f5007e0e880d08017002c0fa81e30037415404b400b9876002c0438daa8017007c0058c0d17e216bc148400b8016007c5d1801b08aa361403b805307d6073c017807d00c20464058868e80a72e8c03b8ec908ba116c3f185a1002e01cc02e402f974601dc764845d08aa073c824875300fa39146568cff1bb633447298d3d024606b40f4805305ba1b4a00dc01b00160784709401b8016007c5d1801b005e073c03e8e41027603aa00dc00b003e006c017c017005d01766ed8cd11ca237bc7298cff00ba39f48c1401b8a36002c00f8ba3003600be0518e40803701f482a801a8017007c5d18c5918ea2cf42d783d107aa03d400587e11e921154082401f974600bc62c8b3d18e20324635801f18f201de8e680f708aa12e200fcc71019231ac0018b3d1746007c6e084591f9a30a47648c4108aa01842d084bb01a2307c09a819680c311547e681cf0ea6025200fc63718e203246358b3d17463b246208061094e007c60f807381ee115425d40619d9231046388753183e12b400f405588aa0152017cd85005e035406b8ba3180e38e40308455039e1d4c0904061980e2e8c07b84550b4212ec090402f81aa035c0018e3900c21f8c6f5845d08b6333c0028ec91c92001c6eb901d0e621cd4763802f0dde088442a826101ca32a2030c0d701aa38e46038ba30202018407a849b02ed01867648dd7209232a422e8753199e473467d8855022e392a02fce351c4a037c726405981fa056c72381531c3d015602a80b680970ef47814039848a025a014c07700710066277868b02e9000600c805f0002009e12281748003009c0588003015e006402f82f500a2020c22a8001020e00a47e68119069e0d245a68239062d00a60368fc11eca0012013c019020a017c0658245003302442c0809720ce024c00e85ab0d161a342fc86030bea025c833802700c201640be801d01ee041403980ad00961e0c07380050052082c6a4823b05e60062049c09720ce0bd402880b101b6038c0498119037e001407c8b3281272e445978087173901fe06e80d70236364200cce3d1c76379c2e8801880e3040407a83dc804f028405480a1004e315406c8c5e80c303d4082404fa68a031402681c0805704d40684027814203fc0a48e0880130004052809b03ae0f4c80481b500c10006000804f048a0294049809b0202027c0ce800904c201c403f8051013211540838027038e3b3426f81bb043e0b3c10480cd0056042c0a88d111a9a081c3948ed91ae20bfc194410b88ca06ba066cd691b06342401582ff02c50266122809880ff000412280a5016205e2027c0a5013601fc0b04013838e3fb2004c09f014a042c0a085810026070c056813100c60594028812f009e3b3434a81bb0c8604cc6c28021019a26c4004899a8027027c08580e50026187c15d401382020294049809b0dba009c0e284a30026115402a817882170294067817881f7009c0b4825d08890266052817480ff029404981010936077c0da815700a23e3c0e385df00fd000605284cf017a026407d8243047a1a2c34680911c2e37d46a48de10002385207dc101016602940654099814a0244086809881d3033c34b40cd8042269a05dc2a70409026604c80a504f6027c02581d5099e06740108245047e352405d826104061ca43c981371c7102ee4b680e512fe03340874099848a) (ReplayFast.packedGroup 5 0xc0038011001600b40cf80b70166004c00783db014e01a400c401381ee001c01680b300220014040819f00a2070c0cc80e3185e00a4599400b805a001c0088005003e04d40038003010205cc61b804b1a1d001e00480032442001c002801d01a200944d88013015600840338001001600bc70e40138006007406880170025009607b8003003a034400380f5025a00b400083dd001500760019221003a25a40238003000e001409a9221004a00744b4402581ee02b402280b6803b004c003800521521f9c7318850800f000c0099221000e00cc4b440138006488400489b701de061c0018009244225a401b821b01de06dc4d8801d132e435c3f681db0f16004a00ec003001248840db89b112d20db401c803704360634077801d00760d1410a803d004a04e4349403d800600e401d8345006e086c077865d007a1f9c91d403d8a8a125c3c784dd03b6047a01dc0ef0092069a01cc0030012064415d4035854e02fa018c01701a1009e01f930e8027047c079400f801a003a008c01300c5001e001801300220274056802d0086009c0ea80790386006c0038ecd0b0209d40cf803901d9008e001818d149a00dc06880ef0046290c1b3848123d2031c38d871f1cd21b9477f86431d6228dc34c85e50d2618bc32e813c8047008c0c8803c8047000c0268a370062120401b818d01a200d42a280230f1a237c38d807b041249dc52c84970e8a111c045811f0be603c499f803a809b03bc04280498cae17c434c403d89021abc51b4031800600c201ac7230047000c34d91e9246a293451b8023006303942c080c31925002607b80cf024a072c07b80cf032a004c01892f1019e00240098ebd002900c6018803d048a0662018c0cf009205d400180f701d2033c0ca8013006200d47e68f65007900c6067804900b10026009800501ee033c004867d0d260b7c0b5803101ea06f417c849b030201ac22d858106a500c601880090cfa0914074403181ee004c0678195001200c40f34009809a00f4067800300120342026c04f019e03c40c7817b00aa07740b3851d009a004c1518391031a033c7cc82df055a476431c825f1ea63f6a02ac003002601bc0c982ad2639013e00180130096013601e819901ee004c1de80cf032a02e40c180e6801305cc004404980fa473434c402b800600dc0158004808b00046d540438002002a020c0f500a23d2201fc0f51d9a060200bc38f011d00560048041007e005c00a80048083005c0138005001235ec0d48db2807f35ec0d08cf0807b004c0024017811a06fc0024009807e34e40788d3b001234fc01f8d39170a2e1c0a8811301ae34bc69980431855)) (q (ReplayFast.packedGroup 3 0x4af40114005815a003c52f4003800e000c0028481003605b497387230015000e00384811e1e003c001800101ea02b452c800d015613e4018400d9b6602c46ce400b90021fcc3e791bd0d42003431a40018222002400580012442003c0038a5f196628da000c0f7000600b405b800102220024910800f14be01146b980110fce398c127917525ce034452681a902820012008ceed0069003e95e8006801b19741dd400b805a001c0018011000a002c007801f026a004c00680a700d2011400a40138016003c0038011000a007c09a8081186d003e0018007002201440e1812d021a0104038802708aa1a2c029400b81ee) (ReplayFast.packedGroup 0 0x2491080070902000c00080ad000a072400680f10056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27037 : (runProg 6 (evenMask 217) (s27037,get4 s27037 0) p27037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h38 h56 h62 h64 h79 h80 h84 h88 h92 h102 h103 h108 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s27037 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z905 u20 20),Z4985,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1826,(R Z6604 u108 108),Z1826,Z1826⟩,⟨Z2731,(R (R Z7718 u54 54) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z159,Z4171,Z159,Z159⟩,⟨Z1140,Z5433,Z1140,Z1140⟩,⟨(R u56 (R u38 Z2046 38) 56),(R Z6931 u64 64),(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,Z3043⟩,⟨⟨(R Z347 u79 79),Z4514,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1374,Z5658,Z1374,Z1374⟩,⟨Z2253,(R (R Z7286 u54 54) u64 64),Z2253,Z2253⟩,Z3401⟩,⟨⟨Z536,Z4807,Z536,Z536⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z6276 u54 54),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4026,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z957 u20 20),Z5050,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1848,(R Z6763 u64 64),Z1848,Z1848⟩,⟨(R u103 Z2830 103),(R Z7754 u54 54),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z185,Z4352,Z185,Z185⟩,⟨Z1187,Z5489,Z1187,Z1187⟩,⟨(R u109 Z2121 109),Z6993,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R Z401 u80 80),Z4564,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1414,Z5738,Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z7318,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3465⟩,⟨⟨Z568,Z4837,Z568,Z568⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6328 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2525 49),(R (R (R Z7463 u16 16) u54 54) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4075,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z5114,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6801 u54 54),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2942,(R Z7803 u54 54),Z2942,Z2942⟩⟩,⟨⟨Z261,Z4404,Z261,Z261⟩,⟨Z1278,Z5531,Z1278,Z1278⟩,⟨Z2180,(R (R Z7076 u16 16) u80 80),Z2180,Z2180⟩,Z3261⟩,⟨⟨Z480,Z4676,Z480,Z480⟩,⟨(R u93 Z1486 93),Z6020,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z7391 u54 54) u64 64),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3538⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4888,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6384 u54 54),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R (R (R Z7481 u16 16) u54 54) u80 80),Z2575,Z2575⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4132,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,Z5150,Z1095,Z1095⟩,⟨(R u103 Z2013 103),Z6850,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3016⟩,⟨⟨(R Z295 u102 102),Z4466,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1341,Z5588,Z1341,Z1341⟩,⟨Z2230,(R (R Z7192 u16 16) u80 80),Z2230,Z2230⟩,Z3331⟩,⟨⟨Z506,Z4753,Z506,Z506⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6184,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2469,(R (R (R Z7418 u16 16) u54 54) u80 80),Z2469,Z2469⟩,Z3614⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4955,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R Z1788 u39 39),(R Z6520 u92 92),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2616 113),Z7589,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3979,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z920 84),Z4995,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1830,(R Z6644 u108 108),Z1830,Z1830⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7734 u108 108),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z165 u20 20),Z4188,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1161,Z5443,Z1161,Z1161⟩,⟨(R u56 Z2050 56),(R (R Z6936 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u124 Z3080 124)⟩,⟨⟨Z360,Z4527,Z360,Z360⟩,⟨Z1382,Z5671,Z1382,Z1382⟩,⟨(R Z2265 u60 60),(R (R Z7297 u16 16) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3430⟩,⟨⟨Z547,Z4814,Z547,Z547⟩,⟨(R u29 Z1566 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3708⟩⟩,⟨⟨⟨Z35,Z4046,Z35,Z35⟩,⟨(R u84 Z967 84),Z5091,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1856,(R Z6774 u54 54),Z1856,Z1856⟩,⟨(R u56 Z2846 56),Z7770,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4374,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1229 88),Z5502,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2150,(R (R Z7017 u54 54) u108 108),Z2150,Z2150⟩,(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩,⟨⟨(R u65 Z440 65),Z4572,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5782,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2322 109),(R (R Z7348 u54 54) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3493⟩,⟨⟨Z575,Z4843,Z575,Z575⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6342 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2532 49),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,Z5122,Z1042,Z1042⟩,⟨(R u38 Z1937 38),(R Z6829 u92 92),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u62 Z2963 62),(R (R Z7823 u54 54) u108 108),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u38 Z265 38),Z4426,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u93 Z1292 93),Z5537,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2185 u108 108),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3300⟩,⟨⟨Z489,Z4707,Z489,Z489⟩,⟨(R u93 Z1491 93),(R Z6074 u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),(R (R Z7403 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3566⟩,⟨⟨Z671,Z4906,Z671,Z671⟩,⟨(R u38 Z1730 38),(R Z6406 u92 92),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2579 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4139,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1119 u24 24) u54 54),Z5177,(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,⟨(R u103 Z2022 103),Z6857,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z3023 u60 60)⟩,⟨⟨Z300,Z4471,Z300,Z300⟩,⟨Z1353,Z5602,Z1353,Z1353⟩,⟨(R Z2236 u108 108),(R (R Z7196 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3339⟩,⟨⟨Z510,Z4757,Z510,Z510⟩,⟨(R u29 Z1508 29),(R Z6208 u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R Z7434 u16 16) u80 80) u92 92),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4965,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,(R Z6528 u92 92),Z1800,Z1800⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7611 u64 64),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z924 84),Z5005,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1834,(R Z6680 u54 54),Z1834,Z1834⟩,⟨(R u56 Z2789 56),Z7742,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u84 Z173 84),Z4326,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1171 u24 24),Z5453,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2074,(R (R Z6940 u16 16) u80 80),Z2074,Z2074⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4532,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1403,Z5701,Z1403,Z1403⟩,⟨(R u45 Z2303 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3454⟩,⟨⟨(R Z559 u79 79),Z4821,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1580 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4062,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z988,Z5097,Z988,Z988⟩,⟨(R Z1865 u108 108),(R (R Z6783 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R u56 (R (R Z2864 u24 24) u54 54) 56) u64 64),(R (R Z7781 u64 64) u108 108),(R (R u56 (R (R Z2864 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4379,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1235 88),Z5515,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R Z2157 u46 46),(R (R Z7053 u16 16) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z455,Z4651,Z455,Z455⟩,⟨(R u29 Z1469 29),Z5976,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2328 109),(R Z7363 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3500⟩,⟨⟨Z585,Z4852,Z585,Z585⟩,⟨(R (R Z1655 u80 80) u92 92),Z6350,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2552 113),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3763⟩⟩,⟨⟨⟨Z88,Z4100,Z88,Z88⟩,⟨(R u29 Z1057 29),Z5131,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z6839,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u124 Z2975 124),(R Z7833 u54 54),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z275,Z4431,Z275,Z275⟩,⟨Z1309,Z5546,Z1309,Z1309⟩,⟨Z2197,(R Z7158 u54 54),Z2197,Z2197⟩,Z3318⟩,⟨⟨Z497,Z4738,Z497,Z497⟩,⟨(R u93 Z1495 93),Z6116,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),(R (R Z7407 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3582⟩,⟨⟨Z714,Z4910,Z714,Z714⟩,⟨(R Z1759 u102 102),(R Z6432 u54 54),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2590 49),Z7499,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4148,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1124 88),Z5418,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u103 Z2027 103),(R (R Z6864 u54 54) u108 108),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u15 Z314 15),Z4476,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1357 u92 92),Z5611,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2240 u108 108),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3359⟩,⟨⟨(R u15 Z518 15),Z4763,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u93 Z1528 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4972,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,(R Z6552 u54 54),Z1818,Z1818⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7629 u64 64),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,Z5014,Z934,Z934⟩,⟨Z1838,(R (R Z6733 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u56 Z2796 56),(R Z7747 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u84 Z179 84),Z4347,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u88 Z1179 88),Z5459,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u45 Z2090 45),(R Z6954 u54 54),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨(R u88 Z385 88),Z4536,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1409 u92 92),Z5716,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2314 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3460⟩,⟨⟨(R Z563 u79 79),Z4828,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1592 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4070,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z5105,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R Z1870 u108 108),(R (R Z6787 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2921 113),(R (R Z7798 u54 54) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z250,Z4400,Z250,Z250⟩,⟨(R u88 (R u84 Z1244 84) 88),Z5522,(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z2170,(R (R (R Z7071 u16 16) u80 80) u92 92),Z2170,Z2170⟩,Z3246⟩,⟨⟨Z471,Z4670,Z471,Z471⟩,⟨(R u29 Z1477 29),Z5996,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z7376 u64 64),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3527⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4861,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6364,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4118,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z5141,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2008 103),(R Z6843 u54 54),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u124 Z2988 124)⟩,⟨⟨Z285,Z4447,Z285,Z285⟩,⟨Z1322,Z5572,Z1322,Z1322⟩,⟨Z2210,(R Z7187 u64 64),Z2210,Z2210⟩,Z3324⟩,⟨⟨Z501,Z4744,Z501,Z501⟩,⟨Z1500,(R (R Z6174 u16 16) u80 80),Z1500,Z1500⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7413 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3594⟩,⟨⟨(R Z720 u80 80),Z4920,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1763 u102 102),(R Z6500 u92 92),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2605 113),(R (R Z7551 u64 64) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4163,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1134 88),Z5425,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u38 Z2041 38),(R Z6875 u54 54),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u103 Z333 103),Z4495,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1362,Z5646,Z1362,Z1362⟩,⟨Z2246,(R Z7265 u108 108),Z2246,Z2246⟩,Z3392⟩,⟨⟨(R u15 Z525 15),Z4801,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1534 93),(R Z6250 u92 92),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2496 49),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3649⟩,⟨⟨Z883,Z4979,Z883,Z883⟩,⟨Z1822,(R Z6576 u108 108),Z1822,Z1822⟩,⟨(R u113 Z2708 113),(R (R Z7692 u54 54) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3974,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z906 u20 20),Z4986,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1827,Z6624,Z1827,Z1827⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z7726 u54 54) u64 64) u92 92),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z162 u20 20),Z4172,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1146,Z5436,Z1146,Z1146⟩,⟨(R u56 Z2047 56),(R (R Z6932 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3044⟩,⟨⟨Z353,Z4515,Z353,Z353⟩,⟨Z1375,Z5662,Z1375,Z1375⟩,⟨Z2255,(R Z7291 u64 64),Z2255,Z2255⟩,Z3405⟩,⟨⟨Z541,Z4808,Z541,Z541⟩,⟨(R u29 Z1557 29),Z6280,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z958 u20 20),Z5088,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1850,(R (R Z6764 u16 16) u80 80),Z1850,Z1850⟩,⟨Z2831,(R Z7758 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u84 Z186 84),Z4366,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1193,Z5493,Z1193,Z1193⟩,⟨(R u109 Z2122 109),(R Z6996 u54 54),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4566,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1416,Z5742,Z1416,Z1416⟩,⟨(R u109 Z2319 109),(R Z7325 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3467⟩,⟨⟨Z569,Z4838,Z569,Z569⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z6330 u16 16) u54 54) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7464 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4076,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1031 84),Z5116,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6805 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2946,(R Z7816 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u38 Z262 38),Z4418,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u93 Z1281 93),Z5532,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,(R (R (R Z7077 u16 16) u54 54) u80 80),Z2182,Z2182⟩,Z3263⟩,⟨⟨Z483,Z4690,Z483,Z483⟩,⟨(R u93 Z1488 93),Z6024,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3540⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4889,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1712,Z6388,Z1712,Z1712⟩,⟨(R u49 Z2576 49),(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4134,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1101,Z5151,Z1101,Z1101⟩,⟨(R u103 Z2015 103),(R Z6851 u54 54),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z3018⟩,⟨⟨(R Z296 u102 102),Z4467,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1343,Z5593,Z1343,Z1343⟩,⟨Z2231,(R (R Z7193 u16 16) u80 80),Z2231,Z2231⟩,Z3333⟩,⟨⟨Z507,Z4754,Z507,Z507⟩,⟨(R u29 Z1505 29),(R Z6190 u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2475,(R (R Z7419 u16 16) u80 80),Z2475,Z2475⟩,Z3615⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4959,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1789,(R Z6522 u92 92),Z1789,Z1789⟩,⟨(R u113 Z2617 113),(R Z7596 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3980,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z921 84),Z4997,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1831,(R Z6648 u108 108),Z1831,Z1831⟩,⟨(R (R Z2785 u102 102) u126 126),Z7735,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z166 u20 20),Z4313,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1167,Z5444,Z1167,Z1167⟩,⟨(R u103 Z2061 103),(R (R Z6937 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u124 Z3083 124)⟩,⟨⟨Z366,Z4528,Z366,Z366⟩,⟨Z1383,Z5692,Z1383,Z1383⟩,⟨(R Z2266 u60 60),(R (R Z7298 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3434⟩,⟨⟨Z548,Z4815,Z548,Z548⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z6296 u16 16) u80 80),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2512 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4047,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z971 84),Z5092,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1857,(R Z6778 u64 64),Z1857,Z1857⟩,⟨(R (R u56 (R Z2861 u54 54) 56) u64 64),(R Z7775 u64 64),(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R u56 (R Z2861 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z4376,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1230 88),Z5509,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2151,(R (R Z7021 u64 64) u108 108),Z2151,Z2151⟩,Z3211⟩,⟨⟨(R u65 Z441 65),Z4586,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5846,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2323 109),(R (R Z7352 u64 64) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3495⟩,⟨⟨Z579,Z4844,Z579,Z579⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6344 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2549 113),(R (R (R (R Z7469 u16 16) u54 54) u80 80) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),Z5126,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R Z6831 u92 92),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R u62 Z2964 62),(R (R Z7824 u54 54) u108 108),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u38 Z266 38),Z4427,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R u93 Z1293 93),Z5541,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2186 u108 108),(R Z7106 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3309 124)⟩,⟨⟨Z491,Z4708,Z491,Z491⟩,⟨(R u93 Z1492 93),(R Z6076 u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3572⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4907,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1736,Z6412,Z1736,Z1736⟩,⟨(R u49 Z2587 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4142,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1120 u54 54),Z5178,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨(R u103 Z2024 103),(R Z6858 u54 54),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R Z3024 u60 60)⟩,⟨⟨(R u15 Z302 15),Z4472,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1354 u92 92),Z5603,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2237 u108 108),(R (R (R Z7197 u16 16) u54 54) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3351⟩,⟨⟨Z511,Z4758,Z511,Z511⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6216 u54 54),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2485 u80 80),(R (R (R Z7435 u16 16) u80 80) u92 92),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4966,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1808 103),(R (R Z6530 u64 64) u92 92),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z2662 124),(R (R Z7613 u54 54) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z5006,Z926,Z926⟩,⟨Z1835,Z6696,Z1835,Z1835⟩,⟨(R u56 Z2791 56),(R Z7743 u54 54),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u84 Z175 84),Z4328,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1172 u24 24),Z5454,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z6941 u16 16) u54 54) u80 80),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4533,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1406,Z5710,Z1406,Z1406⟩,⟨(R u45 Z2306 45),(R (R (R Z7302 u16 16) u54 54) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3455⟩,⟨⟨(R Z560 u79 79),Z4825,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1581 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4065,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z5101,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R Z1866 u108 108),(R (R Z6784 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7782 u54 54),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4380,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5516,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R Z2158 u46 46),(R Z7067 u64 64),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R Z3237 u61 61)⟩,⟨⟨Z459,Z4652,Z459,Z459⟩,⟨(R u29 Z1470 29),Z5980,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2356 109),(R Z7369 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3503⟩,⟨⟨(R Z587 u16 16),Z4853,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6352,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4103,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z5132,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z6840,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R u124 Z2976 124),(R Z7834 u54 54),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z276,Z4432,Z276,Z276⟩,⟨Z1311,Z5550,Z1311,Z1311⟩,⟨Z2198,(R Z7169 u64 64),Z2198,Z2198⟩,Z3320⟩,⟨⟨Z498,Z4739,Z498,Z498⟩,⟨(R u93 Z1496 93),(R Z6152 u54 54),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7409 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3585⟩,⟨⟨Z715,Z4911,Z715,Z715⟩,⟨(R Z1760 u102 102),Z6440,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2591 49),(R Z7500 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4151,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,Z5420,Z1127,Z1127⟩,⟨(R u103 Z2028 103),(R (R Z6868 u64 64) u108 108),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u15 Z317 15),Z4486,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1358,Z5612,Z1358,Z1358⟩,⟨Z2241,(R Z7226 u64 64),Z2241,Z2241⟩,Z3372⟩,⟨⟨(R u15 Z519 15),Z4767,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1529 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2492 49),(R (R (R (R Z7439 u16 16) u54 54) u80 80) u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4973,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1819,Z6560,Z1819,Z1819⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7631 u64 64),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4021,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,Z5041,Z936,Z936⟩,⟨Z1840,(R (R Z6749 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u103 Z2827 103),(R Z7748 u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u84 Z181 84),Z4349,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 Z1180 88),Z5463,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z2110 109),(R Z6958 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u88 Z391 88),Z4550,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1410 u92 92),Z5732,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2315 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3462⟩,⟨⟨(R Z564 u79 79),Z4831,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1594 93),(R (R Z6320 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4071,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z5108,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1871,(R (R (R Z6788 u16 16) u54 54) u80 80),Z1871,Z1871⟩,⟨(R u113 Z2928 113),(R Z7800 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u38 Z251 38),Z4401,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R (R u88 Z1251 88) u120 120),Z5525,(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z2171,(R (R Z7072 u16 16) u80 80),Z2171,Z2171⟩,Z3255⟩,⟨⟨Z472,Z4671,Z472,Z472⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z6004 u108 108),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2382,(R (R Z7382 u64 64) u108 108),Z2382,Z2382⟩,Z3528⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4863,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6366,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4119,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),Z5142,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2009 103),(R Z6847 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z2997 u126 126)⟩,⟨⟨Z287,Z4448,Z287,Z287⟩,⟨Z1323,Z5576,Z1323,Z1323⟩,⟨Z2211,(R (R Z7188 u16 16) u80 80),Z2211,Z2211⟩,Z3325⟩,⟨⟨Z502,Z4745,Z502,Z502⟩,⟨(R u29 Z1501 29),(R (R Z6176 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z7414 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3595⟩,⟨⟨(R Z721 u80 80),Z4952,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1765,(R Z6504 u92 92),Z1765,Z1765⟩,⟨(R u113 Z2612 113),(R Z7552 u54 54),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3855⟩⟩,⟨⟨⟨Z141,Z4166,Z141,Z141⟩,⟨(R u88 Z1135 88),Z5426,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u56 (R u38 Z2042 38) 56),(R Z6882 u64 64),(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u103 Z336 103),Z4496,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1368,Z5653,Z1368,Z1368⟩,⟨Z2247,(R (R Z7273 u54 54) u108 108),Z2247,Z2247⟩,Z3393⟩,⟨⟨(R u15 Z529 15),Z4802,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1553,(R Z6252 u92 92),Z1553,Z1553⟩,⟨(R u49 Z2497 49),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3651⟩,⟨⟨Z900,Z4980,Z900,Z900⟩,⟨Z1823,(R Z6584 u54 54),Z1823,Z1823⟩,⟨(R u113 Z2713 113),(R (R Z7705 u92 92) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3976,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z907 u20 20),Z4990,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1828,(R Z6632 u108 108),Z1828,Z1828⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7729 u64 64) u92 92),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z163,Z4186,Z163,Z163⟩,⟨Z1148,Z5438,Z1148,Z1148⟩,⟨Z2048,(R (R Z6933 u16 16) u80 80),Z2048,Z2048⟩,Z3051⟩,⟨⟨Z354,Z4516,Z354,Z354⟩,⟨Z1380,Z5665,Z1380,Z1380⟩,⟨Z2257,(R (R Z7293 u16 16) u80 80),Z2257,Z2257⟩,Z3410⟩,⟨⟨Z542,Z4812,Z542,Z542⟩,⟨(R u29 Z1564 29),(R Z6290 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z7448 u16 16) u54 54) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4031,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z959 u20 20),Z5089,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1851,Z6771,Z1851,Z1851⟩,⟨(R u103 Z2833 103),(R (R Z7762 u54 54) u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u84 Z187 84),Z4370,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1200,Z5494,Z1200,Z1200⟩,⟨Z2133,(R Z7009 u108 108),Z2133,Z2133⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R Z429 u13 13),Z4568,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1419,Z5746,Z1419,Z1419⟩,⟨(R u109 Z2320 109),(R Z7331 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3488⟩,⟨⟨Z573,Z4839,Z573,Z573⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z6332 u16 16) u54 54) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4077,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z5117,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u109 Z1917 109),(R Z6813 u54 54),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 Z2952 62),(R (R Z7818 u54 54) u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u38 Z263 38),Z4422,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u93 Z1286 93),Z5535,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2183 u108 108),(R (R Z7078 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z3296 124)⟩,⟨⟨Z486,Z4691,Z486,Z486⟩,⟨(R u93 Z1489 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z7401 u16 16) u80 80),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3559⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4893,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u38 Z1723 38),Z6392,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2577 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4136,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1117 u24 24) u54 54),Z5152,(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,⟨(R u103 Z2016 103),(R Z6855 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3019⟩,⟨⟨(R Z297 u102 102),Z4469,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1350,Z5598,Z1350,Z1350⟩,⟨Z2232,(R (R Z7194 u16 16) u80 80),Z2232,Z2232⟩,Z3335⟩,⟨⟨Z508,Z4755,Z508,Z508⟩,⟨(R u29 Z1506 29),(R Z6192 u92 92),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2482 u108 108),(R (R Z7421 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3618⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4960,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u103 Z1796 103),(R Z6524 u92 92),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2628,(R Z7604 u64 64),Z2628,Z2628⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3990,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z922 84),Z5001,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1832,(R Z6656 u54 54),Z1832,Z1832⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z7736 u54 54),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z167 u20 20),Z4314,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1169 u24 24),Z5447,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2063 103),(R (R Z6938 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u124 Z3089 124)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4530,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1386,Z5693,Z1386,Z1386⟩,⟨(R Z2267 u60 60),(R (R Z7299 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3451⟩,⟨⟨Z554,Z4819,Z554,Z554⟩,⟨(R u29 Z1568 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4048,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,Z5095,Z979,Z979⟩,⟨Z1860,(R (R Z6780 u16 16) u80 80),Z1860,Z1860⟩,⟨(R (R u56 (R (R Z2862 u24 24) u54 54) 56) u64 64),(R Z7776 u108 108),(R (R u56 (R (R Z2862 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2862 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z4377,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5510,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2152,(R Z7022 u54 54),Z2152,Z2152⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4587,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5856,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2324 109),(R Z7355 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3496⟩,⟨⟨Z580,Z4848,Z580,Z580⟩,⟨(R u88 Z1641 88),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2550 113),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4094,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1050 29),Z5127,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R u38 Z1946 38) u46 46),(R (R Z6832 u92 92) u108 108),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u62 Z2965 62),(R (R (R Z7826 u54 54) u64 64) u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u38 Z267 38),Z4428,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1304,Z5544,Z1304,Z1304⟩,⟨(R Z2188 u108 108),(R (R Z7127 u64 64) u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z492,Z4733,Z492,Z492⟩,⟨(R u93 Z1493 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3575⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z4908,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨Z1754,Z6416,Z1754,Z1754⟩,⟨(R u49 Z2588 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4146,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1121 u24 24) u54 54),Z5182,(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,⟨(R u103 Z2025 103),(R Z6862 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u15 Z305 15),Z4474,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1355 u92 92),Z5607,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2238 u108 108),(R (R Z7199 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3352⟩,⟨⟨Z512,Z4761,Z512,Z512⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6224,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z7436 u16 16) u80 80) u92 92),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4967,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1809 103),Z6536,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7617 u64 64) u108 108),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4004,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z927,Z5007,Z927,Z927⟩,⟨Z1836,Z6704,Z1836,Z1836⟩,⟨(R u56 Z2792 56),Z7745,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z176,Z4341,Z176,Z176⟩,⟨(R Z1173 u24 24),Z5457,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2083,(R (R Z6944 u16 16) u80 80),Z2083,Z2083⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨Z380,Z4534,Z380,Z380⟩,⟨(R Z1407 u92 92),Z5711,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R Z7303 u16 16) u80 80),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,Z3456⟩,⟨⟨(R Z561 u79 79),Z4826,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1583 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),(R (R (R Z7456 u16 16) u54 54) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4066,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1018 84),Z5103,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1868 u108 108),(R (R Z6785 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u56 (R (R Z2866 u24 24) u54 54) 56) u64 64),(R (R Z7790 u54 54) u64 64),(R (R u56 (R (R Z2866 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z244,Z4384,Z244,Z244⟩,⟨(R u88 (R u84 Z1239 84) 88),Z5520,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨(R Z2159 u46 46),(R (R Z7068 u16 16) u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3242⟩,⟨⟨Z465,Z4655,Z465,Z465⟩,⟨(R u29 Z1473 29),(R Z5988 u92 92),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),(R Z7370 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3505⟩,⟨⟨Z593,Z4854,Z593,Z593⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6358 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R (R (R Z7474 u16 16) u54 54) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4104,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),Z5133,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2004 103),(R Z6841 u108 108),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u124 Z2986 124),(R (R Z7845 u54 54) u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z281,Z4442,Z281,Z281⟩,⟨Z1316,Z5567,Z1316,Z1316⟩,⟨Z2199,(R (R Z7173 u16 16) u80 80),Z2199,Z2199⟩,Z3321⟩,⟨⟨Z499,Z4740,Z499,Z499⟩,⟨(R u93 Z1497 93),Z6170,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2435,Z2435⟩,Z3589⟩,⟨⟨(R Z718 u80 80),Z4914,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1761 u102 102),Z6444,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2603 113),(R (R Z7521 u64 64) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1132 88),Z5421,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u103 Z2029 103),(R Z6869 u54 54),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u124 Z3031 124)⟩,⟨⟨(R Z323 u39 39),Z4490,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1359 u92 92),Z5616,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2243,(R Z7240 u92 92),Z2243,Z2243⟩,Z3373⟩,⟨⟨Z522,Z4799,Z522,Z522⟩,⟨(R u93 Z1531 93),Z6238,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2493 49),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4974,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1820,Z6564,Z1820,Z1820⟩,⟨Z2681,(R Z7689 u92 92),Z2681,Z2681⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4024,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z953,Z5042,Z953,Z953⟩,⟨Z1845,Z6756,Z1845,Z1845⟩,⟨Z2828,(R (R Z7749 u54 54) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z182,Z4350,Z182,Z182⟩,⟨(R u88 Z1181 88),Z5466,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z2115 109),(R Z6970 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u88 Z395 88),Z4551,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R Z1411 u92 92),Z5733,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2316 109),Z7307,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3463⟩,⟨⟨Z565,Z4832,Z565,Z565⟩,⟨(R Z1604 u79 79),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2522,(R (R (R Z7461 u16 16) u80 80) u108 108),Z2522,Z2522⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1025 84),Z5109,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u45 (R u38 Z1879 38) 45),(R (R Z6791 u16 16) u80 80),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R u113 Z2934 113),(R Z7801 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z258,Z4402,Z258,Z258⟩,⟨Z1254,Z5526,Z1254,Z1254⟩,⟨Z2172,(R (R Z7073 u16 16) u80 80),Z2172,Z2172⟩,Z3258⟩,⟨⟨Z475,Z4672,Z475,Z475⟩,⟨(R u93 Z1484 93),(R Z6012 u54 54),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),(R Z7383 u54 54),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3531⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4867,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6368,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),(R (R (R Z7479 u16 16) u54 54) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4120,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),Z5143,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2010 103),Z6848,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2999⟩,⟨⟨Z290,Z4451,Z290,Z290⟩,⟨Z1327,Z5580,Z1327,Z1327⟩,⟨Z2212,(R (R Z7189 u16 16) u80 80),Z2212,Z2212⟩,Z3327⟩,⟨⟨Z503,Z4746,Z503,Z503⟩,⟨(R u29 Z1502 29),Z6180,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7415 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3596⟩,⟨⟨Z722,Z4953,Z722,Z722⟩,⟨(R Z1786 u39 39),(R (R Z6508 u92 92) u108 108),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2614 113),(R (R Z7560 u54 54) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3856⟩⟩,⟨⟨⟨Z146,Z4167,Z146,Z146⟩,⟨(R u88 Z1136 88),Z5430,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u56 (R u38 Z2044 38) 56),(R (R Z6886 u16 16) u80 80),(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u103 Z342 103),Z4511,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1369,Z5656,Z1369,Z1369⟩,⟨Z2249,(R (R Z7277 u64 64) u108 108),Z2249,Z2249⟩,Z3395⟩,⟨⟨(R u15 Z530 15),Z4803,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u29 Z1554 29),Z6256,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3656⟩,⟨⟨Z901,Z4981,Z901,Z901⟩,⟨Z1824,Z6592,Z1824,Z1824⟩,⟨(R u113 Z2714 113),(R (R Z7707 u54 54) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3978,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z908,Z4991,Z908,Z908⟩,⟨Z1829,(R (R Z6636 u54 54) u108 108),Z1829,Z1829⟩,⟨(R (R Z2783 u102 102) u120 120),Z7733,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z164 u20 20),Z4187,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1160,Z5442,Z1160,Z1160⟩,⟨(R u56 Z2049 56),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u124 Z3079 124)⟩,⟨⟨Z357,Z4526,Z357,Z357⟩,⟨Z1381,Z5667,Z1381,Z1381⟩,⟨Z2260,(R (R (R Z7296 u16 16) u80 80) u92 92),Z2260,Z2260⟩,Z3417⟩,⟨⟨Z546,Z4813,Z546,Z546⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z6292 u64 64),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2510 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4032,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z960 u20 20),Z5090,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1854,(R Z6772 u108 108),Z1854,Z1854⟩,⟨(R Z2835 u120 120),(R Z7769 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z189,Z4372,Z189,Z189⟩,⟨(R u88 (R u84 Z1228 84) 88),Z5498,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2136,Z7010,Z2136,Z2136⟩,(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4571,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,Z5773,Z1425,Z1425⟩,⟨(R u109 Z2321 109),(R Z7345 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3489⟩,⟨⟨Z574,Z4842,Z574,Z574⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6340 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4078,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1039 84) u92 92),Z5121,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u38 Z1931 38),(R Z6817 u64 64),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u62 Z2953 62),(R (R Z7822 u64 64) u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z264,Z4425,Z264,Z264⟩,⟨(R u93 Z1287 93),Z5536,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2184 u108 108),(R (R Z7080 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z3297 124)⟩,⟨⟨Z488,Z4692,Z488,Z488⟩,⟨(R u93 Z1490 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z7402 u16 16) u80 80),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3564⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4897,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u38 Z1729 38),Z6396,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2578 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4138,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1118 u24 24) u54 54),Z5156,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,⟨(R u103 Z2021 103),(R Z6856 u108 108),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z3022 u60 60)⟩,⟨⟨(R Z299 u102 102),Z4470,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1352,Z5601,Z1352,Z1352⟩,⟨Z2235,(R (R (R Z7195 u16 16) u80 80) u108 108),Z2235,Z2235⟩,Z3337⟩,⟨⟨Z509,Z4756,Z509,Z509⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6200,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3619⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4961,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u103 Z1798 103),(R Z6526 u92 92),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u56 Z2634 56),(R Z7605 u108 108),(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3994,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z923 84),Z5002,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1833,(R Z6676 u54 54),Z1833,Z1833⟩,⟨Z2787,(R Z7741 u108 108),Z2787,Z2787⟩⟩,⟨⟨Z172,Z4318,Z172,Z172⟩,⟨(R Z1170 u24 24),Z5449,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2065 103),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4531,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1402,Z5697,Z1402,Z1402⟩,⟨(R u45 Z2302 45),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3452⟩,⟨⟨Z558,Z4820,Z558,Z558⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2514 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4050,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,Z5096,Z980,Z980⟩,⟨Z1863,(R (R (R Z6782 u16 16) u80 80) u92 92),Z1863,Z1863⟩,⟨(R u56 (R (R Z2863 u24 24) u54 54) 56),(R (R Z7777 u54 54) u108 108),(R u56 (R (R Z2863 u24 24) u54 54) 56),(R u56 (R (R Z2863 u24 24) u54 54) 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4378,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1233 84) 88),Z5511,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z2156,(R Z7035 u64 64),Z2156,Z2156⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4588,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1468 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),(R Z7361 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3498⟩,⟨⟨Z581,Z4849,Z581,Z581⟩,⟨(R u88 Z1647 88),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2551 113),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4096,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1056 29),Z5128,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R Z6834 u54 54) u92 92),(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R Z2970 u60 60),(R (R Z7831 u64 64) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z268,Z4430,Z268,Z268⟩,⟨Z1307,Z5545,Z1307,Z1307⟩,⟨Z2189,(R (R Z7153 u54 54) u108 108),Z2189,Z2189⟩,Z3317⟩,⟨⟨Z496,Z4736,Z496,Z496⟩,⟨(R u93 Z1494 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z7406 u16 16) u54 54) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3581⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4909,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨Z1758,(R Z6424 u108 108),Z1758,Z1758⟩,⟨(R u49 Z2589 49),Z7498,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4147,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1122 88),Z5186,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u103 Z2026 103),(R Z6863 u108 108),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u15 Z308 15),Z4475,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1356 u92 92),Z5610,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2239 u108 108),(R (R Z7200 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3357⟩,⟨⟨(R u15 Z513 15),Z4762,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u93 Z1527 93),Z6228,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4968,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1815,(R Z6544 u108 108),Z1815,Z1815⟩,⟨(R u124 Z2668 124),(R Z7618 u54 54),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4005,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z5011,Z929,Z929⟩,⟨Z1837,(R (R Z6716 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u56 Z2794 56),Z7746,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z178,Z4346,Z178,Z178⟩,⟨(R u88 Z1175 88),Z5458,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u45 Z2084 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨(R u88 Z382 88),Z4535,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1408 u92 92),Z5712,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2313 109),(R (R Z7304 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3458⟩,⟨⟨Z562,Z4827,Z562,Z562⟩,⟨(R u93 Z1590 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4068,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1019 84),Z5104,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1869 u108 108),(R (R (R Z6786 u16 16) u80 80) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2895 49),(R Z7797 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z247,Z4398,Z247,Z247⟩,⟨(R u88 Z1241 88),Z5521,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R Z2161 u46 46),(R (R Z7069 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3244⟩,⟨⟨Z469,Z4656,Z469,Z469⟩,⟨(R u29 Z1474 29),Z5992,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2362 109),(R Z7372 u54 54),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3506⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4858,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6360 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4117,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z5138,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2006 103),Z6842,(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u124 Z2987 124)⟩,⟨⟨Z284,Z4446,Z284,Z284⟩,⟨Z1321,Z5571,Z1321,Z1321⟩,⟨Z2209,Z7180,Z2209,Z2209⟩,Z3323⟩,⟨⟨Z500,Z4741,Z500,Z500⟩,⟨(R u93 Z1499 93),Z6172,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R (R Z7412 u16 16) u80 80) u92 92),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3591⟩,⟨⟨(R Z719 u80 80),Z4915,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1762,(R Z6496 u92 92),Z1762,Z1762⟩,⟨(R u113 Z2604 113),(R (R Z7547 u54 54) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4162,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1133 88),Z5424,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2030,(R Z6873 u64 64),Z2030,Z2030⟩,(R u124 Z3032 124)⟩,⟨⟨(R u103 Z330 103),Z4492,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1360,Z5638,Z1360,Z1360⟩,⟨Z2244,(R (R Z7247 u64 64) u92 92),Z2244,Z2244⟩,Z3385⟩,⟨⟨(R u15 Z524 15),Z4800,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1532 93),Z6240,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2494 49),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3647⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4978,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1821,Z6572,Z1821,Z1821⟩,⟨(R u49 Z2693 49),(R (R Z7690 u92 92) u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4025,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z954,Z5046,Z954,Z954⟩,⟨Z1847,(R Z6759 u54 54),Z1847,Z1847⟩,⟨(R u103 Z2829 103),(R (R Z7753 u64 64) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u84 Z184 84),Z4351,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 Z1183 88),Z5468,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z2116 109),(R (R Z6987 u54 54) u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u88 Z398 88),Z4552,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1412,Z5737,Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z7317,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3464⟩,⟨⟨Z567,Z4833,Z567,Z567⟩,⟨Z1606,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4074,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z5110,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u45 (R u38 Z1880 38) 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R u113 Z2939 113),(R (R Z7802 u64 64) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u38 Z260 38),Z4403,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u29 Z1255 29),Z5527,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2179,(R (R Z7074 u16 16) u80 80),Z2179,Z2179⟩,Z3260⟩,⟨⟨Z478,Z4675,Z478,Z478⟩,⟨(R u93 Z1485 93),Z6016,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),(R Z7387 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3536⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4884,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6376 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,(R (R (R Z7480 u16 16) u54 54) u80 80),Z2574,Z2574⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4130,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1091,Z5147,Z1091,Z1091⟩,⟨(R u103 Z2011 103),(R Z6849 u108 108),(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z3011⟩,⟨⟨Z294,Z4452,Z294,Z294⟩,⟨Z1330,Z5587,Z1330,Z1330⟩,⟨Z2229,(R (R (R Z7191 u16 16) u80 80) u92 92),Z2229,Z2229⟩,Z3328⟩,⟨⟨Z504,Z4750,Z504,Z504⟩,⟨(R u29 Z1503 29),Z6182,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z7416 u16 16) u80 80) u108 108),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3613⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4954,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R Z1787 u39 39),(R (R Z6516 u54 54) u92 92),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2615 113),(R (R Z7587 u64 64) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3857⟩⟩,⟨⟨⟨Z148,Z4170,Z148,Z148⟩,⟨(R u88 Z1137 88),Z5432,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u38 Z2045 38),(R (R Z6902 u16 16) u80 80),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3038⟩,⟨⟨(R u103 Z345 103),Z4512,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1370,Z5657,Z1370,Z1370⟩,⟨Z2251,(R Z7278 u54 54),Z2251,Z2251⟩,Z3399⟩,⟨⟨(R u15 Z531 15),Z4806,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1555 29),(R Z6268 u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3671⟩,⟨⟨(R Z904 u20 20),Z4984,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1825,Z6596,Z1825,Z1825⟩,⟨(R u113 Z2720 113),(R (R (R Z7713 u54 54) u92 92) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27037 ok27037)
