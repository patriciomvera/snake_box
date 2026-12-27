import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s17517 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819754094670823476) (lf 57349) (lf 57349)) (node (lf 4362444841) (lf 1044942872669454404) (lf 4362444841) (lf 4362444841)) (lf 827459) (lf 3449251)) (node (node (lf 13490266249) (lf 1130534357481406472) (lf 13490266249) (lf 13490266249)) (lf 516157) (lf 1941613) (lf 918829992434565166)) (node (node (lf 1237141) (lf 1130534360702631992) (lf 1237141) (lf 1237141)) (lf 1646665) (lf 135805928259766) (lf 954858784151683088)) (node (node (lf 31338833158153) (lf 140746615816200) (lf 31338833158153) (lf 31338833158153)) (lf 64327135043605) (lf 3178789) (lf 9298077839840896450600))) (node (node (node (lf 872488965) (lf 900819985864589366) (lf 872488965) (lf 872488965)) (node (lf 64325255864357) (lf 140753998102598) (lf 64325255864357) (lf 64325255864357)) (lf 7047258181) (lf 92369915805712)) (node (node (lf 918828891447050372) (lf 1130511268139532302) (lf 918828891447050372) (lf 918828891447050372)) (lf 4362575917) (lf 1648378493627318318) (lf 112161125400640)) (node (node (lf 303139) (lf 138004682096710) (lf 303139) (lf 303139)) (lf 57729259970569) (lf 1693418338057388088) (lf 100062001020944)) (node (node (lf 128105521160329) (lf 1098959680724058132) (lf 128105521160329) (lf 128105521160329)) (lf 103367511432038939215151126) (lf 3350935) (lf 7822230229749414133804))) (node (node (node (lf 13221666949) (lf 112156629106752) (lf 13221666949) (lf 13221666949)) (lf 9002857885867424645268) (lf 15369543845) (lf 117658683621392)) (node (node (lf 1140957193) (lf 1130531059885998102) (lf 1140957193) (lf 1140957193)) (lf 4228309039) (lf 16577896691) (lf 112161125564492)) (node (node (lf 99517413499013) (lf 17181925464) (lf 99517413499013) (lf 99517413499013)) (lf 44535388872717) (lf 210014640652382) (lf 1135023662652096528)) (node (node (lf 7315234829) (lf 882795691616272420) (lf 7315234829) (lf 7315234829)) (lf 778333) (lf 3293511) (lf 918828888426643500))) (node (node (node (lf 10134610055) (lf 963882476886474828) (lf 10134610055) (lf 10134610055)) (lf 9076653869361651925142) (lf 16577847527) (lf 954870334661230632)) (node (node (lf 14295408773) (lf 1130504672680280102) (lf 14295408773) (lf 14295408773)) (lf 97926681115941660810297348) (lf 139104664461493) (lf 1134999473395925008)) (node (node (lf 8486285992611741450374) (lf 1152998479547695112) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1949838) (lf 3227913) (lf 7379508369780556333096)) (node (node (lf 7449468967) (lf 8560118003799113007142) (lf 7449468967) (lf 7449468967)) (lf 8389369933) (lf 3162467) (lf 954858784151830574)))) (node (node (node (node (lf 155655) (lf 963869282075672628) (lf 155655) (lf 155655)) (node (lf 1369119578441187344) (lf 1071964470836396100) (lf 1369119578441187344) (lf 1369119578441187344)) (lf 1990885) (lf 3375485)) (node (node (lf 9597722763) (lf 1130481581190922252) (lf 9597722763) (lf 9597722763)) (lf 1548467) (lf 15906726093) (lf 1135014320159031342)) (node (node (lf 1220745) (lf 138001863196740) (lf 1220745) (lf 1220745)) (lf 40136939708425) (lf 1112522164304265398) (lf 819754091852234768)) (node (node (lf 7046897705) (lf 738667310071709708) (lf 7046897705) (lf 7046897705)) (lf 121510330671253) (lf 3326245) (lf 1134999473396383784))) (node (node (node (lf 1409392645) (lf 100062001102902) (lf 1409392645) (lf 1409392645)) (node (lf 101716973740197) (lf 135247849783376) (lf 101716973740197) (lf 101716973740197)) (lf 7852564549) (lf 95668450738192)) (node (node (lf 9961448974183116652550) (lf 1130493676355878932) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 499765) (lf 16040911023) (lf 138549404860480)) (node (node (lf 1368227) (lf 16845045840) (lf 1368227) (lf 1368227)) (lf 57730333745161) (lf 2056427) (lf 116553870213136)) (node (node (lf 1044936279962468488) (lf 9076861015148939018260) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 16510541974) (lf 3506497) (lf 7822239236948668891180))) (node (node (node (lf 1543577607) (lf 117654187327552) (lf 1543577607) (lf 1543577607)) (lf 65424767508503) (lf 7986815079) (lf 138549404860432)) (node (node (lf 10035389073414974177288) (lf 1130494776941264932) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1564855) (lf 16577880243) (lf 1135023667417153620)) (node (node (lf 8412526037914533249156) (lf 1130538761970434152) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 121509793800333) (lf 2105596) (lf 6420241649148895789096)) (node (node (lf 103915460010125) (lf 90165859631140) (lf 103915460010125) (lf 103915460010125)) (lf 1728715) (lf 3244369) (lf 1135001672419639340))) (node (node (node (lf 22541129293831) (lf 1135024762163822678) (lf 22541129293831) (lf 22541129293831)) (lf 1515577) (lf 13282128667113555558440) (lf 783720904101576748)) (node (node (lf 1252047976952643590) (lf 137999850078246) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 125907571875973) (lf 1135041812513849524) (lf 94562295316496)) (node (node (lf 2751782949) (lf 747672310840082440) (lf 2751782949) (lf 2751782949)) (lf 1513254010118275088) (lf 3162383) (lf 7527091329569755938856)) (node (node (lf 131403384938639) (lf 9076861025044543668262) (lf 131403384938639) (lf 131403384938639)) (lf 16980353237) (lf 3309929) (lf 7527172397661583638574)))) (node (node (node (node (lf 1597573) (lf 7896107282434980642868) (lf 1597573) (lf 1597573)) (node (lf 12148170899) (lf 127550328799302) (lf 12148170899) (lf 12148170899)) (lf 1892547) (lf 3539325)) (node (node (lf 3020038157) (lf 1130504670935449612) (lf 3020038157) (lf 3020038157)) (lf 1564843) (lf 16980484301) (lf 963869287243235380)) (node (node (lf 101165137297544) (lf 1130533261996294212) (lf 101165137297544) (lf 101165137297544)) (lf 57730333745223) (lf 7986815065) (lf 963869282075574288)) (node (node (lf 92919941079177) (lf 9076861010750892507148) (lf 92919941079177) (lf 92919941079177)) (lf 1098999269653364884) (lf 3326247) (lf 7822203208151649861676))) (node (node (node (lf 4630814725) (lf 1135007169977778230) (lf 4630814725) (lf 4630814725)) (node (lf 134702591025317) (lf 1108015258624950360) (lf 134702591025317) (lf 134702591025317)) (lf 16443580645) (lf 100060054863888)) (node (node (lf 1171595) (lf 1130533258775068692) (lf 1171595) (lf 1171595)) (lf 1024061) (lf 17248936173) (lf 918844288233209928)) (node (node (lf 29140078370853) (lf 138005084799056) (lf 29140078370853) (lf 29140078370853)) (lf 127556839309448) (lf 1711436585126035516) (lf 918844280247222288)) (node (node (lf 11611234443) (lf 82469278318614) (lf 11611234443) (lf 11611234443)) (lf 5973401685) (lf 3195205) (lf 963864884029161516))) (node (node (node (lf 2617368583) (lf 918844281589432392) (lf 2617368583) (lf 2617368583)) (lf 101717107859607) (lf 7449927751) (lf 878297596123529256)) (node (node (lf 14161191059) (lf 137999715794980) (lf 14161191059) (lf 14161191059)) (lf 581699) (lf 8389566565) (lf 783718697226534928)) (node (node (lf 88859811120682653817520134) (lf 1130538762238869612) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1062962225558880396) (lf 3260675) (lf 7895981175048344272936)) (node (node (lf 1062952877763674276) (lf 1062939679261327396) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1810525) (lf 3359063) (lf 810743596881182766))) (node (node (node (lf 79791760605864921497911300) (lf 1130494775062216712) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4362543157) (lf 15638241449) (lf 900814494413422636)) (node (node (lf 12282159251) (lf 1130538757541249062) (lf 12282159251) (lf 12282159251)) (lf 7822338331541218279556) (lf 2023543) (lf 963864884028997648)) (node (node (lf 3825541159) (lf 882780299124572168) (lf 3825541159) (lf 3825541159)) (lf 14295916691) (lf 3277077) (lf 92365419708456)) (node (node (lf 1071961176664260750) (lf 8707908139066776682552) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 778327) (lf 3309933) (lf 7896125293534955274286)))) (node (node (node (node (lf 1597579) (lf 954862083492184116) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 130849266401350) (lf 1482805) (lf 1482805)) (lf 8929278100447367282850) (lf 3441023)) (node (node (lf 112711552835723) (lf 1130531059214909452) (lf 112711552835723) (lf 112711552835723)) (lf 2056363) (lf 139104127590573) (lf 100066497396790)) (node (node (lf 156136825651212) (lf 16844980294) (lf 156136825651212) (lf 156136825651212)) (lf 57729796874309) (lf 7852597305) (lf 900819985864507408)) (node (node (lf 128104447402121) (lf 9076861011850404134926) (lf 128104447402121) (lf 128104447402121)) (lf 1761367) (lf 3359031) (lf 6715425585324827770924))) (node (node (node (lf 10000375941) (lf 109957605818432) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424759972) (lf 9076870070726705397868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15906676933) (lf 109964249595920)) (node (node (lf 1140973581) (lf 1130494776001740822) (lf 1140973581) (lf 1140973581)) (lf 1564735) (lf 15973843176) (lf 109964249792584)) (node (node (lf 99517413531813) (lf 138004547862616) (lf 99517413531813) (lf 99517413531813)) (lf 15772262603) (lf 9445872513900345131196) (lf 1135017065582231568)) (node (node (lf 1417261) (lf 1153056754604359702) (lf 1417261) (lf 1417261)) (lf 53332287332425) (lf 3162439) (lf 7896107278036934131756))) (node (node (node (lf 4765048839) (lf 9298113886230101524552) (lf 4765048839) (lf 4765048839)) (lf 135802505322663) (lf 6912794663) (lf 900812289282998307)) (node (node (lf 10182981059645083369476) (lf 1130534359360454692) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1613893) (lf 68727329169461) (lf 918826688060915728)) (node (node (lf 127005875314855) (lf 140754334629998) (lf 127005875314855) (lf 127005875314855)) (lf 16040681615) (lf 3514795) (lf 7822203205952626606120)) (node (node (lf 1062952877763625100) (lf 140748494864420) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 794717) (lf 3473761) (lf 7896026214343152943150))) (node (node (node (lf 11342520455) (lf 137997836746760) (lf 11342520455) (lf 11342520455)) (lf 101717107974313) (lf 7315742763) (lf 94568939520044)) (node (node (lf 14429905047) (lf 138001057972280) (lf 14429905047) (lf 14429905047)) (lf 12027664485213765386246) (lf 974903) (lf 819750793317302288)) (node (node (lf 57727112241161) (lf 74772696842248) (lf 57727112241161) (lf 57727112241161)) (lf 1744981) (lf 3391773) (lf 9298059825442386935848)) (node (node (lf 3154485265) (lf 107758045675588) (lf 3154485265) (lf 3154485265)) (lf 1585320401457348688) (lf 3342703) (lf 963865984212058158))))) (node (node (node (node (node (lf 90117) (lf 900818886352961588) (lf 90117) (lf 90117)) (node (lf 3020234769) (lf 140750642348100) (lf 3020234769) (lf 3020234769)) (lf 876647) (lf 3539321)) (node (node (lf 900812293645844612) (lf 1130537656016338952) (lf 900812293645844612) (lf 900812293645844612)) (lf 417835) (lf 68726792478797) (lf 918841538044854318)) (node (node (lf 1237129) (lf 1130537659237564472) (lf 1237129) (lf 1237129)) (lf 44535120453701) (lf 135805928128694) (lf 963865983540641808)) (node (node (lf 57728185999397) (lf 1044909887320686600) (lf 57728185999397) (lf 57728185999397)) (lf 102762974726248130400632852) (lf 3195173) (lf 954855486422417448))) (node (node (node (lf 1409359877) (lf 918834384642506806) (lf 1409359877) (lf 1409359877)) (node (lf 64325255864341) (lf 127550328864848) (lf 64325255864341) (lf 64325255864341)) (lf 7047258149) (lf 107213658325008)) (node (node (lf 918828891447050372) (lf 137998239318030) (lf 918828891447050372) (lf 918828891447050372)) (lf 532541) (lf 1958123) (lf 112163272884288)) (node (node (lf 319523) (lf 138005084799046) (lf 319523) (lf 319523)) (lf 57730333810761) (lf 1693417238545760312) (lf 1135007169977434128)) (node (node (lf 828755251310133384) (lf 81369766690836) (lf 828755251310133384) (lf 828755251310133384)) (lf 16510542034) (lf 3375425) (lf 7896017206044386557996))) (node (node (node (lf 13221798021) (lf 963886874261880896) (lf 13221798021) (lf 13221798021)) (lf 1499191) (lf 9003074085041038983332) (lf 117660831105040)) (node (node (lf 44531361882121) (lf 1130534358420930582) (lf 44531361882121) (lf 44531361882121)) (lf 516151) (lf 16443662547) (lf 112163273048140)) (node (node (lf 125906229502117) (lf 1130533264412213352) (lf 125906229502117) (lf 125906229502117)) (lf 59928820162573) (lf 210014640652350) (lf 117654187327504)) (node (node (lf 59926403915789) (lf 882795692287361060) (lf 59926403915789) (lf 59926403915789)) (lf 1810643) (lf 3342663) (lf 954857685445673004))) (node (node (node (lf 11208351879) (lf 9298122895628379537484) (lf 11208351879) (lf 11208351879)) (lf 9076626847213796245654) (lf 16040911015) (lf 92369916264488)) (node (node (lf 14295670933) (lf 1130511269750145062) (lf 14295670933) (lf 14295670933)) (lf 97926681115943859833552900) (lf 139104664330421) (lf 783720896249823248)) (node (node (lf 8486322021408760414342) (lf 738665111048454152) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 53331750395977) (lf 3293449) (lf 7527082322370501181480)) (node (node (lf 7449468943) (lf 882796792335859750) (lf 7449468943) (lf 7449468943)) (lf 761933) (lf 3342691) (lf 963865983540789294)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98962489475124) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 140750642413636) (lf 1466419) (lf 1466419)) (lf 1876163) (lf 3391869)) (node (node (lf 11476787339) (lf 1130484879725854732) (lf 11476787339) (lf 11476787339)) (lf 1548459) (lf 15906726061) (lf 819754099167117364)) (node (node (lf 1515669) (lf 138001863278660) (lf 1515669) (lf 1515669)) (lf 48933703852103) (lf 7986913385) (lf 98960341893136)) (node (node (lf 7046766601) (lf 9002893890470824935436) (lf 7046766601) (lf 7046766601)) (lf 134704470204565) (lf 3162407) (lf 6641611587432091074604))) (node (node (node (lf 2483134469) (lf 7822338321638029361206) (lf 2483134469) (lf 2483134469)) (node (lf 134702322573477) (lf 17180590160) (lf 134702322573477) (lf 134702322573477)) (lf 7852564517) (lf 107214061027344)) (node (node (lf 1215997189231337482) (lf 1130511268542185492) (lf 1215997189231337482) (lf 1215997189231337482)) (lf 8389107765) (lf 1958063) (lf 138551552344128)) (node (node (lf 1400995) (lf 138004279394384) (lf 1400995) (lf 1400995)) (lf 128106595131529) (lf 2072701) (lf 117653516058640)) (node (node (lf 1044936279962452104) (lf 738672807629848598) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 135254360342678) (lf 3522881) (lf 819749696624312364))) (node (node (node (lf 2617319431) (lf 1135024762163740736) (lf 2617319431) (lf 2617319431)) (lf 65424633159703) (lf 7047274567) (lf 138551552344080)) (node (node (lf 1204243) (lf 1130504672546062372) (lf 1204243) (lf 1204243)) (lf 1564847) (lf 2007157) (lf 117660831187030)) (node (node (lf 8412526040113556504708) (lf 140754334580840) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 130305886822541) (lf 3162371) (lf 6641602578033813061672)) (node (node (lf 130304812884133) (lf 1044925280483328036) (lf 130304812884133) (lf 130304812884133)) (lf 2056403) (lf 3375445) (lf 810743594733699118))) (node (node (node (lf 40134926016521) (lf 1130480481410842632) (lf 40134926016521) (lf 40134926016521)) (lf 35737953558581) (lf 15638257865) (lf 810742501865848876)) (node (node (lf 1252047979033059346) (lf 1130531060959739942) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 125908377247941) (lf 1103514964915290292) (lf 900814488306286608)) (node (node (lf 31338833174565) (lf 8560036922513145774088) (lf 31338833174565) (lf 31338833174565)) (lf 5839167571) (lf 3211535) (lf 7896026211044618059816)) (node (node (lf 855780147877691534) (lf 882806687940509752) (lf 855780147877691534) (lf 855780147877691534)) (lf 16980353229) (lf 3342697) (lf 7822320302841473335342)))) (node (node (node (node (lf 1335431) (lf 900818887963639860) (lf 1335431) (lf 1335431)) (node (lf 16308936883) (lf 17180524614) (lf 16308936883) (lf 16308936883)) (lf 1892515) (lf 3359103)) (node (node (lf 5167521805) (lf 1130511268005314572) (lf 5167521805) (lf 5167521805)) (lf 2056383) (lf 16980484269) (lf 98966986031156)) (node (node (lf 156134677839884) (lf 1130537660042870852) (lf 156134677839884) (lf 156134677839884)) (lf 48933166964745) (lf 7986815033) (lf 98962489376784)) (node (node (lf 128104447402149) (lf 1153055654421626892) (lf 128104447402149) (lf 128104447402149)) (lf 1098995421161226388) (lf 3326251) (lf 7895990184446622285868))) (node (node (node (lf 9463472261) (lf 918844280247222336) (lf 9463472261) (lf 9463472261)) (node (lf 134702591025301) (lf 140753863868504) (lf 134702591025301) (lf 134702591025301)) (lf 15638241477) (lf 10939269136)) (node (node (lf 11745222791) (lf 1130534358286712852) (lf 11745222791) (lf 11745222791)) (lf 12685058221) (lf 17248936169) (lf 954873085252239432)) (node (node (lf 88253503491431971867082756) (lf 138005219033168) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 15570903176) (lf 14020088509751603462204) (lf 954873077803057168)) (node (node (lf 15772000427) (lf 140747555340310) (lf 15772000427) (lf 15772000427)) (lf 53332287348809) (lf 3227973) (lf 94564442964012))) (node (node (node (lf 4764852231) (lf 9298077857433082495048) (lf 4764852231) (lf 4764852231)) (lf 135802102669479) (lf 7449927719) (lf 810740302842593320)) (node (node (lf 945853788350218387) (lf 137999715860516) (lf 945853788350218387) (lf 945853788350218387)) (lf 1614019) (lf 8389566549) (lf 819747494782369808)) (node (node (lf 100617059377319) (lf 140754334613612) (lf 100617059377319) (lf 100617059377319)) (lf 1062970472097464460) (lf 3293443) (lf 774711501327269928)) (node (node (lf 1062944631225090188) (lf 1071946878650286116) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510321749) (lf 3318163) (lf 9297969756748374245422))) (node (node (node (lf 9740205152082650513412) (lf 1130504670667014152) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 3825639465) (lf 15638012073) (lf 900814488306475052)) (node (node (lf 14429642899) (lf 140754334040102) (lf 14429642899) (lf 14429642899)) (lf 8412634141899923931268) (lf 974963) (lf 94564442800144)) (node (node (lf 2751782921) (lf 882780299661443080) (lf 2751782921) (lf 2751782921)) (lf 16309215443) (lf 3162391) (lf 7527172394363048755240)) (node (node (lf 1071961176664227982) (lf 9076861034940148318264) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 53332690018385) (lf 3342701) (lf 918829987938271278)))) (node (node (node (node (lf 1597587) (lf 9298113875234985246772) (lf 1597587) (lf 1597587)) (node (lf 31339638579221) (lf 135247849783366) (lf 31339638579221) (lf 31339638579221)) (lf 1876069) (lf 3473791)) (node (node (lf 112711552835717) (lf 1130533258238197772) (lf 112711552835717) (lf 112711552835717)) (lf 1126004373065187498) (lf 139104127393965) (lf 900827140072210486)) (node (node (lf 1237135) (lf 16845045830) (lf 1237135) (lf 1237135)) (lf 44535120437257) (lf 7852466233) (lf 918834384642424848)) (node (node (lf 101716168319113) (lf 738671708118220820) (lf 101716168319113) (lf 101716168319113)) (lf 65426915254343) (lf 3211577) (lf 810742495222071340))) (node (node (node (lf 11074117765) (lf 1135017065582231616) (lf 11074117765) (lf 11074117765)) (node (lf 9002857885867424759956) (lf 9076897092324469669996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15906676901) (lf 112161125400592)) (node (node (lf 44531361898509) (lf 1130504671606538262) (lf 44531361898509) (lf 44531361898509)) (lf 4362592311) (lf 17181819116) (lf 1135017070347386952)) (node (node (lf 95119098552453) (lf 138004682096728) (lf 95119098552453) (lf 95119098552453)) (lf 1925323) (lf 9445872513900345000124) (lf 963882476215304208)) (node (node (lf 3020251149) (lf 747687703466000420) (lf 3020251149) (lf 3020251149)) (lf 6510288981) (lf 3211591) (lf 900814489917128748))) (node (node (node (lf 9597689991) (lf 1135017065582428232) (lf 9597689991) (lf 9597689991)) (lf 135801968320663) (lf 16040927463) (lf 900812295390167080)) (node (node (lf 12147925139) (lf 1130537657895387172) (lf 12147925139) (lf 12147925139)) (lf 46734412161093) (lf 139104664576213) (lf 954855485616750608)) (node (node (lf 127005875364007) (lf 140754334679156) (lf 127005875364007) (lf 127005875364007)) (lf 1949898) (lf 3547567) (lf 783718700582027304)) (node (node (lf 1433647) (lf 1044925280483475492) (lf 1433647) (lf 1433647)) (lf 6241820749) (lf 3490145) (lf 819750796135940142))) (node (node (node (lf 13490004103) (lf 137997836812296) (lf 13490004103) (lf 13490004103)) (lf 12416639157) (lf 16040960235) (lf 1135001675037114412)) (node (node (lf 118209782145171) (lf 138001058037816) (lf 118209782145171) (lf 118209782145171)) (lf 12027736542807803314182) (lf 7986667575) (lf 95661806960656)) (node (node (lf 3825541157) (lf 1044909887320539144) (lf 3825541157) (lf 3825541157)) (lf 64327403610181) (lf 3440925) (lf 7822338313941447966760)) (node (node (lf 4362461225) (lf 1044942872669372484) (lf 4362461225) (lf 4362461225)) (lf 1585320401457315920) (lf 3482023) (lf 9298122879135705120814))))) (node (node (node (node (node (lf 155653) (lf 918833285130879028) (lf 155653) (lf 155653)) (node (lf 4362444817) (lf 1044942872669519940) (lf 4362444817) (lf 4362444817)) (lf 106994141370981130044981282) (lf 3187075)) (node (node (lf 1138699) (lf 1130538755527983112) (lf 1138699) (lf 1138699)) (lf 1414164371881738282) (lf 68726792233005) (lf 107214061436974)) (node (node (lf 1515671) (lf 1130538758749208632) (lf 1515671) (lf 1515671)) (lf 48933166964805) (lf 1112522164304265398) (lf 95663954444304)) (node (node (lf 57727112224777) (lf 9076861008551869251592) (lf 57727112224777) (lf 57727112224777)) (lf 102762974726248130400518164) (lf 3260709) (lf 963862685677174824))) (node (node (node (lf 2483101701) (lf 954863182198341686) (lf 2483101701) (lf 2483101701)) (node (lf 93091568025198314593337364) (lf 129749620555856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7315693637) (lf 94568939094032)) (node (node (lf 1171471) (lf 1130531059349127182) (lf 1171471) (lf 1171471)) (lf 8389140541) (lf 16040943791) (lf 10939531328)) (node (node (lf 352291) (lf 138005219033158) (lf 352291) (lf 352291)) (lf 48933703852041) (lf 2072827) (lf 109955995140112)) (node (node (lf 1044936279962468516) (lf 1098959680724205588) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 14430126230) (lf 3408193) (lf 810742497369554988))) (node (node (node (lf 1105927) (lf 116554675683392) (lf 1105927) (lf 1105927)) (lf 31339772698647) (lf 1892455) (lf 10939531280)) (node (node (lf 5435957261) (lf 1130538756467507222) (lf 5435957261) (lf 5435957261)) (lf 516143) (lf 16443662515) (lf 963886881576763476)) (node (node (lf 8412526040113757855906) (lf 1130534363923857512) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 59928551661581) (lf 210014640521278) (lf 1135024762163740688)) (node (node (lf 95119232770189) (lf 882795692824231972) (lf 95119232770189) (lf 95119232770189)) (lf 1810635) (lf 3178833) (lf 963864884700430380))) (node (node (node (lf 11208417415) (lf 1135019264605683788) (lf 11208417415) (lf 11208417415)) (lf 9076653869361651826838) (lf 16577781927) (lf 107213658783784)) (node (node (lf 117110136283269) (lf 137999849930790) (lf 117110136283269) (lf 117110136283269)) (lf 117111747322053) (lf 1135041812513980628) (lf 810742494416699408)) (node (node (lf 8486322024707295297670) (lf 738665111585325064) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 53331750395921) (lf 3326217) (lf 810740298346299432)) (node (node (lf 61026049810471) (lf 91265371258918) (lf 61026049810471) (lf 61026049810471)) (lf 1024093) (lf 3178857) (lf 95663954591790)))) (node (node (node (node (lf 1106053) (lf 1135006070465888308) (lf 1106053) (lf 1106053)) (node (lf 3691421747) (lf 9076861041537218084932) (lf 3691421747) (lf 3691421747)) (lf 1876131) (lf 3416479)) (node (node (lf 1155085) (lf 1130493675819008012) (lf 1155085) (lf 1155085)) (lf 2056381) (lf 15906676941) (lf 98966985769012)) (node (node (lf 12416360585) (lf 138001863344196) (lf 12416360585) (lf 12416360585)) (lf 57729796874311) (lf 7986913369) (lf 918833285130780688)) (node (node (lf 57728185999369) (lf 76971720179724) (lf 57728185999369) (lf 57728185999369)) (lf 1098999269653364932) (lf 3260711) (lf 783720897457799212))) (node (node (node (lf 4630618117) (lf 954863183003811894) (lf 4630618117) (lf 4630618117)) (node (lf 103916265447589) (lf 1108015258624950352) (lf 103916265447589) (lf 103916265447589)) (lf 6778560549) (lf 98966985670672)) (node (node (lf 1215997189231337478) (lf 137998642053140) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 499757) (lf 16040943791) (lf 918844280247222307)) (node (node (lf 1466531) (lf 138004547862608) (lf 1466531) (lf 1466531)) (lf 15570903236) (lf 1711436585663037500) (lf 6442975248)) (node (node (lf 90068884478223274941366282) (lf 828744800714293270) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 53332287348821) (lf 3547567) (lf 918828887084367916))) (node (node (node (lf 4764803079) (lf 138546787385408) (lf 4764803079) (lf 4764803079)) (lf 93696104730989123407855654) (lf 7047274535) (lf 774711505823563816)) (node (node (lf 1543675923) (lf 1130511269615927332) (lf 1543675923) (lf 1543675923)) (lf 1441187619047702584) (lf 8389566579) (lf 138551552344160)) (node (node (lf 1368103) (lf 1130534364192292972) (lf 1368103) (lf 1368103)) (lf 1062970472097464516) (lf 3187075) (lf 774711499179786280)) (node (node (lf 130303739076749) (lf 90165859713060) (lf 130303739076749) (lf 130303739076749)) (lf 2056395) (lf 3424597) (lf 7379508373079091216430))) (node (node (node (lf 9740061023700435124228) (lf 1130484879457419272) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3825655861) (lf 15638257833) (lf 819749701120606252)) (node (node (lf 10256777044238822162438) (lf 1130533259983028262) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 117111747289221) (lf 9298262528114529304756) (lf 918828887084204048)) (node (node (lf 22542605918217) (lf 8560117987306438590472) (lf 22542605918217) (lf 22542605918217)) (lf 14430150867) (lf 3244303) (lf 819747497601056808)) (node (node (lf 1071961176664260774) (lf 101160975908920) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6510338135) (lf 3195245) (lf 900815589428756526)))) (node (node (node (node (lf 1597575) (lf 7822338320538517733428) (lf 1597575) (lf 1597575)) (node (lf 12282388627) (lf 127550328864838) (lf 12282388627) (lf 12282388627)) (lf 1990851) (lf 3383707)) (node (node (lf 5167751181) (lf 137998105100300) (lf 5167751181) (lf 5167751181)) (lf 1466539) (lf 15906480301) (lf 107214464090164)) (node (node (lf 156136825323532) (lf 1130538759554515012) (lf 156136825323532) (lf 156136825323532)) (lf 57729259986953) (lf 7986683961) (lf 1135006070465789968)) (node (node (lf 101716168335497) (lf 738668409583337486) (lf 101716168335497) (lf 101716168335497)) (lf 9003002017000365523092) (lf 3211569) (lf 783720899605282860))) (node (node (node (lf 11074084997) (lf 954873077803057216) (lf 11074084997) (lf 11074084997)) (node (lf 134702322458773) (lf 140753998102616) (lf 134702322458773) (lf 134702322458773)) (lf 15638241445) (lf 13086752784)) (node (node (lf 1171591) (lf 1130537656821645332) (lf 1171591) (lf 1171591)) (lf 16980091061) (lf 17248919785) (lf 963880282359513160)) (node (node (lf 88255274378863047984037892) (lf 17181925456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 127556839309448) (lf 141304224719085) (lf 963880277192015888)) (node (node (lf 15772016811) (lf 140747555405846) (lf 15772016811) (lf 15772016811)) (lf 6510288983) (lf 3293509) (lf 7527172396562072010796))) (node (node (node (lf 2617434119) (lf 7896161336625625464904) (lf 2617434119) (lf 2617434119)) (lf 135802102669463) (lf 7986798663) (lf 92369916002344)) (node (node (lf 1220629) (lf 1130531060825522212) (lf 1220629) (lf 1220629)) (lf 1663171) (lf 8389566517) (lf 92363272028176)) (node (node (lf 127005338443943) (lf 1130537662861443182) (lf 127005338443943) (lf 127005338443943)) (lf 8707854107422429315212) (lf 3350935) (lf 783718698434543656)) (node (node (lf 1062952877763674252) (lf 1098968476817162276) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 6510321741) (lf 3375457) (lf 819750793988456494))) (node (node (node (lf 9740205152083120300038) (lf 1130511267736879112) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 4362543145) (lf 1049465172316979368) (lf 918828892922937388)) (node (node (lf 1499287) (lf 1130511270958104632) (lf 1499287) (lf 1499287)) (lf 8412670170696942895236) (lf 974951) (lf 1135001672419213328)) (node (node (lf 7046766631) (lf 8560172030501967134728) (lf 7046766631) (lf 7046766631)) (lf 14430134419) (lf 3277079) (lf 7822320299542938452008)) (node (node (lf 3154485289) (lf 1153055657374416952) (lf 3154485289) (lf 3154485289)) (lf 12986944728738600517712) (lf 3285391) (lf 954858784957300782)))) (node (node (node (node (lf 7158066364012550996100) (lf 9298122882434240004148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64324987412501) (lf 17180590150) (lf 64324987412501) (lf 64324987412501)) (lf 7315726437) (lf 3506559)) (node (node (lf 94567463469188) (lf 1130537656284774412) (lf 94567463469188) (lf 94567463469188)) (lf 1548349) (lf 9298226494919463764140) (lf 963877534855512118)) (node (node (lf 1564815) (lf 138004279394374) (lf 1564815) (lf 1564815)) (lf 57730333745221) (lf 7047159865) (lf 954863182198259728)) (node (node (lf 128105521160357) (lf 828743701202665492) (lf 128105521160357) (lf 128105521160357)) (lf 48934106488855) (lf 3359035) (lf 7379508371979579588652))) (node (node (node (lf 13221601413) (lf 954875276826345536) (lf 13221601413) (lf 13221601413)) (node (lf 9002839869819446395028) (lf 1153056760375722092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16443547845) (lf 112163272884240)) (node (node (lf 1140973577) (lf 137998776188950) (lf 1140973577) (lf 1140973577)) (lf 4362592303) (lf 17181802728) (lf 954875284275494988)) (node (node (lf 125905692598437) (lf 138005084799064) (lf 125905692598437) (lf 125905692598437)) (lf 1679437) (lf 9445872513899808129212) (lf 963886874261880848)) (node (node (lf 3020201997) (lf 747687704002871332) (lf 3020201997) (lf 3020201997)) (lf 5973385289) (lf 3227975) (lf 9298059827641410191404))) (node (node (node (lf 10134560903) (lf 954875277631717452) (lf 10134560903) (lf 10134560903)) (lf 7010591510958326464662) (lf 16577798375) (lf 900827139132686376)) (node (node (lf 14295408787) (lf 1130538757407031332) (lf 14295408787) (lf 14295408787)) (lf 97926681115943860034904130) (lf 139104664576181) (lf 963862685005709328)) (node (node (lf 6715398561535624495238) (lf 140754334695542) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1654926) (lf 3178761) (lf 9297942731852075089960)) (node (node (lf 7449468971) (lf 9076861023945032040484) (lf 7449468971) (lf 7449468971)) (lf 8389369941) (lf 3514795) (lf 900815587818078254))) (node (node (node (lf 11342520453) (lf 1130531058946473992) (lf 11342520453) (lf 11342520453)) (lf 12416639145) (lf 16040943787) (lf 810743601377476654)) (node (node (lf 12282159239) (lf 1130531062167699512) (lf 12282159239) (lf 12282159239)) (lf 98531217821732469624815622) (lf 135805995245751) (lf 900815587817930768)) (node (node (lf 2751766537) (lf 74772696924168) (lf 2751766537) (lf 2751766537)) (lf 48933972254741) (lf 3490077) (lf 7896125290236420390952)) (node (node (lf 3154452497) (lf 140750642266180) (lf 3154452497) (lf 3154452497)) (lf 1585320401323098192) (lf 3252619) (lf 1135002771931267118))))) (node (node (node (node (node (lf 90119) (lf 954862082686713908) (lf 90119) (lf 90119)) (node (lf 4362412049) (lf 1062957271447437380) (lf 4362412049) (lf 4362412049)) (lf 1892581) (lf 3219847)) (node (node (lf 1006739467) (lf 140754333794312) (lf 1006739467) (lf 1006739467)) (lf 1564861) (lf 13429720636300764741676) (lf 1135002774548742190)) (node (node (lf 12416376969) (lf 140754334187576) (lf 12416376969) (lf 12416376969)) (lf 57729259987013) (lf 135805122822326) (lf 1135002771930857488)) (node (node (lf 3825541129) (lf 1153055654153191432) (lf 3825541129) (lf 3825541129)) (lf 117112149942421) (lf 3309861) (lf 9298122875837170237480))) (node (node (node (lf 4630585349) (lf 963870381587300406) (lf 4630585349) (lf 4630585349)) (node (lf 93091568025198314593222676) (lf 130849266401360) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7315693605) (lf 94562496643088)) (node (node (lf 9961448974183116652550) (lf 140754333843470) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 4094074925) (lf 1958119) (lf 13087014976)) (node (node (lf 1351843) (lf 17181925446) (lf 1351843) (lf 1351843)) (lf 57729796874249) (lf 2056435) (lf 112155286831120)) (node (node (lf 1044928033423917192) (lf 9003056024455457079316) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 135254360342678) (lf 3440961) (lf 819749694476828716))) (node (node (node (lf 1006706695) (lf 1135023662652096576) (lf 1006706695) (lf 1006706695)) (lf 65424767508519) (lf 7449944167) (lf 13087014928)) (node (node (lf 5435957257) (lf 140754333909014) (lf 5435957257) (lf 5435957257)) (lf 12819292335) (lf 16577880275) (lf 116561319559252)) (node (node (lf 8412490009117514285188) (lf 1130537662458789992) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 112713566560397) (lf 210014103650366) (lf 138546787385360)) (node (node (lf 130303739125925) (lf 90165322760228) (lf 130303739125925) (lf 130303739125925)) (lf 2056413) (lf 3211601) (lf 9298122878036193493036))) (node (node (node (lf 1122313) (lf 1135023662652194900) (lf 1122313) (lf 1122313)) (lf 9076653868811560468630) (lf 1908841) (lf 1135014319756378152)) (node (node (lf 1237015) (lf 137999850012710) (lf 1237015) (lf 1237015)) (lf 125907840344261) (lf 1135041812513980596) (lf 819749693805658128)) (node (node (lf 1384489) (lf 6789149491433807593480) (lf 1384489) (lf 1384489)) (lf 53331750363153) (lf 3244301) (lf 7379517376979811090472)) (node (node (lf 131403384971407) (lf 91265371340838) (lf 131403384971407) (lf 131403384971407)) (lf 14832804045) (lf 3211625) (lf 1135002771931004974)))) (node (node (node (node (lf 1335429) (lf 7527172400960118521908) (lf 1335429) (lf 1335429)) (node (lf 12282405043) (lf 5906235462) (lf 12282405043) (lf 12282405043)) (lf 1990887) (lf 3506557)) (node (node (lf 1140957195) (lf 1130494775330652172) (lf 1140957195) (lf 1140957195)) (lf 1564851) (lf 15906676909) (lf 918841538447507508)) (node (node (lf 1515657) (lf 1130531062973005892) (lf 1515657) (lf 1515657)) (lf 44535120453641) (lf 7986913337) (lf 954862082686615568)) (node (node (lf 101716168335525) (lf 140746884251660) (lf 101716168335525) (lf 101716168335525)) (lf 990909030104334484) (lf 3309863) (lf 7527055302971760164908))) (node (node (node (lf 4630683653) (lf 9298122883533751631926) (lf 4630683653) (lf 4630683653)) (node (lf 101716973625493) (lf 140753863868496) (lf 101716973625493) (lf 101716973625493)) (lf 15906709733) (lf 100066497314832)) (node (node (lf 11745222795) (lf 1130531059751780372) (lf 11745222795) (lf 11745222795)) (lf 8389107757) (lf 16040960233) (lf 918844286085726280)) (node (node (lf 1351717) (lf 138004682096720) (lf 1351717) (lf 1351717)) (lf 13490487432) (lf 1711436585662906428) (lf 138546787123216)) (node (node (lf 11745468587) (lf 82469278236694) (lf 11745468587) (lf 11745468587)) (lf 48934106603593) (lf 3178821) (lf 954857684640202796))) (node (node (node (lf 1543626759) (lf 7822338331533634011208) (lf 1543626759) (lf 1543626759)) (lf 105015777091751) (lf 7986864231) (lf 783718705078321192)) (node (node (lf 10134659219) (lf 137999715713060) (lf 10134659219) (lf 10134659219)) (lf 565315) (lf 68727329415253) (lf 774711497837576208)) (node (node (lf 88859811084653856798556166) (lf 1130537662727225452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 990904631520952460) (lf 3195139) (lf 7379472340983537303592)) (node (node (lf 846771849111306380) (lf 1044925280483409956) (lf 846771849111306380) (lf 846771849111306380)) (lf 137453719142602) (lf 3539285) (lf 7527082325669036064814))) (node (node (node (lf 9740205138888510980100) (lf 1130493675550572552) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4362543159) (lf 15638241481) (lf 94568939257900)) (node (node (lf 1252047979033059334) (lf 1130537658029604902) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 8412670172896167502018) (lf 1135041811574325428) (lf 954857684640038928)) (node (node (lf 57727112241189) (lf 882780298453483528) (lf 57727112241189) (lf 57727112241189)) (lf 16309199059) (lf 3457297) (lf 963862685005905960)) (node (node (lf 1071952929991475342) (lf 101160975990840) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 794719) (lf 3244397) (lf 7822338317239982850094)))) (node (node (node (node (lf 1335435) (lf 918833286473154612) (lf 1335435) (lf 1335435)) (node (lf 16308953267) (lf 129749620555846) (lf 16308953267) (lf 16308953267)) (lf 1990819) (lf 3408255)) (node (node (lf 81000834017446539126980612) (lf 137998105182220) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 2056371) (lf 139104127590605) (lf 1135006073083625524)) (node (node (lf 156136825651220) (lf 140754334285892) (lf 156136825651220) (lf 156136825651220)) (lf 48933703852101) (lf 7852597337) (lf 100059853537296)) (node (node (lf 128105521160359) (lf 140747018469390) (lf 128105521160359) (lf 128105521160359)) (lf 1098999269653250196) (lf 3424565) (lf 9297942734051098345516))) (node (node (node (lf 13221568645) (lf 963880277192015936) (lf 13221568645) (lf 13221568645)) (node (lf 6936804533563976614036) (lf 9076861061328427384936) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16443613413) (lf 109962102112272)) (node (node (lf 1433743) (lf 140754333892628) (lf 1433743) (lf 1433743)) (lf 16980091053) (lf 140753462198504) (lf 963880284506996808)) (node (node (lf 88255274414891845003001860) (lf 138004279394392) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1679563) (lf 141304224719069) (lf 109957605818384)) (node (node (lf 8633859947400709554314) (lf 9076861016248450646038) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5973401673) (lf 3342661) (lf 7822320301741961707564))) (node (node (node (lf 4764917767) (lf 954873078608461896) (lf 4764917767) (lf 4764917767)) (lf 135801968418983) (lf 7986798631) (lf 107213658521640)) (node (node (lf 5704687637) (lf 1130533259848810532) (lf 5704687637) (lf 5704687637)) (lf 1728707) (lf 7852433461) (lf 900812289282998288)) (node (node (lf 100616656707719) (lf 1130538762373087342) (lf 100616656707719) (lf 100616656707719)) (lf 1062970472097415308) (lf 3449251) (lf 7379481348182792060968)) (node (node (lf 8707709974640019669132) (lf 1107975676206120996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8389402717) (lf 3408225) (lf 7527091332868290822190))) (node (node (node (lf 9740205152083120300036) (lf 137997836664840) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 11511056563710617616424) (lf 7449976939) (lf 918841537910636588)) (node (node (lf 1761431) (lf 138001057890360) (lf 1761431) (lf 1761431)) (lf 8412670172895966150788) (lf 974935) (lf 810743593928343568)) (node (node (lf 31338833174537) (lf 74772159971336) (lf 31338833174537) (lf 31338833174537)) (lf 16309182611) (lf 3375389) (lf 7896107275837910876200)) (node (node (lf 4362461229) (lf 107757508804676) (lf 4362461229) (lf 4362461229)) (lf 1585320401457348696) (lf 3309935) (lf 9298113871936450363438)))) (node (node (node (node (lf 1089541) (lf 1135006070466150452) (lf 1089541) (lf 1089541)) (node (lf 31339638464533) (lf 1108015258624950342) (lf 31339638464533) (lf 31339638464533)) (lf 7852597349) (lf 3539327)) (node (node (lf 112159649513604) (lf 1130504671069667342) (lf 112159649513604) (lf 112159649513604)) (lf 4362575925) (lf 1957999) (lf 109962102112320)) (node (node (lf 12751913102) (lf 138004547862598) (lf 12751913102) (lf 12751913102)) (lf 48933166948361) (lf 1693418338862694456) (lf 963870381587218448)) (node (node (lf 128104447385737) (lf 81369766608916) (lf 128104447385737) (lf 128104447385737)) (lf 65426780905495) (lf 3391803) (lf 7527082324569524437036))) (node (node (node (lf 11074183301) (lf 963882476215304256) (lf 11074183301) (lf 11074183301)) (lf 9002857884217955877012) (lf 16443547813) (lf 116559171977232)) (node (node (lf 5435957263) (lf 137998776336406) (lf 5435957263) (lf 5435957263)) (lf 532543) (lf 7986913395) (lf 963882483530252364)) (node (node (lf 99517145063557) (lf 138005219033176) (lf 99517145063557) (lf 99517145063557)) (lf 59928820162629) (lf 9335178535360133824700) (lf 116554675683344)) (node (node (lf 7315234853) (lf 828752496758816804) (lf 7315234853) (lf 7315234853)) (lf 6510288969) (lf 3260743) (lf 7896125292435443646508))) (node (node (node (lf 11208302727) (lf 9298113888429124780108) (lf 11208302727) (lf 11208302727)) (lf 9076653869361651925158) (lf 15638257831) (lf 918841537642201128)) (node (node (lf 12147925125) (lf 140754334023716) (lf 12147925125) (lf 12147925125)) (lf 97926681079912863791333380) (lf 139104664461525) (lf 92365419511824)) (node (node (lf 8486322024707362447522) (lf 630578720528236552) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 15973564558) (lf 3211529) (lf 810740296198815784)) (node (node (lf 3154436111) (lf 828753596807315494) (lf 3154436111) (lf 3154436111)) (lf 761941) (lf 3539297) (lf 918829986595995694))) (node (node (node (lf 13490004101) (lf 1130533257969762312) (lf 13490004101) (lf 13490004101)) (lf 12416622761) (lf 9224444023324234301610) (lf 900827139535339566)) (node (node (lf 14429905047) (lf 1130533261190987832) (lf 14429905047) (lf 14429905047)) (lf 12027736550504384708614) (lf 135805928259798) (lf 918829986595848208)) (node (node (lf 7046766629) (lf 1044909887320621064) (lf 7046766629) (lf 7046766629)) (lf 64327403610133) (lf 3522845) (lf 918826689403387944)) (node (node (lf 4362461201) (lf 107758045757508) (lf 4362461201) (lf 4362461201)) (lf 843877) (lf 3424633) (lf 819754092523339828))))))
set_option maxRecDepth 524288 in
private def p17517 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14544eb845d000a26ec094840102c611d412d80cb865e26ac169803d073a007406580e88803117c4e6804d083623442398ab51386009c214840100e5274e19b835e80ef048c03b42df88ee121a034c2df00d22c1a2fbc0cd01d901a622f812905be059c0b18069030e02f44df899504a6275c4e3844f88be04a40b3816103d2274c22781db13b22c3c4e885c108ee17da16fc2df138d2b4628a89cc8b6302f44ca42df809a0b7c4eb85b113762b444d58ae715d92b46168824b15a22bf4575caeb0b812bb616f89d7009a2bb458745b185be275c094804d11a202f406089951312022458785b90c0a1574588801f004e008c4e1899b05a616c400e8349068e03441e74b11809a01ca587c455155d2bfe1a582f295f703044c480270046270c4cd834b0b610b7e4ec89c705be26ec02589cd15f6012c57f89bf021601cc011899a95ff012c5874005800a2bfa587c073000b00145878ae713552c3e0258245073a03b456dc5750bea2b6a586caff00462c0a57ccaf90b212bfe0258af195622bb657885b885bf271c09489d108ba0b4402682df02c2058c121825b13562bb40398005139a0e7407685750bea16fc17e8451017a274c0f4899495db076c2b285a10bf202f44ca81e913a611dc22884a095bf114455745b1807202f455d899485bf013416888d1017a03044ca8989011227342388473156a270c01380730abe181c2d882df05c20cf41be899b0072027a55ac08902520b4c01e82f305ea00741a4834706e20f3a17ccaed05f1158e56f85908a0b270c21289d913a109660268af684af095c12c829a88032754260840107fe15942b185a10ba6170c2c782fd15fe0e641ce850513752ace4e78ab315692c2e0948162961310cc23a45f78942174c2fb4ab3938e061c4df816715662c1e0b989ba95670134168812908be09440b189ab0486094c4eb8ad1073e16e42df86050bea15742ba806f000a03b222bc123009601de22b8ab280eb01d40008076960b094c0b149d9896a2762282c50504b626aa581c10b13352c0626084fe956b2ad44e74afd824611640a84af588be0942554c123048a2aa403a4ab5938e01344e68af5137e2bf44dd812908be065c0b1825315692bf657e89c695eb013416885150a3601d44eb89d50aca158c22e84c10b42174c2e1858f15fe26ec580825b15ea26aa580c2d10a0a298c1cc89d308a20bf257fc2d1024611640a882fd04860e642824ab593ae2ad457b4afd809a01d457dc56515f316842e18ab095ef0b4422a839b05f92bd61ce82f895e72b840394af18c0a2bbe2ae807295db16842e14aeb8ba6163a574caaf152e1792573c0230202266a572c1e1029d2b8e167842906f60b82570c56515bf16842e18aae95bb0b4417c4adb85a216fc17c4ad986da0e9a56bc109133516ae16985aa95ab009c0394ad380722aea074c2d105fa03a412085be95a311541cf82fc959f17a4566c07304cb174c2b1426384c60a3c1324acb80660282564c43108e92b1e0278087001515b62fe856c954f048c0bb814f154e01ca562c123019a09140a8858d81da1634120c5f50ae908f61208289047913be19b835c89d313bc20484e89587135426b8846870f0e1c1e74ac1811202722f5c4c1087a139a283c2c704b9070e2d085ea826b048401581c30269028604480a08a0714942a4440f8a06103c2834abf83a207640d8809e957b140427f825b07492aee044809e957304ac0d8801c956f2abc55ac61300e92a760268a9c9567091c0a8401380261062558c459155f0b4417d4aad85a2016417e4aab8252118c20c4aa982a22a9e2c5855c954b2a9438a84d30e1d2a9626a84d70e812a8e03885838b06181c2af4aa188d2053c54fc58b0bc92a7616882fb00e2184e2dc86050ab9172e30986150b952a6e1938601861a21da2ffc4d31169173630085cc8a97002c2c086050a95155e2ab85fe95330b3c16f4a978c0a16e23b3c2470ecd2a5609081348987149c2614a93859e108418c82de8987130c1e74a9181ee047a547c3e705ca0d3a157c2af090a14c2546c5db0bba16a21bfc3f706fe045a29ec3eb0a792a2e292853b0a7a130421b84189513049c01a843f0462066c0a44a8787f22a162a38a8394861752128c12904a2065c0b14a81884604d22cdc5890b3529fe16981270086007253ec3e7079d29ee220804305e516d62e985b48b13181c2c145558aaa16220b2c12902c929e605b81f081c30374070801c94ef16cc2b3c5fd0acd15c62fa85708bdf17f42f74a758a4a14f2539c6070b61174630a85d094e315e42eb4a6f8c16175a2cbc5970c0215ea536c5b10c0e179a3eec2bf058a1f72535c4d5055614ba534c1af03d9101e203850094cf0ff43074a65811a120452e4a6388c21402072c0e505da0e5a530ca430c1129661548a5894bf04ac096829a94bb06bc0ea4a5b8a4a0adc24d853e94b30f9426a852e94af29241664a558b4a15e6306857894a704e415981ce94a30b5416b83ce87430dac1d04a4f841e29360d782b30535292e1f281169493182c2d245e187ca14ba2d5c43d05e9162e302858a8ab7156c2d5454d8a9a17842024a47819e0072522c36d0721182e306860a948718543094a41856607422bec4050bca18142f045598c2618542d143fd8ab215f21fdc3d90546045a1e0c3fd07820fea51fc33b06b5) (ReplayFast.packedGroup 6 0x334005854e95f704244d44af988b2043c081810913e626dc55889a8954314744f949c5889a27121abc10f13e50d461a883c506ad29ee22c805903c218522dec49509710bce225830d155e16f454b85510bca0bca0f4c1e908c60592306c1e90c1915ce53d89c089930b24130437786ee1324069438980ae0e222b6c05315ba190c2de89ab0ada15cc5504af5805a0d042b5c3690b8e17145398a970ad52bb6107823695d311940b040ad836a1062055c3c906bd001e056800701552b9e069801c95cb05c41cb4a8786d22a1c4e04a77884a021c01681c1012e29dc54c4a93867e2a4a52dc3370699271652d89c495bf13044dd4ad7952e275a4e0c02d13812b4621482e0958f054457582fc85e70da4234833d05e52b16164811e957b077c0a74ab589560d82559c45d08e90bce20d82f295630e742274aa9848a0a12553c19900be020a550c12908c62c2c00e821501a52a7e1c783c9069d2a1e2a885b29503091438c438b871616aa318c8cf079d154e091863102a2154c2c7456b8ad62a6253dca6d1385296e54f89c293b7270c210802f0bce272e53982e0938b01440ef844d029d270e2108468850b275c10dcaeb13b106ee0dd821b050927061a08a928c2b18544eb49ab87920d722f1c5e313920c344ed46158b8616440a7460d88c605822fec5fd13920c0c4e245fd862e0c2c4e0400b8ae2002a2fdc4770941178e191830b139517761e2835c86ff0f641bf40a78172029a2edc465157903a602b80e88ba7012c55345c982ee2aa22e0c44d135516b620e89c2872f01641cb45a182422a02072c3e701c904ce0908132826f048409b42dd859e0b72171c2cf05c50bf616882fc829f048c0a742ff85a20bfa2bfc5ad0afd167e2ee85da835b16840d645658b4215922a9c5d30aa516662e985c08adf17ec2b742858c1a0a122c9c6150b3115462fe85c8880b178c20242858b3e0a120d6c5930359002e2a8800a8aa7154c0054a4f80a62b7a4ecc05915f909661898258826b109c09a49d780b22ac229ec5250a7906de09581b682c304a40b0415f8252057a0a5c127029505260938148828b049c0a24147824e051a0aec12902b90bc616982f085ef0b4c17b447f8a5211fa29dc5250a7514e629285388a7f149429f45e185621782179c2d305e50bbe16982ee93a3019457a49cf85a629ea0ecc3eb14b5074e0e9828b03b1273625584b8935705d44d540cb8872032a4e3c2c7149d15d602f81950ae916462d085909387062423449bf866e0d4a4ddc46109fd26ae09181e11541158e54f846885f7112c2b14005800a043c17d499b95d211a24cac12904a611940af48d1866e0d6a2bac1290ae90e2616888d0870f0e241c342e1859e0b820a8c12302a126262258ae092c7112c5574005800a273428e89be91a30e7417e460782462b92302c421088e11a22fcc0c100e10bee17d89c68beb112c574457588ca2c1217dc963009a001418a844b05a215d417d45ed88ca13fa0e1c565038611a22dcc1c30ac915d600283150896062c2e085b90ba618142f4855d00e601d457d89d1083a11a2227c055158910061f3839085f30fbc54340ed8c0e17b2002c9c705a200144e7844f139a0c4c18282f912c6270c4dd81a10802016422c845d020e04344eb89ab13360e6c066824b01da15d42fa85bf05fd16c605485698c0a15a22cec1c1084a0d1416f458d809a0334125839f0b1a2bf2227c9c7000a27344df844f13760c4c4b1898902e2116402c839d158a2b5a250c4a10b2216842fc4573810a02a2227c9cd05f300144e78313060a258c22789c284a318542ce8284800b0014128810f05f1153e066837d005e036217cc00504a2041417c89bb04a201144d58963138e116416889cd073a0bf42dc86050aba042c4cd802302e601ca17cc251008a0194031899512c6271c05e89ab12c627341ce8b030046153a128c9c705f2017c02e8045137611644df89ab05a209422a7c54f00dd15ae1ff8aae8a9f15942d085c315b90be64b189c7008a0be403289bb020226fc0bb899b0a0b008c57842f992c626fc4e3804513560be44e6839d0a0a153c4dd450585a214122a7c54f12c50be64d589bf008a271c4b189cd073a061c16882f88a0b05dc22c8505072d153e03185b085f301d417c8564872f091457e439387260f0c1cb406980b201a20b1c05915f201da002c9cf000a258c0878162814f016409182d1010e077c563854f0c0e15ac05342f585a60bd2282caeb05f9058e4e381630ae62344195850491a323444df45738ae626220b1c163131127561e483a282c726fc4e382d100ae058c4dd845904a309144e6839d05fa17042e9858f02e22bf20b1c9c70ae6015c168812908be113c0b189c3048609444e6457380ae26fc1688167033226ec0918459048a15cc0a84251873a094456b4989820626aa468cad1139a275c28d845d159227522b9c5910b42170c17e839d1399113e22f819908030cac5844251805e0df406682e101da16bc3028572800b273c0028ab281970b4c01e8afe800b271c0028167009a061c0b980bd137e26ec4ca812908be058c129844f13ad01a657b8aeb00ed00164e3804d00d2106c1ff8067017a03044ca89890112273400289bf161a26ec094845f032e09440658474800b01a44e380bd132a03044c489cd0112013420d83ff00ce)) (q (ReplayFast.packedGroup 6 0x31c0388a9d0abe0ffc22c8a730b122a644f4833d0682064c0cb899113ba27cc0448a950a9606e44d480390145076e05381db13090346053898501a2076e0268a1e81a3287c05389850672007c0138a0d004626a401089910216076c4ee800d008e029c4a881a900c602241698127003a034406e899906920d1c1e74339814e261451b831508962b8419c41e980c607a219cca81014e01cc4c241db814e261451b8a1f062a112c02680250671033e2118468801b033c0538985001a27740128007008e18344f4804b15022bbc0ed8a1e86732a0457941db8a0a033e05380cf130900360538985001a033e3098a1e801b287c0538985001a26a40118007008e18344f4804b15022bc2030c38115a100360ed8a37000e00340538985008e18344f4804b150200fc19c85c9019e14142ae806100e515461cc8243158d141600380470c1a15b20edc5051352266c0ed4505800e011c30689e9014e26140258a810a0901860138021141a26440448a7e801b011c0308a1f014e26142a88a37062a1724003860d13d200340538985062a2a04025822f0a0a26a2006c0a7130a011c50f8551146e0c5400680070c1a27a40258a810292106c220843f141a0cc451d80270ec201cc2af84d71395172600380470c1a27a44db8a81155227ca2a8c007008e18344f48a1f08b201844db80a7130a012c22d84350aa227cc23a8301145a031c2e44551808e01844db80070c1a27a450f80a7130a012c5408a2d018e1542540c047000e059c3068a8113d11836031860c9503029c0b98984949f159403a46278882189a51ec03f067128e60c98148933700fc21f823502912666220804305ed011e4cc8007008e28dc2598a3c8aa3029c4c2830f0aa201c42ae8a9715ba0e745184047814e261405e818b014e26140238a1f062a112c55b447d88960c540128423038506de23e81b68dd7030403a462780860bd20e1c1c300e1001e00384b88c0f17a41328074808b10844cd4007814e261400380c71459001e50f86eb1472287c022800714f627a2003c627141a28e450f8451014e2614003804512a2018c30389dd004a2a72303c0430c0d2916020838a8c4f28e450f8451014e261402280271539181e0c986268b630cf4051456188a6181a003c007133115460538985003e009401189dd13520ce60ce843503c708bc0a44007814e261405e80451472001c0018a3103c6157403a83251459078e0538985017a078c02385b080db088419c4007947201140f180a7130a02f4023806d0aba15a4003406d814e01b44c2442b885a2a6219cc42b026d030e228802101862a72037c33908fd01261078260808b029c4c28045149e28dc0378049132200ec522406f8602059c053898502e605f44f489dd08be10d423a4049949e28dc00f80a7130a05cc0c3817d018227a44f989dd13a2010c4db8a0d009201bc2b08551145a029c4c280c106820da2527c0a703162612022c0a7130a0114522c17d13b91bae05389850c270c3c5164045814e261430989f3008a05cc4f44613814e061c4c24045947228b40b380a7130a2544063818b146e10d43138149008a018c1178a1f133226a41878023149e184c0374585861a11a22b8ca9914da11a22b6cad713d100ae01581bd1529152e017821f026d0bfe1cc82fe80ab0154122815086af0acc52e432381c62912079c0f301a5098e21a814683b7152c51841338b12179c234412f86da0f3a074c3e7137d036602c84590c0d03361be82e0814f040c50f89b7019a26640538991006628c41d480e901b227a402f8aa7010628dc0ca8aa081b3013c22c812f0b86164406c412f825e28b2074c9b7073a26640278301026628dc22582fd0b86164407489e902ea2af2074ca2d02660c044db839d133202fc25c84a7010203a2099c301136e0e744cc804f145a02fc56e85c306c2164422d80d913d20664074c05f06c2058408481db0ad903665728356819b029c4c88033136e28c402d80d901060c0409989e900aa287c1ce845905fa170c2c88ae513e604344d480cd01d104ce50f805b01b2183451c80a7132200cc0418301136e28c44a88057073a114417e85bb14e604cc51b832b0c4e28344ee842d00622a6419e8aba8267119c25c40d994620d5c0b389b70a3a28dc51e819913d2015412280d90b1e16642598a3908a628b450f812f873a0c2c17e40d993b2287a053c9b71462029c4cc8af915fa04bc06c819b0322067c4f989e904c628dc5408323145903660978afd02ce02344ee81d3005606f43758afb141a0d5c01b810904d227744d480cd043e1b94099823d0b0a10f42b882f506f2036257ec05b011a020c01b8035141a27740e981bd15f61d3c0bd835695f70c5c5164af9943e28c44db8081025e0e741d486dd15f62be451b4afb811a0cac5068a2d06a20d0439d4af9831205fc4f989dd1512152e28b8a3a825f031451640a78a9626dc518810913520334014810913520d5c03d808100fe02e4043804f12a204bc4ee851d146e189c50f80a713d1189e22f84350aa72c2c0b08149138e051a2a5cafb021e00a44db80cd0172021c0278a3113e604bc4ee80350a96020c02f8a1f13d205c457c454b93e626dc0b38191033e27a41318a37048a11342a9412f80520234097812102f606f410f81d30c4e152c099454f8882051a005c02f059e) (ReplayFast.packedGroup 6 0x14b43e2476d811e11e410282a515ca1f042f9c4ab016e274a296c0b7152111e60478207169e06bc15982a508f204e452981d1011a1204268c3e515e111fe1fe8af888f30a943b6820b0c2e01b43c283af81ee2c1a1d0c08d15e1082e305857907ca2be4298808d09020d5a047c795011e083c15281ff07ca1d6c10583ff01aa132c23f43878a5206cc14d408f8f2a2cf40ff808f0fb5082e09c82b3041608dc307828907fa12543f9428b80b6020a105c2b30272082a047c3e5054a09bc16685a5011e2d72141c3af074108f605a828a841708dc11e828909961204296412587ca14c2047c5a50c1615e415981b90bc22be4572820b09a2023c23c81250be6121a105c5a50b460e1c105825083cb0a0c0f2824c96bb182c2984b5b842229325acc3ff046e132c06a8b5787ca0ac423fcb53022d02ce059847e96ab050406f823c96a7299c2f04b5184ea2d423f9cae50fe52d46137876c969f03d45834b2f87ce2cba595c47316552d361c089da851702c400e40ad852a0a2c056447f815e007219dc33b08fd154e0d782b314d207c41ab81d10252022403181390282154c526841104220072109c2b3149a297c1098418963f0f9c1728b1f07192d2e3d981f90fc904160828b069693080c3b84b4787920d6a056ca5f015a0a6a3cac1ff040a1e5259ec2bd16791d4e10382050ea52d1613f8b438fca07f43b84b41821608fa59fc27f0eb52cf615d87da9677084c14d4b39963608fa59bc29b14be06cc20c4b3585aa0d6a596c2b316592cce572877e8eb7081c0ff875a9663131c20c4b2f85ca0d32596c1d1045308a414d41d78452075a595c153010206a2594c55b05992c9e2f080d509960e4a592c57915c92c8e164829a964304e41448236962f11cc58b4b1f87920d324bfc3e512fd2c7610780f504c12c6e14a81d69633128c25384188993083c2644b1781022c5609c81aa96270acc0a18b11835e074257ac4a50952106254ec30315e9158e22c85629463113454e440580961012516c3131461161622585848ae70c642b949c5863227120abc07902ad11f605c8a2c86ab0fac1aa43ff85660ffa0d6c18508f9033601780cc824b04940d64a1f855a287a036c2c300d92be61588af8885700c421542ab87ba0aaa030c02f00c128e621a8a38829710ec0a5454f8086153a50fc3e3143d2c361f182cd14aa287a1c3c2b107ca15e43058117070e1782585c2b501c6138c11d4b0982a6141a036c3f100d92b961f18ae4960f0b2c05b811e960b0fbc1fb435984220d62581c3ed07b20fda562c0ff15892bfe14381d095fb0fdc541ca830a8900ae163802a95f703d4164825c85130a54144813903a10d660f681f101120d620a2c2b3028a08e257cc3e502312bce24a81d495e304642bf86110a612bbe24d853c95cb024c08c414b807607340a5412f87ce0cdc097456387122bac02a414f8ac6053a2e0c421063a170230ac0590c292b86018842d1529004e00a8012959b152c56685868c2b116430a454b885a152a527ca4f0b6d2b462268468958f181c3024abd88422a6255bc3a5081d2aa601d843b039a051a553c32d01052a8e5518a94954302941ae4a9d883a05e4234459587ca0ac429842098b2a0822540c0750b7216b2061c30f018529fe22589c294ef12ac0f64a4781f2044251dc451153911f6026847c946f013417e4a31809a0604039440582ee01ca04bc5550809021e04380b9012d070e026841d03160c5422581c2945b0d1453b45f18be216d454c45958b121652250c4a1029d04ce0bf81330b41287e04a8118891b054c13e81a88913122424684188dfb1c041dc86fc94230b5c1d24a0d887210dc1c64a0185a60b541a649f389ba138420c49e987de011c54183f686ab12441aa49dd87b225fa023c2c3008d272e1ec897f14e20fda4dbc3d912fe26a653883f8932311ac196497f855a024408c41f3940225fc1848a1082af09f40ab81a283df07cc14881ee930b12441a6495189aa135c42c461986ea034a113c06302b904c6153813104e6089a309c43b028d0e1e06a83868c07054c0f6404787de011a157c3e1055d122e247848b083114d61f885348b9f0afc2a242ab8556136429745cb86d60ec427b83830b961512231c15704b9057e231815e8b93290c2a345b186e2034a2b6c57f0b9d157e2ad86028a6b13dc2a2450582720ffc29a81d087ff04e411c438b86da0e921c3c4cb04750d66031801c869301e40d54347892629d20f5c3b50781076e11f8145852a0742068c3dd09a614ba053ca610a5d028e28f85570c3101b627d8544808f13e42a2402b82a607aa006c4350289001e05180d1008e001c053898512a20d64006801f004a009c01189dd141a26a421a838705e900360068a1f014e2614516830f03b62a041a4400d808e028c50f80a7130a28b418781db01a20034540855f0aba29cc2c48a9713ae2abc4f483ff0326065c4ee89f3005600940368a95026e264451d81b9043e02244d48039071628342d88a988147076c068800d1502011c05389850602028c1698a1f14620d1c2af855d0b122a5c4eb8aaf15ba27a41ff839d0252018c0c98197136e27744f9802b004a04dc4c8821f011200f452389a88693031c0384347945a0c0454080a7130a0ce606380748147029c4c28a0d004e0344006830103b62a040238a2d143e))) (q (q (ReplayFast.packedGroup 6 0x182c57c8125011a263a0aac4d702a9219e21f84e690332064433881e9033135440c4acd804e2b322c1c0730b062a521e7ca5116620f3a0f3c0f103cd2066269881882bb054c0ae4aef856e2bba599c2b705352cb60a9827d15f5055615481551371219e26b8866931f12040e9498184d61d6a400c981101609bc400498184e209b441449619302031406389609303263c060898083cb0a7c53c40ef841a0792075c49f04150026077800901d52cae2bc89b8964726e453382aa962703d408f422585620892588c13b00fa06aa30fca6702b5089630b861f044a2ca2583c127025206920aac0d702a92bc610a826083cb13e40f24a79857e09c41664a658b46290c29a4a6188e60b9419a4a4d87d612444df47c387d6124419b87c2949700ac14a8b08844b0ac411241e7842a2c22045c1e70115292601d8a35886a0522510ca5914c214d24f0c48106a126e615483df01ae045a4bfc5a50eb70aec166434985620f942bc860b0691118e26a849a86932be45328530844b15e43058a4b044617820aac597044902b61f282b108c62be2047c017001e027a009c75b1372004c037c27f0691004e4dc806f00261ecc4bf82b50eb620a404782c11082278450f408f92fe1a9c292875b09ba1384165808f02ba055405649b9802626e24f0c577148601b41d78848938f0ad427183e90a7d057605b815c93731d4c5a487b2932b04ac09481ec92ff004c03787b3109a25fc2bf86110eb60abc2f98840836f149c59d408b811606da266c4cd0a991306260840709c91b0636086c300390d7e11b843f04750cee19b835f09460cea07ec2c901f91f061078b228f2b1e545a542c187d60b023adc75b0f810b06248853e83cb0b04521859303ca09423e1c9bf069a00f456047c180de1f923adc1f9002601bc3d9453394921782252c3e70699126e5a9897e88c715fc299433b86be129c20c8489087a0d32115c3cb078e0e3a109c4931621019652a82cc8027084c09c8065056608ac24d8b1100ca08ac03786a70426126c13f813905662d7459f823703a2004c04d80db0522118a115c065042609fc578421382ca084c03281af09260b2c127421380de1a94353816500ca149419d8b5b035e08ac5aa80b3042607c2115c165067606bc032852505662934115849303a10cee165816485130a5411581d082cb1d6c5a1401382720acc14481d1028a08dc0d984dd09c204240d181ab08be004c0b2424f8a4a2cb20f7c2b309c2126429c4115812604520adc2b115c9019603282cb02b5061e0c3818b02e627820aec4ab03dd01960ad806f06761294127827f105226540ae80650752152442484f9144226e41ce8a34894b056c14784a505661f0409c8b588edb03541d0c2b114950cee0378b450f85082e24a84ba8307122c19d841882b72cac0378a790d4a1a9c1d0820b041e056c0a989c716261dc428181430eda060a105c06f10520b0c1d081af094a2c1c0f8849f09f2150c1058616965704141d04b13938e149c2948418960f02dc1d04a79874212ac534420b8562082a3c1c20f04b90e8603787e503fa01bc1d0827f0ee111fe046847e89a30ac426845338c2214ca254ca4300d90e8603787c3168612a40ac82b3041e0e1c1ff813900de1a9435383a101ea06ac3c18260895301bc3e18b4302720e8425449ab8206068a3e1c7c10272068c1d0c139094a0acc08483a1046d1f060378b428f1308f408f44a98356117c25481648edb0acc3b644a980c612a23c2c4e504711e0e260843108310e861f282b1052a0a24529848107411dfe14a81d48edb050c21882388307241c4a5818311bd0586232806302c11a1622e85008cc70b1429a44a980ca047a252c06f1099084e14184a50952084c57a45d1821208da109c5270425118e55c80fd81fa118a2a9c1af011d141e1658a4c8507123c589408f8596023a0afc15f050514161f083430a610d664d583a48507089c1b040e7854a14ba037c78900de08143ca875304fe0a8c15f85f30f822b942bb85790ba21694166826f0f56083c1638b2b1612054c58587bb01ce03e412f87c30f8a13c41f882828693083c3b6408f895629e2037c789056a0afc103806f04d209fc3ad81af09260a8c0e882cd046216940ec8579166501be1038789056a1494047849300de2bbc29c8b0715e2137427086650cc62bd4165855280df081c29282bf00de2bc43ad877f05462b942bc89c70b4a2d44166406f892607fc15a81d900de04e45ae8b3f03a208dc282809b013204ac0d980db0d0a27cc00e846d069101be0ec84e109ba138c2498207056a0afc3ad86650cc61e0c0d7835715ea0a8c1ef806f03a2023401d8359023227cc2bb85791486169429a82cd0f0a2d4407c815b0a0d2d76249828883cb07942a14b1b85662c6c11b4b3f8272074a3c4c08f167e152404782a303fe1ff45ae8831041e09ec4e3890704ea1db43c44b5d857e09bc16685a3148614d41d78868836b06d419d4b47968e0e92282c1af056a141229bc53714a227ca59fc2050f912c1e0ff875b0f2a1ff4159853d15e30ad409c84930fe72afc14480df046d14f6248853c8a5b0a8c572408f811e09a415282bf059a169413f8b3f054a082c3a944799652187a1acc28f052a0d62047c479011e14b410787530edb054c57d452d88f2023c10287ab05961db42bb8a4300da) (ReplayFast.packedGroup 6 0x231445e83a500b214242b08461118501a645f8069117922e60c8810302c62a5c45c89e111ca015c55746158a26144447d41638bca066c0c8819f02ce24ec47e88eb123a058c0cf819102ce066c2f2893b11d6247430a819f129224740c888eb02ce149c0f08945050a27f61218a62938f14a4293812705a6110420c49a38a32253a49dc93b134627844e388f711ea10842c288f893c3112c22688e4938f16b44e18911138b12c448b49a38a52149c09382d308821064230898792ce260e28e85111209259e47d893f8a2624fa49dc93b11ee147448d493b92ce240428e893a92cf29ec470851d11d1077e210841f1225053e02f819501050146028817503be053a4afc303067e109455780011531053e226814e8a1f0afc1eb850e90570eec1e98b048f8316942d485790c16167c1bf85e08eb709bc3ad46db866e29f22c1c1bf02fa160a2b1c027031a112c56789c282d705ac2b14041808200dc08845f98bf2284c4fe8317143917e62fc8a0b060628aa2fcc30b0db5008601081730bf11d26025817300e117c622c8aac8b3b0d1401685f10b391b6e501830514251b4e0df8ae088f30eb458143c988f2173a127c3ef049e173a1e2c3c9078a0e3232bc109130d188e1f7822883af0acc14a81d68c3b2c0c2eec5d70af2182c57c8595011a2782287c2a5160a25a42eb85df0c16156c073850f0599172e1e08a8d14f1125e24b84df0a7d15ae1f683b507ed14de1548116822b0f8c08a4503804a28b2256c1751389079e13e81e6836b12b40da43b987e2172a1b0c3030ad50bc616187d480cb0a8c03242af87de2a141fb4119855a04620a2c1450d6e0eb43594141828208da0a2c3b307721b12032c065023103ce06d80f28237290c023410594ce0aba045c145020a0acc25881db0946129c045811a8087010c1784183883206cc0c142898b1a0a2217ac04710550a264b98b5913050416045810509620d82127c7490c3908a654183f883d30fbc2e7418785922c4a082c1050116061c3348145094e128c08dc5490a06177415a811a830f051425586ce828b022c1b0410584fe041208dc5370a7d041608286ce8117051425881e9028a022c1598503023612cc58a860d030e12ac17a896683b7049c5ae411b8236047404582b3028a128c25384ab096612c42a48503049e297c199827f04f6042c29b82c107b2183414a8549056614fc0ed83c30282071406983a5047a08a436986570512188a114c6db12bd07a64e385488117152415a85030452051404584ab09661f040f48b38845304740a2808b095612cc2a48503056a1f0411481e9034e1b3a38cc2bf05f1018e0318ae88dc70f341ad454f8a9e0d3a0a2c145166a152428182b512cd195e51f89e90e310bde1568b0c828b051417b86518a920d4e24989c685ef02dc13f86ce85eb195c32881ff0c45051657382b305ee15242498145066e0fac160896506a6138401e82f48cab0fbc1fc428993ce05cc4be4227856605045aa8289046d05162818ae70566047452f81450dc62d120a2c65515ce046c05b854909260bdc13f827b044e051425c46d7854604622c6cb53140a0c2450a4145821609fc2a48493056605145598b310a7e08c400286db12fa279c4d889a31452283c0be858c8cab140c57382b3023a297c08d854909260bdc25c8145166a02dc159865504fe09ec55986d7044e2cc41d4853f04621ccc36c86d296bb04ac0e84b59860e25e25a9c315064227e25a8c9e910412ce60d486ce95fb10ec24e40f386ea03ca573c5490a4a0ad4573827f166a259a574c22715d20122528c1bf00091e0e07c87828dc72cd45a046d986ce0d941dd884e8daf1b6437186d692bf257c4be80c1131928fe1b189e90e3526f621884350471257e06380c512bd25b61e989e88cab2d045a2446f94de14ba021c04316710bde23782b312da2cc42a484930a7e138432a82f7066119562a482b309262cc429f84dd09c2140c235828905ee19540448a5b013d195615981d50522294459b42f791a20bda144c2b3051111be199896d15822cc425a846f137e0bdc197464d8c9a081432a496d866612d42358b31147e1524007801112d70ad44f9853e92d30fbc57e4967823a2d1452f8b40830f061c4b481750312259a4b4c18712d605c44b6496587d60d32399c73312d205a44b2473382fa05cc4de4669824e1cca108c2110c5207dc3124211840a07fc33440f3842203ca419c36510652cde1598b368e6704a40d141db8566076a21cc43905dd1bf613482cc8deb07dc37a46db8eaa1ccc37e83bb03f61b6a573c0b70d9d0a2e086810715cd08b601a828a845308b41144b45823604425a0c0df16811b661b383630db12d0606d823c96730acc01e8041167105161598143086207440a2829516812d0e1da83bb10851bfe07b83a48ddb1bfc0fb86ec96770f5c073498f83f21f8a3acc36710a51d262cf83f88e6707fc10383bb0eb11b561dd83bf0e651b4e1da83bb0e791b4613786d28d9f1b3c36a898f0da11b3e3a486ce8f0b049c096878496630f141ad46e183f61b823c2c417081a1e123a6c1ff16611b46368874c96630d9c1b287e88eab0efc1dd88348dc70d943b946d58df61d54101878c8da307d40fc86d48d9f1b3c37182010da11d2610281ff040e1d22367c1f703f61b3a4c7c1fd03ea1ba2092c2b10af2)) (q (ReplayFast.packedGroup 6 0x252c285895a82c705dc22b414b8042149c292899b0456139208fc17311e502f60f0875680bb0c0402e80bd139e047c0a5830f0612242a0a5c879060621d208fc05d060202f44e78877050a242205ec301017a189c09f40bd823e02f4010803f01c628d208fc0bd00420f1c1e5811f14920e4405e8301004210d423a845b08ba117c02e8293052e0f2c118825f0746052c49288bf11ed052e0a58879061621ea0a5c30f062624a209fc021023e2aa41e683c70699047e01083cd078e153c14c828d15e502f605e805d05b102f602e80a195360c8443c4069863a243a02ec06900ba016c149811e80d30c040108035010501164958023862e24da010c045004600840c9806910ee24741938918808b008c022891880e3246c481851711f501160118021031e064c47b891d008a24244e384650a262492022c02100e210fc01180a1123e064c48e8045018e059c2948525017a0cf41a0849d039a225205ec421004e293c54c40a18042064c0118071087e01a429483cd0a4e0f1c24080a1069a0cc4484833f0d622aac25c40a1808a008401180c7032624740c788f702ce271c2228a8080e7009c549407180e2008c010818f02c501c6011802103262472022c02300d221da011c069004601cc43a88790042064c034802310fa1084038844b02ce16142b985e70bca21ac5398a9712be011421d887e808b112c294852512c6257c000887f157a07340224073804214a41e6852705a61104555835a80e300840c9806900460bec43e40238042064c01181a90042064c011818f11fa01c44e384651292145449b40718042064c011804d121e009c038816700e501c6026855d152e01c4587894880e3013403b839915b9011619e849c8047008401189c708ca011428e893e808b008401189c708ca063c30a890480470c54225804d0042063c0b38045004623d4481814b027e04e44e180270bce17a45398265157a01c419e80c1017a2244050889e8047008c18a804d0ac5052e293852510cd008e0228913062a112c0268167155e170c2cc85650bd201cc37585ad0046224c48888ab046a052a0cec52708ca096c28440458042063c022851911e901160b383150896013402240778a4e17b2010c02111ca01a4010887100ee06740b388e700ea23bc20f83150b0a031c30342fb8c0221e2010c0690042067417d88830a2e21ea17dc07500ed00860ce802106960c5402582fa869700842c585e5033a113403b81670a4e14942a8834b083e248a2dcc9230a1624921a5c919064e11a219cc50b126500860ce8021064e0c8618a8918804301dc29385250aa2059c025819d00420ce42f48265064200842f28ad712110ce60ef816715a101d629385250aa10086025819d089a01dc0b38561004224bc0638075046208bc4aa88b3083e008c0a8c4690b721d2203ac04b0ac211340a882430672255c49080750aba2a5c2f88399081d0ce602585610a4e149428585d2804306744e38167009601dc293852508c21a6c4c48021067217d4518850b06961a740a5886711391a76293852510ce253a1a5c4410a5214941188139129e22741a5849c8beb067403b804b0bea1a6a19cc33912651a6e4e384610a4e1494492850b0aa2248a2e9c86712a915461188866833b01dc0ce85250a92252a202c3cd06b90bfe487831b12550b6643e891d03530c3c495407780d201dc0d442478a4e13fc28083990486086a03bc46d00ed03e627b895c80ef049c21a8077121a1a7403485290a4e271c20c82471212009c07c82858636246207cc1670a4e03e4472892508ae163c1328404848f091c0138309050a0b6414b829304be11cc27c869a85b323c422c85d312ba07842598956850b149c07cc4ff01f2140210dc21b0be1091e0b3852711c61164123891509fe14041cc8243117a27645758a36848f238c22c816708ae163c2cc804d09ee0bf4187890a80ef2314486806910fa21dc03b89c7050a21d203bc87108b201640b3829905260a5c22e845b04be22140f6888100ee091c0f0858f0fb2166417f428585b221dc4388285110a22f422c805902ce149c27f85510a010a1643b887102ce091c1428877060621e248dc51d0a3224f2486c90d11ea271c462846d11f9243603481a900d221cc47b830911c2059c4868a7b120124362598906918b01a423381a891870d1454c432186422b5234ec069035211b434e48bf85320a4c0f688e51242091c0f087d989ee1f6245dc9170612221a34ec127052e0a4c12e8069035210d434285290a4e271c20c81a907960eac14b829304ba11cc45f88c30d3a2214492830912291a7634e8247049622ea461c87111ca0c24471469d89ee1a7245fc3cb07560a5c149825d0d361adc27d890511e2091446248bd917a21ec48d8309121922f645e88750626242245ec305063e21da342c5270d0901a60c8819b020601a414b829304ba0e261e58ab682c722f447b406982c601a40cd8388917b146449143898712260c48d48b9920e144c4ae43898622259a18ec31d060e0c44486431d92360c7448441638206067c0c888eb033623f44608167123a11640848937156222ba034c19f0322066c034816702c6162c47e88eb0712040c4604389872e2472034c163152e162c0cd819102ce0a4c14b810304ba22e4226806900aa23ec1c488f680d3149c1e588bb00d2) (ReplayFast.packedGroup 6 0x1740108909001a24741988035123e2aa444a834103161dca01ac0031212003448e842100b600b40338331059e04fc02e8021079a149419f807310a61ab43b985af031a05e447b88e500ea0924491892108ee111c266400d805a000c484802700b6017401a891f084a0cfc54c85b30bde00340dc82df00a62482006c0031212016c01a891f067e00b4013805d084a2a642d7858b086a0b3c01085290a4e049c00682630022106422e845f01522494472892302c608c447b402d800600b437180538966249a01ac003096a249a016c00310ee016c0018909123a00b448f8035027e01740108053112a018447284ad1576228a030c6e30042051a029c4210b3a11f405d89210c1a228a016c0031212016c09f805d00422aa40298895037200b41a089c10b6629cc2b385e7010e228c05d860d124218140c4806111ed02ee47289e102ea15ca054c44508b6117422f8921124a239423b84bf02461532030c575151216e202dc0031231014e294852515f900fe49885171251000e0018053125600fc02d8931031606240ba887911f2239c2ba833880b7062c0c48879151223e2029c6e3000612cc49a4003828600fc02e80210dc6014c25784b300b60cfc00188a70c1a047c479888702e2043c483405b880a1834476817302e221fc08788fe80a7050c0108053067e0d0402d89431552226202dc6e30286014c1a0814a80a71b8c010806100a62aa444c80bb00b62222029c6e3028600fc02e802102ee250c00188a50c1a23ac0b9887d065a08b2001c42500a602fc1b483610b8e171400180ed14e62a5c2b4895f0152100c0fa848682ef1b8c030814b879a0d7402dc03f004218340a5803b02ee062c02d887082ef05d401f405b80b62a9a0a5c175111d02ee1e68aa080c301840a180bb0dc6017401080c5150e149c4a188a5084a0a1430685af11d62a5c2f8839909ee26ec4a440618dc612c421d86e3007e00840a388f302e623cc01f817510fa00fc02e802102ea05c447e8a89031e251c0bb88af00c2252205dc05301762a720a3c3cd0491050e371840500421834471803f02e605c443a810f11e900fe09f805d0042051c0a188ab1336052c487844b03be00fc44984690bca2a5c0d48ad3114106a60298962807f02340a58021028e050c455803f00ba06a40dc81c10c2624420d4c299051a245c19686e30e9e12c40ea4143828e050c48889c50dc5050e06a8147027e017401085290a4e149409384810296243c225841d08d21794115865d0ef21dcc242874f0972050c0f18aab122a08bc471414380ba00841e38525079610fc0a183950352244a124c60d06b908be54b858b13b213ec2f8422b865a052e0a38917029312cc3714147827e017401085290a4e049c0a58147086a0b440a384350292035402e8021024e08bc11585270a4a1392117c0d50a52149c1e383cb072a24c419083810cc20b0a0a3c14b029200bc06a813f00ba00841e383cb028e10fc1ca822f089609245a6893084932a4c5368a7e845f24ac4a3833f07021dea0a3c14b084a0524017805d0a4e14940a3844b08d2276c2f38379070229cc549822e828f052c2128149005e04fc02e80210a4e049c495833f0ee6197c54c83310b6600d42f7814703720b7c58c89448297052402e85270a4a052c496843b049224ac22589db06f20e04117c4e51261052e0a5814901aa08ac02e8021045e119c196877506fa0e0449e422f82920354115813f00ba008411782fb07021dd4330832d04a600842948527024e2aa421d82c3113108be01083410ef60e044a786e3095e251a0a4c021078e0f2c0a4899b071a08ba17dc021129e2aa444e42d1867e1dcc32f82c388d61062117c0210292266c09f805d0a4a08bc49882c305a2225c1a5833105f50d2e010899b12621494124892d068a1e04269877a85a300844cd8931085204fc02e85290532149c1498525024e2aa449682d1086a0c841a586670832117c22d88e703da24bc0f0875c869714a4293846b0832134c33043218a4a0bee3ba84d30ef10b46168852512560cc422587750cb21de43b98469099e120c2be42c3845e05240868021133624c447c851b12510a1601688c2849312d449a422f804205244cd8249067e08bc12984af0dc5094e21a805d004214a42938127129e094c20c845f08b623b453d894c84a719841bd8938845f0d0419f8021133608bc1298891113a146444c42538042266c55488ff1346250a117c02113360174292818f045e10ec4a7832d035109260a4813f00421dec010813f0a4a1e041ee865f00ba1dcc294852705260a5c1e58127065a10d451e841908be117412f83a30ed2134c3be82c30771052609f8021115a092411581490ef60084292878100ea17fa124c021067e0d044588aa91115052609f88ad0492149c29284e5115a017401085290a4e0a342928297024e22d411d81a90292004401a803b083221b4198888b0186116c459424980420a341e38525052e0f2c21d843f06be22c445a8395067e1dec3c084d90ec508d608488ae83c72a5c29485270cba106423289d711c5052e21f814a80c3018448741cd8a4e1194129850080c301842d78a97039a11944eb88ea839b149c27f85010732094c2f888ea83531de43ba84d90ec1064e47e84f105260a5c1e588c1075609841cf82490ed5063e01f81e282ef)))) (q (q (q (ReplayFast.packedGroup 6 0x22dc11b821f1021078e00881290a52149c18883051296245c22f8433083105ae4a0800311be241c08188c7124e05ac0f0c30b1269077e149829709e2097c3b341d58006237c0ea817b120d075600188df02fa043444341a99082205c04f8860833f0a7c2e5419b876a25a20cccb0502f3175452183ef02f1063e52181e883130a8c3ad4049859203d413d804882f313dc2e7401180222cd20bac3d9160a2a340a84171873e25720a8c2a3027d02a61f780a880bb000c5284029853205e2008c011093e05441ec8719093e00a40a8805d07b21a8c1f782f907f20a040ba405d8c7a017431a4151893e0544014863d095618ac16283d5055e0b5c37f817082a300a41b284ab0d0607fc351405d87aa1c62014c05d0312127c1ec802902a10636210803102fe15c20c4c2d505a601740c4834d094a0f44014849f0d9212ac34482c507760aba0c4c4af00ba00a41698189065a1aea0c4c3670c9505e600181d082eb2c942eb41518e321aaa089c00305320a340e84083951a0b3202ac9ab04b9006e1648b1c80330adc2498538802b0adc1a340118036005400880190d4e0a8c0a8864700aa1b040ba8ae480ab054435382a30106015416a82d306aa023408981758af2169453c405d87d601720b9c9b90ada0e0a0a5c55f0a45027e15f829f14ca29e202ac0550296027c366414b81aa052c36380d702a1052e16982d707d20e3a0a3ca55022d04d653883c082470afc4b440a986ca0fe202ec2d505a6261202ac055077e015402e83b70d95017616b805d0749020e01486cc80ab020c169813502ce01540a381990296278c2fc8147096612d409180a9140d052e02a8303029628941698173028d052e02a8083026a0b4c0a381990606279c0d08175033e052c0b386d30b02162c1cb8103136105d64f5830313dd02a623b845101510176081808280ab0b4c4fc8083026a01544f2819902ea285202ac08300aa043c4f6405582f204d404182691392053416989f902ce069402e8189040a287457084b30206160450c89af0b16114c02a4189820604244d7899f048a152c10f859b04ed017616989f9085a00c450e84b3096a286450b81e1037e082402e4179826a020c0cf8a15089a066c4f68167082210540818109135e267c22783990a2613fc50d41358602102c208813502f211d450a4179826a0b4c4fc81758632283a0b9c4b50bf1052e16985fd000904d61698135028f051c4ff83071445051e1868303140904d61808411081611d2091ca2706062822082c58d06260ca418f89fa81770c1418889748107020c16980bb12e625e4181897c81770b4c05d830f063627e205dc2d313fe0c2450740a980b2078425040298052027c1df8178810702ec16981468053041404f80290606052c18d82d305ae25e404183670c7a040c1d2861d0c85020e0828029029605cc0ba4029820a020c0bc816705a60f042eb85790c1606241d08af90bc21654014808d085212041a880a90b6e155409a800509aa1a3c09c81c10ced041616989ff05a627e4041809f061a0c3c0b382d30bf225cc502819913c6016422c84b3096a282450381e10bf61582041c09f060200540088083013e048c0824147828625bc185897082870c5c1828976820b0c04208840b05a6050c4b88977060e04120a1c3010822102c0a18303063211d44bd41438602104420582d312de0c3423a89748247027c180841108160b4c0a181230bae02ec1e0831b061e0c9c23a89fa81770c7c05d4123813e0b4c2bc860b02462be42ca808d09020d4432f806b0c79050e04f866500d6191a091c09f0602104420582d3028a06244fb8315020b11d40f940ed820a287a056c27b0f05027e0bc8123013e0f940a38143031a0f041fc80ed07da02b416b86ff0d8906360a3814305a617720a3c123028e175c0c4c5790c162be41a28594828f027c1f286548287027c0c4812305a6175c0a381430d79048e59a809f05a6280c09184b30659062616b81eb0dfe1afa0bcc3e50a56102c20a82d30c8e05440098b2314d6139c363860f07260ff43b641778bae2c120bac6c7015a1b0a09fc2bf0599027e169813f0a56102c00d80150022105400c81730d8e02b4360814b0c8e054404f809300261354273898a82e72c8c0a8c64700261a5209fc2d307de04fc2eb85790c16050c0a28af90bc21654046848106a2134c35e413f827e0f941fb83bb02a202b40b8c3b50d7e0d943214151876a1b120a2c2b10af2182c2828af8828715e43058b270741048e35c863902860d940a886b10c2e048c598849f095619fc1f782c50a8d050e35c83e5028a0f041fc814307da1acc35b816381ee0e2a0a2c2b105a6175c2bc860b0742178406a84cb072605120a8c2b105a615e43058af90b2a0234282848106a21ac20a5c341067e13420a3c5790c160e841c085e0828b0344359414386f2051409fc0f71421048e16a82d314020d3c240811f811a1342076c37b06fa2d5a056c2d505a60b5c1f3838d094a0d3c2658481011a02b205dc2d3064a0c4c4fb40a987020b8a043c4270b0501d60268025154501ce211817f0b09018601882e080bb06fc0bd8a9480b7004c36f4053873a231a01ac9070a3a252a016c9390a3a23fa010c2b114ae1652001c6e3000611041698527024e2c62006c179089a031c0a84003805a019c02d813f0006) (ReplayFast.packedGroup 6 0x13432d801f000e243c56688af004e25240808192804f004400188d5004a14a42938465083210dc0438942803f000c46a88fd02f60a6414988eb03be25241238461017a2512003c0030a4e0a342928297148a10f411b84e6800b226406589428003043c003802300a600d400180270052000400288d511ae21bc46780c7031601340e1801f05e50006001802f014205fc3a781a70062179c2f28589152e1684000802512c621da018c17f0062246422580ce806305fc03980cf09ea0734492402f9256250c43e891d018e109c0be830f00e900a625886e2804f000c01380cb096200a400288d510de233c44688d90316030a014c1bd1132225c4358895018e06b2013c003005200bc063802711ae250c0d6891e804f00bc0638027007a000c0df88d5119e062c02682f2805f000c43781bf10fd00a602e892c804f000c013805911ad009e0df81bd1135008e0018299051a073c0658028800f014c001802711aa24ac487842d000e06e4011887d0636031c0be80751239008e14c828d0006073c0dc88d5085a00c401788eb02d22a542c385b5021a24dc45783170199001e0298027121e24ac0118053004e001c01a8051000623540be887d02d223ac08688af00be04a4487829905260f1c1e58937071e0df43db81bd03ea22643f584b1007e07c2028c053004e243c00188d5085a00c400385290a4e0f1c29283cb126e014424e833d085616dc2aa81370432139c4a3838d06f60864293852509da216426a894680a3014c49b800311aa10b401883c70a4a0f2c21b8a0d128e2b8c2db855512a204da013c007006a000c2948525004e00144858031085a05fc258892f088e014418e8605031a179c19e8a730b1212740308137086e0de44a8893080a3000c002817f121600c40dc85a10b12179c18e8604804f043c013403f802200cc14b83cb01120a2a013c035000e00fc18c802700a212c44404051800621bc0bf8031084214a429284470c0a06342f3833d14e616240308ae1026e06e424e843709ae220a013c035000e00fc18c8003079a0f1c1e58027018e062c02884b111b228ec3184051806a031c0d6818b063212c45638920807f000c466810f10ea031c0d68908805f00cc0a7400780a6000c14c83cd051a0f1c29281d1069a001c48588cd121e24440908427037e05fc03487bd0f6a19cc3a784830686224c01781a710ea073401289150b4211242798096805f065456588e300a22282003c3c7079a0d340298003000e00bc22180f901b200fc00880d9000614a4293833f063201dc35784b911b61064230850b11b903660018299051a074406c40f980220f1c1e6834d00060a6414681d10a52149c222841901f2235449581bf067e19d207cc129089a0c74473833f0d5d00be0298007078e0f341a6800305320a340e880f9005e1124226831d020e0cfc3da81bf11ba073446441079266073447340f980060a6414681d100a6036646a892b037e0cfc01187b4805f0f1c1e6834d00060a6414681d1063a10940018077000a0cfc3da802f04061cc2017c0030a4a11a42b885e7005e29cc45482dd04660de42744077884a00c40df8132800f000c292892d11ae250c018842d02fe0c6403b80071386179c539858900c204dc1bc821909d1001e224844d000e073447640778022250c00185290a4e110c4a78077088a113420c812911d901de00188d7085a00c44e185e714e6162403084d7026d01660e0888c80a7052401ac00311be249c029894b00ee075445b80f9122e10b44a08305019a16bc54b803511e601642f88af7073203644ae4035806a249c029894b00ee25040ea88b70006237c07c8917085a0c1406685af152e041c443837d07960f1c1c789d1030a15d4463817110a9041e00188df02da096447981cd12b903e6008892700a6252c03b8167006a10cc559895d08aa075445b800311be14a429383cb12820e8c1cd80f903021ad42df84190482117c479816d00b2221c08388c7049617da03bc07701f3249c0f0894081b3149c22e84fe80ef03641cc816b11e601dc07c416b80a6252c06c816b12b2116c1cc852709fe03e205ec1ed017905ae53d892681b3014c4a58927006a05bc0b5895908a206042e18591030a03644794185879606120c0c5f105fa23cc02b89d1118d05ae008816f00a6252c49380350006237c29485270a4a0f2c22d816b0cb61de4564841912b6106c2198917030216ec2f888f3030b27440e683aa830300c4539858900c2136409b416b800605ac46f416f80a6252c49380350006237c3bb816b832e068447988870be200942e185650e92031c49a40539282014c288895c80a700d400188df00a605bc0c288f30aea221a029c92712820c4401a81cd11e605ac207824304aa014c10d416b924e2504188844b073217c400188df0b3217a4067403582d6241c01a868512ba14544a04035806a25020b5c92700220604094816b120e000c46f85290532149c1468297033a252c22f8419086210cc21789bd12b622ec4a981d1044206fc3ce419d8302149c1498297079606742ed8260833b060412d88b88303090c483800311be05ac443818111e6249c4ec858f04ca140c4a0416b82d623cc29383cb033a176c1d1419d9282249c0f181eb120e067428a895c83d7249c4a089070006237c14682970796231c1d2839d0212)) (q (ReplayFast.packedGroup 6 0x1d1429e8491056a1c4408d8a430a8e127c25d413781da1cec2f9870303ee1caa063c5a30baa182416680c70a362cea099c1f70e0503a62bb85d50c122be42ca85e10e860234240837f01d21cf2097c3530e86032c39e412d8a2a0b32039c4cb00e504ae106826d02a904a6286852e824f290c083407980fa079c03c8006801b00341d441078a8e151424f84f1020d048609783370a4e0004597801f05ca2642061c3d7018629aa08fc6db06e200b208dc5a303c9016626b8058814f0b9405384cb163e0f14240811f151d04361d28b4706b20dcc1ba84b3065a00c4174802c820f27541ad410580261d1a080c75910c903e603d8a71017503861f080a8814f0f9c5ab85e101aa183c23f8a9e81130afc152850f07ae0b3428a851b014e07a203dc3d50151014603d8812801f003c028400d801e0032025c00f009501160078044807f003c1e7403d801e00fa01ac00f007900c60078034805f003c018402d801e00ba014c00f0059009e0078028804b003c0134023801e009200fc00f0045005e007801e8017003c0054007800e003e00b80e1001e19bc1018632802f003c1008016801f0224070800e81130224070c1b9002d022604486208167127c2e440a1842a186204bc36f0db5023e0e481c504ad014e001805281070fac24b405d81be089a021c4390085012e01a804a809f0d9c1df819e8043020c1fb4017809e03840958127002e076c0e98a41056e023402e808f00421aa2047c05d011a023c0ff82bd0c920f941388064811f1a1c010c3e515f215fc3088a6a802f013c070809700420a1c15c84810926125404786870d020a941f085310c22156c166826904e2005c33e408f83fe192431d82a507c214c4308855b059a09a413880170c5901562928b3280431204249849500421a040ff863a8043104c2068129082e04b409380a10022017405981ff057a07ec32480210c42023c13480550c5d02ce343862901261342050c001057e02843438629054a0f8410385310c9e1844239855b0dfa2c1a050c1ff03f6192431082a507c211cc2988b070c2209a4594409781c2025c249808d09021344354409781c204ac09381cf01c2120424a86a10c66028435483e1053a187c298404f809e0382047c2a3012d013e0948127011e1254255804e811f049c095808f039e0a1c05940e1801e022431240d9856e084a050c0a1056e124c0ed40cd87be035c138805e81770aa457240a1817602263268207040619ba02ec68d0d2e0174066868b0576022202ec693025204b416480a101ea09f4133865309e2036402e818f0b45036609481270d220ed4087873280bb04a409682c901fe017412e40cf87be017a044c3e50546049c166809d004201942d281c1024a0222066c27104de1a2a00bc12d024e005a061ca6f0ad5027629982cc801f02ec319809d0996003c1348129024e09f4087862f034e119c23986370c8a0efc0a58188813b02ec322800f04fe030c05d800f04d20274085862507b218b431782bb041a062417b81550b5218ec31f859f080215ac1b6864081970eec02640c787ae0fda061c0bb0c6502fe1f785468177027405d866f0d321a9405ec9dd023615da05dc0bb040a19e205dc09d040a19b40c4811b0b45027613e800f825a2c1c33481030102003c04e8b09042102760818467025202ec31786250c6e0aec13782a10c8a0efc4ef89ad0496027205dc2050ce219b41378679077e0d9c4f7400f8cd2020434f800f0c6502ce094812b14ed003e337800f0d4a02441df836713190286094812d15f50276166855f0a41005e11b80e30f09003e00780170139025e135812512fd022633584d50cf5021e03e813b03450216271832280ff13e4390407b80261cda03bc1050512050c05d896e80eb07c44ca802c80e7083c13d823a80e30f8c049806480d30ef416d83db070901861dd8a3280bf0a8c0a3815080bb09a40a8405987be035c0b94053838e072c14d405180fe01ec003400d88c229d423d800c809f06bc57f8a68809b0f4c1fb401180222cda025c01103050116008896a807f00445a0403d80220cea01ac011163100c60088788805f004411e402d802202ca014c0110915009e0088af4804b004407040238022122200fc01113e500760088ab8801b0044545400b80221062003c011003900161eb83ef12d20fdc140846e8003001c00280010a4e0f2c2ed8986800f001400380a1000a000400180070a4a00d41468297130e01c40058a45046e17aa005c0030016147443d88d311d2108c012800d1251002e00188fb119621cc47088f5089a012c2e08077120212c40164007800200140818293052e09741c48986800b014c0008003051a0a5c0038005160e069402f801f004e08dc008800311aa0a6414682970796040c03e88c101a600740058899039e06f437280c51255002e0428937115e000c46a812101122294027800b121e008c0658943037e24ac05f86e4804f0424003401f800e000c46a802711f90016003800311aa23f40bd8005003e009c3b0401f803e001a002c0070006235447e801f000a009e10f8234803f000c14682970ba1001600188d511fa05ec0028045121d001e00188d511fa05ec146829710fa06ac0038239128e08843b082ff000b000c46a80230e9606fc0de8004800f000c46a887d035623f40bd891d05b2) (ReplayFast.packedGroup 6 0x1c5a035c493066e29340ec89650136026400785aa808700242a484930116011c084810f0206015c022806b02be1d5403a8043136204bc04989fe810b0fa40424093904a208c16d882080c30acc09c82790fe5011e0048163008e018402284f107b21b54091406b85662c82021c2ef087a010a030c0f70751011e0b1855305460024023805700d603a40304057958a00f402b406b8a920f6415f806b092a082c25e849f01261b5c04680b9018a074c4b08b3f06a2265c195822c812715dc52180be80d70a8c030c1ff07b201841b28ae514e21952030c75b0fad011e00485a30b4a16a452185790b3e14b41fd80d500ae011c074800901aa015c41582f480af0acc10782c901fe1864017827b0281011e2d2857907f603541ec86d7011a00241598047092a26fc1a880450c4e2c6c0eb80f7047e1304059404787b216a42cf80090caa1d34022c3af01ee04cc37f8359168e0ea40b08373023a02b4531403f85da026c1a84015856e0f0c1b9853b008e29d2004c1630012125419b801511a2128c25380f70dfe0ea41e183cb007e0b9c1a64015801203a41ec801500ae1b540bb4015801203a427485530a920054076804501cd005600a80a90a1e07fc3e9404586ce28ba00ac3bf07760342004c009056e124c022806101ee1bfc08683c30029018636a80f700c21ca4393870b0e4a0d8c09a89b880c31b541ec8b050bbe156c2eb8579024613c40c481750dae03ac134808d05921dfc13040458012011400a83c30dfd011602280f702190116030875500ea0f042ec856f0bae15e41ec8045017614dc06b883c808b01d43aa8803008a201456280ff0126045405280c901aa019c035811104fa1d7a030c55300c202ac1e085d70af2067c29681ff0f9d02ae1b28367101e02a6138817480c30f6436c83bf07de0fe42eb857903fe1fa405d87cc80130f6400480570b4a175c1f780ab01960fda004c54909d20024076806102010026054854901c20c041cc8a1d01ee1bfc00489b481c304b41b283f307760afc070885f044a041a096c3010732284c07b86ff136600261d48b4706e627f400440a98a9213a405480ed00ea28ba054c5530a921d3451583d90db20efc15181370fba02a409640e1902a038440d4101907a038442340e7906a200c591883a81a307fc3f540a987de0f642d4859f07f202a4080836705621f0442740578af2182c06880e70e8226e438a40098012015c56d413787de1f74114413384fe2c5a097c9e7048a27ba073caa501cd046e1dd87e0822711cc040833281db2b0c40684d3100d03ae0f2870881a31ca439782ab0e15032e1dd80890e5102ce1e183a6815720ac3a0409188ba0cca043c2bf058a0bc203dc02d06ea0e9203ac3671065019605583a4809f0a7c4c04047893213aa022c80712da1ffa014c029003221240ff87f90aa608143e24035866e130c01a4029803200a4023807500f6019424883eb036a081410389cd0ea211cc23680450f46013c3dc40658032019403dc02901d201d6023801900ea0f64048808700f6175c2bc86d6810f08143df4075808e00642a981ff0fe2018e2968a7100f5011e0148019008e20fc1f5849107de03a43d889cb14b62d0c1df82e5106d011e014852500320d941f7807b01f226dc2ea85d710121ec45218579056a045406a8047104e09ec1078237027200ae107827b0a0e061c07a82c900c62bea014c0b30032212c10287c703fe1fec0d782070f0e01d441781e704fa00ac0a98087005101d6059884b057e21a41f7801903fe1fec10287c707b20a8c06583f90bae177c2bc855b15ca0b34431826b00ea2072032c06501d502ce00c80b30aa6034410287c501c217cc3df40d18f6203b406840b380ca02cc075c79303fe1ec2059c0eb03fe1fe407087f1092a1fe41f782bf054a152425d80b3018d03ae42487e303fa0ac43b783ef01c220fc24a81130a9212ec25e803b08e2210c04b803081c3056c53880e080f311c403c848c81a317cc41f4091812602443df40758596125415981af05060d5c0db8113013600945ad807481970d942f9886280cb08144c7401980320fbc3a1401980321d0a01dc0d114de032a00cc0190e5603ac065873d07d20f641fb83f9057e00ec37882b7092603a439d812f06c61c4439a827103ca01942d1853f0686290c26d84df0b9e012c288846b13e2043c19940eb857e0a8c2ea85df1486156c02385cf059a079438f84f104d2006c38840e9892607641f5833712ca130c21e80d98062234201dc2bf00761cec0fb82f70e0609bc5a7871e807717cc09940198a92046c074874515de0adc249801901d61c0c0d782cb01b2297402a843f00762aec262802503e103ae0748745023600541f4873d15de1cec07583630e6a04dc38889b90af2175c06541378032124c0f784dd0062012c23584b681d703a43a2811b002a0fa439e849307b20fe42eb857913721c4439586d703f6023459f86dc81d3046c1ec872b01d20fe407585d70bbe1c0c2bc860b0ab60d241d085e102a20acc111871081d31cac074873b028a169404440eb857e0ac41ec871907f207ec0ee85d50bae1b7412885790c16049409c83a10bc2087438840e98e560afc08d82b101d2290c075854682371cac37883d9057e046c39d82f7143e15dc2bc8a430bae173c28a83f682371cac15f86f1026e))) (q (q (ReplayFast.packedGroup 6 0x12f42a481d913320cd403b8044801703d4068815904d20a5407e82c904c206cc03a81d3027604f400e8377001501d6068815904d202142498027098e011c2a4807500fa2582043c1d301ea03440ac8269052a03f4164826103620214011800104d2124c247802b1602011c2a488191326030432b408582720acc52980b915d901ce0008a21109901b600080c51089018e000875280c3000440584d71089017600084e901a5015e00087b316921cb2026c001016e202c1398770807f00043ca803e809307fc138802e807f000401f403b800220e401d8736808f000438982710e590116000883904e2204a01fc72d0de607dc382403b83fe1fb2008c0010e2600443a34035857e0f22019c0010209004e0008012803f00040ff8712803709b4077401185561cfa002c00116961cb2000c0110aa600d400d801f00220004023800501f2027c3ef401f808e0114002401b806a006c0088047000a007c01d80c30fed007e023800501d200ca00dc047000a00ec3804001892a006c00f803f0002274a023c2c500c2004201dc03b137100ce07c8032808b027c37d403b8af2018a01ac09d002100ce02c87ee80630b24047402f800a1f42015c291008d008607880c680230044018816300510046019802b002200840248365006a1e7a010c011005600844ee8365040a15dc521802f169e07e43ef402187b200ac0108a1f0af2175c2b5402180661c34393803b0e362d3c3764011802200ac0198021009a00d604f803480430f6402e879a80230fb44db83d9005600cc02b83f90bae177c2bc855b00420044022811880af26dc1ec870d0e1602544d480b2805700ac018404d813e1ba2024c6e90066027c3724045854e0afc0dd813e806b00cc3d680f90f3500c60188045009200d41f7804d0f5e1f844ee82c5024e15da01ac04900621c0401a86ee80930ebc022c031008a01243d783ef1686272a024c04500621ca2022c03100520114024804d840a07fc3c84049808a00c438081f70ddd01160188033008a08143d0803b169e1ea2022c03100661c3c01d8b4f0e3900c602483ef006226e42bb85791486175c23c804d008a00a408382c5023500c601883af000900c61f7803300521c2c018879a80930124066800480932d3c022803308f217542eb8a430af226e40368709040a1e62022c3af005100ee0368559009d00d60fb8728806708640508004805f01b4411402181521c9a00fc337165d004615683d9022d003602b83a4801301141974005805e00343e583ef0df600143ef836507aa00440048029076a0fd42ea85d7148615e4055853480230fbc37d80050fbe0d944db878c800b1bec1ec80110fce0ac41f7803b0fc2038c00f878d0566027427b83b5006a00140398086803f126c265801b0042274a008c6fb07b2149400f83ef0fc20eec4e589e90f1a1f540ec82c9041e09ec0248afb09c213742328010805f0214004802f001a20241628032810b00bc006870b005e00340fc879a80c7175c23c402f801a00bc16283d900c600d40144063858a03dc031896913d213c4024871680c70eec1c58728805f0b1401780618066027201ac3b5006900be162802f005200ce27b83d9033500be16280f301ee1b3c13f80330592061c017803d00fa2d12019c03306ca0184031838b017a1eba030c3ef06f2018404281130ea902161ec89e880c72094090882280c31e9c1dd89ca80670fbc1ec89b70c4613e43d34031875a272a015c01b11a1008605380e50003000408f401f856a018200dc4a7066e025c018801f05d61292006c00d00361bdc102802b0f15006e006802100660f64031801b0051018e1ec83ef057e021407b87010776048c04989e909e209a426486f880c3138c16040338042003406f870680430034019802080bb13dc12740338056081401980630f1d00860068021005702741da8179160500861ec820501121e5a006c1ff001a0f640fb86e5013a006e1da8198801b07fc06e801b0012003429280e9092600ac01483ed07b20ad415e82a303f60084134805d157e04e4368401b87b207dc367827f001a048c4f484f100361b9a006c00d076a00a2006c2b5010a03dc36a83a5168e04341e1800c806b13dc4b4402b80c200aa019c3eb056a14f452682c1011600d40198ac081bb07fc06e80df87b2022206ec2bd0dea02741f683b5012609a41ec809d057a03744b483b30e7204cc37040dd89e213ec00d872281b703c457840d3903227d2068c291052a09f412e40cb87d2136c04c40c7842a03742d840c5877a20e205fc4d701ae26e42cb8130816f09c405b40b982ae06c405c40a389ee028c33140b981b6037c003405986d60ec402c40b784ea1d92059c3e30dad02b626a8271013502ae1408ae48153287c3744089854a0afc1f7850f0112031c2d28a430c1604a40f440a1816e2ad2047c0ff008600ba00ac36d0029000e001808e812f149c04b409d801200a204dc2a30139026615b84930a7d024e1ec82a30041015e02b83a880eb0a54069801c80d71024203405786e61402023c2950366098427e800a808b040c1ac404381f60282004c163008e010c39483bb07b201d4004404387b2011c004805700860d9c022875516a1010e0218009008e01143aa8a2a80870ebc00486510012022c07980470a9201ac1ec80430e520eec03ac9e900ae) (ReplayFast.packedGroup 5 0x8c0158027001a017200dc01b0b45009e0048001016202d4011802b075e009c00a803e804f002400080b1016a008c015800d81aa02c405a8023002e000400680f701aa0afc02f807107be01ec04e8039066e0d5200bc001019e0282004c009002602cc0138ac5007a005a013c3af0186002407b807f004e00f40208110804f000407b81510b46290c2a1849f00c90026000800d005a061c548810f02120a3c14382b9002608ec059807f0996026c0a880270b4e2c2c2ab80a10a3e0ef4004800a805b03cc1d7802d00fa0092020c01304fe02f40fd805a806f0e2c050400d80820ebc07b8047009600dc02483a901220032025c0f70096013202ec077015204ac04a404d87160ea4006806b08c22344177404b80820ebc024c27d0049011e07b8046808303dc0208047874a0ea41b9807b030e298c032402b8a920172012c0c5016602f40fd802a802b02cc009807701fe03a41c5808b012a02ec06b857b0b9a01840348089074a043400a401784f6291a002c4f70069000e231803a8003000c00080c704de004c06040018006005c023800104d2001402440178026000c13a802b041e09a41648afb00de056405e81f700ce0acc09c83ff070e2bb4265801701aa2d5c01340038166000c009804c800702cc0018013018d000e1348003000b0b1c0a980f5165a292c0688217015e180c03c8024800702cc0098021000a03d416482c500ee09a405b800308da11c402540b7842e098427e808f00e6016406580948003000405b40518002014202dc00100b501fe000807e819300040d440c780022002062c00102c9030e0008b3c8183000439040bd80021c1205cc0010ff902ce000872c815700043ed40a9800220a2053c0011061029600088568143000439f409d8002217204bc001105902560008844812700043fa408f80022122046c0011099022e00088408113000441c408780021e92042c0010e2501de000880a80eb000440f406780021bca02ac0010f55014e00087c8807700043d9403180021dc2015c0010dbd009e0008746804300043f2401d8002216a008c00110a1002e0008736800f00043dd4003830e02c405a80a50aa60b241348b11000e085401080db15f613c4005808d1576000c07481ab0b7a019c0408109093e00c40148adf07e2150430b861b0c1615bc00880c90076178c00e821f044226944d08311134d00760008125103d002e1348187016a02c45888007042a2bec16480db08ca03d40058055003a064408481d306ee009a00ec2c90356014c2a484bc801709a404282c901ea0a540d880d104c203f40ac800b0046021c09d813d038e064451c802b1602)) (q (ReplayFast.packedGroup 4 0x20c26d80d880370afc05680508033004c006c02f003602cc1518001003200d427884f7005203fc264800d005d006e05982a3000200b413d800d81ea006404280b305460004006809f003600d2018c2a9054601da00fc031003e03a43e184ee803f00bc00f8009057e004c00080710191007e0178009005202a4045801f095215da018c02f006200cc03a40318062029a01bc08114c100c6046820d0576000410281ff00a602e416581af009e12ac2d181ed0b26053427c824c805f02cc00082a3005b02cc03f803500330fc400c402b80ee081404340278152081402a402380c6015a00cc0090031007e00980bb00ed006e01484f115b1005e0048028802b0afc1628020801f00bc0ff8076801b02cc050801701ae0212004c015001a0424011800900ee005400680b1000203dc1c5805d012a010c06b810f001e01b44ce4015802a00241d7801b003e00ba00dc01515220ae40c383af02c6006c055812b0125006e1518001059a006c2d28b2b012d006e151801b059900560c3800901ee0e2c02e400d801203dc0068111004601dc1c5805d012a09f44dc80310afe02fc308803b14b20054046402380120ebc07b8023005e07941c585a51656024a011c2bd0546002400080f7059a16942bc81ff010a26e401b400d816a02c400480010216) (q (ReplayFast.packedGroup 2 0x9401f81ff001200a402c80950002006400a807307d2026426580a30016001c30b80370af22b940644003803200440ae801f0aa6009c0158003057602b2008c5530045002e29a808e800b0fc40024007876e022400582050016004c02880070036007415b82bf008a079403885a5002215e416089b9014a) (ReplayFast.packedGroup 0 0xd000600640008031000e00840028016800f000c00c800f0062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17517 : (runProg 6 (evenMask 217) (s17517,get4 s17517 0) p17517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h63 h64 h76 h78 h79 h80 h99 h103 h104 h108 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s17517 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5593 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1212 24),(R Z7742 u104 104),(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R u49 Z2493 49),Z3861⟩,⟨⟨(R u76 Z187 76),Z6016,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u29 Z1468 29),Z2734,Z4386⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z6520,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z1818,(R (R Z3047 u124 124) u127 127),(R Z4819 u72 72)⟩,⟨⟨Z1003,(R (R Z6862 u64 64) u104 104),Z1003,Z1003⟩,Z2156,Z3488,Z5388⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5653 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1322,(R (R Z7796 u64 64) u99 99),Z1322,Z1322⟩,(R u49 Z2525 49),(R Z3986 u72 72)⟩,⟨⟨(R Z296 u72 72),Z6132,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u29 Z1502 29),(R (R Z2810 u39 39) u56 56),(R Z4518 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6588 u99 99),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1834,(R (R u60 Z3077 60) u64 64),(R (R Z4844 u72 72) u112 112)⟩,⟨⟨Z1035,(R Z7262 u99 99),Z1035,Z1035⟩,Z2212,Z3613,Z5436⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5720 u96 96) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1359,(R u113 Z2558 113),(R Z4026 u72 72)⟩,⟨⟨(R u24 Z365 24),Z6272,(R u24 Z365 24),(R u24 Z365 24)⟩,(R u29 Z1564 29),(R u113 Z2921 113),(R Z4602 u112 112)⟩,⟨⟨Z926,(R (R Z6652 u64 64) u108 108),Z926,Z926⟩,Z1937,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4887 u72 72)⟩,⟨⟨(R u24 Z1111 24),(R Z7522 u99 99),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u45 Z2297 45),Z3649,(R Z5476 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5802 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1409,(R u113 Z2612 113),Z4288⟩,⟨⟨(R u76 Z500 76),Z6408,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1736,Z2990,(R Z4797 u72 72)⟩,⟨⟨Z985,(R Z6730 u64 64),Z985,Z985⟩,(R (R (R u103 (R Z2028 u99 99) 103) u104 104) u111 111),Z3353,Z5342⟩,⟨⟨(R u24 Z1155 24),Z7582,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u45 Z2337 45),Z3765,(R Z5535 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5602 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z7750 u108 108),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,(R u113 Z2508 113),Z3873⟩,⟨⟨(R u65 Z221 65),Z6032,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1485 93),(R u120 Z2763 120),Z4416⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z6536 u99 99),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,Z1822,(R Z3051 u127 127),(R Z4826 u72 72)⟩,⟨⟨(R u24 Z1007 24),(R Z6951 u104 104),(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z2180,Z3496,(R Z5410 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5658 u96 96) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1335,(R (R Z7801 u104 104) u108 108),Z1335,Z1335⟩,(R u49 Z2530 49),(R Z3994 u72 72)⟩,⟨⟨(R Z323 u39 39),Z6180,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u29 (R u14 Z1506 14) 29),(R u120 Z2820 120),(R Z4546 u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6604 u104 104) u108 108),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1838,(R u109 (R u93 Z3151 93) 109),(R (R Z4852 u72 72) u96 96)⟩,⟨⟨(R Z1040 u88 88),Z7285,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R (R (R Z2240 u99 99) u108 108) u111 111),Z3618,Z5447⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5738 u96 96) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1370,(R u49 Z2577 49),(R Z4042 u72 72)⟩,⟨⟨(R Z375 u16 16),Z6352,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u93 (R u79 Z1591 79) 93),(R u113 Z2934 113),Z4668⟩,⟨⟨Z933,Z6668,Z933,Z933⟩,Z1968,(R (R (R (R Z3313 u96 96) u112 112) u124 124) u127 127),Z5313⟩,⟨⟨Z1138,(R (R Z7532 u99 99) u108 108),Z1138,Z1138⟩,(R u109 Z2322 109),Z3691,(R Z5501 u112 112)⟩⟩,⟨⟨⟨Z147,(R Z5855 u112 112),Z147,Z147⟩,Z1413,(R Z2651 u56 56),Z4314⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z6424 u108 108),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,Z1754,(R Z2995 u124 124),(R (R Z4802 u72 72) u96 96)⟩,⟨⟨(R u24 Z990 24),(R Z6811 u108 108),(R u24 Z990 24),(R u24 Z990 24)⟩,(R (R Z2053 u39 39) u56 56),Z3382,Z5354⟩,⟨⟨Z1193,Z7625,Z1193,Z1193⟩,(R u109 Z2361 109),Z3799,Z5542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5611,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1286 93),(R (R Z7770 u99 99) u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2513 113),Z3879⟩,⟨⟨(R u14 Z261 14),Z6060,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u93 Z1490 93),(R u120 Z2774 120),Z4446⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z6552,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,Z1826,(R u60 Z3060 60),(R Z4832 u72 72)⟩,⟨⟨Z1018,Z7029,Z1018,Z1018⟩,(R Z2185 u108 108),Z3506,Z5424⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5700 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1348,(R Z7825 u108 108),Z1348,Z1348⟩,(R u113 Z2550 113),(R Z4003 u72 72)⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z6216,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,(R u29 (R u14 Z1510 14) 29),(R u120 Z2868 120),Z4556⟩,⟨⟨Z894,(R Z6620 u104 104),Z894,Z894⟩,(R (R Z1867 u99 99) u104 104),(R (R Z3182 u61 61) u64 64),(R Z4859 u72 72)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7370 u104 104) u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u60 Z2245 60),Z3633,(R Z5458 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5756 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1394,(R u49 Z2587 49),Z4260⟩,⟨⟨(R u65 Z441 65),(R Z6372 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u49 (R u1 Z1675 1) 49),(R u60 Z2957 60),(R Z4785 u72 72)⟩,⟨⟨Z960,Z6684,Z960,Z960⟩,(R Z1973 u104 104),Z3323,Z5321⟩,⟨⟨(R Z1143 u88 88),(R Z7541 u104 104),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2329,Z3716,(R Z5516 u112 112)⟩⟩,⟨⟨⟨Z164,Z5980,Z164,Z164⟩,(R u60 Z1426 60),(R u120 Z2667 120),Z4330⟩,⟨⟨(R u76 Z541 76),Z6444,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1760,Z2999,(R Z4807 u72 72)⟩,⟨⟨(R u24 Z994 24),(R Z6840 u104 104),(R u24 Z994 24),(R u24 Z994 24)⟩,(R u109 Z2116 109),Z3417,(R (R Z5368 u96 96) u112 112)⟩,⟨⟨(R Z1198 u88 88),Z7718,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u63 (R u45 Z2394 45) 63),Z3816,Z5553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5633 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1307,(R (R Z7778 u99 99) u108 108),Z1307,Z1307⟩,(R u113 Z2521 113),Z3883⟩,⟨⟨Z283,Z6080,Z283,Z283⟩,(R u93 Z1497 93),Z2778,(R Z4470 u96 96)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z6572 u99 99) u104 104),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,Z1830,(R u60 Z3067 60),(R Z4839 u72 72)⟩,⟨⟨Z1025,Z7165,Z1025,Z1025⟩,Z2189,Z3572,Z5431⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5712 u96 96) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1355,Z7844,Z1355,Z1355⟩,(R u113 Z2554 113),(R Z4012 u72 72)⟩,⟨⟨(R u24 Z356 24),Z6244,(R u24 Z356 24),(R u24 Z356 24)⟩,Z1553,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z4572 u112 112)⟩,⟨⟨Z920,(R Z6636 u108 108),Z920,Z920⟩,(R u109 Z1905 109),Z3206,(R Z4866 u72 72)⟩,⟨⟨Z1095,(R Z7397 u64 64),Z1095,Z1095⟩,Z2253,Z3642,Z5467⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5772,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1404,(R u49 Z2591 49),Z4273⟩,⟨⟨(R Z483 u12 12),Z6388,(R Z483 u12 12),(R Z483 u12 12)⟩,Z1712,Z2965,(R Z4790 u72 72)⟩,⟨⟨Z971,(R Z6700 u64 64),Z971,Z971⟩,(R u103 Z2019 103),Z3337,Z5333⟩,⟨⟨(R Z1147 u88 88),(R (R Z7545 u64 64) u104 104),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u45 (R u14 Z2333 14) 45),Z3761,Z5526⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z6000 u104 104),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1441,(R u49 Z2688 49),(R Z4350 u112 112)⟩,⟨⟨(R u76 Z548 76),(R Z6504 u104 104),(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1787 u39 39),(R u63 (R u60 Z3006 60) 63),(R Z4814 u72 72)⟩,⟨⟨Z999,(R (R Z6849 u99 99) u108 108),Z999,Z999⟩,Z2136,Z3452,Z5380⟩,⟨⟨(R u24 Z1204 24),(R (R Z7734 u99 99) u108 108),(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R (R Z2459 u16 16) u64 64),Z3825,(R Z5572 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5598 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1213 24),(R (R Z7747 u64 64) u104 104),(R u24 Z1213 24),(R u24 Z1213 24)⟩,(R u49 Z2495 49),Z3864⟩,⟨⟨(R Z190 u72 72),Z6020,(R Z190 u72 72),(R Z190 u72 72)⟩,(R u29 Z1477 29),Z2742,Z4388⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z6524,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z1819,(R (R Z3048 u124 124) u127 127),(R Z4820 u72 72)⟩,⟨⟨Z1004,(R Z6863 u108 108),Z1004,Z1004⟩,Z2159,Z3489,(R Z5398 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5654 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1323,(R (R Z7797 u104 104) u108 108),Z1323,Z1323⟩,(R u49 Z2526 49),(R Z3988 u72 72)⟩,⟨⟨(R Z298 u78 78),(R Z6136 u99 99),(R Z298 u78 78),(R Z298 u78 78)⟩,(R u29 (R u14 Z1503 14) 29),(R u120 (R u103 Z2816 103) 120),(R Z4520 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6592 u99 99),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1835,(R (R u60 Z3078 60) u64 64),(R Z4847 u72 72)⟩,⟨⟨(R Z1036 u88 88),(R (R Z7265 u104 104) u108 108),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R (R (R Z2236 u99 99) u108 108) u111 111),Z3614,Z5437⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5732 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1360,Z2574,(R Z4028 u72 72)⟩,⟨⟨Z366,Z6280,Z366,Z366⟩,(R u63 (R u29 Z1566 29) 63),(R u113 Z2927 113),(R Z4604 u112 112)⟩,⟨⟨Z927,Z6656,Z927,Z927⟩,Z1940,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4889 u72 72) u112 112)⟩,⟨⟨Z1114,(R Z7523 u104 104),Z1114,Z1114⟩,(R u109 Z2314 109),Z3651,(R Z5489 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5805,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1410,(R u113 Z2614 113),(R Z4294 u112 112)⟩,⟨⟨(R u76 Z501 76),Z6412,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1737,Z2991,(R Z4799 u72 72)⟩,⟨⟨Z986,(R Z6798 u104 104),Z986,Z986⟩,Z2041,Z3357,Z5343⟩,⟨⟨(R u24 Z1158 24),(R Z7590 u108 108),(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u45 (R u14 Z2338 14) 45),Z3774,(R Z5536 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5603 u96 96) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1254,(R (R Z7753 u64 64) u108 108),Z1254,Z1254⟩,(R u113 Z2509 113),Z3874⟩,⟨⟨(R u65 Z232 65),Z6036,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1486 93),(R u120 Z2764 120),Z4422⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z6540 u104 104),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,Z1823,(R u60 Z3054 60),(R (R Z4827 u72 72) u96 96)⟩,⟨⟨(R u24 Z1008 24),Z6998,(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z2182,Z3498,Z5418⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5673,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1342,(R (R (R Z7802 u64 64) u104 104) u108 108),Z1342,Z1342⟩,(R u49 Z2531 49),(R Z3996 u72 72)⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z6196,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,(R u29 Z1507 29),(R u120 (R u103 Z2823 103) 120),(R Z4548 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6608 u104 104),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1860,Z3158,(R (R Z4853 u72 72) u96 96)⟩,⟨⟨(R Z1041 u88 88),(R Z7312 u104 104),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R (R Z2241 u99 99) u111 111),Z3619,(R Z5449 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5741 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1380,(R u49 Z2578 49),(R Z4044 u72 72)⟩,⟨⟨Z406,Z6360,Z406,Z406⟩,(R u93 (R u79 Z1593 79) 93),Z2946,(R Z4676 u112 112)⟩,⟨⟨Z934,(R Z6672 u64 64),Z934,Z934⟩,Z1969,Z3317,Z5314⟩,⟨⟨Z1139,(R Z7533 u99 99),Z1139,Z1139⟩,(R u109 Z2323 109),Z3707,(R Z5510 u96 96)⟩⟩,⟨⟨⟨Z160,Z5956,Z160,Z160⟩,Z1414,(R u120 Z2660 120),Z4318⟩,⟨⟨(R (R Z535 u12 12) u15 15),Z6428,(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,Z1755,(R Z2996 u124 124),(R Z4803 u72 72)⟩,⟨⟨Z991,Z6812,Z991,Z991⟩,(R u45 Z2084 45),Z3384,Z5357⟩,⟨⟨(R Z1195 u88 88),(R Z7690 u108 108),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2363 109),Z3800,Z5544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5612 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z7775 u64 64) u99 99) u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2514 113),Z3880⟩,⟨⟨(R u14 Z262 14),Z6064,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u93 Z1492 93),(R u120 Z2775 120),(R Z4450 u112 112)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z6560,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,Z1827,(R u60 Z3061 60),(R (R Z4833 u72 72) u112 112)⟩,⟨⟨Z1019,(R Z7035 u64 64),Z1019,Z1019⟩,(R Z2186 u108 108),Z3525,Z5425⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5708 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1349,(R (R Z7831 u64 64) u108 108),Z1349,Z1349⟩,(R u113 Z2551 113),(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u79 Z343 79),Z6220,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u93 Z1531 93),(R u120 Z2871 120),Z4564⟩,⟨⟨Z904,(R Z6624 u104 104),Z904,Z904⟩,(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z3183 u61 61),(R Z4861 u72 72)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7376 u64 64) u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2247,Z3635,(R (R Z5459 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5759,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1395,(R u49 Z2588 49),Z4262⟩,⟨⟨(R Z455 u77 77),(R Z6376 u108 108),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u113 (R u65 Z1695 65) 113),(R u60 Z2958 60),(R Z4787 u72 72)⟩,⟨⟨Z967,(R Z6688 u64 64),Z967,Z967⟩,(R Z1974 u104 104),Z3325,(R Z5322 u112 112)⟩,⟨⟨(R Z1144 u88 88),(R Z7542 u104 104),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u45 Z2330 45),Z3756,Z5519⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5988,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u60 Z1428 60),(R u120 Z2673 120),Z4331⟩,⟨⟨(R u76 Z542 76),(R Z6448 u64 64),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1761,(R u63 (R u60 Z3000 60) 63),(R (R Z4808 u72 72) u112 112)⟩,⟨⟨(R u24 Z995 24),(R Z6841 u108 108),(R u24 Z995 24),(R u24 Z995 24)⟩,(R u109 Z2121 109),Z3422,Z5373⟩,⟨⟨(R Z1199 u88 88),Z7725,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2440,Z3817,(R Z5554 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5636,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1310,(R (R Z7780 u99 99) u108 108),Z1310,Z1310⟩,Z2522,Z3884⟩,⟨⟨Z292,Z6084,Z292,Z292⟩,(R u93 (R Z1499 u77 77) 93),Z2780,Z4476⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z6576 u99 99) u108 108),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,Z1831,(R u60 Z3068 60),(R Z4840 u72 72)⟩,⟨⟨Z1029,(R Z7207 u104 104),Z1029,Z1029⟩,Z2197,Z3582,(R Z5432 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5715 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1356,Z7846,Z1356,Z1356⟩,(R u113 Z2555 113),(R Z4014 u72 72)⟩,⟨⟨Z357,Z6252,Z357,Z357⟩,(R u29 Z1554 29),(R u120 (R (R Z2890 u88 88) u104 104) 120),Z4584⟩,⟨⟨Z921,(R Z6640 u108 108),Z921,Z921⟩,(R u109 (R u103 Z1911 103) 109),Z3207,(R Z4870 u72 72)⟩,⟨⟨(R u24 Z1098 24),(R Z7493 u104 104),(R u24 Z1098 24),(R u24 Z1098 24)⟩,(R u60 Z2254 60),Z3644,(R Z5468 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5781 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1406,(R u113 Z2602 113),Z4274⟩,⟨⟨(R u76 Z488 76),Z6392,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1723,Z2978,(R Z4792 u72 72)⟩,⟨⟨Z980,(R Z6708 u64 64),Z980,Z980⟩,(R (R (R u103 (R Z2024 u99 99) 103) u104 104) u111 111),Z3339,(R Z5335 u112 112)⟩,⟨⟨Z1148,(R Z7546 u108 108),Z1148,Z1148⟩,(R u45 Z2334 45),Z3762,(R Z5527 u112 112)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z6004 u108 108),(R u76 Z176 76),(R u76 Z176 76)⟩,(R u76 Z1442 76),(R u113 Z2708 113),Z4362⟩,⟨⟨Z554,(R Z6508 u108 108),Z554,Z554⟩,(R Z1788 u39 39),(R u63 Z3018 63),(R (R Z4815 u72 72) u96 96)⟩,⟨⟨(R u24 Z1000 24),(R Z6850 u99 99),(R u24 Z1000 24),(R u24 Z1000 24)⟩,Z2150,Z3454,Z5383⟩,⟨⟨(R u24 Z1206 24),(R Z7735 u99 99),(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R (R Z2460 u16 16) u64 64),Z3830,Z5575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5599 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1215 24),(R Z7748 u108 108),(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u49 Z2505 49),Z3866⟩,⟨⟨Z194,Z6024,Z194,Z194⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),Z2754,(R Z4404 u112 112)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z6528,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,Z1820,(R Z3049 u124 124),(R (R Z4821 u72 72) u112 112)⟩,⟨⟨Z1005,Z6876,Z1005,Z1005⟩,Z2162,Z3493,(R Z5403 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5656 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1330,(R (R Z7798 u104 104) u108 108),Z1330,Z1330⟩,(R u49 Z2528 49),(R Z3990 u72 72)⟩,⟨⟨Z300,Z6148,Z300,Z300⟩,(R u29 Z1504 29),(R u120 Z2817 120),(R (R Z4534 u96 96) u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6596 u99 99),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1836,(R u109 (R u93 Z3141 93) 109),(R (R Z4849 u72 72) u96 96)⟩,⟨⟨(R Z1037 u88 88),(R Z7275 u108 108),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R (R (R Z2237 u99 99) u108 108) u111 111),Z3615,(R Z5438 u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5733 u96 96) u112 112),Z88,Z88⟩,Z1368,Z2575,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨(R u24 Z369 24),Z6288,(R u24 Z369 24),(R u24 Z369 24)⟩,(R u63 (R u29 Z1568 29) 63),(R u113 Z2928 113),Z4652⟩,⟨⟨Z931,Z6660,Z931,Z931⟩,Z1943,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4892 u72 72)⟩,⟨⟨Z1127,(R Z7524 u108 108),Z1127,Z1127⟩,(R u109 Z2315 109),Z3689,(R Z5494 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5809 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1411,(R u113 Z2616 113),(R Z4296 u112 112)⟩,⟨⟨Z505,(R Z6416 u99 99),Z505,Z505⟩,Z1749,(R Z2993 u124 124),(R Z4800 u72 72)⟩,⟨⟨Z988,(R Z6799 u108 108),Z988,Z988⟩,Z2045,Z3359,(R Z5347 u112 112)⟩,⟨⟨Z1161,(R (R Z7598 u99 99) u108 108),Z1161,Z1161⟩,(R u45 (R u14 Z2339 14) 45),Z3793,(R (R Z5537 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5606 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1255 29),Z7761,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2510 113),Z3875⟩,⟨⟨Z247,Z6048,Z247,Z247⟩,(R u93 Z1488 93),(R u120 Z2772 120),(R Z4426 u96 96)⟩,⟨⟨(R u76 Z605 76),(R Z6544 u108 108),(R u76 Z605 76),(R u76 Z605 76)⟩,Z1824,(R u60 Z3055 60),(R Z4829 u72 72)⟩,⟨⟨Z1009,(R (R Z7009 u104 104) u108 108),Z1009,Z1009⟩,(R Z2183 u108 108),Z3503,(R Z5420 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5688 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1344,(R Z7810 u104 104),Z1344,Z1344⟩,(R u49 Z2532 49),(R Z3998 u72 72)⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R Z6204 u104 104),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,(R u29 (R u14 Z1508 14) 29),(R u103 Z2829 103),Z4553⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6612 u104 104),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R Z3180 u61 61) u64 64),(R (R (R Z4854 u72 72) u96 96) u112 112)⟩,⟨⟨Z1065,(R Z7346 u108 108),Z1065,Z1065⟩,Z2243,Z3620,(R Z5455 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5745 u96 96) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1382,(R u49 Z2579 49),Z4254⟩,⟨⟨(R u1 Z408 1),Z6364,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1629 u16 16) u64 64),(R u60 Z2947 60),(R Z4704 u112 112)⟩,⟨⟨Z936,Z6676,Z936,Z936⟩,(R Z1971 u104 104),Z3318,(R Z5316 u96 96)⟩,⟨⟨Z1140,(R (R Z7539 u104 104) u108 108),Z1140,Z1140⟩,(R u109 Z2325 109),Z3710,Z5511⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5964,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u60 Z1417 60),(R u120 Z2661 120),Z4322⟩,⟨⟨(R Z536 u12 12),Z6432,(R Z536 u12 12),(R Z536 u12 12)⟩,Z1756,Z2997,(R Z4804 u72 72)⟩,⟨⟨Z992,Z6833,Z992,Z992⟩,(R u109 Z2110 109),Z3385,(R Z5358 u112 112)⟩,⟨⟨(R Z1196 u88 88),(R (R Z7698 u99 99) u108 108),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2383 45),Z3811,(R Z5546 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5618,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1292 93),(R (R Z7776 u99 99) u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2518 113),Z3881⟩,⟨⟨(R u14 Z267 14),(R Z6068 u99 99),(R u14 Z267 14),(R u14 Z267 14)⟩,(R u93 Z1493 93),(R u120 Z2776 120),(R Z4452 u112 112)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z6564,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,Z1828,(R u60 Z3062 60),(R Z4836 u72 72)⟩,⟨⟨Z1023,(R Z7087 u104 104),Z1023,Z1023⟩,Z2187,Z3546,(R Z5426 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5710 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1353,(R (R Z7832 u64 64) u108 108),Z1353,Z1353⟩,(R u113 Z2552 113),(R (R Z4008 u72 72) u96 96)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z6224,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,(R u93 Z1533 93),(R u120 Z2877 120),Z4566⟩,⟨⟨Z906,(R (R Z6628 u64 64) u104 104),Z906,Z906⟩,(R (R Z1870 u104 104) u108 108),Z3195,(R Z4862 u72 72)⟩,⟨⟨(R u93 Z1083 93),(R (R Z7382 u64 64) u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u60 Z2248 60),Z3639,Z5464⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5768,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1396,(R u49 Z2589 49),(R Z4270 u96 96)⟩,⟨⟨Z459,Z6380,Z459,Z459⟩,(R u113 (R u65 Z1704 65) 113),(R u60 Z2959 60),(R (R Z4788 u72 72) u96 96)⟩,⟨⟨Z969,Z6692,Z969,Z969⟩,Z1975,Z3328,(R Z5329 u96 96)⟩,⟨⟨(R Z1145 u88 88),(R Z7543 u104 104),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u45 Z2331 45),Z3758,(R Z5521 u96 96)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5992,(R Z166 u12 12),(R Z166 u12 12)⟩,(R u60 Z1431 60),(R Z2678 u124 124),Z4334⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z6496,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1762,(R u63 (R u60 Z3004 60) 63),(R Z4811 u72 72)⟩,⟨⟨(R u24 Z996 24),Z6842,(R u24 Z996 24),(R u24 Z996 24)⟩,(R u109 Z2122 109),Z3427,Z5375⟩,⟨⟨(R u24 Z1202 24),(R Z7731 u64 64),(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R Z2456 u64 64),Z3823,(R Z5567 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5641,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1317,(R (R (R Z7781 u64 64) u99 99) u108 108),Z1317,Z1317⟩,(R u49 Z2523 49),Z3885⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z6092,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,Z1500,Z2785,Z4492⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z6580 u99 99),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,Z1832,(R u60 Z3072 60),(R Z4842 u72 72)⟩,⟨⟨Z1030,(R Z7241 u108 108),Z1030,Z1030⟩,Z2198,Z3589,Z5433⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5718 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1357,(R Z7848 u64 64),Z1357,Z1357⟩,(R u113 Z2556 113),(R Z4016 u72 72)⟩,⟨⟨(R u24 Z359 24),(R Z6260 u99 99),(R u24 Z359 24),(R u24 Z359 24)⟩,(R u29 Z1555 29),(R u120 (R (R Z2892 u88 88) u104 104) 120),Z4596⟩,⟨⟨Z922,(R Z6644 u108 108),Z922,Z922⟩,Z1924,Z3208,(R Z4883 u72 72)⟩,⟨⟨(R u24 Z1107 24),(R Z7494 u108 108),(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u60 Z2256 60),Z3645,Z5471⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5797 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1407,(R u113 Z2603 113),Z4276⟩,⟨⟨(R u76 Z489 76),Z6396,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1733,Z2979,(R Z4793 u72 72)⟩,⟨⟨Z983,(R Z6712 u64 64),Z983,Z983⟩,(R (R (R u103 (R Z2025 u99 99) 103) u104 104) u111 111),Z3351,Z5338⟩,⟨⟨(R u24 Z1152 24),Z7559,(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R u45 Z2335 45),Z3763,(R Z5532 u96 96)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z6008,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u76 Z1447 76),(R u113 Z2720 113),Z4370⟩,⟨⟨(R u79 Z555 79),Z6512,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1789,Z3041,(R Z4816 u72 72)⟩,⟨⟨(R u24 Z1001 24),(R (R Z6856 u104 104) u108 108),(R u24 Z1001 24),(R u24 Z1001 24)⟩,Z2151,Z3456,Z5384⟩,⟨⟨(R u24 Z1207 24),(R (R Z7740 u64 64) u99 99),(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R (R Z2461 u16 16) u64 64),Z3854,(R Z5579 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5601 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1218 24),(R Z7749 u108 108),(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R u113 Z2506 113),Z3868⟩,⟨⟨(R u1 Z195 1),(R Z6028 u64 64),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1484 93),(R Z2757 u56 56),Z4414⟩,⟨⟨(R u76 Z599 76),(R Z6532 u64 64),(R u76 Z599 76),(R u76 Z599 76)⟩,Z1821,(R (R Z3050 u124 124) u127 127),(R Z4824 u72 72)⟩,⟨⟨(R u24 Z1006 24),(R Z6882 u64 64),(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z2171,Z3495,Z5406⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5657 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1333,(R (R Z7799 u104 104) u108 108),Z1333,Z1333⟩,(R u49 Z2529 49),(R Z3991 u72 72)⟩,⟨⟨(R Z321 u15 15),(R Z6168 u64 64),(R Z321 u15 15),(R Z321 u15 15)⟩,(R u29 Z1505 29),(R u120 (R u103 Z2819 103) 120),(R (R Z4536 u96 96) u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6600 u64 64) u99 99),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1837,(R u109 (R u93 Z3150 93) 109),(R (R Z4850 u72 72) u96 96)⟩,⟨⟨(R Z1038 u88 88),Z7280,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R (R Z2238 u108 108) u111 111),Z3616,(R Z5443 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5736 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1369,(R u49 Z2576 49),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R u24 Z372 24),(R Z6292 u64 64),(R u24 Z372 24),(R u24 Z372 24)⟩,(R u93 Z1590 93),(R u113 Z2933 113),(R Z4656 u112 112)⟩,⟨⟨Z932,Z6664,Z932,Z932⟩,Z1957,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4896 u72 72) u112 112)⟩,⟨⟨Z1128,(R (R Z7531 u99 99) u104 104),Z1128,Z1128⟩,(R u109 Z2316 109),Z3690,Z5497⟩⟩,⟨⟨⟨Z141,(R Z5845 u112 112),Z141,Z141⟩,Z1412,Z2628,Z4308⟩,⟨⟨Z512,(R Z6420 u104 104),Z512,Z512⟩,Z1750,(R Z2994 u124 124),(R Z4801 u72 72)⟩,⟨⟨Z989,Z6807,Z989,Z989⟩,Z2048,Z3375,Z5353⟩,⟨⟨Z1190,(R (R Z7605 u104 104) u108 108),Z1190,Z1190⟩,(R u109 Z2360 109),Z3794,(R Z5540 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5608,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z7769 u99 99) u104 104) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2512 113),Z3878⟩,⟨⟨(R u14 Z249 14),Z6052,(R u14 Z249 14),(R u14 Z249 14)⟩,(R u93 Z1489 93),(R u120 Z2773 120),Z4436⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z6548,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,Z1825,(R u60 Z3056 60),(R Z4831 u72 72)⟩,⟨⟨Z1017,(R (R Z7015 u64 64) u104 104),Z1017,Z1017⟩,(R Z2184 u108 108),Z3505,Z5422⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5696,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1347,(R (R Z7816 u64 64) u104 104),Z1347,Z1347⟩,(R u113 Z2549 113),(R Z4002 u72 72)⟩,⟨⟨(R u79 Z340 79),Z6212,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u29 Z1509 29),(R u120 Z2867 120),Z4554⟩,⟨⟨Z883,(R Z6616 u104 104),Z883,Z883⟩,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R Z3181 u61 61) u64 64),(R (R Z4857 u72 72) u96 96)⟩,⟨⟨(R u93 Z1070 93),(R (R Z7363 u99 99) u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2244,Z3632,(R Z5457 u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5754,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1391,(R u49 Z2586 49),Z4258⟩,⟨⟨(R u65 Z434 65),(R Z6368 u99 99),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u49 (R u1 Z1669 1) 49),Z2952,(R Z4784 u72 72)⟩,⟨⟨Z959,Z6680,Z959,Z959⟩,(R Z1972 u104 104),Z3319,Z5317⟩,⟨⟨(R Z1142 u88 88),(R Z7540 u104 104),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3715,Z5512⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5976,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u60 Z1420 60),(R u120 Z2666 120),(R Z4326 u96 96)⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z6440,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,Z1759,(R Z2998 u124 124),(R Z4806 u72 72)⟩,⟨⟨Z993,(R Z6839 u99 99),Z993,Z993⟩,(R u109 Z2115 109),Z3395,(R Z5367 u96 96)⟩,⟨⟨(R Z1197 u88 88),(R (R Z7705 u104 104) u108 108),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u63 (R u45 Z2385 45) 63),Z3813,Z5552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5620 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1293 93),(R (R Z7777 u99 99) u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2519 113),Z3882⟩,⟨⟨Z270,(R Z6072 u104 104),Z270,Z270⟩,(R u93 Z1495 93),Z2777,Z4462⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z6568 u64 64),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,Z1829,(R u60 Z3066 60),(R (R Z4838 u72 72) u96 96)⟩,⟨⟨Z1024,(R (R Z7151 u64 64) u104 104),Z1024,Z1024⟩,(R Z2188 u108 108),Z3566,Z5429⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5711 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1354,Z7835,Z1354,Z1354⟩,(R u113 Z2553 113),(R Z4010 u72 72)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z6232 u64 64),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,(R u93 Z1535 93),(R u120 (R Z2887 u104 104) 120),Z4568⟩,⟨⟨Z907,(R Z6632 u108 108),Z907,Z907⟩,(R u109 (R u103 Z1899 103) 109),Z3196,(R (R Z4863 u72 72) u112 112)⟩,⟨⟨Z1091,Z7390,Z1091,Z1091⟩,(R u60 Z2250 60),Z3641,Z5466⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5769 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1401,(R u49 Z2590 49),(R Z4272 u96 96)⟩,⟨⟨(R u14 Z478 14),Z6384,(R u14 Z478 14),(R u14 Z478 14)⟩,(R u113 (R u65 Z1705 65) 113),(R u60 Z2962 60),(R Z4789 u72 72)⟩,⟨⟨Z970,Z6696,Z970,Z970⟩,(R Z1976 u104 104),Z3333,Z5330⟩,⟨⟨Z1146,(R Z7544 u104 104),Z1146,Z1146⟩,(R u45 Z2332 45),Z3759,Z5523⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z5996 u99 99),(R Z167 u12 12),(R Z167 u12 12)⟩,(R Z1434 u12 12),(R u49 Z2682 49),Z4336⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z6500 u99 99),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1763,(R u63 (R u60 Z3005 60) 63),(R Z4813 u72 72)⟩,⟨⟨Z997,(R (R Z6848 u99 99) u104 104),Z997,Z997⟩,(R u109 Z2128 109),Z3451,Z5376⟩,⟨⟨(R u24 Z1203 24),(R (R Z7733 u99 99) u104 104),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R (R Z2458 u16 16) u64 64),Z3824,Z5570⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5645 u112 112),Z35,Z35⟩,⟨Z1321,(R Z7789 u99 99),Z1321,Z1321⟩,(R u49 Z2524 49),Z3886⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z6128,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,(R u29 Z1501 29),Z2787,(R Z4514 u96 96)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z6584 u99 99),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,Z1833,(R (R u60 Z3075 60) u64 64),(R Z4843 u72 72)⟩,⟨⟨Z1031,(R (R Z7258 u99 99) u108 108),Z1031,Z1031⟩,Z2209,Z3591,Z5434⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5719 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1358,(R u113 Z2557 113),(R Z4022 u72 72)⟩,⟨⟨(R u24 Z363 24),(R Z6268 u108 108),(R u24 Z363 24),(R u24 Z363 24)⟩,(R u63 (R u29 Z1557 29) 63),(R u49 Z2895 49),Z4600⟩,⟨⟨Z923,(R Z6648 u108 108),Z923,Z923⟩,Z1936,Z3209,(R (R Z4884 u72 72) u112 112)⟩,⟨⟨(R u24 Z1108 24),(R Z7514 u104 104),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u60 Z2259 60),Z3647,Z5475⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5800,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1408,(R u113 Z2605 113),Z4280⟩,⟨⟨(R u76 Z499 76),(R Z6400 u64 64),(R u76 Z499 76),(R u76 Z499 76)⟩,Z1735,Z2989,(R (R Z4794 u72 72) u112 112)⟩,⟨⟨Z984,(R Z6724 u108 108),Z984,Z984⟩,(R (R (R u103 Z2027 103) u104 104) u111 111),Z3352,(R Z5341 u96 96)⟩,⟨⟨(R u24 Z1154 24),(R Z7581 u108 108),(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u45 (R u14 Z2336 14) 45),Z3764,(R Z5533 u96 96)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z6012,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u76 Z1453 76),Z2731,Z4384⟩,⟨⟨(R u79 Z557 79),Z6516,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1791 u39 39),(R (R Z3046 u124 124) u127 127),(R Z4817 u72 72)⟩,⟨⟨(R u24 Z1002 24),(R Z6857 u104 104),(R u24 Z1002 24),(R u24 Z1002 24)⟩,Z2152,Z3458,(R Z5385 u112 112)⟩,⟨⟨(R u24 Z1209 24),(R (R Z7741 u104 104) u108 108),(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u49 Z2490 49),Z3860,(R Z5587 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17517 ok17517)
