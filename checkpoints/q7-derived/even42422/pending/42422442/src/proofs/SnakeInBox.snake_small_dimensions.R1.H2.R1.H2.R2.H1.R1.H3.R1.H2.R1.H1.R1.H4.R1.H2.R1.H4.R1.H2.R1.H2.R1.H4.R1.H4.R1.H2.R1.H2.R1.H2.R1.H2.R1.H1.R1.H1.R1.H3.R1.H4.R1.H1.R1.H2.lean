import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s16139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896017207143898185774) (lf 57349) (lf 57349)) (lf 1044936279962468488) (lf 7852564549) (lf 13087522846)) (node (node (lf 79791760605864921497911300) (lf 1107970729880502284) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 31339638464533) (lf 16040911023) (lf 783713199668314128)) (node (node (lf 46732801187861) (lf 1099005862830047336) (lf 46732801187861) (lf 46732801187861)) (lf 12819226783) (lf 3522833) (lf 98966247473176)) (node (node (lf 1351843) (lf 135255768875116) (lf 1351843) (lf 1351843)) (lf 12618104422856248672278) (lf 3490145) (lf 783713202218582046))) (node (node (node (lf 1089541) (lf 105565196386356) (lf 1089541) (lf 1089541)) (lf 130303739125925) (lf 7047274567) (lf 11543085091)) (node (node (lf 765696608578928779) (lf 738675561106538518) (lf 765696608578928779) (lf 765696608578928779)) (lf 3825639465) (lf 2007157) (lf 94565516541968)) (node (node (lf 118207768879251) (lf 101164465455116) (lf 118207768879251) (lf 118207768879251)) (lf 614467) (lf 3227941) (lf 83570400591896)) (node (node (lf 8412526037914533249156) (lf 17181638704) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14564376728) (lf 3375473) (lf 6420241649148895789096))) (node (node (node (lf 11074117765) (lf 917600) (lf 11074117765) (lf 11074117765)) (lf 131403384938639) (lf 7584161865) (lf 688195)) (node (node (lf 17043571204107) (lf 747687708499165220) (lf 17043571204107) (lf 17043571204107)) (lf 1564851) (lf 206715971502136) (lf 786448)) (node (node (lf 101715094462601) (lf 11006246948) (lf 101715094462601) (lf 101715094462601)) (lf 1035945575395639430) (lf 3391797) (lf 95667980976156)) (node (lf 31338833174565) (lf 778327) (lf 107212584452112) (lf 92365419773992))) (node (node (node (lf 10134560903) (lf 1071941932593037320) (lf 10134560903) (lf 10134560903)) (lf 26941055115281) (lf 13429734148749317144620) (lf 783709901133381648)) (node (node (lf 1225005488064806924) (lf 127553751547952) (lf 1225005488064806924) (lf 1225005488064806924)) (lf 1581245) (lf 3514795) (lf 6641539518842936737816)) (node (node (lf 10478164998020038606868) (lf 127555697705016) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 16040648847) (lf 3227975) (lf 85769423847452)) (node (lf 57728186064937) (lf 1876131) (lf 107212584845336) (lf 105564659515436)))) (node (node (node (node (lf 1204357) (lf 11677630510) (lf 1204357) (lf 1204357)) (lf 11745452171) (lf 16443580645) (lf 107212987826206)) (node (node (lf 92919001325703) (lf 747682759824424974) (lf 92919001325703) (lf 92919001325703)) (lf 101716973740181) (lf 62129722695729) (lf 86868935032848)) (node (node (lf 99516071190661) (lf 90169080578056) (lf 99516071190661) (lf 99516071190661)) (lf 1441187619047702576) (lf 3375389) (lf 810731502253277208)) (node (node (lf 1351717) (lf 747687701318516772) (lf 1351717) (lf 1351717)) (lf 122610110881943) (lf 3195235) (lf 810734799177547806))) (node (node (node (lf 4630585349) (lf 98961684234292) (lf 4630585349) (lf 4630585349)) (lf 1062944631225090188) (lf 7449927719) (lf 963877534184423468)) (node (node (lf 24740957921293) (lf 1044920335768289302) (lf 24740957921293) (lf 24740957921293)) (lf 106115288703145) (lf 134706416615604) (lf 95662343831568)) (node (node (lf 118208171532435) (lf 91268994875406) (lf 118208171532435) (lf 118208171532435)) (lf 1728707) (lf 3227943) (lf 86871887822876)) (node (lf 88859811084653856798556166) (lf 12765570287955020955674) (lf 3252619) (lf 774711501327269928))) (node (node (node (lf 13221798021) (lf 7516979284) (lf 13221798021) (lf 13221798021)) (lf 1071961176664260750) (lf 108807456308923179341512744) (lf 1597536)) (node (node (lf 81604190059559036492267526) (lf 1044925283906158628) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1466523) (lf 16376496316) (lf 5637734416)) (node (node (lf 119309428007049) (lf 11140464678) (lf 119309428007049) (lf 119309428007049)) (lf 57729259970569) (lf 3350935) (lf 810733699665920028)) (node (lf 26940786663433) (lf 14967038111) (lf 94568939094032) (lf 6641611587432091074604))) (node (node (node (lf 11208351879) (lf 10403020812) (lf 11208351879) (lf 11208351879)) (lf 62125695672337) (lf 15906726061) (lf 83568521052176)) (node (node (lf 10134659219) (lf 1044936279022436408) (lf 10134659219) (lf 10134659219)) (lf 12684992669) (lf 3227913) (lf 756688307798474776)) (node (node (lf 103364630364300) (lf 14497120324) (lf 103364630364300) (lf 103364630364300)) (lf 7718215763) (lf 3293515) (lf 92369580261406)) (node (lf 128104447402149) (lf 1990891) (lf 756694358065217564) (lf 11543642156)))) (node (node (node (node (lf 1204359) (lf 864786792409727022) (lf 1204359) (lf 1204359)) (lf 26941055131661) (lf 15906676933) (lf 11274616867)) (node (node (lf 92368171745412) (lf 118757658837006) (lf 92368171745412) (lf 92368171745412)) (lf 134702591025301) (lf 1990771) (lf 92363808899088)) (node (node (lf 810731505810817156) (lf 107761266884616) (lf 810731505810817156) (lf 810731505810817156)) (lf 106115624304824) (lf 3490077) (lf 117657945423896)) (node (node (lf 88255274378863047984037892) (lf 1044925280483147812) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8191327264458147414166) (lf 3309929) (lf 117658348077086))) (node (node (node (lf 2483200005) (lf 117660629778496) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 16577798375) (lf 11677319203)) (node (node (lf 95118293049483) (lf 12349300792) (lf 95118293049483) (lf 95118293049483)) (lf 101716906541208) (lf 16577872102) (lf 864790088797028368)) (node (node (lf 963853893275631750) (lf 135249460641806) (lf 963853893275631750) (lf 963853893275631750)) (lf 97926681115941660810297348) (lf 3522861) (lf 6420241642551826022428)) (node (lf 127004935774343) (lf 14899888282) (lf 3187075) (lf 783718700582027304))) (node (node (node (lf 2617319431) (lf 10402988040) (lf 2617319431) (lf 2617319431)) (lf 35737416622125) (lf 128108541542568) (lf 105558753935395)) (node (node (lf 10671480967) (lf 882796796832153638) (lf 10671480967) (lf 10671480967)) (lf 4362575917) (lf 3162371) (lf 7516880912)) (node (node (lf 237595) (lf 135251071254566) (lf 237595) (lf 237595)) (lf 1613965) (lf 3522881) (lf 10469572636)) (node (lf 57727112241161) (lf 193520556818524) (lf 105564055535632) (lf 783720900679024684))) (node (node (node (lf 13356032135) (lf 828747552983023628) (lf 13356032135) (lf 13356032135)) (lf 91882494582086001678942224) (lf 1941677) (lf 783712100156669968)) (node (node (lf 7748434236364146507923) (lf 1062957274601717828) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362592303) (lf 3195149) (lf 774702705234247704)) (node (node (lf 999886538786652302) (lf 127556637229126) (lf 999886538786652302) (lf 999886538786652302)) (lf 1089988771729391762) (lf 3539285) (lf 6641602572536254922782)) (node (lf 101716168319113) (lf 1990819) (lf 10469531676) (lf 94564443127852)))) (node (node (node (node (lf 1335435) (lf 95663954755630) (lf 1335435) (lf 1335435)) (lf 59926403915789) (lf 15369543845) (lf 107213658914856)) (node (node (lf 1006739467) (lf 738675560972320788) (lf 1006739467) (lf 1006739467)) (lf 9002857884217955877012) (lf 16443662515) (lf 810742494416699408)) (node (node (lf 47830836387863) (lf 135249057988616) (lf 47830836387863) (lf 47830836387863)) (lf 140750441922744) (lf 3490079) (lf 864774698855563288)) (node (node (lf 125905692598437) (lf 1044926379994775590) (lf 125905692598437) (lf 125905692598437)) (lf 9076798001593970114710) (lf 3244397) (lf 86868935376926))) (node (node (node (lf 10000343173) (lf 786516) (lf 10000343173) (lf 10000343173)) (lf 61026049777679) (lf 16040911015) (lf 95668451147822)) (node (node (lf 11610988677) (lf 15570526312) (lf 11610988677) (lf 11610988677)) (lf 1564861) (lf 7986913337) (lf 98963563118608)) (node (node (lf 31337759301641) (lf 135249863294996) (lf 31337759301641) (lf 31337759301641)) (lf 12027736542807803314182) (lf 3211569) (lf 774704903452196892)) (node (lf 1035920284480454790) (lf 1826911) (lf 3383707) (lf 11274879016))) (node (node (node (lf 4764852231) (lf 882790748243132424) (lf 4764852231) (lf 4764852231)) (lf 62125695688745) (lf 16040960235) (lf 10939662432)) (node (node (lf 9346855575561) (lf 1071947981182058534) (lf 9346855575561) (lf 9346855575561)) (lf 4094009373) (lf 3227907) (lf 7084252369413516525592)) (node (node (lf 1269907) (lf 15570108464) (lf 1269907) (lf 1269907)) (lf 1958087) (lf 3227973) (lf 10469900316)) (node (lf 31338833158153) (lf 106994141370981130044981282) (lf 10939662352) (lf 810742496564248620))) (node (node (node (lf 40133852274697) (lf 1044920335097200652) (lf 40133852274697) (lf 40133852274697)) (lf 16308920467) (lf 7449960495) (lf 85767544340496)) (node (node (lf 46732801122323) (lf 1071965573368102982) (lf 46732801122323) (lf 46732801122323)) (lf 516143) (lf 3211535) (lf 7084333434206809341976)) (node (node (lf 303139) (lf 16510550134) (lf 303139) (lf 303139)) (lf 12544308434414017740820) (lf 3375457) (lf 774706004842872862)) (node (lf 828755251310133384) (lf 7047258181) (lf 774708756708950046) (lf 98967723868206))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810743596881182766) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 3154485291) (lf 7852564517) (lf 107212987498526)) (node (node (lf 79791760605869319544422404) (lf 698140415144149006) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 64325255864357) (lf 131407344877742) (lf 810734797835190288)) (node (node (lf 86321931657363) (lf 1108013062084804712) (lf 86321931657363) (lf 86321931657363)) (lf 1581121) (lf 3211543) (lf 7084360455804573614104)) (node (node (lf 1368227) (lf 135255903092846) (lf 1368227) (lf 1368227)) (lf 119311441748167) (lf 3514795) (lf 783713204097630238))) (node (node (node (lf 872488965) (lf 12080382004) (lf 872488965) (lf 872488965)) (lf 130303739076749) (lf 7047274535) (lf 11544059948)) (node (node (lf 1155085) (lf 85222217875478) (lf 1155085) (lf 1155085)) (lf 3825639449) (lf 7852433461) (lf 810743593928343568)) (node (node (lf 87421443301511) (lf 134149814779916) (lf 87421443301511) (lf 87421443301511)) (lf 680003) (lf 3309861) (lf 83570400690200)) (node (node (lf 8412526040113556504708) (lf 1071984262045827120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1777816) (lf 3457393) (lf 6641602578033813061672))) (node (node (node (lf 13221601413) (lf 963875880890449984) (lf 13221601413) (lf 13221601413)) (lf 855780147877691534) (lf 7584161833) (lf 1597524)) (node (node (lf 17043571204103) (lf 90170355744804) (lf 17043571204103) (lf 17043571204103)) (lf 1564843) (lf 17248985325) (lf 917520)) (node (node (lf 119307280507017) (lf 101166076067876) (lf 119307280507017) (lf 119307280507017)) (lf 57729259987013) (lf 3522869) (lf 7084333436405832597532)) (node (lf 22542605918217) (lf 6376054815) (lf 107212987154448) (lf 92366493515816))) (node (node (node (lf 11208302727) (lf 698136016963354636) (lf 11208302727) (lf 11208302727)) (lf 62125695672361) (lf 13429734148749317144620) (lf 810731499300257808)) (node (node (lf 1225005488064790536) (lf 129752774836272) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 12685058221) (lf 3547567) (lf 86871619387416)) (node (node (lf 10478164998020038606860) (lf 135252279214136) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 130856783495310) (lf 3293511) (lf 963856089681149980)) (node (lf 57727649128457) (lf 1990887) (lf 107212585173016) (lf 11543412780)))) (node (node (node (node (lf 1335429) (lf 117659421818926) (lf 1335429) (lf 1335429)) (lf 15772016811) (lf 15638241477) (lf 774711505823563816)) (node (node (lf 92919001325701) (lf 85221681004558) (lf 92919001325701) (lf 92919001325701)) (lf 134702322573461) (lf 1657386792662171696) (lf 774711497837576208)) (node (node (lf 99516339626117) (lf 91268592222216) (lf 99516339626117) (lf 99516339626117)) (lf 1441187619047669808) (lf 3391773) (lf 810731503327019032)) (node (node (lf 29140078370853) (lf 6789149506826970382372) (lf 29140078370853) (lf 29140078370853)) (lf 135804250415303) (lf 3309923) (lf 810734799982854174))) (node (node (node (lf 1409392645) (lf 98962489540660) (lf 1409392645) (lf 1409392645)) (lf 1062952877763674252) (lf 7986798663) (lf 94565516541987)) (node (node (lf 24740957888517) (lf 11007123492) (lf 24740957888517) (lf 24740957888517)) (lf 106115288703129) (lf 2023543) (lf 95663149137936)) (node (node (lf 118208171532423) (lf 9529851918) (lf 118208171532423) (lf 118208171532423)) (lf 1613893) (lf 3309863) (lf 7084261378811794538524)) (node (lf 10847144904496058220550) (lf 1827027) (lf 3424633) (lf 774711502401011752))) (node (node (node (lf 1105927) (lf 117655261151318) (lf 1105927) (lf 1105927)) (lf 1071961176664227982) (lf 15638249700) (lf 1335408)) (node (node (lf 9961448974183116652550) (lf 1062939682415673380) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1400987) (lf 210014640521278) (lf 6443040784)) (node (node (lf 828746454143238280) (lf 101166210285606) (lf 828746454143238280) (lf 828746454143238280)) (lf 1477237857281687560) (lf 3375425) (lf 810733700471226396)) (node (lf 57727649128487) (lf 1826975) (lf 107213926793232) (lf 95669054717996))) (node (node (node (lf 13355835527) (lf 738675560435449868) (lf 13355835527) (lf 13355835527)) (lf 35737416572945) (lf 1941733) (lf 83570400100368)) (node (node (lf 14161191059) (lf 891820488761327684) (lf 14161191059) (lf 14161191059)) (lf 1548461) (lf 3293449) (lf 6420241640352802766872)) (node (node (lf 846763051944411276) (lf 127556503011396) (lf 846763051944411276) (lf 846763051944411276)) (lf 5704933395) (lf 3375445) (lf 756691603649003550)) (node (lf 101716168335497) (lf 1925315) (lf 878294296783290396) (lf 864785692092792876)))) (node (node (node (node (lf 1335431) (lf 864786793483468846) (lf 1335431) (lf 1335431)) (lf 26941055082509) (lf 15906676901) (lf 11275624488)) (node (node (lf 756688309476966532) (lf 1044920335231418382) (lf 756688309476966532) (lf 756688309476966532)) (lf 6936804533563976614036) (lf 7986913395) (lf 92364614205456)) (node (node (lf 810733704834072708) (lf 108860778528776) (lf 810733704834072708) (lf 810733704834072708)) (lf 1153027620231151800) (lf 3522845) (lf 10201333784)) (node (node (lf 88255274414891845003001860) (lf 140748494602276) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 9076798002144061571222) (lf 3342697) (lf 10603986974))) (node (node (node (lf 4630683653) (lf 12885688384) (lf 4630683653) (lf 4630683653)) (lf 26941189316623) (lf 15638257863) (lf 11678277678)) (node (node (lf 10537246859) (lf 13154607172) (lf 10537246859) (lf 10537246859)) (lf 516157) (lf 16577872086) (lf 98960878764048)) (node (node (lf 963857191810515078) (lf 1098956382188994574) (lf 963857191810515078) (lf 963857191810515078)) (lf 15369543813) (lf 3408175) (lf 6641602571436743295004)) (node (lf 783718705347707014) (lf 6510321749) (lf 3219847) (lf 810740296735686696))) (node (node (node (lf 4764803079) (lf 738675560167014408) (lf 4764803079) (lf 4764803079)) (lf 26941189365777) (lf 15638249640) (lf 105564055928896)) (node (node (lf 11745222791) (lf 891803996086911014) (lf 11745222791) (lf 11745222791)) (lf 4362575901) (lf 3187075) (lf 6420169582758764707864)) (node (node (lf 253979) (lf 12348489776) (lf 253979) (lf 253979)) (lf 1941645) (lf 3547567) (lf 10469670940)) (node (lf 31339370061861) (lf 23623114846) (lf 10939334672) (lf 98967589650476))) (node (node (node (lf 7305658333200028598407) (lf 882790748511567884) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11289920812058490978322) (lf 1957999) (lf 810733698323546128)) (node (node (lf 1220629) (lf 1071964473856475204) (lf 1220629) (lf 1220629)) (lf 4362592287) (lf 3244301) (lf 774702706307989528)) (node (node (lf 999903581552459926) (lf 135253218738246) (lf 999903581552459926) (lf 999903581552459926)) (lf 64327135043605) (lf 3359063) (lf 94568603549726)) (node (lf 128105521160357) (lf 8929278100447367282850) (lf 107212853280796) (lf 94565516869676)))) (node (node (node (node (lf 1597579) (lf 963865984212058158) (lf 1597579) (lf 1597579)) (lf 90671650296583557193433100) (lf 1892455) (lf 783720904101576748)) (node (node (lf 9597722763) (lf 85222083657748) (lf 9597722763) (lf 9597722763)) (lf 1515577) (lf 16577880243) (lf 11543085072)) (node (node (lf 47830836371475) (lf 1044909887320358920) (lf 47830836371475) (lf 47830836371475)) (lf 140750441906360) (lf 3522847) (lf 83568521445400)) (node (node (lf 99517413499013) (lf 140748628820006) (lf 99517413499013) (lf 99517413499013)) (lf 1777878) (lf 3162479) (lf 86868935475230))) (node (node (node (lf 11074084997) (lf 917588) (lf 11074084997) (lf 11074084997)) (lf 91277957943850287122169894) (lf 16577781927) (lf 12080930868)) (node (node (lf 11611119757) (lf 15838961772) (lf 11611119757) (lf 11611119757)) (lf 1548467) (lf 7852597305) (lf 12885426192)) (node (node (lf 31337759285257) (lf 135249997512726) (lf 31337759285257) (lf 31337759285257)) (lf 98531217821732469624815622) (lf 3244337) (lf 7895981168451274506268)) (node (lf 1035923583015338118) (lf 6510338135) (lf 3408255) (lf 11275075624))) (node (node (node (lf 2617434119) (lf 891797947497889800) (lf 2617434119) (lf 2617434119)) (lf 35737416622097) (lf 130857723322538) (lf 13087146080)) (node (node (lf 26939175854093) (lf 101165472088112) (lf 26939175854093) (lf 26939175854093)) (lf 12953559221) (lf 3260675) (lf 702645109585575960)) (node (node (lf 1269899) (lf 15972810800) (lf 1269899) (lf 1269899)) (lf 1630351) (lf 3293509) (lf 864776897878818844)) (node (lf 57728185999397) (lf 1892581) (lf 13087146000) (lf 7896017206044386557996))) (node (node (node (lf 40134926016521) (lf 1062934733606715404) (lf 40134926016521) (lf 40134926016521)) (lf 1089970077883973778) (lf 7449927727) (lf 85769423388688)) (node (node (lf 29139004497941) (lf 127557845606504) (lf 29139004497941) (lf 29139004497941)) (lf 516127) (lf 3244303) (lf 783709903683698712)) (node (node (lf 319523) (lf 2097368) (lf 319523) (lf 319523)) (lf 12544308438262509764628) (lf 3408225) (lf 6641611579735509680158)) (node (lf 1044936279962468516) (lf 7047258149) (lf 878296495940796446) (lf 7084360467899201519662))))) (node (node (node (node (node (lf 1106053) (lf 810743597954924590) (lf 1106053) (lf 1106053)) (lf 11745468587) (lf 6778560549) (lf 89620801650718)) (node (node (lf 79791760605869320014209030) (lf 10403037198) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 93091568025198314593222676) (lf 62129856946225) (lf 86866250678288)) (node (node (lf 86321931657349) (lf 76974940848136) (lf 86321931657349) (lf 86321931657349)) (lf 11806208975238779568176) (lf 3277079) (lf 810731500642664472)) (node (node (lf 1400995) (lf 135256305746036) (lf 1400995) (lf 1400995)) (lf 119311441748119) (lf 3539297) (lf 98966650126366))) (node (node (node (lf 1409359877) (lf 12080513076) (lf 1409359877) (lf 1409359877)) (lf 846771849111306380) (lf 7986864231) (lf 864785697394393132)) (node (node (lf 15944059559947) (lf 882790749182656534) (lf 15944059559947) (lf 15944059559947)) (lf 4362543129) (lf 16443662517) (lf 11677319184)) (node (node (lf 118208171548823) (lf 135249326424076) (lf 118208171548823) (lf 118208171548823)) (lf 1614019) (lf 3162407) (lf 6346391615862070296604)) (node (node (lf 1368103) (lf 140753058463792) (lf 1368103) (lf 1368103)) (lf 778333) (lf 3482023) (lf 774711499716657192))) (node (node (node (lf 11074183301) (lf 105560633245760) (lf 11074183301) (lf 11074183301)) (lf 1071961176664260774) (lf 62129453998121) (lf 14362894422)) (node (node (lf 25840603766799) (lf 882795697320525860) (lf 25840603766799) (lf 25840603766799)) (lf 1564827) (lf 17181868220) (lf 105558753935376)) (node (node (lf 119307280490633) (lf 127554355527716) (lf 119307280490633) (lf 119307280490633)) (lf 40136939708425) (lf 3359035) (lf 783712102706954268)) (node (lf 57727112241189) (lf 778271) (lf 92369915805712) (lf 963862686750916648))) (node (node (node (lf 13355786375) (lf 698139315498287116) (lf 13355786375) (lf 13355786375)) (lf 35737416605713) (lf 1941739) (lf 10200743952)) (node (node (lf 1543675923) (lf 130852286480432) (lf 1543675923) (lf 1543675923)) (lf 12685058205) (lf 3178761) (lf 711652311524687896)) (node (node (lf 86321998758028) (lf 17181376568) (lf 86321998758028) (lf 86321998758028)) (lf 1728595) (lf 3342663) (lf 85769423945756)) (node (lf 57728185999369) (lf 1892547) (lf 734173611149213724) (lf 117659287601196)))) (node (node (node (node (lf 1597573) (lf 11677728814) (lf 1597573) (lf 1597573)) (lf 15771984011) (lf 15638241445) (lf 878296496611885096)) (node (node (lf 756688309476966532) (lf 882790748645785614) (lf 756688309476966532) (lf 756688309476966532)) (lf 101716973625493) (lf 1657386792662138928) (lf 783718697226534928)) (node (node (lf 6641530511650192507012) (lf 9127198728) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1441187618913452080) (lf 3440925) (lf 105563317338136)) (node (node (lf 55528894341157) (lf 8560036937906308562980) (lf 55528894341157) (lf 55528894341157)) (lf 119311441649815) (lf 3178857) (lf 810734801861902366))) (node (node (node (lf 2483134469) (lf 98963563282484) (lf 2483134469) (lf 2483134469)) (lf 8707709974640019669132) (lf 6912794663) (lf 94568939651116)) (node (node (lf 80999653353768227677749252) (lf 11141341222) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 106115288604825) (lf 974963) (lf 95665028186128)) (node (node (lf 711652314142883974) (lf 14496677902) (lf 711652314142883974) (lf 711652314142883974)) (lf 46734143692805) (lf 3326247) (lf 711654508668895260)) (node (lf 96218610196615) (lf 1826971) (lf 3449251) (lf 95668786282536))) (node (node (node (lf 1006706695) (lf 698134917183275016) (lf 1006706695) (lf 1006706695)) (lf 8781505959233624260750) (lf 128108541542568) (lf 1597552)) (node (node (lf 10671480971) (lf 1071946881670430756) (lf 10671480971) (lf 10671480971)) (lf 855787295240175770) (lf 210014103650366) (lf 7516782608)) (node (node (lf 972861642219094152) (lf 14496874534) (lf 972861642219094152) (lf 972861642219094152)) (lf 1486246156182241290) (lf 3408193) (lf 810733702350274588)) (node (lf 31338833174537) (lf 193520556818524) (lf 107214061027344) (lf 7084333445201925619756))) (node (node (node (lf 11208417415) (lf 747682759690207244) (lf 11208417415) (lf 11208417415)) (lf 62125695639569) (lf 15906676909) (lf 711654505045000208)) (node (node (lf 12013723795) (lf 118760410406980) (lf 12013723795) (lf 12013723795)) (lf 1548445) (lf 3326217) (lf 6641602569237720039448)) (node (node (lf 10551960982613777399830) (lf 135253084520516) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 16309215443) (lf 3391829) (lf 756691604454309918)) (node (lf 128105521160359) (lf 1925283) (lf 783715955829489692) (lf 864785692898099244)))) (node (node (node (node (lf 1597575) (lf 95665028399150) (lf 1597575) (lf 1597575)) (lf 59926672416805) (lf 16443547845) (lf 13087604776)) (node (node (lf 92369178402950) (lf 1062934733740933134) (lf 92369178402950) (lf 92369178402950)) (lf 9002857885867424759972) (lf 16577896691) (lf 92366493253648)) (node (node (lf 810733705035423876) (lf 14496628744) (lf 810733705035423876) (lf 810733705035423876)) (lf 1153027620231151800) (lf 3359007) (lf 10201464856)) (node (node (lf 99517413531813) (lf 8560118002699601379364) (lf 99517413531813) (lf 99517413531813)) (lf 9076770979996205891734) (lf 3178861) (lf 10604118046))) (node (node (node (lf 4630814725) (lf 12885819456) (lf 4630814725) (lf 4630814725)) (lf 61026184060967) (lf 15638257831) (lf 13087653934)) (node (node (lf 11610988683) (lf 13288824902) (lf 11610988683) (lf 11610988683)) (lf 499755) (lf 16577773782) (lf 98961684070416)) (node (node (lf 1253401) (lf 9932505108) (lf 1253401) (lf 1253401)) (lf 125357547602052) (lf 3457327) (lf 94568469331996)) (node (lf 1035923583082487970) (lf 6510321693) (lf 3416479) (lf 810740298346299432))) (node (node (node (lf 1543626759) (lf 747682759421771784) (lf 1543626759) (lf 1543626759)) (lf 62125695688749) (lf 15638233256) (lf 117660831105096)) (node (node (lf 11745353871) (lf 1044926383417786406) (lf 11745353871) (lf 11745353871)) (lf 4094074925) (lf 3195139) (lf 6641530511643681980440)) (node (node (lf 1286299) (lf 13288128560) (lf 1286299) (lf 1286299)) (lf 15906414733) (lf 3178821) (lf 117658213859356)) (node (lf 26940786647049) (lf 23623114844) (lf 13086818320) (lf 7084360466799689891884))) (node (node (node (lf 1122313) (lf 891797947766325260) (lf 1122313) (lf 1122313)) (lf 12148170899) (lf 7584211051) (lf 10469212176)) (node (node (lf 15944596496403) (lf 1044943975603830854) (lf 15944596496403) (lf 15944596496403)) (lf 532543) (lf 3293453) (lf 6641611576436974796824)) (node (node (lf 999903581552459918) (lf 15571026024) (lf 999903581552459918) (lf 999903581552459918)) (lf 12544200348022960848916) (lf 3391835) (lf 7084324430306089467934)) (node (lf 128104447385737) (lf 7315726437) (lf 89620667564060) (lf 963864885774172204)))) (node (node (node (node (lf 1597587) (lf 963865985285799982) (lf 1597587) (lf 1597587)) (lf 90673421184014633310388236) (lf 7449944167) (lf 878297596391964716)) (node (node (lf 11476770955) (lf 882790749048438804) (lf 11476770955) (lf 11476770955)) (lf 35737953542169) (lf 16309182643) (lf 864785690750451728)) (node (node (lf 10256777027746147745798) (lf 78074720927756) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 565315) (lf 3178789) (lf 83569326751768)) (node (node (lf 125906229502117) (lf 8560118003799113007142) (lf 125906229502117) (lf 125906229502117)) (lf 14564376728) (lf 3244399) (lf 963857188119035934))) (node (node (node (lf 13221568645) (lf 14362083414) (lf 13221568645) (lf 13221568645)) (lf 91277957943850287122169870) (lf 15503777959) (lf 13087801408)) (node (node (lf 774704907278172292) (lf 15973179502) (lf 774704907278172292) (lf 774704907278172292)) (lf 1548459) (lf 206716105818216) (lf 688144)) (node (node (lf 1261038683667202056) (lf 1107967979624464406) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 15503909063) (lf 3309873) (lf 774704905331245084)) (node (lf 1384489) (lf 794719) (lf 3473791) (lf 11275206696))) (node (node (node (lf 4765048839) (lf 1044920334828765192) (lf 4765048839) (lf 4765048839)) (lf 62126769446959) (lf 1941613) (lf 702645106632753168)) (node (node (lf 26939175854089) (lf 107762541953072) (lf 26939175854089) (lf 26939175854089)) (lf 12953559213) (lf 3449251) (lf 702645110390882328)) (node (node (lf 10478020865789331144716) (lf 16509747248) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1958111) (lf 3162439) (lf 85767544700956)) (node (lf 57727112224777) (lf 1925349) (lf 878287699444989976) (lf 810742497369554988))) (node (node (node (lf 79790579942186610048679940) (lf 1071941932861472780) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1482805) (lf 13503521126143666995246) (lf 756691601501437968)) (node (node (lf 46731190542357) (lf 1062977065811017832) (lf 46731190542357) (lf 46731190542357)) (lf 12953575599) (lf 3408145) (lf 783709904489005080)) (node (node (lf 352291) (lf 130857453863016) (lf 352291) (lf 352291)) (lf 1761367) (lf 3440993) (lf 95668115193886)) (node (lf 1044928033423917192) (lf 7315693637) (lf 783715955963707422) (lf 810743595270570030))))) (node (node (node (node (node (lf 1138821) (lf 105564793733166) (lf 1138821) (lf 1138821)) (lf 11611234443) (lf 15906709733) (lf 89620801781790)) (node (node (lf 79791760605869320014209028) (lf 738675560569667598) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 101716973740197) (lf 62129856913457) (lf 86867055984656)) (node (node (lf 99516339658901) (lf 78074452492296) (lf 99516339658901) (lf 99516339658901)) (lf 1441187619047702584) (lf 3424537) (lf 810731501447970840)) (node (node (lf 1466531) (lf 17181884534) (lf 1466531) (lf 1466531)) (lf 122610110881991) (lf 3162467) (lf 7084360459103108497438))) (node (node (node (lf 2483101701) (lf 864790092018352180) (lf 2483101701) (lf 2483101701)) (lf 1062952877763674276) (lf 7449927751) (lf 107213927022636)) (node (node (lf 24740957888523) (lf 891797948437413910) (lf 24740957888523) (lf 24740957888523)) (lf 3825541145) (lf 16443547829) (lf 864786790262095888)) (node (node (lf 118207768879239) (lf 17181016076) (lf 118207768879239) (lf 118207768879239)) (lf 1630403) (lf 3211559) (lf 6641539521041959993372)) (node (lf 10846892702916925472774) (lf 761939) (lf 3539313) (lf 7895981175048344272936))) (node (node (node (lf 13221666949) (lf 6443139144) (lf 13221666949) (lf 13221666949)) (lf 1071952929991475342) (lf 7047028777) (lf 786499)) (node (node (lf 25840603750407) (lf 891802896575283236) (lf 25840603750407) (lf 25840603750407)) (lf 1466539) (lf 17181802684) (lf 105560632983568)) (node (node (lf 119309428007061) (lf 135250937036836) (lf 119309428007061) (lf 119309428007061)) (lf 57729259986953) (lf 3391803) (lf 98966515908636)) (node (lf 31339370061863) (lf 1827031) (lf 107213658325008) (lf 92366493712424))) (node (node (node (lf 10134610055) (lf 698140415009931276) (lf 10134610055) (lf 10134610055)) (lf 62126769446957) (lf 15906726061) (lf 864774695634010128)) (node (node (lf 3422740499) (lf 882806692436803640) (lf 3422740499) (lf 3422740499)) (lf 1548469) (lf 3211529) (lf 756688305114120216)) (node (node (lf 103364630364308) (lf 108864805060676) (lf 103364630364308) (lf 103364630364308)) (lf 5839167571) (lf 3457353) (lf 6346436652957855711262)) (node (lf 92919941079177) (lf 1892515) (lf 878288799225069596) (lf 11543511084)))) (node (node (node (node (lf 1138823) (lf 11677859886) (lf 1138823) (lf 1138823)) (lf 1417261) (lf 16443613413) (lf 783718705078321192)) (node (node (lf 83572078723204) (lf 891797947900542990) (lf 83572078723204) (lf 83572078723204)) (lf 134702591025317) (lf 1657386792527921200) (lf 11274616848)) (node (node (lf 810733705035423890) (lf 101164197019656) (lf 810733705035423890) (lf 810733705035423890)) (lf 141300197744825) (lf 3473693) (lf 10201235480)) (node (node (lf 88253503491431971867082756) (lf 828752495148138532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9076798002144061571270) (lf 3211625) (lf 105563719991326))) (node (node (node (lf 4630618117) (lf 98962489638964) (lf 4630618117) (lf 4630618117)) (lf 1062952877763625100) (lf 16040927463) (lf 107213927350316)) (node (node (lf 9887652990688889487364) (lf 1269808) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 105565532881048) (lf 974935) (lf 12080021520)) (node (node (lf 7895918115861830975622) (lf 130851414065166) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11953940559313576148996) (lf 3391789) (lf 711654510547943452)) (node (lf 127005338443943) (lf 1728667) (lf 3539321) (lf 783718698971414568))) (node (node (node (lf 1543577607) (lf 698136016694919176) (lf 1543577607) (lf 1543577607)) (lf 26941189365801) (lf 128108541542568) (lf 107215269199936)) (node (node (lf 11745222795) (lf 91269867372582) (lf 11745222795) (lf 11745222795)) (lf 4362575925) (lf 2105536) (lf 6443139088)) (node (node (lf 972878684850651272) (lf 127554489745446) (lf 972878684850651272) (lf 972878684850651272)) (lf 1941701) (lf 3506497) (lf 105563585773596)) (node (lf 57728185999399) (lf 193520556818524) (lf 1335312) (lf 783720899605282860))) (node (node (node (lf 13355901063) (lf 85221546786828) (lf 13355901063) (lf 13355901063)) (lf 62126769446929) (lf 15906676909) (lf 774704900767711248)) (node (node (lf 14161207443) (lf 1044942876092203076) (lf 14161207443) (lf 14161207443)) (lf 1564735) (lf 3178765) (lf 774702704428941336)) (node (node (lf 10551960982613777399822) (lf 14497136710) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 14430134419) (lf 3424597) (lf 756691605259616286)) (node (lf 128104447402121) (lf 1990851) (lf 878297595318222876) (lf 864785693971841068)))) (node (node (node (node (lf 1204363) (lf 963865983540953134) (lf 1204363) (lf 1204363)) (lf 59926672416781) (lf 16443547813) (lf 107213658587176)) (node (node (lf 92369178402948) (lf 1071941932995690510) (lf 92369178402948) (lf 92369178402948)) (lf 9002857885867424759956) (lf 16443662547) (lf 783720896249823248)) (node (node (lf 1237015) (lf 127552476479496) (lf 1237015) (lf 1237015)) (lf 140750441922748) (lf 3473695) (lf 864774696976515096)) (node (node (lf 95119098552453) (lf 828753594659766310) (lf 95119098552453) (lf 95119098552453)) (lf 9076798002144061472918) (lf 3195245) (lf 864777995511398430))) (node (node (node (lf 9463472261) (lf 917576) (lf 9463472261) (lf 9463472261)) (lf 61026184060943) (lf 16577847527) (lf 95662343831587)) (node (node (lf 10537246853) (lf 1769627) (lf 10537246853) (lf 10537246853)) (lf 11584834534455200006170) (lf 135805928259798) (lf 98962489376784)) (node (node (lf 13745439023113) (lf 14496727060) (lf 13745439023113) (lf 13745439023113)) (lf 1630279) (lf 3178801) (lf 7084324429206577840156)) (node (lf 8486285992611741450374) (lf 6241820701) (lf 3359103) (lf 810740299420041256))) (node (node (node (lf 2617368583) (lf 85221278351368) (lf 2617368583) (lf 2617368583)) (lf 26941189333009) (lf 7449976939) (lf 13087146056)) (node (node (lf 783713206178758790) (lf 1062940781927301158) (lf 783713206178758790) (lf 783713206178758790)) (lf 4094074909) (lf 3219847) (lf 85772107743256)) (node (node (lf 1302683) (lf 1769520) (lf 1302683) (lf 1302683)) (lf 15839297676) (lf 3195205) (lf 10469769244)) (node (lf 57727649128485) (lf 843877) (lf 13086916624) (lf 810742495758942252))) (node (node (node (lf 22541666230281) (lf 118757658820620) (lf 22541666230281) (lf 22541666230281)) (lf 16308936883) (lf 7584210991) (lf 864776894657298448)) (node (node (lf 46731190509587) (lf 1062958374113345606) (lf 46731190509587) (lf 46731190509587)) (lf 4228243487) (lf 3162383) (lf 95667712540696)) (node (node (lf 8191210140077751713934) (lf 15973679214) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12544308438262509879316) (lf 3318163) (lf 774706002963824670)) (node (lf 128105521160329) (lf 7852597349) (lf 107212853608476) (lf 94565516967980)))) (node (node (node (node (lf 7158066364012550996100) (lf 95665028595758) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 90673421238059478307602444) (lf 7986815079) (lf 810742495423397932)) (node (node (lf 11476787339) (lf 1044920335634071572) (lf 11476787339) (lf 11476787339)) (lf 4362543157) (lf 1108019665060905138) (lf 94563637493776)) (node (node (lf 87421443301523) (lf 9395634188) (lf 87421443301523) (lf 87421443301523)) (lf 581699) (lf 3195173) (lf 83569326850072)) (node (node (lf 8412490009117514285188) (lf 1044936275599491120) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14564376728) (lf 3285391) (lf 963857189192777758))) (node (node (node (lf 10000375941) (lf 14362214486) (lf 10000375941) (lf 10000375941)) (lf 131403384971407) (lf 1908841) (lf 1335380)) (node (node (lf 1171471) (lf 16510050422) (lf 1171471) (lf 1171471)) (lf 1548443) (lf 206716105818168) (lf 14362001424)) (node (node (lf 101715094462613) (lf 91270471270436) (lf 101715094462613) (lf 101715094462613)) (lf 14430036103) (lf 3195187) (lf 6641611578635998052380)) (node (lf 26940786663461) (lf 6510338079) (lf 3506559) (lf 864783493874843688))) (node (node (node (lf 9597689991) (lf 1062934733338279944) (lf 9597689991) (lf 9597689991)) (lf 62125695688721) (lf 62129722662957) (lf 711652306021711888)) (node (node (lf 26939175837705) (lf 108862053597232) (lf 26939175837705) (lf 26939175837705)) (lf 12953559197) (lf 3482023) (lf 702645112269930520)) (node (node (lf 10478164980977407000588) (lf 2097200) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1958031) (lf 3211591) (lf 963856087936303132)) (node (lf 31339370061833) (lf 1876163) (lf 878296495538143256) (lf 810742498443296812))) (node (node (node (lf 79791760533807327459983364) (lf 1098963530625744908) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 29140480991253) (lf 16040943791) (lf 774706000279355408)) (node (node (lf 46732801155093) (lf 1071984265065775208) (lf 46732801155093) (lf 46732801155093)) (lf 12953575583) (lf 3457297) (lf 783709905562746904)) (node (node (lf 417827) (lf 135255500439656) (lf 417827) (lf 417827)) (lf 65426780905495) (lf 3473761) (lf 783713201413275678)) (node (lf 8560118005452542083208) (lf 7315693605) (lf 10940039198) (lf 810743596075876398))))))
set_option maxRecDepth 524288 in
private def p16139 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13b62a484ec869b15dc1a6453f8aee158a27ac57709e913fe2d2856689e3169427f43a98b6a0ea215bc5b5056d09ce2d9827289b716cc27844d18b6213421ecc58b07b10ea62ba83a8869b15a41a642b78a8e0ada139c53f04e5000e26d800289b3136400144d189a2000a527c05914a928fe0a48a3e945b01745274a238306288a0c8c3ff0321281602e8a2c93a7076c502437185fa274a078c15901e106de0c181b6836b060c0da416582aa05920b5c15502d5068e0c081a2834306040d0419f8302067a0d9c18303650d06193834084f7061c13d432986520dc20b8c15702e105de0ab8176857b01c44f3422f803e0f940db411f823e007a114c229057a08ba533c099019528760e58a1c8a5b15242964a1d82f608d42438a1c94070ef45014a499492112221dc183087606d20dcc183037129962bd856d8b6a15b2198c31d066106ae0bd81aa94c7036404040cf819e007a50cc17b143129862118a4c94bf0fe420e8487089127ce06f8080810b125420a8084837310ec0dc459389da164c22445a980de27ca2cbc5b30b2d13de2d884f68b3b16a42ce4a5d842e0ff452d45258a4a09c250bc1450072024a2dcc40b142d0cd61928043066915162dc8545056d29360bd81c91499292e0a28039011d158602e8561149d278e0c189e28ac3292c2964537819613ec2b045258a6e14921d5c42d00ba0eaa043c43503de021a52dc45708c527ce21989f294b30f941f3801e93ab0c7c1448a4f13aa158a1c5c32708620e2a52bc42708f92956213833894a7014c19c45898b6616241ec4a51830606e2043c40b08a1021614884a8800302140008086943f08d423e4a17864a285a2abca1f0aad293e0bd842d0355289e0bd8139144e0212526c2330351292e2a4856514590eae1d5852c93ab15dc2954437886e27541c4c3e909050e161c4838507612926509858c943308d40d443ab8a92159419c4397864e28621cac39507560e5a523c495082a0fca4ddc415143510ae19289ba851310ac1bf833a813b00fc00b809d05120b32275c57709d529162048450940b05e4502459f82f6167a098c1310012023a521c52909f716a427d4a4180120014096459f8846016c0d545058b3e141251fc1f70129278e03889e2947b102c2254945947a28fc4a281d912c128fe0ee81e5128528f648b890f03b6242251dc2f3077e135a298c5530a6128e622c8482946f026c05e4a35819a007a519c3f1003d28c61ed83dd0905164e2a48592832305e40168219032103a60748110945f026c06b44b5878e0ec2259c4b307c612d2077c15701de0ec20ddc183087606ea4f4c2fd13d105d6180817482d305540b4428985120432103c185040e007a2dbc0530b6d157617e831089a71394269855d067128b62168339863e0ce2515c2bf05960892514c18308720fca513c1ab144b26e42724a2383d610e403181b69443020428fc51f143f16cc273453b8b5214ea50ec449035226e42c645378b6214da2dbc31f067202042ae85b109c915ae2db85b90ad516b610282428adf16b42b74a1b864a286601e8334942f011c19a4a15885e11322d5c57b079d137626e85aa865f0c741974a138b62157249fca13127e253c0df8944927f075c0e5893e942725044ac81c5129128460bc8190941f01840474a0d885e112a505c18308720fcc00a81b8941313cc2904a07892e0ec2502c28107f600c40c9409f840a027c06b44d787a20c2418dc5810b06153a0b9c15702e504561d983cc821f043c00481148633060401d8417051e07c40d0409786360ae418c4095812e001404a44d58006135c26a4a0387a21334500c9af0af1141e2d6850693ff0fec0c8495581be014c026895493e70c9c4f9438b87160d024fec325066927ee19281810092007a2cdc5b10b3527e644b83b093ef163c4fac5b30a3d27ce1c683408143056c05049eb832e007a28dc35b06b20922271c51b07a2138c2c2451593d614524f8c473049127be0c181ba93db03b409649eb8b7215e24f4c20504912556495835b12a905d61e5815701aa05d24f3c183087a06ea2acc55909e716a427949df82aa277a2ccc5a90b31150e271854293cb16cc2ab49e3887a06e22b9c5b90ae52786285857a8a5f16d429749d982aa27624efc2df02d1156e2ad85770a45277616e89ca93b7155c2d9858e9347110c4d149d985da05a24ebc4430316264248dc44300ee246a245c5a1091511be102824488ab08142378199044d114e22983db08a9275621b84b08b4316dc2dc85a08b4701dc48644df89be168a4e9c2dd06212746156831093570aac4d549cf816e05a24e6c185030e0b324e5c2050455272617584710991271e221848c8a1716d428540ef81de05ca2a0c5b50a81175619483b08ba717542e9801e938b0d9c1bb49c3850e270610282e3059926fe1b283b0937b0b9408381669377105419a49b98b6214922a8c4e30aa1161e269858707b114d62d28534936f03a400f49b582ae05d24d9c5b90a2926c62df85198b0614624d7c5b90b6d26b615489ab85b60c42288c3090b6e16e42a544fd82aa02ec174816889c30bc4169815104a20c24054854f02c61384288430d82a202a40b180e10a1616d427e416782aa059a185c30d05660c2a1eac151076a0b4c0b043d382a60efc179816c874b0f541d283d29353116c4d3c2cb0761) (q (ReplayFast.packedGroup 6 0x121443583ff0042075450889f50b1e14740bc800b001a0afc16489f910f210d40f68871050221cc18e838b0b0e12441f9840910fe0a5414187de87171094213888110ea0e2c43b428190e221ac0bc800b001a0afc16480470816219414983f30502124430f87c908f6161a4fcc41d08920d1c15e88748f570afc165822b0f5523f610c88f7807a0d5a465c23701b609c243dc347057a23aa10cc8f1043117e64658af910f5086610c85f9057e0b2c1158159058a056c1ab8325003e060c122885f11c6186c46588f710f5232e10982171195238e471823704662362471c3ad075e222411a89f890bf056c0ab80d6843317e415f82cb04560564162815b02ae238c43788e5118608641ab8325003e060c12288cf0c3608e406b888a8bf30afc165822b02b2056c42f88e310de23c4461821906ae0c9400f8183119e23f40de83590322237c28e842d00ba26e40d481570bf20d7c44580c50b9123f60c188cf07ce0f8430581c5089e2382478c15902b623c242fc15902b6217c478c9fb06ad217e16282bf059608ac57f835f0486217c0ac815b11ee23c457e48f790da218c4358233042a186a478c2c5057e0b2c1158aff06be090c42f82170c3618b412f85c891af05640ad819f03020f7c00f485591ae06fc0ea885491af23040e48852912b22540eb81cb1181225646481bf11a9217e15f82cb045605640ad885f003e21ec0c088cb04260d7c2e480db1129217e15f82cb04562bfc46b887b064a0c9c47888f7005e10b402e885f1196084c20281bf142214744dc898f06be225242fc8d7064e23dc216832511e200bc1ef819f037a2c0447e81f510be037c1a285b6960306f446b832711ee0174216832511e20d0c580853f06712c0602e842d02b6055c29585b30352225411880d695ff05640ad818315fb007c192835695f710842db4a6983ae29a40d3461b82b2056c30e861b003d2be610a886a95ef06140c18242956f0ed455b4af593b200fc56c412b825204ac00f43a9877a05441da83a895e70e8c1ca43e3894a129c1f943db87c60f6c2544af1879204940b94aef876a2b82576c3b515c22bae4f083d08a2b14541d240e1874a0384280c5010b092ba6130807b01c52b9e20a8a8d13fa0ad605b816a843f138c0b7421d843e0ad410e4ae5935e26cc17d8ad102de11cc05f836295c70f1c1b14ae185b202a40b14adf85fe133a56ec2ed09892b6e250837684970f1c19f8362848f092c1618246870312bc1c04ad985da059a56bc2ed13b20d4c26340f186de03c256ac2fd13a10c5616d82ab06292b4e03481b295a30bec1e284cc850b0b540c582a10509275e17e89aa87130f8c1c4426384c6275a567c1ad056127c605f89f0959b105c20984c88b5f0bb4263438186ce0e022a1c5430b5d2b0e1e08ac2959712bc564c2f5099515ae1b384af06ee15ac2654ac7886a112a562c4770999104620889fc8ae310e40da45138a2615c2561c4af09952b06221826d091d2afe0ca8abf0986089a55fc19505292ace16e8ab2957b01a400f448b88ee122a55dc1f11561122e24584cc9573281c2544ab781f6058255ac473101e02fc4f44ab385fa0c5a558c03b0125145e07084f10a2d2abe2028a74955b013406e807c936f019c4db4a21885a06a24eaca7501be28824aac02701be288454f400181062554000437386e62752555c4190669160e0348582822713f40894aa98082067a553c281031d2a260228a88954b0f244da4aa380da2942550c0dd0b6d2a7e1fd8a74953b10841a3802707f62a5254dc0230b6d0fa6014808287bb0fa41ee84a895330fec20e848714d229d2531c023009a298a54bc38d06812a562c9808095271064548c04913f90e1e1c3838387060ec2547c40b06692a36023842a951700a42db4a1988522862544c1f3081a2a1e14681a0950b10a42b14a8185062a02541c409089529f6214802301b229f2540c403032529fe21481a894fb08e40408a25035129ee21a845094f310f40db4a4994920ce24edc32f13b61122538c05714e129de1be839a94eb00b41098a1094e700cc14081928357016c0d54a718132036c2d24a6f882e0682536c43308a129ae17e89ac94d327d42c78448872f102c1cb4a6193fe147252ec03d0121295603081410119293e1e58172949b108c0e881a884830904523c43913dd160e120858294870f3c1d4857a8a6f016452782370a6d289e17f83168ab30ff404c802f042e02bc2ac832e943b10bc203844c93ff284c502455388b2154a4eac401066126561fc8574931f08cc0d444d989b2032a2d2c2330b49262e16f81668b17162c4ca898b0396263a26cc4fb09b1264601e898d881627f24c4c8c7076105c61e581708b6b26cc0b645b380ae08cc21181a88b630fe4224452d80b2281421682330a5916960658a43035114b62b2852d0351162e2c58991038e26322c5c1cf03c226222c1c439036d16061e589b4868310f41a0409d82b60272098c067026115de0e68a26861b0b641864575884628722b4c04d14c1159e2428a5c8ac701445264553864a291a2a4c05d13a90a2618f8288834f05e44ff416182a205820b7c15302dd063e0bc818e832705e40c9416382a2058a0aec15102b9057e0a8815e82db054c0b6417b82f6069a19dc31f067506a60bd81a88a27154c28945018aa614022a3c5830b01) (ReplayFast.packedGroup 6 0x7bc0db453d862216c2227c44f115e0b2c15f82c50a7a06040c18225112a182c2e282130bd2217c1af82448bd3060c43682c515ee218c119860e8b8b05542f4818110d602a42e2453d90f60afc16580010c2e00ec1128861089e22bc29e88691166084c2cc85210a761e940db835906b622f44428487119521ee00086170076218445781d71155185e43088af02b6056400f8617039614e452888ac8c2f0c9c227861710e706dc45948619172113e02482cb075a0b14203844f085e10d4219824510be0d8a2adc55b065d217601d88d690b721e410988c887eb0fd443948599156074c4584853875a0ebc43a82131311213e449823311a90fd610988c4851b0fd455342418102289450c410d82b20554022828d028e04320efc1df11d1000600082411171213643688d911a614dc44447ab8a72112a34ec023005221ca120c2410092101c16582c50d3a2b1c12246c791660d1445a469d84820124203885f0d3a1ab6219844a8d3b0eb41b145b18b62187c34e82550d8d187e128825d0d4116c634b86ad04ce1a9a2d2ca09015d0906024851b04811656013802310d5146e2038a0c8483000445c412f85960b141af8243090500060248001025e0d3c1ac824106920d1c2ca424190b60d0c42c412f800222bc024812f04820d241a388770716146c1a788f28a370d6c0f1834f090e23144468213153e1244465438b869e23aa120c12f000222bc024884d10c2214c243821303ae2a7c290853b1196213c1ad885b06860d3c42c412f800222bc1658159058a056c4fd812f109a218442c84870686216c1ad884f0492036c11b86ac825f056c0ac89fb115e0b2c16281e306920d1c43988f311d6037c20e835b0492223404c804d0b4a21ec4684001915e21440f182410716008c06f85b100022bec30f40018b62214445782410716056c0ac89fb01be078c16582c506b6146c00084e509d626e42c887ab112e15a446c843d025d1eae2438a5f102a08dc446412f912e15a44f788d88003008c0008a63010204d4448804f025e220a30fc0df0046056c0ac89fb03c6055c47c88eb14be16442758001010204d4027812d114d16c642888af04820e2c011815b02b227ec0f185b10b2a0fe41af8359111e298c27389e5065d16c642888af04820e2c06f885c8717056c0ac89fb115e21cc2d8838b10f916c60ad815913f621cc45781e3083a297c3d5858d10ea284c529438b80520e2a120c8af10a2090424385b110d621f4013838b86b221d430f838a90ef0d3c439461f86be187a2d8c8af0482121c42881e30046037c43b835911790906457885103c6012444c802301be16c43d582408b6310840298855010213ac2c885b1069e231244cc8af03c621ac1fd87ab10ea10840298a488f570d643d5487795f609060f183ad075e26244aa8a9900a2013447c88d30482223a42ec023071521560298a9c8f570d6c45782cb058a092430f86a913ce238a30fc0dd01be218a2fcc05d0ae914de04c80db0a6d16660eb8a9e8b2b0d64475412f82b2055c1c6812e8b27014c02888df13c6233a2c3c1bd03ca077446d8a87118515660ac815b07de28ca29cc15902b62962231c4070895106e2058a7a87eb147c03e4049809222ba1c5c1e315f5012602488ba8503013c09b807c8433026406d80ae8093086402488f710a106de45a83431171012643481b70432008406f82810716012407a835f112503d6029848907ea078c1a3842115290126029831f01be085c01080990836118c4778049008e232444f817903aa064428e85210a46134427984eb015a03d403e446381be0d142ac441b89120fd40f183470842164c531438b80420d6406f821711ea12240f1838b0a4e14e4138823106be223c2d98a4711a50e2e1fa8159075a0ebc0ad89e513ea06444c489fb11d60d24197432b885e28f2140c1b7057e13242048a0c836f08641d683af13520b2c16281b7048a0a040de832b03aa078c1ab800b001a0b241d780490b0e2322195c281037a0b2c16281b7048a0eb41d789a90432002c00682c90836118c195838b03ae21742c3c435081606e41f98a45093d118e20d884d036e22f42428457046221642b385950b36295c2cc441b843200f414088bd08360e2c0eb81d311de239c51f88ec88370b2c16281b7043200ec2fc8281048a08c424281bd07fa115c23185950b3611f420d8a50850306dc10c80210502161c1c5821507fe284428e859b0c3e218401e88f28c3f08c416582c508ae121423e84270b3200f428d88ea8b330b2c162851b10b5161e19583568a7b00ec455449193ea14e21c5c38b009200f4429438b90b200ec462428185960b140db8245049208c410c802111e217e414083ff14221474290859b0a760e2c1388489090a23fc43e843506b623e402989d5068a28f4479438b85960b1411880df10fa146c22b848508fa109c43a428180420eb41d785f910d6233406f848504e214e429e859709d6159c462804711320e2c140807c871705640ab8135026e04b445041b791e206dc455428180a60d6c4c441b791fa23c414081bd10aa07540eb81b7086a2172140c28111e222f422b85f9090a0ffc0c885210b32118a141c3bf043d0a0647e82bf059608ac10c88f1117a12142fc83ad075e26a4010886b109a0ffc0ea8a110a3a26e43d5828110da014450c428188ae))) (q (q (ReplayFast.packedGroup 6 0x238c03581a900920b2c15f86970d1a07d411241a980920afc162820f08a607dc29e41a780422142097c8bb03be22ec20387aa80970eb442b81b1075a017c1b140219176008402581a708221b1a036c3530091012e45d804b080e1ab445a804b025e008c012806d0d3a16e4432406d917601b4097c06b1176012c28d805300fe012404084e5137222bc203812f158e0cdc30b88e3144104be0298049010213944dc800100d222f450c88ac804322bc45d804b004210d4231402183fa069c45d804b00fe04bc0028001008623444698345004223640d4842715422222097c459085e04ba0fec1a5034e22ec02581df800a0eb4231842f03630d8c0d4c2cb058a091442f41a7809610cc23188ba83431014539417982f2198c07e867282f3040407f865c823710cc231410d8302010400f40c981ba0202042c0ff032501b601483551165012e025806b86a622ea025c07f11760004024804b00d601b4034810d0a4a0214467886d004602042758591069e088a042c07f000201b4034810d117601ac292811b00ce012c024842302f21a74011802510de21d443380c910fa21942fc857707ee21c4042887e82f3108c000804b009201fc04084e5137229340bc82350b6e237a0bcc07f084601242db88f882370004025804911c221e446a88ff00460902086c35f00d9032643c886710da22041a3854880db01ac000804b009201fc45d80c900da23d446f888f10ea02640868a6309ca26e427b85b311a6032c118823711f222ec2098001002a11641c48a28821b0d241c5406d8002012c024807f00da0d1c2108a9b08420d1c03f886309a6077a039c3f9065d01b6000804b009201fc45d88e110f2224c01181a1010213944dc8073115201b446a842d0ac501ce45d88e1112621e400081a10a6e23fc024806b00ea045c0398439021a08c451c410d91760684025807f0046020427284f714cd032603580010096012403f88bb05960b140ab8a2b0b2a149404084e709ca27d450981a7063e0434118824300da06b406488e1119221e444988a902f22754109809909aa0f5c3b3811b0675032618f80490002012c03f85950102139427b8a1308420cec0d4888710d6228404c80c90236184426841a980920004025807f01021394509842106760c7c27b84e702f206a4445886f1146026426a811b019106a603f8421117625545458876834f23d446f8853034e231a086c10d009201fc2ca88bb00d6149457d800100ea07f40d8806d0092012c03f8595117601ac292808109ca284c27389f5002623844648879112622a455789d50a6e0a24477840311fe240c2a9890083430d1c1a2834f11dd04360358595009201fc086849111be2bec470410d809201fc3468a2b00921a2c12a869480d701d40008071021a07f4162806b0596090c025800500fe22ec1ac84110342235446088cf10da06a446841a18002012c0d088e511fe233443e88f303530d244aa41a18b2a28ac000804b0092068429584eb010209c411c87a103520fd41a4885a835323841a488dc834310a450c81a90472222a086c00100d601c4037804b009201d403f88bb034208041ac834f021a239446e88cf11162384437834914f9043603f810d0672225c4498889132a223219cc1df09ca13ac4dc8591044615a454288fe8447235446c8a5f11a1043603f88bb069e1a741388223069211a446888a5021a15a444e852b09d60a02111c69d11522354427822284e3224c1a4888c8447156447d84e5021a0a0444f41df94c621a20d0c1a111c221bc000806b111601c4467804b00fe22ec0ef8a7d06b223920efc349069e23720d0c00100d601c403f81a106b2238a0d0c2c5000201ac165807104860124346407f917606f430785e904e2182c111800100e206f430785e90c16088c000827100d217a41d6836308b2183c0de82c9075e09c421c81df154601fc0f181d511ea224c464805301ba104c111800110f200540028023013228a40d0819f051e083c24f843b0462032c27c84db043101fe30781bd0922228c46f88e10b26077421088c30672104c11185650002012443784ed000a008c03f8587026e226a0efc1df03ca078c46d41df83be238230bc84d119d183e0de84528447010411145e98bd22142305c8ab03ba22e2111c4130446067a2f4c60f115a018c2f481bd115e000430588588c1f17a445881c7115d17a62f48149116d182e111885c8bd306f404a45d383e629b20bdc1c9046604e45568a2502f5171601f80bc8ab700dc0484559937205ea29cc3c502dd149645c8349068e0e2a248c8e1068e237a234c34911d9113e0388a7884e309c446781e311a909c60e481d111c107c62cc81b7892209c20ccc2350a4a2862024c001115e21a406d80df110a017c4284001809200041a7844f05960afc0db82250332065c234818103ea14e42ac83f3064e156c0248001069e113c15f82cb036e08940cb8539033206042ac846907e60c9c0f881f5115e0b1418888730cae09bc32741b7809200041a7844f115e0564162815b036e0604209803b03ea068c00f83270b8a26b4439864f04ca189a2e2c327069e156e0ac815b10e6174a0dbc049069e22cc457800100920d3c22781bd10d2156c16582c5005e22ac1098aaf0a4213cc10c81b68ab722ac4598035080a156c55741b7910a217c1af835b048a) (ReplayFast.packedGroup 6 0xaac1738ad5137a00e41048275013e003c0028109006e053c0a583850265027e01c825705ce26f417e82ab15aa082413b89cd0b2a027c264846b0aa5027e01c859504ae129c2a9400f85ce0b9401c825705ce26f417e82ab15aa082413a82c7051602f40078a37013e0f1c048839b02660532104c209052d168e1e585d4852f171414b45958036003405e458793fa0d5a2c0c3c505f605b229cc2fb0a71156625c890d0eae134c2ac45719482283a28dc51b1065157612b824d85b6157204fc09f049909160c2818304890fce10583f28a6314c42d3455388fe12041f945378a6e1ea413487c68a6f098413687f685cb0d4c26442578a6e133c01c825705ca257a29bc03904ae0b9415582a9012a168c3dd41b5836a2b72269c767006e003c05e44b98c1e1c4a172c24905520c5a085c2e50215118e2858ae084af095c4de846300720c5c419851b12a511b61b783b088c7118c0f24469879617542ca446785a20c22231c46304ad0a5e14b8aa90525118e172865a852f0a4c20b8296862f134c408825b04a61fb2171c5bf0a320902153c9231242142425c89af063d0a6615380770279095e03f82db0cb6095a143c0bf0b01095e406803905f21e4c14382570a12195c2a942878cae1d92135c2ff1355076e0ed899884af26cc24841cf839e243c4a581d112c10926124825304ae1ea2124c7b104c21f3a0dac29115b106ce137895e833b1d5c16983070a9a142c2c3419b874624da0b8c4cf098d02361db808c824709ac3df826d1089027e4f18362812f048c0b8408d81fa058201cc03900ff16cc419403985c600e4154831105520b8c16082c3157e025a01cc7bb049200e417e8205011a119c236845d00fe270404f827703362854505893e8337092401c82fd040a023422e807f08c60aac12289e9033a01a43b3860b0a6d02361718227051e132201cc7bb04920aac01c8571036500e63b78249062e22bc3d282ab05c6168c0cd808d0986027c01c82990f8106ce3b781a5036a06cc234843500ee1eac143419b84921dbc3d282ab0b4602340cd80370451168e48685a300ee1bf2046c24914aa293c04643178f4a0c5a143c76f0dfa246c40f409f85c60a1c04f47a584920c3c3b7895e84930dc43d2419d840a10d40ce82488f830b8c0cd864e833b0b8c50a8a1d033a089a3d5c72308ee268a3d2c2e30cb607923b7c2570edd1e8606881708a6f243448b89c103ae0a1c4844243895e20f2110c2fb0485027e11082cc811b023415482ab101a1b1c3e0805f125603143c9408d85c60aa4155808d0f420894114809f101a1b1c3d2892b143a24fc29b47a1945e1d9c3d5880c811b0aac154819b011a1e843e0c5a30f751eae2d186c70a6e24aa2d1c2570b461c4a3d2c949125608e44ad47a18f621bf403b890d0edf09b440f4767806e023238ec09f145e08aa363c2570f751ab601b808e8d3b017c048868b800e035a0f2c80d1082195c3c941cf83ca073c0e6891683cb253c0f2890a8cbb0be4561465785ee195a327c03704490c5e171831684870814121846f017e11cc32785388cb70bfc188465980c6294232bc4770922193e4d88ad08c4f0f04201461780f204f2308c571057a2b4c571460f80ee01e43e0460b80ee01ec38e4299858e0a622f4c2650fcd16de2a6850b0a9116ce2c8826f1081165606889b48b27133c0864591899e257a2c3c163076e20e22bbc3c700e115a654983568acb0c2416887e68417082c22d44618b2e11822b1c2e7157d1566054891e8aa71fdc15f88488a931f9c15f88388a7b0afc40c45378f6203143b7420984120b32292c50b04ca153418442bb95a227c429c4125824a0aea248c3c50921047e091811e856b017c04840d181a228d20b7c2f702dd033e06980ce8217042c15a451b854a1c4a27bc12b02e513b6389883d02321e4a268c6590cb60fca124c24509a2092226ac2f30f25134e12d82650f9d06e603481b889a301a4528449f84ee0b32248c0c502dd1166171845888fb0d4c0b44469921a25240d9c0630365118e10282e30042270c1124459844e0a1c166426b84d609bc3e342e9817e26d205dc2e90176272a0b5c10705ca05aa21dc205044d10be0ea89d482f701440bd442787660dda209c1d712a9100e17c8ac487ef096c30f4281804a0a021fac031154d07760ee885487af015c4c7427382fe09ca1a6c32106990c7e1e2831e86e701942ad403380660dca037c06f152d0f0e0e585b2875f1214213823708ae11f21a0c155139d0aee1e582ba80e301c41a043ad82aa0bb4264846b08ca0ec41b683f286730bec4d989af06710e2e17f8af086730f1418f816d0956045c1c9431f85f6132a180c2d104ca0c1215fc3b715c10aee18080d502ed0a261de83ce84e315e41e74241878604640b6422384d20c320fec3bf07a2280c2bc8473136627a405f816e83bf272423883570452105454841bb879e280426541b186360f420d4c2c70576065411341a7848a092404d8abc825f01a40dd410d88e2131a036c051149901ae01a84050661012e0ac815b021900860d3802100ca01ac0004049811e02440a481fa80430084428804911760b2c162834f06a601b4000806300be090c097804b115d04be02f88848097018c43988ad04661aa2024c8bb080e2b1c45d851b004201fc16582c5048a012c09781a700be)) (q (ReplayFast.packedGroup 6 0x1134006819f06ba00545288247127e02fc30685c70c320c342f5427784ee0aae16f89d9137a0d4c15584c88b77176c2ea85c50b860bdc2e642778b7609dc32482ff05de176e2ea85c50b9a0a3c2ed4277855a09da2e2c5c50bcf0ef41e885790af626bc2858aef0c5e100c30e45d5876a0b942e2c5ef0bee195c2f345bb85c22b520a0c14902820e522dbc3bd15d916ce4cb81c5133d0fae01083eb115d16b6178830884b309644e343eb891222e21aec3e507d6120c1ae8649074a15e40ba832708b618022d3c32708b617ea2cac2df06210c36134830c8b270ed41698a3a8b0f0e7c4bd430d876a0c322b5c4a31389144e0ad851306ed15961d1832484930bd4124427f868a245a124c2cf049209fa2aec1550ba915664f083a48aaf0bd40dd44f785fe2a92271c2fd0b590ffe1ff84f6864b0c942718974864b155c1a1832512d1155e193896e8a9725a44b783451229152607e893689c70f941ef844a856f0ee41e840d982fa05fc15b407d81b201f2027c04f09c514f61fd844889c7009c09c81d9010500be02884e30aae00ba29bc957122a0374496402f87fa00ba197c3ff065d0cc601a8330865f08540e98a1081270524049402f805e0cba242c053004a04ec0414199890a06621f4c34907d114ce257880a8a3712bc3224131871a050c098409180c607ac04844f7842a2842279c3b305110a3e23b8a02813f0a3c04f421987ae0864279852889c7008c0e489f289ab0efc1e88a01063d134e3e186e900f21a5204ec2ff013912e626f857e86370c6c1d2449d874a0c6c13f449994020e9224ac2fb15850676167819c89230eec1e7447d85ae0582234c2f90375091616b8ab6841711fc10541fd85f607f20d3c245034d116e1e28ae487830f042b5412d825a2bca22ac2d902c508be0c1822e88770efc1e78579135e2b4215dc0c5057505be062816e85c70efc57541b383660b8c48380df12390836106845a87e70ef417a839b85a6135a1c4c2d902c10e161de82f505a2135a1a0c3bd05ea135a18bc3a506360c2a189c18106250746486895903a2252218ac2d302c50c4e0c28226860b1174010425185a20bd4128830886030c0439b825b0e610c0613282530e850ba617383e3099106ee1de81ba85cb0ed41d98678800f0bec1414005800e001406b42e381ba036c48242c980ca00ec048416d877e138c0b642c78382250215dc2f70505087e1df82f3043d0aae1f783df09510a9e154827a844b017c345808e8367247c48680d91255005e0a081728023005c00880d681db03b424d827a82470414112409d879213da01cc039013a048c4af4039836602744af8ab300710a5e17c84908367027429b895e813b06f404e81b31081089605b8164812f034404b801e83cb03fc4e2409d844a20cc04e8add0b5e0bb40f282fd06260ab4007840f02aa1e4c2548713051620f41e38a0685170bec1718ac282232b6457a8110844b0274112883284f30e24254422585be289a077c3cb02aa27341a080ef08d10436175810c8437065c10d42218032004c06b421b81720892104c49d06de09ea04ec09d0f7504ce17584710266272204ec00f013a06bc419882305ea0b3c1458306835f208c14f8832813b086c04e820905ba0bf40d7414f936626bc0a741af840a115423889cb087602e405a8793044206b40d786490302012c00f82cd04f2154c1f94209801e027410d82dd02ae0bf410282cd08aa08244e44293859e09fa10dc21b03c9095e17585928437095c00788331046086c40682cf04b60c24145c54d0a161d5c0ad883883f706040c181fa84af1eec00788230eae027440682dd050e0a2c38980fb001e095a148c197017208a2145c25f10810a1e17f89d084ff0bd40ce42498a9606d64d78ac2813b1f9c3ab809d1066099441982f50b6e159204ec7570f7606d40078823013a09a4420409d81520bf4170891f04fe0ab404e8249126909fe17e827785c20c42104c499095106d60f287e70eae08240da8811001e200c14f82f504fe0c020dac1b5001e208a0dac209062e0be41438203036a153416c8276850f0824419427f8a9a142c29e4277853e0c120dac0a9036909d62518376849303ec080871e841308243f3423d892a0f6c25842098eae0bfc00780a904121ed43d882490f8e080c17c823c84130b8400782091006207c134865b055a1bf407d8257821e24d2104c21b0152003c1298209104508f60da85bb0a6611dc201823d07720ba210dc2f91019082617f8203036a14cc4208477050e08f20dac2d902a2142c29782b702ba09fc10d419d853e0c1a04ec09d0b89056e16b83b7020205820a7c2fb057505362858160826708ac113809f808229ba01cc6c70ede1ec2007c25702ea003a01bc38512ad003e01b800f13b200e426789270fce02a43ab400f806e003c04f851b099e06d44b241098bd220ca04fc0a3001e00dc28d809f09aa067204fc833006f003c01c803713b2157415485370ab21f9a01bc2e70aba00dc56c829108fa132201bc039001e157415484d30a6e12e4486400f80fe00dc155800f137a00e43f387570f26152405482a6806f095c17e831505ce2b54155800f094e130c2c38569006e04241648292806f161c002810906ae29740a7814b070a0e6a007c07f137a0b9c12b803905562b54007815b05920a5a007c25705fa) (ReplayFast.packedGroup 6 0x26e450c806a80bb01244b9835b126206fc547892500ba01ae1ac898280bb10a45384049837e0174024806b032624641a2896d151e249410980df0656260c0cc834f1301064e216805d037e064c4b68035080a071429389f514ea0ffc492823586a626020e2ca1907ae260c1af893083272644024418986be260a035c337038901264bf804900d629842cc404992fe10b40df8189034a0d1c1a1891912da25e4035803d0092166402f851d126226e41eb406b92fe2494035834306a225b2040c02707f6139428e858d01022844134844880d70fec21681bf13fe14742aa858d089212244c08987069e25b401a806b0326128c110c4c3130907ee1e18930838b25cc0df8560830b0edc080837683030bb4264415f876e057a04dc051013505be03b8758805b00b4217413d875a0e92091c29f062d03161798240803300b42d28a108027016c50c859f12f9000600085ce80170ed41f94001800200644af84cf0003000409e82fd0c6605bc000813d05fa08841f683e70906060c00983ed07ce0bf4241860708ee0612000c00b00020bf414d400b82de0fb41f383e107e2002c31c86050cae1342005c16f00160bbc31980c50c0e06042f240c582de18cc1f683e7090608840c18013818a24a449782351255002e0b7822105c20fb41f381830016004c4e68483117a071409185fd077e2bb414d861a838b22b44428239117900361de800c8363097c0b34187876a138200cc299003105be0ab816e830b097c4ad4181876a0a3a0b3c3df018a145a091c5ed08ee17d206bc1b1060d02f61de84cc803300640b385c904ce176200cc5d10ca609a431240018032000431180d70c2602f41f383e10895035e17e8633049e0ae40c3818101ae048c14a830f12bd035e1f381bd07c2060c0c080d71325048e1f382fd0c66093c0de8185038a048c52289a482470c3c091418587ce06f41f081830302266c06bc30f08a2005a00cc00105fe17fc0fd800105fa004c00c82ff01ae06141f083f10c46173c12980c5095224ca0fdc00105fa18ca0c2c63b094618fa05ec2a903f500060c2818705c20b3400580130032055405e8000853706140c382dd06260c14166429988e20bac189416f85fe0b844e6416784ca09bc316413d82aa06140c382ed0599048e09181830302250c4a581bf12a5048e0c18181058e252208cc00f0d9503360f38658819304640b6409d88e6280a03bc6c3108201dc091883480ef1b0c420809d0f2a20ec1e28115013a1e541e2807705be15e42bf89b3135e13c40b780c9101e2b543de87e913be028c574883680ef1b0c04e87950e2a21041df82df02ce03cc1d285790af615f44d9856d0a0e13740b7880f05fa0a643de8a6b0b2a209414d8617108220ec1d9871505be059c07984a3054613041bd84bf027a107c01483f900ee276a04ec64b108205d440783a50af226bc57a865d107e13dc066809c87cb0eec08a43e38af604521efc3bf02dd0ee616980a90a4a1152091c83b09fa1fa418d83b906160ecc09182a50e29048e1dc82d10c9628ec3ca8ad90246276408180b3012d0ee612d8265101e1fa405dc471017503be17f80ee84470bd411143ad8af20cc64d78494819314e414b8ab515a102be1db81010a25026e0e48a18807f085c0574007813600fc0034085806227944fa8085066101f602680c880470134011807c873b039c13985030239001e00389b6813b001c04e42e9800e0ba204bc007012d047e003811e86bb001c3d04327800e154a067c007019d034600380d0834f001c0d34325800e0eb2095c00702550c3600383e2840f001c103401f800e007a171c9f713a50ade210853c855712241fe8035042a29a20e8c0db03a10a9e16983b505c6058a0afc0fd02bd0a7613784d68457001c1158227013627aa0f8c33d15c507460eb821303e1062e0c5821c8097001c0258000838707440e189170392253a0e1c1e30396242a003c1c3000e19241938643078e13cc22d857884f70b3c24e40078a36192400383bd09322b220e1c1c30c0109de1de8aca84830994233422f84de0c5a003c0070c79088e167829d060d070e0ab85a283530bec28a8240803b15e41d2400d84be0be42454007800e13f400640078c92001c31a83a50af226bc3268015877a100a003c00d06ba0f9400a81c3000e055c528800d040a0bf416e81a90599001e1ae800d13d202fc0e183e5002a001c52882fd001a0b74188835d0386081400e83ef054e07b41f582cc800f19242fb8609076a001a0edc2f9051d06a600e83ef04f611c40d441c385fa11ba06ac951130608e4498400d81aa070c00685650be50356324800d0386076c1da82230af6142c06a85cb05b202342eb40d58c9200340e181db076a088c2bd850b0af226cc57080d5078e0f2c31481c10bf5035632483b5044615ec2858ae10af2179c1ae83270b4e03541b14223851219220edc35d064e177c2f185dd0b820ed457082230a1602fc2bd82b706c5074e16c808c838715741dc800d0c920f2c1e3839d064a0e942f086030caa15e417d81190b69070617d82408037118c2bd40178b16005c0e981d7037e267200bc5b30382076a006c2ab001a0f7c13b819f07160bfc1f283ef079612dc00a801d001a006c0ba822f0a3618544a389510382070c4b1801712310aae32482ab0b7619241f283df04ee)))) (q (q (q (ReplayFast.packedGroup 6 0x257449284871576251c014ca750426148429d88cb0101009e012897f083a01aa011c02512fe00644b68023123200a401389e500e5009e4ae858f0abe139c00c896d00462464014802512fe078c52f807d130624c41b0897300a610844bc833b07d20df409a83a0804700644b6802512fe009c4a8802d12e61084011895d12f200c4019855f0b1e297c4c185831262016453b833a806700644b68979004e25440318031142e24e44ae8023004a25fc1fc859713ca27d40198985006a258c0a483190dce02144a3403580c600644b6802512fe0fe44e98947130e00ec20b819f14a2083c21c89830986121c52d89808063009c4a8802d12e62574012897f084200644b681e7128e0aac4c081eb0079008e012897f0046251c0eb895c8047009c4a88063004a25fc01d895d004625e2016c02712a2018c012897f12ba25e4016802f83ae008c01d8946805b009c4a889e312ba009c4a881e7128e07ac4b1897900c600944bf801912da0d644c18a4b14be0b8c49c4027804a25fc01381cb12b9009e4ae802712e600b42968930805b00944bf801912da0fe44ae802712e617e40c4402792ba00b40138930805b00644b6802512fe0fe402b81c4804f2574012897f003225b41fc8361130615d402d893b026225e2012c025004e2464016803112a100960168951005e258c0128947006a071c4ae4035805a009c48c803b056a103450a80d5048e1eb2017c027123207dc2294027805a254400c896d006a258c017834512e625740138947081a174a017c02d12a20124021893b006a258c016895100a200644b68029151207cc49c813712ba072404184e709ca27944dc8033013626144c1809f143a24940178980808700d44b1802d12a2010c0128947081a07cc4ae809b142a260a021c9790b5225cc01683ab12a100d6016895100a200644b68029039a013401a852b09d614fc0418979027224ec2d48042809b00644b68029005a25441a2897312f216a41ad893b12ba05ec4984035805a254402881cd009e01344b983590069013e0268973005a25441b0898301362572026c02d12a207345164043940a25ca01ac9511306035453f4025804a00b600c896d086a114c0de81ef03d207b448c894712ba258c014802d068a25cc4bc85a906b624ec4988139155a139c4fa8a8115062612016c04d127200644b6845303d2251c20281ef123207b44b1895d037a060c01a897300a600b4492804309ce27d402e4043803225b4014807d009e010a02ec01912da114c0f48947080a25740f78919006a25cc029802d124a00a40f68963065e08d201ac01912da114c0f78919005207b44b1895d03d2251c0de805d09ce27d41978a81006a260202ec01912da114c0f78919005225740de807d0101013600c896d08a607bc48c802903da258c4ae81e9128e06f409d804d0a4613ac556893102360d14242404d83b20682018c1f50091006600c80310b7225fa024c05d128d010e49d8007126100c600c8a8d130a12ec0188962807f15dc1c180708063006401883a312f100c60a38978804b01744a8401980322572011c1bd03c2024a00cc031128e106450d80191262046c48c802312fe24e40128031128e0d3c4c080f501be2aac492403d92c612ec01ac221130d00c600c8931004625fc49c80350062260401e858f13ea16641aa8924807b24644bf81d706b625cc01e8487031100c648c897f03ae00c424483ff13ea163c08d803d868e0ada01ac02712a225fc01e804912c607ac15a40199526251c0138951004625fc49c8031006a08c411b898300322604021891901ba00fa021c02312fe288c0248962807f008c4bf8a93128e075c49c803107fe148c2758489004e254414081dd127625cc037897880332a4c4a3802312fe075c1fd83550032249201ac0351232013406e803f13020d5449281d10826121c1a3898306b225ca01fc1d709120ffc10a81b6806b00fc01a8924807f075c1fd801981b602641098018806b00f40138951066a024420a8034804724e4043893112ba00fc4b9802312a2009c0c94023872e246406e8025009a26345498043128e24940ea82130132008c0658231089e07b44b1806d07ea147c55640238132009427c84fb09b627d427480ad031e03ec011403f92ba021c4988939151e2494015819912a22a3c492809901b6102c1a78981007e13bc27a859b0a460ebc4c18a15037a07a40c8894683332a3c492809901b6102c216834f1302085c01f821909de06f42cd8a15075e260a043c08703272a4c4a340938126258a043c93900ba25444ae8a8f06b624944b982130062021c48c81d501be014c20d81ed12c60a34036c13b0b7224e202ec02712b900d601a8962809326ec01ac4bb1309009e0138919009225cc01a896d072e25fc1fd8359069e260c4c08487042a115c0cc8931078611842934035806a06644984035806a01744928057009225cc0df83591306286429389f507fe08d202ec057009225cc0df8193155d009e02e896d004e01244b9806d010107162ba806a80bb01440248973037e01744bf81c514320f0c4c1836112610716013852713ea16641ff892506aa26020ccc04902370d6c4b9408186b624c2036c233009225cc0df819907fe2604036811b12fd01b602881bf08460d2403689b90101046e024811b12e5066602881938a3a) (ReplayFast.packedGroup 6 0xf1c0b3814506c5028612b8005055a0aa427e80f0811f0bbc50140658ae20192045c49f05610016002810c80970bfc094400584ae0014025806180c2275c10282dd0266086c1e3813680c3138c4eb8205078e041409980f5035a0282025c257000a0dc40ba803185fa11c4102803105ba0182018c47113ba02e416e8205044e082c17e81590096069c018848109c600fc5674061859a11641d183c7027204ec24d80ed09620cf41c8402f956224fa002c257000a022c02183c703be02e407a802f00c1022e12b82dd000a022c04a83c7011e0d8c239843702820c4417783a5017a15e2047c37303bd022e002825709ee06cc030c0a3078e114c05c80b506a203d400f833f020e018430881c280c31f0c3d781b10ed5010e34e838b0129001e0748ad8800b001c021806104ae0b7418882ff05860b042b1800500be0046238871c800b0044002811f0226052a030c043078e095c16e800706220b1416182c10ac604bc030806500cf022407a80a080cb0f1c047806515e610dc1b14061832e193a021c25705ba001c18882ff00c20014008806708e2010a030c257000e0b7418882c30582158c17f82c5025e01842b8808b02420282097c3c703660d4c09389c8823f059c579812f040210c408f4167857a047c2198200823f080408f81f8828b08040fc840d1419001e0038257055a0e8a021c2070085001e12b82ad055213f4087830f028a0d6c0b38129044a24dc003854b069e2a4c1a8822882530f1c0b98129005d059e1e38104828b0f1c12b82a9055a14dc4e4810507ba0f6c04784830495050e4ba894d0396255a09cc3c702720b3209dc209059904e6104838f07260cfc4f6413781ea00c205ec9af017904c613783408257096c2d6407d876a01f2093c227082e2ae208fc40d0895046e2ac815a81bf0abc06f8964820f041c08cc119068609fa08cc9710692244a083c96712d60d1c488410581720bac23889c906ae15a4199822d09520b2c50340f582b211b2078c3a3021e03bc49b40a1814202d400f40ef82f219e433480fb0d69038e12d826f0dfd037e06f82a5053e1c0206fc70d05462082050c0a1003d03561d2850101c5028610380a0819f16142a8819c8137049c04d40b788b615e41444035806a0b04078409f867e0e5204dc121003d004e41e801301061afc3aa83bd15da1f92009c83d0016004c17e808302ea026a009c083107a12cc3aa83b5002620fc0ed853281370ef41028755076a033c1e8408389fa002c06f80830d7e0b844ef80a3013e2b5404d8ad9016e051c4ab40b785fa165204fc4b3016e004c04f80d481bf13f435f883f0fca09a403940dd874a280400a40d58966004c3c881670a65033e2bc814f0f2102de425881b0cae1e72041c04d0015017625184c0801702dc35f80dd0016210c3b180cf05d60ed416983bd01060f442bd850b062a028c02e400b81ba1afc418826f04ae002c1de838515da035206ec4cf15ad036e22f818d043900f656c8105007a276206ac3b30ebd03462a38114800704742828002819f1fd43b180cd85ea0ed41dc400b80161cea065c4a301fe109a05bc07f0d7d02c61cf89a0815b02e4004409f8a66097c41f409b81361e9c13487c4813709b413087f4813312cc2998012812f0b74143404f888211dc027409380da277a048c2ad03fd021e1a6808680b302fc0bb401980b20062001c0590005021e02c83d8810b01642c4407980f2038a041c81d04b60d02040c265070901f6153859301b6087a039c39f12ad00f6058803c8013272423883b1092e0d5c20a89fd00120ca2038c2f504ba1444201406b82b6142c1f140598c8e0ef402c83b506460c841d485aa80030bfc1e4800109ed018e035844c808f0bb40238ae700c60592037c15507620dbc1b682ed067a0cfc0168ae700da05941ab8107081e12a2036c0b3016e007a035c409080e0602023c047151a10440c040598c8e17c456c83bd01e6190418e832300b1018e1aa818080bb11c44e54001800205ca02cc3b300b20dd202dcad913b22bd4059803c80b315b42d54057888212f201ec1030079014e25180ae80a30de41d3837a809f12342d08ad0809b0b7c0774049823220aa003c00700921b6c080871a809303ec07f875c800f1d2438280fd10510006000800680870004115403f80020ba201ec001012d00ee000811e806b00041ae403380020c9a018c001019d00be00080d0805b00041924029800204aa013c0010619007e000801e804b0b3c1a04023895e004a00cc05501321362009c95d002600944bf801912da008c1a48919068625cc032802f12f1004e012897f003225b4011834912320d0c4b983591306009c032802d12c600a44a3895d090e004c29385290b2e167425d8987130a130c4c084570ace24942ad81e7143e2542009c02512fe00644b68023069224641a189730052251c4ae835912f200c41c6893b0026254421e80cc806300944bf801912da008c1a1897300e225441ad81fa805300b44b18023003225b4012897f068625cc01389790692246445f80290286051449d893913a614744dc81ab007e2542014c023003225b4012897f068625cc1a4891900ca1ab4492895d004a25fc00c896d00460d0c4b9835913060fe42438028805b00944bf801912da008c1a48919068625cc1ac898300ca25e41fc81490d5a)) (q (ReplayFast.packedGroup 6 0x43412389e315c5043613e80e105b60434264845d08d600841e38128821b09f407084a7094a00ca085c14d0af503f61be802281e30b641da816081db0e043a940e784fa05d4070c0e1001a023400480ed01ce26cc2bc83e50e1d03b637284990c4d039e1ef866481c300340468009051602dc07840c78766052a05bc3b30139021e1be80ec801b0034009404f822a1e6c12c876c801b0384006808d137a04d402783b507660b9432b8760809f013c00282f7077e054c0ed808705761a8408a820305b20a0c0b685790a8a031c4d780e6810f0aec33d400d81c2003404683c7009e0ecc15d80b7074622dc0438674809f001402740b7878e03d44ef806d067e02da027c0650da21a7c3648255009d03de1de81db0d121de4576872e81c3023400480f107660382078c0dd0f3503860ed879480cf135c09b8066815b0ed41d9872c814f0ed41d98760801b002c002800c811f0eb4248408d8ff2007e00f80090efa02644de813500ae0efc1e7857b0a1615e44d9837d000a14e42c080550e82202431880370f95015e1da8056806f0b6422a80a702c200ac07b401f803e00dc400801f0dea0024145877a806f007c004877b077e001435187c915da1cfc013c3c7011d007e004877d003e009c0028098804f0efc0138115079e0ed43a240278af6142c3a087cb15de1a9200fc6f7003e0ecc404401f8efa0a2c17d8083050602fc0858a0308e60f1c0f8824b01ea00b4013801f08ca0832006c0f10b2100260068037001202343fd838b01310236135880680af0ecc3a24009801a00243518805074a15f426e83bd011a1cfc57687c900be272425784a100ae1ff2046c04d01590026056800d02ae023433083bd009a1b4c1da8aed07a21bac2bd800500be142c0a582b302c60f2c0518008811b026416d8001000a038434b867105ca0ef416c83cf0af6142c04686aa81c3001407083bd15da1f2a070c2db00021d02056c00d006e201a052c6d300772bb4375400d815a003401d838b009a029400940ad801a00dc410403b801a00ec27e805f014b0be406e80e10e9900ee006803b05f20294172828f0d7102961de80dd0fbe2bb43a6403b801a00dc01d804d0d6100ee026800d006e209c267825f024100360068037014a02b41c5803b002502b635d80a505f202b402f80e1876a052a056c0a5077a2bb43f040a584d626f43a7400d814a00dc00680ad076603743b040ad83b605ba006c04d015a19dc006875a815b02b41cf84fd099e03c44d040ad800a050a000c98b000205a2052c0a5076a0be40568a0308d211dc257805f0fe902961e58157010f0ec41b28005076a05441de82f9015a03845018469079e290c23c847b08ee15ec35086f30c56142c2b680fd02be0ddc1ba80a50926100404340ad85f20ef41da80ac81c3076c3f940ad879e2bb4501857b08ee142c36881d30cd500ee1da809c806f00dc01d86a305ea02b412087c900be12bc2ab83b509fa1cfa056c0370076153c2a384f30ffd00ee01b803b0d4901661d986aa807700dc0b2830301e200ec4de814480770c0c01d873106020b4417a83090a9e151c2798744807703341de82f502721f4201bc03b006e1aba01dc0370076016c0a4403b84b604ec0a080050796055c0868009015a2b7c05180b500760164070414182821ccc12881590a9d0506169831b025504ee12d82f10276017c1dd81370daa0a94117874c8277096c0a082a5061608bc2a7813b02b3151c279874a82831b540c386ec806f056401b81710606001400583bb137a0b941e781410af105c6178861f137a0ef4172813709ae0b44337414381e2050a01bc303024e0c0c1e5815701e2257c56f8173006e01ca0b3c14b00bd0596181812788e2049a0acc25b060616420a5c491036a15e20a4c25b028b0c0c0a1c4cf024105064d7827682770ed427087de82730ed4169829c801b003422e8126826f0ed41cd412f86720e1c030409b878e026c1cc405d8a860172073c0e705f60f1424a84cb023a12b4139850282530ec41b68032824f0b9c0b840f781ee000a090c3a3134100be1768acd005d047e0a989af0a8a0c7c256839c82270d9c029410782fa05fc2a240438792010a082c269158214c40c540e3820a1be40718660820b097412f8666808b1604022853881e300c42d840ed899e161a074c023010502f603b80150d49001e57a8006804712cc01140a185f6032204ec4af08d1006e00d83a4811f03d4088406785a21c92032c515052d01861e3845a8083128c0c240318062010202fc005002501160728018808700a40b940418082204c13487cc8083097c12987ee806309bc1fb82650fa100be0d180450082059200bc3c71571001612b800500c2001412b801700620dc200bc1750009004601781c2800b0044308800509fa0b94008805f08a60f1c12b806505ba019c0e7801700860b241b1831108e6023a02fc05f09fa0b92033c1430292070a032c0110c22004400280650746114c0a140658d260ecc02fc69503b61a32025c1db0d010046032825705ba012c02f80a106220bfc008404b80ca095c16e806700d211c4148804b0e39019e12b82dd01420c440fc82c3058a065423889c9078e049a032c0a100ca0af412b82dd062213f4177800505ca027457140658142095c16e83c706220b0c10d80bd00ce13dc03240bd8142) (ReplayFast.packedGroup 6 0xefc03680b3022a06ec2bd84ab0ada09d41b280688017002c02582df00360efc1d9800300561a6415d808b011a15e42bf8ad509aa13fc3d1804500f61f5a025c0030036027401780030e6901164d98581066e0dfc03087da805f0b5c022401b800600fc3b940038036000c09e8083078e01bc030801c8007006c0058ad902062764015802f00a2000c01f804b0f02080c3cd8269077a0be420184770b7a16fc29a84df0a8e01b411d848d009e02240d2843f0121012e3cd878b13b2028c16f823115aa01f4082845d03020f6c025405180061af2025c06304c5006e01f80030036012c1df8aed0ea5012e01f8003003619e405586d080371a1c056801b0e5900de1348956800700fc001804b001600dc015802f13b2028c56c80f305be0ecc02883bf057604542bc857b0a5e15042b6805d094615ac13a8067050a0da44d982bb01460b7c09a87b915aa205431b843b09aa14e42c0826901b6109423a80c3016e047202ec82d011a09a456a80d508a61ecc03a89450886051c4ba405195b203cc16f83b30f12128c1d2857b0a8203341428ad50ed5000e025800b006e00ac02e83b3077e0f342bf84f10af615b42bc89af13660aec0a98ad901e627640518047026a01dc16a84a3138a019c028832d05f614e42c08107000501de57482df02aa023456a84530f6e09a4220849501aa25d44b5808300ea0e1c08c405d801600dc015803f0f0a0ecc56c80f300ba0b7c3b48ad500ee076c3be404b801600dc16f83b3007e00ac02586850d660efc25183cf0af6150456c80f3050a1a4456a86cd03b61aa2034c33f0135012e0058037007e00ac56c80f305be012c35783bf15b203cc1d983cd0af226bc02e80bd05be2b54347404b87661a0c344805d0cfa2b540254037806e00ac01f806902361d42022c3b30202030201bc0cf0766006c01f802b008a034c06b816f07660efc1e68579135e2b4418f8425136614e406182d50af6054c17d80d90b020df409a826908ea0ecc1e6857b0ada019c2568441023a00dc281845f0109035e1d983bf079a15e44d7801b092a1d52069c01b0e8d01161de8044818b031439340cf807e00ac1d983bd019e0f3c2bd850b01a6056c33a40d38d7202ac33940cf8d06046c33640cd8efe076c3cc40698e921acc0348788818b16dc341407b80f611141a540c1877e042c1e74095829e09c203ec78115aa1db2035c2fb018d000e06080c30005019e251836b01f2109a02ec4a30542111c02e828480170e94033857900fa133c2d7846b15ba00ac0aa83310015019e01f878f00ce0e92005c0170015019e0628095007e15e42c28551019a26bc04a807d02aa0bb40158067001601ac16782f3061209bc3f440cd8b0a154401582930ee1031604a803f0cfe1a7c1df82f3022a00ac0678698812b0254062809500fa055401580cd01a30bb403340cd80160cc42bc83e504921ad204ac03f00560254066826502450256066826505a21e2c1de82f5012903363418687053e0b441d983bd05ea035a040c3b30101022e01581150fb101f606683b500fa00fc015808b0eea1f541df83d10af6142c0ad87ea8117033403e808b077e2bb401586b102361b12045c07d011503363a7807d81a6034403e803f005603343b8811b0eed034606880d30d36164c13386c281a30344069c0e101a600ac072873d0e6609bc1678a3b07661ce2072c0e101a6031618d80c481c300fc1de82f501a61c94168872f015a0a72069c67b0cde0b94133838481a300fc015868302361a1a05bc0850a0502ae1df83b5079e076c00cc579136616042bd850b076a0b640788455015603944d9815305f6041c00c408b807e00ac045409d80561f4a045c72b0f0e046c3cb406b84ee1f5202dc3b505a604c201fc05b00d600fc04585b70fc5022e01f86bc80d71d4c01fc08b077a01ac01f408b811602741c5874e813b0f2c04583b3077a1d3c17f8173079e045c2bc857301da1d52045c1750116002204ac30901a2153a045c2f507660ef4167830309ae0c0433a4067899e13142638055881e005a022caed0e5100fe0ba8008806f045425c848e805709f4015800d001200fc01b801f002226f405b872c807f09f4015801f05ee00dc0068011137a052c1d98752806f0ed413e802b001a027400f402b802226f40ba80370ee600ac01b8734805700dc01f83bf076a0f3c2bd850b07aa0c54015857913660f4c072807d0462188400c403f806e00fc3f04037808a05d401b80ad00ce1e52022c03702ea00444eb878e806f00dc02280950ea5011601b83b5011500de01b801113ae1d3a01bc037076a0efc118801115da0f3c2bc857b1366142c22a83890156275c3288044806f0ed4008813505f6052c1df83b5079e15ec28582d902a60a0c0b6805501b200da04ac3b305a228ec133816e80cf099c1de806681170efc1e7857b0a16115416c8579136609f4008813505e628ec10f83d3042201544d78ac3023d00662c080190a7101a61df8aec80cf0bd4033403f93ae0042019c0fd0e21004600884cf074625ea008c011004303f40094011821a09f407080e714d600440dc89e300d20f1c07a812c802309f40708a6b021a008406983a3012a114c008895712ea25dc48a848709a5008613e80e1047e29ac12682fd05b6120423f803f08ba11ac010808b0065043613e80e114d6))) (q (q (ReplayFast.packedGroup 6 0x602580010092002400580b9016a010c014810f00690026000804902ae0bac4e4847106ae01541998016800300540248157000202a401984b5004a0d9402940018092002c0ab80010066013c16b80fb096a057400e80248003007c0118157096a0d9400a8269009200b400482bf0a1e13c403c8000805b005413482d901f60574287850d09e215bc03c80410089008e0ab84b506ca01240058015005e00fc1db82bf020214342b78274803f002c01682d90092055c41280fb096a008c0ae801d86ca14342b78040801f001400a400b8716003c0248125003a002c00f801d024a0a4c2a6850b02b600ec005801d8716012400c804a80170bc4169804907160074183854d0a160014018815b00150156208842b0991007600e8049801a0052000c0010091014600084ec8073000401c404f80021bc2025c0010ead011e0008822808b0004423403f80021c7a01ec001107100ee0008818806f00043c9403380021f72018c0010d6d00be0008708805b0004391402b80021f9a012c0010fe1008e000884880370004420401995b2006c0a384fd001e005400c89568037007427e801b12a5007600081ae803700040848014803300042f4401580021b02008c0011019003e0008832801b0004007400b80021b3a004c001105d0016000807e8007090c000c0010056004400489d7024d0006006800b0002000c00d8019002a043c062878b0ee21524002839e8033006c0008003021e00341da83bd079e002c050805f00322bb43ec83a30a91006600580090462006434c401b800600341da83bd00160024385806315da016c376870303fa0092001c00d00160024001820500360bf40228785012e04ca00dc00b001a2084357805b1049003600087470017000407e8067077a002c0068753077a000407e8067021e002c02f867500021cd40b780ff04d224d2006c0010dad002e02f806700020ed41e7857b0a16091423e815b01de2bb43774001802a0004006801b026a009c0048001017604d404183a5073e000400d800b0af226cc0e08771006e1e32006c00b0002006c34186b505f60ecc0648283001a10ea005c00902ea00b4005801d01060004028879a803b002c04184fd003a008c1348001026a01ca00ec00100a21dda005c00b000206a4041801d078e018419f80f50125008e0048175004500360068082804700040178023010500be028828b0d0d00b60008023803604d4013400b8002002c041800100360554068400b826a021a000c009001602ec00080690022008c37680810e0d008e13d8001804601a438680010065008e07e808300d21b8c17d806900221c3c1d98022804b05d4370402385060034501401582ea0022005c00b00d2018a005c27d001205d400580670d7e19a432f83b308760bec141800d88e602fc016400b80d219a4035865e8013002c1e583bd002a008c006800b0012055c02b83d10af6142c12289bf001a015c00580090e8a03fc08a80470af5008e0058157001209f400a804d004613f4018803a8047002c00a804d077a003400486a70446153c2a381150d5500561de800b001a0054011802f004a017a017c03f01490096006837d0131008e00686a4802b0034005803d0dfe0134006800b007a002437c80e3004a0ecc37d400d874a002c0068023009a0f2c00481570af215ec4d7850b0ada005412280a70ec203fc1d8836504e9008e267800d026a002c004827d01bd003600680550016002402781db076a01ba006c00b001a000c02f838b00450036017804b00b2002c004800d0a9a142c1de82cf00e2015402e815b0e41016602a804b0db20ed402c404b84ae000a017c055005e199c1de800b00960022017c2f9005e000a02ac00b009a002c01e8055077a002403282cf00e204ac2a78547022a1c82032c03d0e2e0ecc02cc1db0e310156005804d077a002c00480690cce012e025866a808f15b413a403b826a133c56e85af00aa02c2017c07d00bd002e005802f0f360ecc3c182f9007603dc3cd83b302cd00ee005802f0f360ecc3c182f9077a055427e802b00061e3437281150af615b40a5879f078e01d2017c00b01ba1df2006c2cf0255002e017800b001a0bdc01d83df0a3216fc561403b807600bc005800d0da20bdc063403b805e002c032800d00160efc20185bf0a8e0f9435e402f827a017c001802f00b200ec1d98057004e205a01dc05f000602341df83d10af6142c023810f00da091401d406d811a1d1436980ff0335011e02f8003004e020a016c155078e07c412580f5008e00b4036805506ad0166032802f80ee016403d805f0006198435f86ab078e0bec04683bf01fe04540178a03050615ec3388473017e15b40aa81f1076200b41b28ada80f701640474077877e01ec03b86b880fb0b940a5407b80f61b44017816e80f70efc03bc499080501d61d88365019500f601e800280df0ecc36e406989fa000a033c05f0005018e008866280bb1b7c03886d280a30eec08a83b3094629940f2404f8dbe046c390404b859e01c2022c3bd076a0252000c2df0001007e0468802803704d4008400d84fa0032005c27d003d000e00187e30096055400d83bf0766000c0158ad901e6002c3ef84a3022a15e42bd856d05f60f0413a808306ca0f1c097400b8016012c00d83b309460bec56c80f30782020c08189d915ea) (ReplayFast.packedGroup 2 0xac13484b50006014449e400b85fa0124074859515b208f40a3813f0206027c049400582d60012004c039002900164ef8018800300040258037002a006c32b800500220bf40048013078e005400680470036195c008803d02b6128c28480af029e0d944d34009801a011c089803c80030084000804d001d)) (q (ReplayFast.packedGroup 1 0x6c118818108ee097c4ad8049146209e2002c00706a60012003c0210092009a001c01109fa06040058049030208f400d8155002a2b64088800701d6) (ReplayFast.packedGroup 0 0xa8009099e000402680050006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16139 : (runProg 6 (evenMask 217) (s16139,get4 s16139 0) p16139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h44 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u40 := (R u104 Z2030 104)
  have u100 := (R u104 (R u103 (R u102 Z2057 102) 103) 104)
  have u112 := (R u104 (R u103 (R u102 Z2058 102) 103) 104)
  have u120 := (R u104 (R u103 (R u102 Z2059 102) 103) 104)
  have u72 := (R u104 (R u103 (R u102 Z2060 102) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s16139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5515,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1040 u88 88),(R u49 Z2530 49),(R (R Z4208 u27 27) u91 91)⟩,⟨⟨Z164,Z6094,Z164,Z164⟩,Z1321,(R u103 Z2832 103),(R Z4770 u72 72)⟩,⟨⟨Z478,Z6662,Z478,Z478⟩,(R u93 Z1593 93),Z3399,(R (R Z4979 u27 27) u91 91)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7481 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z2212 u44 44),Z3762,(R Z5228 u106 106)⟩⟩,⟨⟨⟨Z35,(R (R Z5587 u27 27) u91 91),Z35,Z35⟩,Z1128,(R u49 Z2578 49),(R (R Z4321 u27 27) u91 91)⟩,⟨⟨(R Z244 u101 101),Z6238,(R Z244 u101 101),(R Z244 u101 101)⟩,(R u60 Z1428 60),Z2946,(R (R Z4809 u72 72) u120 120)⟩,⟨⟨Z542,(R (R Z6935 u16 16) u80 80),Z542,Z542⟩,(R u49 (R u1 Z1678 1) 49),Z3491,(R (R Z5038 u106 106) u120 120)⟩,⟨⟨Z933,(R (R (R Z7672 u44 44) u64 64) u88 88),Z933,Z933⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3826,Z5313⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5698 u27 27) u91 91) u112 112) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1193,(R u60 Z2645 60),(R (R (R Z4487 u27 27) u91 91) u106 106)⟩,⟨⟨Z302,Z6350,Z302,Z302⟩,(R u93 Z1489 93),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R (R (R Z4844 u27 27) u72 72) u91 91) u112 112)⟩,⟨⟨Z599,(R (R (R Z7399 u16 16) u80 80) u88 88),Z599,Z599⟩,(R Z1815 u100 100),Z3564,(R (R Z5103 u27 27) u91 91)⟩,⟨Z991,(R u63 (R u45 Z2394 45) 63),(R Z3976 u72 72),(R (R Z5377 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6014,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1213,(R Z2756 u62 62),(R Z4737 u72 72)⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z6470 u88 88),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,(R u126 (R u93 Z1530 93) 126),Z3337,Z4924⟩,⟨⟨(R Z694 u16 16),(R (R Z7438 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u103 Z2022 103),Z3645,(R (R Z5174 u106 106) u120 120)⟩,⟨Z1007,(R u113 Z2510 113),(R Z4084 u100 100),(R (R Z5443 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5525 u27 27) u91 91) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1082 93),(R u113 Z2550 113),(R Z4240 u120 120)⟩,⟨⟨Z175,Z6118,Z175,Z175⟩,Z1336,Z2853,(R (R Z4780 u72 72) u120 120)⟩,⟨⟨Z499,(R (R Z6779 u16 16) u80 80),Z499,Z499⟩,(R (R Z1630 u16 16) u64 64),Z3451,(R Z4986 u112 112)⟩,⟨⟨Z883,(R Z7489 u88 88),Z883,Z883⟩,Z2222,Z3767,(R Z5237 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5610 u100 100) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1144 u88 88),(R u49 Z2588 49),Z4348⟩,⟨⟨Z261,Z6270,Z261,Z261⟩,Z1450,(R (R Z2996 u106 106) u124 124),(R (R Z4816 u72 72) u100 100)⟩,⟨⟨Z551,(R (R Z7069 u16 16) u80 80),Z551,Z551⟩,(R u113 (R u65 Z1705 65) 113),Z3501,(R (R Z5061 u27 27) u91 91)⟩,⟨Z959,(R (R u45 Z2312 45) u61 61),Z3854,(R Z5322 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5843 u106 106) u112 112) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1198 u88 88),Z2651,(R (R (R Z4496 u27 27) u91 91) u112 112)⟩,⟨⟨Z321,Z6378,Z321,Z321⟩,(R u93 Z1494 93),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R (R Z4861 u72 72) u100 100) u106 106)⟩,⟨⟨Z611,(R (R (R Z7411 u16 16) u80 80) u88 88),Z611,Z611⟩,Z1834,Z3613,(R Z5117 u100 100)⟩,⟨Z995,(R u109 Z2421 109),(R Z3990 u72 72),Z5418⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6042 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1217,(R u102 Z2770 102),(R (R Z4744 u72 72) u106 106)⟩,⟨⟨(R u65 Z434 65),Z6510,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1534 93),Z3353,(R Z4948 u120 120)⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R (R Z7446 u16 16) u44 44) u80 80),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,(R u45 Z2089 45),Z3668,(R (R Z5196 u27 27) u91 91)⟩,⟨Z1019,(R u113 Z2515 113),Z4126,(R (R (R Z5450 u27 27) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5537 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1098,(R u113 Z2554 113),(R (R Z4265 u27 27) u91 91)⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z6142 u44 44),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,Z1349,Z2893,(R (R Z4789 u72 72) u100 100)⟩,⟨⟨(R Z509 u106 106),(R (R Z6783 u16 16) u80 80),(R Z509 u106 106),(R Z509 u106 106)⟩,(R (R Z1653 u80 80) u88 88),Z3456,(R (R Z4996 u27 27) u91 91)⟩,⟨⟨Z906,(R Z7506 u88 88),Z906,Z906⟩,Z2237,Z3799,(R (R Z5252 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5657 u27 27) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1148,(R u113 Z2603 113),(R (R Z4373 u27 27) u91 91)⟩,⟨⟨Z281,(R (R Z6306 u16 16) u80 80),Z281,Z281⟩,(R (R Z1463 u91 91) u124 124),(R (R (R Z3047 u91 91) u124 124) u127 127),(R Z4827 u72 72)⟩,⟨⟨(R Z562 u91 91),(R (R Z7080 u16 16) u80 80),(R Z562 u91 91),(R Z562 u91 91)⟩,Z1736,Z3534,Z5088⟩,⟨Z972,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z3866,(R Z5335 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5970 u16 16) u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1203,(R (R Z2678 u100 100) u124 124),(R Z4525 u106 106)⟩,⟨⟨(R u103 Z344 103),Z6410,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u29 Z1502 29),Z3317,(R (R (R Z4885 u72 72) u106 106) u120 120)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z7421 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u104 (R u102 Z1963 102) 104),Z3619,(R (R (R Z5128 u27 27) u91 91) u100 100)⟩,⟨Z999,(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z4006 u72 72),(R Z5427 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6058,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1224,(R u126 (R u102 Z2780 102) 126),(R Z4754 u72 72)⟩,⟨⟨Z455,Z6550,Z455,Z455⟩,(R u29 Z1555 29),Z3373,(R Z4961 u112 112)⟩,⟨⟨(R Z772 u80 80),(R (R Z7455 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,(R Z2133 u106 106),Z3715,Z5209⟩,⟨Z1029,(R u113 Z2519 113),(R (R Z4143 u27 27) u91 91),(R (R Z5489 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5567 u106 106) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1114,(R u113 Z2558 113),(R Z4300 u120 120)⟩,⟨⟨(R u1 Z195 1),Z6178,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1358,(R u113 Z2928 113),(R Z4800 u72 72)⟩,⟨⟨Z519,(R (R Z6791 u16 16) u80 80),Z519,Z519⟩,(R (R Z1657 u80 80) u88 88),Z3465,(R Z5008 u120 120)⟩,⟨⟨Z922,(R Z7572 u88 88),Z922,Z922⟩,Z2241,Z3813,(R (R Z5273 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5688 u27 27) u91 91) u106 106) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1167,(R u113 Z2614 113),(R Z4402 u112 112)⟩,⟨⟨(R u102 Z292 102),(R (R Z6326 u16 16) u80 80),(R u102 Z292 102),(R u102 Z292 102)⟩,(R u93 Z1484 93),(R u60 Z3056 60),(R (R Z4834 u72 72) u120 120)⟩,⟨⟨Z573,(R (R Z7200 u16 16) u80 80),Z573,Z573⟩,(R Z1788 u39 39),Z3546,(R Z5095 u106 106)⟩,⟨(R Z986 u91 91),Z2382,Z3881,(R (R (R Z5353 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5990,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1208,(R u113 Z2708 113),(R (R Z4694 u112 112) u120 120)⟩,⟨⟨Z354,Z6434,Z354,Z354⟩,(R u29 Z1508 29),Z3321,Z4910⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u104 (R u103 Z2009 103) 104),Z3635,(R (R (R Z5134 u27 27) u91 91) u120 120)⟩,⟨Z1003,(R u49 Z2505 49),(R (R Z4034 u72 72) u120 120),(R Z5436 u106 106)⟩⟩,⟨⟨⟨Z159,Z6078,Z159,Z159⟩,(R u93 Z1299 93),(R u63 Z2802 63),(R (R Z4761 u72 72) u106 106)⟩,⟨⟨Z469,Z6586,Z469,Z469⟩,(R u63 (R u29 Z1568 29) 63),Z3384,Z4968⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2160 u44 44),Z3758,(R Z5218 u120 120)⟩,⟨(R Z1036 u88 88),(R u49 Z2525 49),Z4194,(R (R Z5509 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5516 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u29 Z1044 29),(R u49 Z2531 49),(R Z4216 u100 100)⟩,⟨⟨Z165,Z6106,Z165,Z165⟩,Z1322,(R (R Z2835 u120 120) u127 127),(R Z4771 u72 72)⟩,⟨⟨Z486,Z6666,Z486,Z486⟩,Z1606,Z3424,Z4980⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7484 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2217,Z3763,(R Z5231 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5593 u27 27) u91 91) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1140,(R u49 Z2579 49),(R (R Z4322 u27 27) u91 91)⟩,⟨⟨Z247,(R Z6246 u88 88),Z247,Z247⟩,(R u60 Z1429 60),(R u60 Z2962 60),(R Z4813 u72 72)⟩,⟨⟨Z543,(R (R Z6943 u16 16) u80 80),Z543,Z543⟩,(R u49 (R u1 Z1679 1) 49),Z3495,(R (R Z5047 u112 112) u120 120)⟩,⟨⟨Z934,(R Z7674 u88 88),Z934,Z934⟩,(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),Z3829,Z5314⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5739 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1195 u88 88),(R u60 Z2646 60),(R (R (R Z4488 u27 27) u91 91) u106 106)⟩,⟨⟨Z305,(R Z6354 u88 88),Z305,Z305⟩,(R u93 Z1490 93),(R u126 Z3195 126),(R (R (R (R Z4845 u27 27) u72 72) u91 91) u120 120)⟩,⟨⟨Z600,(R (R Z7400 u16 16) u80 80),Z600,Z600⟩,Z1821,Z3570,Z5104⟩,⟨Z992,(R u45 Z2395 45),(R Z3984 u72 72),(R (R Z5378 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6030,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,(R Z2757 u38 38),(R Z4738 u72 72)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z6474 u88 88),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,(R u93 Z1531 93),Z3339,(R (R Z4925 u27 27) u91 91)⟩,⟨⟨(R Z695 u16 16),(R (R Z7442 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u103 (R Z2029 u101 101) 103),Z3649,(R Z5179 u120 120)⟩,⟨Z1008,(R u113 Z2512 113),(R Z4108 u120 120),(R (R (R Z5447 u27 27) u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5526 u27 27) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1083 93),(R u113 Z2551 113),Z4254⟩,⟨⟨Z181,(R Z6122 u88 88),Z181,Z181⟩,Z1343,(R (R Z2864 u40 40) u64 64),(R Z4784 u72 72)⟩,⟨⟨Z502,(R (R Z6780 u16 16) u80 80),Z502,Z502⟩,(R (R Z1631 u16 16) u64 64),Z3452,(R Z4987 u120 120)⟩,⟨⟨Z894,Z7490,Z894,Z894⟩,Z2223,Z3773,(R Z5240 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5612 u100 100) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1145 u88 88),(R u49 Z2589 49),(R Z4353 u120 120)⟩,⟨⟨Z264,(R (R Z6294 u16 16) u80 80),Z264,Z264⟩,Z1451,Z2999,(R (R Z4819 u72 72) u106 106)⟩,⟨⟨Z556,(R (R (R Z7070 u16 16) u80 80) u88 88),Z556,Z556⟩,Z1712,Z3505,Z5062⟩,⟨(R Z960 u27 27),(R u109 Z2318 109),Z3860,(R Z5323 u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5853 u112 112) u120 120),Z88,Z88⟩,(R Z1199 u88 88),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z4498 u27 27) u91 91) u120 120)⟩,⟨⟨(R Z323 u39 39),Z6382,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u93 Z1496 93),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z4863 u72 72) u100 100) u112 112)⟩,⟨⟨(R Z612 u80 80),(R (R Z7412 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R Z1843 u40 40) u44 44),Z3614,(R Z5120 u106 106)⟩,⟨Z996,(R u109 (R u103 Z2423 103) 109),(R Z3992 u72 72),(R (R Z5419 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6046,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1218,(R u126 (R u102 Z2777 102) 126),(R (R Z4747 u72 72) u120 120)⟩,⟨⟨(R u65 Z441 65),Z6534,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u126 (R u93 Z1535 93) 126),Z3357,Z4952⟩,⟨⟨(R Z722 u110 110),(R (R Z7447 u16 16) u80 80),(R Z722 u110 110),(R Z722 u110 110)⟩,(R u45 Z2090 45),Z3707,(R Z5198 u100 100)⟩,⟨Z1023,(R u113 Z2516 113),Z4128,(R Z5457 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5538 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1107,(R u113 Z2555 113),(R (R Z4266 u27 27) u91 91)⟩,⟨⟨(R Z191 u100 100),Z6146,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1354,(R u49 Z2895 49),(R (R Z4792 u72 72) u106 106)⟩,⟨⟨(R Z510 u106 106),(R (R Z6784 u16 16) u80 80),(R Z510 u106 106),(R Z510 u106 106)⟩,(R Z1654 u88 88),Z3458,(R (R (R Z4997 u27 27) u91 91) u112 112)⟩,⟨⟨Z907,(R (R Z7511 u64 64) u88 88),Z907,Z907⟩,Z2238,Z3800,(R (R (R Z5253 u27 27) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5658 u27 27) u91 91) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1154,(R u113 Z2604 113),(R (R Z4374 u27 27) u91 91)⟩,⟨⟨(R u102 Z282 102),(R (R Z6310 u16 16) u80 80),(R u102 Z282 102),(R u102 Z282 102)⟩,(R u29 Z1468 29),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z4828 u72 72) u100 100)⟩,⟨⟨(R Z564 u91 91),(R Z7115 u88 88),(R Z564 u91 91),(R Z564 u91 91)⟩,(R u102 Z1757 102),Z3538,Z5089⟩,⟨(R Z983 u91 91),(R u45 Z2330 45),Z3868,(R Z5342 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5974,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1204,(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z4538 u120 120)⟩,⟨⟨(R u103 Z345 103),Z6414,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u29 Z1503 29),Z3318,Z4907⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u104 (R u102 Z1966 102) 104),Z3620,(R (R (R Z5131 u27 27) u91 91) u106 106)⟩,⟨Z1000,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R Z4010 u72 72) u100 100),(R (R Z5431 u27 27) u91 91)⟩⟩,⟨⟨⟨Z139,Z6062,Z139,Z139⟩,(R Z1278 u27 27),Z2787,(R Z4755 u72 72)⟩,⟨⟨Z459,Z6554,Z459,Z459⟩,(R u29 Z1556 29),Z3375,(R Z4962 u120 120)⟩,⟨⟨(R Z773 u80 80),(R (R Z7459 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,Z2156,Z3716,(R (R Z5210 u27 27) u91 91)⟩,⟨Z1030,(R u113 Z2521 113),(R Z4152 u100 100),(R (R Z5490 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5572 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1116,Z2575,Z4314⟩,⟨⟨(R u65 Z221 65),(R Z6186 u88 88),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1413,(R u113 Z2934 113),(R (R (R Z4801 u27 27) u72 72) u91 91)⟩,⟨⟨Z525,(R Z6823 u88 88),Z525,Z525⟩,(R (R Z1658 u80 80) u88 88),Z3467,(R (R Z5014 u100 100) u106 106)⟩,⟨⟨Z926,(R (R Z7577 u64 64) u88 88),Z926,Z926⟩,(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),Z3818,(R (R Z5294 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5689 u27 27) u91 91) u106 106) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1170,(R u113 Z2616 113),(R (R Z4422 u27 27) u91 91)⟩,⟨⟨(R u102 Z293 102),(R (R Z6330 u16 16) u80 80),(R u102 Z293 102),(R u102 Z293 102)⟩,(R u93 Z1485 93),(R u60 Z3067 60),(R (R (R Z4838 u27 27) u72 72) u91 91)⟩,⟨⟨Z579,(R (R Z7305 u16 16) u80 80),Z579,Z579⟩,Z1789,Z3547,Z5096⟩,⟨(R Z988 u91 91),(R u45 Z2383 45),Z3882,(R (R (R Z5358 u27 27) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5994,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1209,(R (R Z2731 u101 101) u125 125),(R (R Z4696 u112 112) u120 120)⟩,⟨⟨Z356,(R Z6450 u88 88),Z356,Z356⟩,(R u93 Z1527 93),Z3323,(R Z4911 u100 100)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u104 (R u103 Z2010 103) 104),Z3639,(R Z5144 u120 120)⟩,⟨Z1004,(R u113 Z2506 113),(R (R Z4036 u72 72) u120 120),Z5437⟩⟩,⟨⟨⟨Z160,Z6082,Z160,Z160⟩,(R Z1304 u91 91),(R u63 Z2805 63),(R (R Z4764 u72 72) u120 120)⟩,⟨⟨Z471,(R Z6630 u44 44),Z471,Z471⟩,(R u63 (R u29 Z1569 29) 63),Z3385,(R Z4972 u106 106)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z2162 u44 44),Z3759,Z5222⟩,⟨(R Z1037 u88 88),(R u49 Z2526 49),Z4196,Z5510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5517 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1070 93),(R u49 Z2532 49),(R Z4234 u112 112)⟩,⟨⟨Z166,(R (R Z6110 u16 16) u80 80),Z166,Z166⟩,Z1333,Z2844,(R (R Z4774 u72 72) u100 100)⟩,⟨⟨Z496,(R (R Z6716 u16 16) u80 80),Z496,Z496⟩,(R Z1627 u16 16),Z3427,(R Z4981 u100 100)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7486 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2219,Z3764,(R (R Z5235 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5594 u27 27) u91 91) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1142 u88 88),(R u49 Z2586 49),Z4326⟩,⟨⟨Z249,Z6254,Z249,Z249⟩,(R u60 Z1432 60),(R u126 Z2979 126),(R (R (R Z4814 u27 27) u72 72) u91 91)⟩,⟨⟨Z545,(R (R Z6944 u16 16) u80 80),Z545,Z545⟩,(R u113 (R u65 Z1695 65) 113),Z3498,Z5058⟩,⟨⟨Z936,(R (R Z7677 u64 64) u88 88),Z936,Z936⟩,(R u45 Z2297 45),Z3830,(R Z5317 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5743 u112 112) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1196 u88 88),Z2647,(R (R Z4492 u27 27) u91 91)⟩,⟨⟨Z308,Z6362,Z308,Z308⟩,(R u93 Z1491 93),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R Z4852 u72 72) u106 106)⟩,⟨⟨Z606,(R (R Z7405 u16 16) u80 80),Z606,Z606⟩,Z1822,Z3589,(R Z5108 u106 106)⟩,⟨Z993,(R u63 (R u45 Z2398 45) 63),(R Z3986 u72 72),(R Z5404 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6034,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1215,(R u126 (R u102 Z2768 102) 126),(R (R (R Z4739 u27 27) u72 72) u91 91)⟩,⟨⟨(R u1 Z408 1),(R Z6478 u88 88),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1532 93),Z3351,(R Z4933 u120 120)⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,Z2083,Z3651,(R (R Z5183 u112 112) u120 120)⟩,⟨Z1009,(R u113 Z2513 113),Z4122,(R (R Z5448 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5527 u27 27) u91 91) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1088 93),(R u113 Z2552 113),Z4256⟩,⟨⟨(R Z188 u72 72),Z6130,(R Z188 u72 72),(R Z188 u72 72)⟩,Z1347,(R (R Z2865 u40 40) u64 64),(R Z4785 u72 72)⟩,⟨⟨Z506,(R (R (R Z6781 u16 16) u80 80) u88 88),Z506,Z506⟩,(R (R Z1632 u16 16) u64 64),Z3454,(R (R Z4991 u27 27) u91 91)⟩,⟨⟨Z901,Z7495,Z901,Z901⟩,Z2224,Z3793,(R Z5243 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5613 u100 100) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1146,(R u49 Z2591 49),(R Z4354 u120 120)⟩,⟨⟨Z268,(R (R Z6298 u16 16) u80 80),Z268,Z268⟩,Z1456,(R u63 (R u60 Z3000 60) 63),(R (R Z4822 u72 72) u120 120)⟩,⟨⟨(R Z559 u91 91),(R (R (R Z7075 u16 16) u44 44) u80 80),(R Z559 u91 91),(R Z559 u91 91)⟩,Z1727,Z3506,(R Z5066 u106 106)⟩,⟨Z968,(R u109 Z2321 109),Z3861,(R (R Z5328 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5954,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1200,(R (R Z2676 u120 120) u124 124),(R (R (R Z4500 u27 27) u91 91) u120 120)⟩,⟨⟨(R u103 Z341 103),Z6386,(R u103 Z341 103),(R u103 Z341 103)⟩,(R (R u93 Z1499 93) u125 125),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z4864 u72 72) u100 100) u120 120)⟩,⟨⟨(R Z613 u80 80),(R (R (R Z7416 u16 16) u44 44) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,(R (R Z1894 u38 38) u39 39),Z3615,(R Z5123 u120 120)⟩,⟨Z997,(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z3996 u72 72),Z5420⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6050,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1220,(R u126 Z2778 126),(R Z4751 u72 72)⟩,⟨⟨(R u65 Z446 65),(R Z6542 u44 44),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u126 (R u93 Z1536 93) 126),Z3359,Z4953⟩,⟨⟨(R Z747 u16 16),(R (R Z7451 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u109 Z2121 109),Z3708,(R Z5201 u106 106)⟩,⟨Z1024,(R u113 Z2517 113),Z4134,(R Z5459 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5547 u100 100) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1108,(R u113 Z2556 113),(R (R Z4268 u27 27) u91 91)⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z6150,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,Z1355,(R u113 Z2921 113),(R (R Z4795 u72 72) u120 120)⟩,⟨⟨(R Z511 u106 106),(R (R (R Z6786 u16 16) u44 44) u80 80),(R Z511 u106 106),(R Z511 u106 106)⟩,(R Z1655 u80 80),Z3460,(R (R (R Z4998 u27 27) u91 91) u120 120)⟩,⟨⟨Z920,Z7516,Z920,Z920⟩,Z2239,Z3810,(R (R (R Z5254 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5659 u27 27) u91 91) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1155,(R u113 Z2605 113),(R (R Z4376 u27 27) u91 91)⟩,⟨⟨(R u102 Z283 102),(R (R Z6314 u16 16) u80 80),(R u102 Z283 102),(R u102 Z283 102)⟩,(R u29 Z1470 29),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z4831 u72 72) u106 106)⟩,⟨⟨Z565,(R (R (R Z7190 u16 16) u80 80) u88 88),Z565,Z565⟩,(R (R Z1762 u100 100) u106 106),Z3540,(R (R Z5090 u27 27) u91 91)⟩,⟨(R Z984 u91 91),(R u45 Z2333 45),Z3875,(R Z5347 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5978,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1205,(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z4568 u100 100)⟩,⟨⟨(R u103 Z346 103),Z6426,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u29 Z1505 29),Z3319,Z4908⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u102 Z1969 102),Z3632,(R (R Z5132 u27 27) u91 91)⟩,⟨Z1001,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R Z4012 u72 72) u100 100),Z5432⟩⟩,⟨⟨⟨Z141,Z6066,Z141,Z141⟩,(R u93 Z1286 93),(R u63 Z2789 63),(R (R (R Z4756 u27 27) u72 72) u91 91)⟩,⟨⟨Z460,Z6578,Z460,Z460⟩,(R u63 (R u29 Z1557 29) 63),Z3378,Z4966⟩,⟨⟨(R Z774 u80 80),(R (R (R Z7468 u16 16) u44 44) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z2158 u44 44),Z3735,Z5211⟩,⟨Z1031,(R u49 Z2523 49),(R Z4174 u120 120),(R Z5495 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5573 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1118,(R u49 Z2576 49),Z4316⟩,⟨⟨(R u65 Z226 65),Z6194,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1425,(R u113 Z2939 113),(R Z4802 u72 72)⟩,⟨⟨(R Z536 u27 27),(R (R Z6886 u16 16) u80 80),(R Z536 u27 27),(R Z536 u27 27)⟩,(R u49 (R u1 Z1669 1) 49),Z3488,(R (R Z5016 u100 100) u112 112)⟩,⟨⟨Z927,Z7582,Z927,Z927⟩,(R (R (R Z2290 u100 100) u106 106) u112 112),Z3821,(R Z5298 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5693 u27 27) u91 91) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1172,(R u113 Z2617 113),(R (R Z4472 u27 27) u91 91)⟩,⟨⟨(R Z294 u72 72),(R (R Z6334 u16 16) u80 80),(R Z294 u72 72),(R Z294 u72 72)⟩,(R u93 Z1486 93),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R (R (R Z4842 u27 27) u72 72) u91 91) u106 106)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z7341 u88 88),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R u103 Z1808 103),Z3550,(R Z5098 u120 120)⟩,⟨Z989,(R u63 (R u45 Z2385 45) 63),Z3884,(R (R (R Z5359 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6006,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1210,Z2734,(R Z4733 u72 72)⟩,⟨⟨Z359,(R Z6454 u88 88),Z359,Z359⟩,(R u93 Z1528 93),Z3333,(R Z4914 u106 106)⟩,⟨⟨(R Z692 u16 16),(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z692 u16 16),(R Z692 u16 16)⟩,(R u104 (R u103 Z2011 103) 104),Z3642,(R (R Z5150 u100 100) u106 106)⟩,⟨Z1005,(R u113 Z2507 113),Z4052,(R Z5438 u112 112)⟩⟩,⟨⟨⟨Z162,Z6086,Z162,Z162⟩,Z1307,(R Z2810 u39 39),(R Z4768 u72 72)⟩,⟨⟨Z472,Z6654,Z472,Z472⟩,(R u93 Z1581 93),Z3393,(R Z4974 u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7475 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2189,Z3760,(R (R Z5223 u27 27) u91 91)⟩,⟨(R Z1038 u88 88),(R u49 Z2528 49),Z4198,(R Z5511 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5521 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u93 Z1076 93),(R u113 Z2549 113),(R Z4238 u120 120)⟩,⟨⟨Z167,Z6114,Z167,Z167⟩,Z1335,Z2847,(R (R Z4777 u72 72) u106 106)⟩,⟨⟨Z497,(R (R Z6733 u16 16) u80 80),Z497,Z497⟩,(R (R Z1629 u16 16) u64 64),Z3434,(R Z4984 u106 106)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2220,Z3765,Z5236⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5604 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1143 u88 88),(R u49 Z2587 49),(R Z4332 u100 100)⟩,⟨⟨Z255,Z6258,Z255,Z255⟩,(R u60 Z1433 60),(R u126 Z2990 126),(R Z4815 u72 72)⟩,⟨⟨Z547,(R (R (R Z6945 u16 16) u64 64) u80 80),Z547,Z547⟩,(R u113 (R u65 Z1701 65) 113),Z3500,Z5060⟩,⟨(R Z957 u27 27),(R u45 Z2298 45),Z3832,Z5321⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5769 u100 100) u106 106) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1197 u88 88),(R u60 Z2648 60),(R (R (R Z4495 u27 27) u91 91) u112 112)⟩,⟨⟨Z317,Z6366,Z317,Z317⟩,(R u93 Z1493 93),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R (R Z4855 u72 72) u120 120)⟩,⟨⟨Z607,(R (R Z7409 u16 16) u80 80),Z607,Z607⟩,Z1828,Z3591,(R (R Z5115 u27 27) u91 91)⟩,⟨Z994,(R u109 (R u103 Z2419 103) 109),(R Z3988 u72 72),(R (R Z5408 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6038,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1216,(R u126 Z2769 126),(R Z4740 u72 72)⟩,⟨⟨(R u1 Z420 1),Z6494,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u126 (R u93 Z1533 93) 126),Z3352,(R Z4942 u100 100)⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R Z7444 u16 16) u80 80),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,(R u45 Z2084 45),Z3656,Z5193⟩,⟨Z1018,(R u113 Z2514 113),Z4124,(R (R (R Z5449 u27 27) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5528 u27 27) u91 91) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1095,(R u113 Z2553 113),Z4258⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z6134,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,Z1348,(R (R Z2866 u40 40) u64 64),(R (R (R Z4787 u27 27) u72 72) u91 91)⟩,⟨⟨(R Z508 u106 106),(R (R Z6782 u16 16) u80 80),(R Z508 u106 106),(R Z508 u106 106)⟩,Z1639,Z3455,(R (R (R Z4995 u27 27) u91 91) u106 106)⟩,⟨⟨Z904,(R Z7501 u88 88),Z904,Z904⟩,Z2236,Z3794,(R (R Z5247 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5633 u106 106) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1147 u88 88),(R u113 Z2602 113),(R Z4356 u120 120)⟩,⟨⟨(R Z270 u38 38),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z270 u38 38),(R Z270 u38 38)⟩,(R (R Z1462 u91 91) u124 124),(R u63 (R u60 Z3005 60) 63),(R (R (R Z4826 u27 27) u72 72) u91 91)⟩,⟨⟨Z560,(R (R Z7078 u16 16) u80 80),Z560,Z560⟩,(R Z1735 u38 38),Z3528,(R Z5069 u120 120)⟩,⟨Z969,(R u109 Z2324 109),Z3864,(R Z5330 u100 100)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5958,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1202,(R (R Z2677 u100 100) u120 120),(R Z4516 u100 100)⟩,⟨⟨(R u103 Z342 103),(R Z6402 u88 88),(R u103 Z342 103),(R u103 Z342 103)⟩,(R u29 Z1501 29),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R (R Z4884 u72 72) u106 106) u112 112)⟩,⟨⟨(R Z617 u80 80),(R (R Z7417 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u104 (R u102 Z1962 102) 104),Z3618,(R (R Z5127 u27 27) u91 91)⟩,⟨Z998,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z4002 u27 27) u72 72) u91 91),(R Z5426 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6054 u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1221,(R u102 Z2779 102),(R Z4753 u72 72)⟩,⟨⟨(R u65 Z447 65),Z6546,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1553,Z3372,(R Z4959 u106 106)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z7454 u16 16) u44 44) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u109 Z2122 109),Z3710,(R Z5203 u112 112)⟩,⟨Z1025,(R u113 Z2518 113),Z4136,(R Z5460 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5566 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1111,(R u113 Z2557 113),(R Z4276 u100 100)⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z6154,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,Z1356,(R u113 Z2927 113),(R Z4799 u72 72)⟩,⟨⟨Z512,(R (R Z6787 u16 16) u80 80),Z512,Z512⟩,(R (R Z1656 u80 80) u88 88),Z3464,(R Z5005 u106 106)⟩,⟨⟨Z921,(R Z7567 u88 88),Z921,Z921⟩,Z2240,Z3811,(R Z5261 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5668 u27 27) u91 91) u100 100) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1158,(R u113 Z2612 113),(R Z4381 u100 100)⟩,⟨⟨(R u102 Z291 102),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u102 Z291 102),(R u102 Z291 102)⟩,(R (R u29 Z1483 29) u61 61),(R (R Z3051 u91 91) u127 127),(R (R Z4833 u72 72) u112 112)⟩,⟨⟨Z567,(R (R (R Z7195 u16 16) u44 44) u80 80),Z567,Z567⟩,Z1765,Z3545,Z5091⟩,⟨Z985,(R u45 Z2336 45),Z3880,(R Z5348 u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5982 u88 88),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1207,(R u49 Z2682 49),(R (R Z4576 u100 100) u120 120)⟩,⟨⟨(R Z347 u72 72),Z6430,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u29 Z1506 29),Z3320,(R (R Z4909 u27 27) u91 91)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R (R u102 (R Z1975 u101 101) 102) u110 110),Z3633,(R (R (R Z5133 u27 27) u91 91) u112 112)⟩,⟨Z1002,(R u49 Z2490 49),(R (R Z4024 u72 72) u106 106),(R Z5433 u100 100)⟩⟩,⟨⟨⟨Z158,(R Z6074 u44 44),Z158,Z158⟩,(R u93 Z1287 93),(R u63 Z2796 63),(R Z4757 u72 72)⟩,⟨⟨Z466,Z6582,Z466,Z466⟩,(R u29 Z1567 29),Z3382,(R (R Z4967 u27 27) u91 91)⟩,⟨⟨Z776,(R (R (R Z7470 u16 16) u44 44) u80 80),Z776,Z776⟩,(R Z2159 u44 44),Z3756,(R Z5215 u106 106)⟩,⟨Z1035,(R u49 Z2524 49),(R Z4176 u120 120),(R (R Z5499 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5577 u112 112) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1121,(R u49 Z2577 49),Z4319⟩,⟨⟨(R u65 Z232 65),Z6210,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u60 Z1426 60),(R Z2942 u125 125),(R (R Z4806 u72 72) u106 106)⟩,⟨⟨Z539,(R (R (R Z6934 u16 16) u80 80) u88 88),Z539,Z539⟩,(R u49 (R u1 Z1675 1) 49),Z3489,(R (R Z5037 u106 106) u112 112)⟩,⟨⟨Z932,(R Z7637 u88 88),Z932,Z932⟩,(R (R (R Z2291 u106 106) u112 112) u124 124),Z3823,(R Z5299 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5694 u27 27) u91 91) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1190,Z2628,(R (R (R Z4486 u27 27) u91 91) u106 106)⟩,⟨⟨Z300,(R (R Z6342 u16 16) u80 80),Z300,Z300⟩,(R u93 Z1487 93),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R (R Z4843 u27 27) u72 72) u91 91)⟩,⟨⟨Z594,(R (R Z7398 u16 16) u80 80),Z594,Z594⟩,(R u103 Z1809 103),Z3555,Z5102⟩,⟨Z990,(R u45 Z2386 45),Z3885,(R Z5368 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6010,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1211,Z2747,(R Z4734 u72 72)⟩,⟨⟨Z365,(R Z6458 u88 88),Z365,Z365⟩,(R u93 Z1529 93),Z3335,(R Z4917 u120 120)⟩,⟨⟨(R Z693 u16 16),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u104 (R u103 Z2013 103) 104),Z3644,(R Z5172 u106 106)⟩,⟨Z1006,(R u113 Z2509 113),Z4064,(R Z5439 u120 120)⟩⟩,⟨⟨⟨Z163,Z6090,Z163,Z163⟩,Z1315,(R u103 Z2829 103),(R Z4769 u72 72)⟩,⟨⟨Z475,Z6658,Z475,Z475⟩,(R u93 Z1582 93),Z3395,(R Z4975 u120 120)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7477 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2209,Z3761,(R Z5225 u100 100)⟩,⟨Z1039,(R u49 Z2529 49),(R (R Z4206 u27 27) u91 91),(R Z5514 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16139 ok16139)
