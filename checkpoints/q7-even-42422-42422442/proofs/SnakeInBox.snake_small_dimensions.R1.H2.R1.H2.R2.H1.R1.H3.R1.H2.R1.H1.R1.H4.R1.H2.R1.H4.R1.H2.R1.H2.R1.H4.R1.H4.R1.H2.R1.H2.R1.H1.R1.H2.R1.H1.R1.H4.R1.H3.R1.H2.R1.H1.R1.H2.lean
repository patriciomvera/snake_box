import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s30156 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (node (lf 31338833174537) (lf 819741997224149016) (lf 31338833174537) (lf 31338833174537)) (node (lf 127008023044231) (lf 828752501791981604) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449960491) (lf 6789140490831622602772) (lf 7449960491) (lf 7449960491))) (node (node (lf 40134926082057) (lf 14362894422) (lf 40134926082057) (lf 40134926082057)) (node (lf 92487031301390908245950482) (lf 774706002963824670) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306155323533) (lf 1130538759688732742) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662547) (lf 936849882931986464) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190509587) (lf 112163272949836) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 963875879145603136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650839) (lf 1062924286098145288) (lf 16577650839) (lf 16577650839)) (node (lf 141304224555201) (lf 9076626837863919976486) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 103914386137229) (lf 105564659515436) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 1062934733740933134) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 6789149493632830849036) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 9003056057440805912656) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 864786790262095896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 140754334023716) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726061) (lf 8707908119275567382548) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476770955) (lf 5637693464) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593222676) (lf 864786790262095912) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7449698319) (lf 1130537662458789992) (lf 7449698319) (lf 7449698319)) (node (lf 138554908754100) (lf 1071965570347876384) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1237015) (lf 12080021528) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 738675560167014408) (lf 3825639465) (lf 3825639465)) (node (lf 1810635) (lf 1153012773199069192) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 8560181064089500958776) (lf 3211529) (lf 3211529))) (node (node (lf 999903581552459918) (lf 100067638165556) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 1130531059751780372) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 675618011578810382) (lf 1876069) (lf 1876069)) (node (lf 3260741) (lf 1153056760912593012) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074084997) (lf 1597464) (lf 11074084997) (lf 11074084997)) (node (lf 12684992677) (lf 109956800512024) (lf 12684992677) (lf 12684992677)) (node (lf 15638012101) (lf 1130511270958104632) (lf 15638012101) (lf 15638012101)) (node (lf 7449960495) (lf 7674674279463350894614) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552835717) (lf 878307491057238046) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 1135017065582231592) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 140753864188020) (lf 1728595) (lf 1728595)) (node (lf 135805928128694) (lf 1108019656671526944) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118209782210711) (lf 109961632350236) (lf 118209782210711) (lf 118209782210711)) (node (lf 516139) (lf 1130534357481406472) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 7674737322161552801800) (lf 6510321693) (lf 6510321693)) (node (lf 3440925) (lf 1153056756886061112) (lf 3440925) (lf 3440925))) (node (node (lf 1368227) (lf 112163071557696) (lf 1368227) (lf 1368227)) (node (lf 12953575609) (lf 1071941933532561430) (lf 12953575609) (lf 12953575609)) (node (lf 16443547845) (lf 7674584203072756809742) (lf 16443547845) (lf 16443547845)) (lf 3359055))) (node (node (node (lf 4764852231) (lf 12215148598) (lf 4764852231) (lf 4764852231)) (node (lf 11745452199) (lf 7379508363183486566428) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 1130517868833275972) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709713) (lf 1153051257046138902) (lf 15906709713) (lf 15906709713))) (node (node (lf 95667109314694) (lf 1135014320024813612) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107957927) (lf 7084369475098456277038) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308434414017740820) (lf 8707529810309797806088) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1711436585126035516) (lf 7674737337554715590692) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 31338296188937) (lf 123155906297886) (lf 31338296188937) (lf 31338296188937)) (node (lf 1400987) (lf 1130533258238197772) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 9003074032256896827400) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 1153052359644790852) (lf 3260711) (lf 3260711))) (node (node (lf 88859811120685952419553314) (lf 123159664394326) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 46734412128261) (lf 138002668584992) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257863) (lf 8781695092272004923406) (lf 15638257863) (lf 15638257863)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 86867055984664) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486466154191170060422) (lf 936838887815544859) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 7674674278363839266836) (lf 16040943819) (lf 16040943819))) (node (node (lf 79791760605869319544422404) (lf 15033983072) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12282388627) (lf 9297942726354516951070) (lf 12282388627) (lf 12282388627)) (node (lf 130306960629901) (lf 1062963871671484496) (lf 130306960629901) (lf 130306960629901)) (node (lf 2007157) (lf 1107986671322202144) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465157) (lf 117660831105108) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772813353) (lf 1135019264605585484) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101255881) (lf 6125057697579801018376) (lf 15101255881) (lf 15101255881)) (node (lf 3187075) (lf 8707800042780114944038) (lf 3187075) (lf 3187075))) (node (node (lf 990895282651873420) (lf 117659287601196) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980091061) (lf 1130537656418992142) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 7674674273965792755724) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 1153051260938453072) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 59927477723173) (lf 864790088797028376) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512069) (lf 1130512369261789222) (lf 13490512069) (lf 13490512069)) (node (lf 16980484325) (lf 1153051256911921172) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 138546787147800) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 900818886352863272) (lf 99517816152213) (lf 99517816152213)) (node (lf 1504262753647902734) (lf 1071986464089030764) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 974963) (lf 1062963868517138464) (lf 974963) (lf 974963))) (node (node (lf 47830836387863) (lf 13690830872) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543129) (lf 828747552714588168) (lf 4362543129) (lf 4362543129)) (node (lf 2056415) (lf 8560117987306438590472) (lf 2056415) (lf 2056415)) (node (lf 3326217) (lf 8560226100085774745656) (lf 3326217) (lf 3326217))) (node (node (lf 53328528793629) (lf 12080283700) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575599) (lf 1130537656821645332) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 1153003977508569102) (lf 7047258149) (lf 7047258149)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 10940039198) (lf 13221601413) (lf 13221601413)) (node (lf 15906218125) (lf 1135019264605519896) (lf 15906218125) (lf 15906218125)) (node (lf 14027399305) (lf 1130517868027969592) (lf 14027399305) (lf 14027399305)) (node (lf 16040911023) (lf 7305793441184017317910) (lf 16040911023) (lf 16040911023))) (node (node (lf 918828891447050372) (lf 1134993975838007326) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 7084333445201925619756) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 639585916024897544) (lf 16309215443) (lf 16309215443)) (node (lf 7986913385) (lf 7305658340891777351716) (lf 7986913385) (lf 7986913385))) (node (node (lf 963870386419851410) (lf 123155772080156) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564861) (lf 140754333794312) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 9076689871766028861448) (lf 8389369933) (lf 8389369933)) (node (lf 3359007) (lf 9002902928456405270596) (lf 3359007) (lf 3359007))) (node (node (lf 29140078370853) (lf 138551351017536) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 140754333909014) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 7305739393590442262542) (lf 7449944167) (lf 7449944167)) (lf 3211601))) (node (node (node (lf 9597689991) (lf 13087801408) (lf 9597689991) (lf 9597689991)) (node (lf 16040452263) (lf 9298023790048298139676) (lf 16040452263) (lf 16040452263)) (node (lf 100344237589254090412032012) (lf 1130534361507938372) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941713) (lf 747687700647411744) (lf 1941713) (lf 1941713))) (node (node (lf 1204243) (lf 107214463991860) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 9298077843139431333934) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426781003799) (lf 6789077433839769534472) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445872513900345131228) (lf 8781587017975575740452) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 237595) (lf 12080021544) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 698140415144149006) (lf 1548349) (lf 1548349)) (node (lf 1585320401323032608) (lf 1153055654153191432) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3375405) (lf 9076734941847163109446) (lf 3375405) (lf 3375405))) (node (node (lf 100617059360903) (lf 85764591550488) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 138004547862560) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 675621310113693716) (lf 16040911015) (lf 16040911015)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 105557411561496) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 1130531060825522212) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 1153029266679037972) (lf 1941613) (lf 1941613))) (node (node (lf 109960357789828) (lf 85766403489816) (lf 109960357789828) (lf 109960357789828)) (node (lf 64324987412517) (lf 7527136360068471586846) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132620) (lf 1130538760359821392) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389566549) (lf 1044942872669356064) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516339626131) (lf 1135024762163740739) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543159) (lf 698136016694919176) (lf 4362543159) (lf 4362543159)) (node (lf 1835208) (lf 8560027915313891016712) (lf 1835208) (lf 1835208)) (node (lf 3293443) (lf 9076861025044543668262) (lf 3293443) (lf 3293443))) (node (node (lf 10551681742394114621454) (lf 100067235512366) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 1564735) (lf 85222083526676) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 8560226075896518934540) (lf 1892515) (lf 1892515)) (node (lf 3440961) (lf 9076861061328427384936) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 11068532857727317475340) (lf 864791188308672536) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107132035271) (lf 1130531060959739942) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980484269) (lf 1044917583901622294) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887797112474035109892) (lf 878296495806578716) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103916265447573) (lf 900819985864507432) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223433) (lf 1108015261108060268) (lf 6510223433) (lf 6510223433)) (node (lf 974935) (lf 140751447654432) (lf 974935) (lf 974935))) (node (node (lf 84022336846697872777953286) (lf 16912449560) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105565532897460) (lf 1130512367248523272) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728667) (lf 9076626821371245559816) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 9076734934150581715000) (lf 3277077) (lf 3277077))) (node (node (lf 35736342732825) (lf 105565330604086) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819226783) (lf 85222217744406) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 891790796242812942) (lf 7852564517) (lf 7852564517)) (lf 3375433))) (node (node (node (lf 7231862348606289805445) (lf 11544059948) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1433647) (lf 7084261378811794538524) (lf 1433647) (lf 1433647)) (node (lf 630859) (lf 1130533261190987832) (lf 630859) (lf 630859)) (node (lf 16040960209) (lf 1153030366324899862) (lf 16040960209) (lf 16040960209))) (node (node (lf 2080497675) (lf 109955995164712) (lf 2080497675) (lf 2080497675)) (node (lf 65424767508503) (lf 7527091331768779194412) (lf 65424767508503) (lf 65424767508503)) (node (lf 46734814781461) (lf 8781289765007005958152) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716105818168) (lf 1153012775078117412) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 13745439023113) (lf 95668115193886) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056381) (lf 137998104789004) (lf 2056381) (lf 2056381)) (node (lf 16980386013) (lf 9002947931467330224136) (lf 16980386013) (lf 16980386013)) (node (lf 3490079) (lf 8707800059272789360708) (lf 3490079) (lf 3490079))) (node (node (lf 99517413499013) (lf 138551887888456) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 137999849668640) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 9076626824669780443150) (lf 7986864231) (lf 7986864231)) (lf 3391829))) (node (node (node (lf 10134610055) (lf 13690830915) (lf 10134610055) (lf 10134610055)) (node (lf 96218744414351) (lf 864777994169024542) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323595) (lf 140754334285892) (lf 130306155323595) (lf 130306155323595)) (node (lf 2105553) (lf 1107975676205760544) (lf 2105553) (lf 2105553))) (node (node (lf 10134659219) (lf 105558753960000) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 9298059832039456702516) (lf 135802102669463) (lf 135802102669463)) (node (lf 1540295949585891350) (lf 1153003977105915912) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 9335178535360133824700) (lf 8707908128071660404772) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269907) (lf 13690830888) (lf 1269907) (lf 1269907)) (node (lf 8389140541) (lf 747682759824424974) (lf 8389140541) (lf 8389140541)) (node (lf 141302345490641) (lf 1153002877862707212) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506477) (lf 9076843028238220197958) (lf 3506477) (lf 3506477))) (node (node (lf 819750800901554310) (lf 864776894657298456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412634141899923931268) (lf 138005084799008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 1153003977911222292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 783720896249823256) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 1130534359360454692) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788191944845590604) (lf 9076689878363098628116) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13422895236) (lf 100066497314840) (lf 13422895236) (lf 13422895236)) (node (lf 64324987297813) (lf 9298059819944828796958) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449747527) (lf 1130533264412213352) (lf 7449747527) (lf 7449747527)) (node (lf 139104664576181) (lf 140750642249760) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 98966516703378) (lf 10603446296) (lf 98966516703378) (lf 98966516703378)) (node (lf 35737953542185) (lf 698140414741495816) (lf 35737953542185) (lf 35737953542185)) (node (lf 680011) (lf 7305658325498614562824) (lf 680011) (lf 680011)) (node (lf 3514795) (lf 8707746009480191049784) (lf 3514795) (lf 3514795))) (node (node (lf 105014031999119) (lf 11677630510) (lf 105014031999119) (lf 105014031999119)) (node (lf 532543) (lf 891797948303196180) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 9076861010750892507148) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 1153056760107286632) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 11611234445) (lf 1135007169977434136) (lf 11611234445) (lf 11611234445)) (node (lf 128106595147913) (lf 1130537658029604902) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127393965) (lf 140747554947094) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093899) (lf 107212853379100) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025301) (lf 1135012667535654952) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432137) (lf 1130538762373087342) (lf 14027432137) (lf 14027432137)) (node (lf 7986667575) (lf 1108015258624950304) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532435) (lf 95667980976156) (lf 118208171532435) (lf 118208171532435)) (node (lf 516157) (lf 1130531058946473992) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 8560172030501967134728) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 1153049060304551992) (lf 3424537) (lf 3424537))) (node (node (lf 303139) (lf 117659958689846) (lf 303139) (lf 303139)) (node (lf 11806208975238779568160) (lf 891797948437413910) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241445) (lf 1071934784021987342) (lf 15638241445) (lf 15638241445)) (lf 3440973))) (node (node (node (lf 2617319431) (lf 11678277678) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 85767544438812) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 1130537659237564472) (lf 1679437) (lf 1679437)) (node (lf 17248936145) (lf 8707908120375079010326) (lf 17248936145) (lf 17248936145))) (node (node (lf 96217938911371) (lf 13086916648) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855654) (lf 9298059827641410191404) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 7231790284410349322248) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056427) (lf 8781478931584518651940) (lf 2056427) (lf 2056427))) (node (node (lf 31337759301641) (lf 109961766567966) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 1130512367516958732) (lf 2056383) (lf 2056383)) (node (lf 16980353181) (lf 8781695088973470040072) (lf 16980353181) (lf 16980353181)) (node (lf 3227941) (lf 9076843027138708570180) (lf 3227941) (lf 3227941))) (node (node (lf 1026919682161262724) (lf 138552156323916) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 138001863180320) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 7674737325460087685134) (lf 7986798631) (lf 7986798631)) (lf 3359063))) (node (node (node (lf 13355901063) (lf 1597524) (lf 13355901063) (lf 13355901063)) (node (lf 1581231) (lf 1134993975837786142) (lf 1581231) (lf 1581231)) (node (lf 130305886871693) (lf 1062958374113345606) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852679251) (lf 1044926379994693664) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 918844288233209928) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 7896071254737473241142) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967038151) (lf 882780298318970888) (lf 14967038151) (lf 14967038151)) (node (lf 25636487230) (lf 7674674288259443916838) (lf 25636487230) (lf 25636487230))) (node (node (lf 85837127537679366701088780) (lf 16912449576) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094009373) (lf 1130512367651176462) (lf 4094009373) (lf 4094009373)) (node (lf 17248821457) (lf 140746883858444) (lf 17248821457) (lf 17248821457)) (node (lf 3506479) (lf 1153052359779008582) (lf 3506479) (lf 3506479))) (node (node (lf 8486322024707295297670) (lf 1134992876326060056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839069255) (lf 17181138976) (lf 5839069255) (lf 5839069255)) (node (lf 15638257865) (lf 1062930883167911956) (lf 15638257865) (lf 15638257865)) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 155653) (lf 155653)) (node (lf 57728185999399) (lf 864777994168942616) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575462789314) (lf 1130504672546062372) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040960235) (lf 7674584206371291693076) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740061028098481635332) (lf 15033172003) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12282405043) (lf 9297933719155262193694) (lf 12282405043) (lf 12282405043)) (node (lf 130306960629957) (lf 140754334302278) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880275) (lf 1044936275599491104) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004497941) (lf 963882476215304259) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 1135012667535818816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 1071931485487104008) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248821441) (lf 1153022670817132582) (lf 17248821441) (lf 17248821441))) (node (node (lf 846763051944411276) (lf 109962706092076) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980123837) (lf 1130533258372415502) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 7674593209172499939340) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 9076843033735778336848) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 918829986595848216) (lf 1417261) (lf 1417261)) (node (lf 12101532526851584983048) (lf 828753601303609382) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 139104127639757) (lf 9076843000750429503508) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624254603) (lf 13086916632) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740197) (lf 900815587817930792) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449665551) (lf 1130538761970434152) (lf 7449665551) (lf 7449665551)) (node (lf 134706416615604) (lf 1107994367903711264) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 17044108140563) (lf 12214255640) (lf 17044108140563) (lf 17044108140563)) (node (lf 3825639449) (lf 1130493675550572552) (lf 3825639449) (lf 3825639449)) (node (lf 2056413) (lf 7231952413996934955016) (lf 2056413) (lf 2056413)) (node (lf 3227913) (lf 8781541992974418231352) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140077751713934) (lf 105565196386356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516143) (lf 1062934734143586324) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 6789077437138304417806) (lf 7315726437) (lf 7315726437)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 10940022812) (lf 13221568645) (lf 13221568645)) (node (lf 11611185293) (lf 963880277192015896) (lf 11611185293) (lf 11611185293)) (node (lf 13490495625) (lf 891813891691561016) (lf 13490495625) (lf 13490495625)) (node (lf 909415) (lf 8781478923887937257494) (lf 909415) (lf 909415))) (node (node (lf 112711552966797) (lf 86867056287774) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759956) (lf 112155823800360) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 140754334679156) (lf 5839167571) (lf 5839167571)) (node (lf 1112522164304265398) (lf 140753863868448) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782145159) (lf 112160655638556) (lf 118209782145159) (lf 118209782145159)) (node (lf 516123) (lf 1130537656016338952) (lf 516123) (lf 516123)) (node (lf 6241820749) (lf 8560181037701221892104) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 7674737355146901635140) (lf 3473693) (lf 3473693))) (node (node (lf 1400995) (lf 12885590080) (lf 1400995) (lf 1400995)) (node (lf 17248559295) (lf 1130534358420930582) (lf 17248559295) (lf 17248559295)) (node (lf 16443547813) (lf 8560027918612425900046) (lf 16443547813) (lf 16443547813)) (lf 3408207))) (node (node (node (lf 2617434119) (lf 12214362166) (lf 2617434119) (lf 2617434119)) (node (lf 11745452175) (lf 7084369465202851627036) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162573) (lf 1130531062973005892) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941737) (lf 1153052356557783062) (lf 1941737) (lf 1941737))) (node (node (lf 95668115988618) (lf 864786790262095907) (lf 95668115988618) (lf 95668115988618)) (node (lf 101717107957911) (lf 7527136368864564609070) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308438262509764628) (lf 9002677715489687502856) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 14020088509751603462204) (lf 8560181053094384680996) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10330428900450345598996) (lf 138549069316126) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2056363) (lf 1130537656284774412) (lf 2056363) (lf 2056363)) (node (lf 193520556802128) (lf 9076861008551869251592) (lf 193520556802128) (lf 193520556802128)) (node (lf 3309863) (lf 8560226107782356140102) (lf 3309863) (lf 3309863))) (node (node (lf 88859811084653856798556166) (lf 138552827412566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 127553751547936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 1153049057485979662) (lf 15638257831) (lf 15638257831)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 1134993975837704216) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575395639430) (lf 936838892849070116) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 8560117993903508357140) (lf 16040943787) (lf 16040943787))) (node (node (lf 9740205152083657170950) (lf 16912769148) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16308953267) (lf 7084369466302363254814) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132676) (lf 1130533262801600592) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389566579) (lf 140749836845088) (lf 8389566579) (lf 8389566579))) (node (node (lf 46732801187861) (lf 123158389325908) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813337) (lf 137997836312584) (lf 31339772813337) (lf 31339772813337)) (node (lf 1835222) (lf 6789140484234552836104) (lf 1835222) (lf 1835222)) (node (lf 3195139) (lf 1153035864956862502) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 123156845821996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 1130538755930636302) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 8707691942095406694412) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 1153052360450097232) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 900818886352863256) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 936839992360697894) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676941) (lf 1153055654958497812) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 138551552344088) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 918833285130780712) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712209) (lf 1130534364192292972) (lf 1712209) (lf 1712209)) (node (lf 7986896983) (lf 1071971067906097184) (lf 7986896983) (lf 7986896983))) (node (node (lf 47832447000599) (lf 688152) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825541145) (lf 1130504670667014152) (lf 3825541145) (lf 3825541145)) (node (lf 1826971) (lf 8707691939896383438856) (lf 1826971) (lf 1826971)) (node (lf 3195149) (lf 8707800052675719594040) (lf 3195149) (lf 3195149))) (node (node (lf 35736342749209) (lf 117659824472116) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 1130538756333289492) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 738668406630514702) (lf 7315693637) (lf 7315693637)) (lf 3260743))) (node (node (node (lf 11074183301) (lf 10603749406) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 138546787287064) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035209) (lf 1044936279022436408) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407344877742) (lf 8707745990788493377558) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828892453707914) (lf 1135014319085289502) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1499191) (lf 9297942734051098345516) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 6051171642093026263048) (lf 14430134419) (lf 14430134419)) (node (lf 7986913337) (lf 7674593222366639472676) (lf 7986913337) (lf 7986913337))) (node (node (lf 963870385950048390) (lf 138548935098396) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548467) (lf 1130481581190922252) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 1153030365385375752) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 9076689904751377694788) (lf 3408159) (lf 3408159))) (node (node (lf 55528357437477) (lf 112163608428616) (lf 55528357437477) (lf 55528357437477)) (node (lf 565315) (lf 90170355646496) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 7674674275065304383502) (lf 7986815079) (lf 7986815079)) (lf 3244369))) (node (node (node (lf 10134560903) (lf 13423108168) (lf 10134560903) (lf 10134560903)) (node (lf 12819226767) (lf 900805693018800156) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114947084) (lf 1130537660042870852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248886993) (lf 828752495148040224) (lf 17248886993) (lf 17248886993))) (node (node (lf 1543675923) (lf 100061195821110) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 819754093865517108) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426780905495) (lf 7305586267904576503816) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345131196) (lf 9002947946860493013028) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 253979) (lf 12214255656) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 85221680873486) (lf 4362575925) (lf 4362575925)) (node (lf 193520556703776) (lf 1153056753664835592) (lf 193520556703776) (lf 193520556703776)) (node (lf 3391789) (lf 1153035867104346182) (lf 3391789) (lf 3391789))) (node (node (lf 127005875364007) (lf 774704900767711256) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840311429) (lf 130852286480416) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781959) (lf 6789077440436839301140) (lf 16577781959) (lf 16577781959)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 5637472280) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 1062939682415673380) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478765) (lf 7674737328758622568468) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 109960357789828) (lf 107212852920344) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339638464533) (lf 864777995511398430) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 140751448268880) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566517) (lf 1062957271447273504) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516339626117) (lf 1135024766928781398) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772715033) (lf 1130481580922486792) (lf 31339772715033) (lf 31339772715033)) (node (lf 761939) (lf 8707601867903835865096) (lf 761939) (lf 761939)) (node (lf 3416479) (lf 7305793459875714990136) (lf 3416479) (lf 3416479))) (node (node (lf 10551816850933027127318) (lf 105564793733166) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4362592311) (lf 137998641659924) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 8707800028486463782924) (lf 1990891) (lf 1990891)) (node (lf 3473729) (lf 1153051262549065832) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 11068532865973856059404) (lf 918834384642424856) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912455614601) (lf 1062940781927301158) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906480301) (lf 1062931982679539734) (lf 15906480301) (lf 15906480301))) (node (node (lf 9887797121270128132100) (lf 900827138327379996) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702859493557) (lf 918834384642424872) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750395977) (lf 1130538762238869612) (lf 53331750395977) (lf 53331750395977)) (node (lf 974903) (lf 1062977062656868384) (lf 974903) (lf 974903))) (node (node (lf 84023517438318590189256710) (lf 86871887822876) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416630964) (lf 936833943771676680) (lf 12416630964) (lf 12416630964)) (node (lf 2056395) (lf 1153022668803866632) (lf 2056395) (lf 2056395)) (node (lf 3162391) (lf 1153035866164822072) (lf 3162391) (lf 3162391))) (node (node (lf 53328528777241) (lf 109963377180726) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581121) (lf 137998775877654) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 936826793187606542) (lf 6778560549) (lf 6778560549)) (lf 3408201))) (node (node (node (lf 1105927) (lf 11543273516) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 711654508668895260) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 1071957873766367259) (lf 15772262603) (lf 15772262603)) (node (lf 1958125) (lf 8707800033984021921814) (lf 1958125) (lf 1958125))) (node (node (lf 3154239499) (lf 109964249595944) (lf 3154239499) (lf 3154239499)) (node (lf 65424633258007) (lf 819749695819005996) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158293) (lf 5534689829625983565832) (lf 64327135158293) (lf 64327135158293)) (node (lf 206715971502136) (lf 7305739405685070168100) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 31337759301653) (lf 98966650126366) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 747682759690207244) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 9076734907762302648328) (lf 15101304989) (lf 15101304989)) (node (lf 3522847) (lf 9002947964452679057476) (lf 3522847) (lf 3522847))) (node (node (lf 810742502000967812) (lf 13690896460) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 101165472088096) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 8707745986390446866446) (lf 7449927751) (lf 7449927751)) (lf 3424597))) (node (node (node (lf 11208351879) (lf 13691805772) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 900806791724859422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 1130517868967493702) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153052362330144976) (lf 140748494503968) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 12013707411) (lf 963877535526600768) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 7379562420672666271798) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134471) (lf 738665108095631368) (lf 14430134471) (lf 14430134471)) (node (lf 7986864191) (lf 1153049058962374692) (lf 7986864191) (lf 7986864191))) (node (node (lf 1269899) (lf 688168) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 1130494775464869902) (lf 4094074925) (lf 4094074925)) (node (lf 15101305041) (lf 1153003977374351372) (lf 15101305041) (lf 15101305041)) (node (lf 3522861) (lf 1153049061244076102) (lf 3522861) (lf 3522861))) (node (node (lf 1035927981531652258) (lf 900805692213133336) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026930679425286276) (lf 135247849324571) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 828743699054985236) (lf 1908841) (lf 1908841)) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 819749693805658136) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 1130537657895387172) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429720636300764741676) (lf 8560226080294565445652) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1138699) (lf 100060054863896) (lf 1138699) (lf 1138699)) (node (lf 93089501971846011145191444) (lf 1134993975838146590) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436399631) (lf 1071984265065775208) (lf 5436399631) (lf 5436399631)) (node (lf 139104664461493) (lf 936857579513495584) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 98966046916740) (lf 327704) (lf 98966046916740) (lf 98966046916740)) (node (lf 35737953542169) (lf 1130485978969063432) (lf 35737953542169) (lf 35737953542169)) (node (lf 1558296054108602394) (lf 7674593206973476683784) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3547567) (lf 9076680890955053170744) (lf 3547567) (lf 3547567))) (node (node (lf 855771350710796430) (lf 117659421818926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309039) (lf 1130512368053829652) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 1153051256375050252) (lf 1990819) (lf 1990819)) (node (lf 3178821) (lf 9076870070726705397868) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 15906218155) (lf 918839882200645656) (lf 15906218155) (lf 15906218155)) (node (lf 14027399365) (lf 1130538757541249062) (lf 14027399365) (lf 14027399365)) (node (lf 9298226494919463764140) (lf 7674584207470803320854) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552835723) (lf 963877533110681628) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859460773) (lf 918844280247222312) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101206733) (lf 140753461534830) (lf 15101206733) (lf 15101206733)) (node (lf 135805189939383) (lf 140753326932000) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782145171) (lf 98966515908636) (lf 118209782145171) (lf 118209782145171)) (node (lf 499763) (lf 1062934733338279944) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 8707745983091911983112) (lf 6510321749) (lf 6510321749)) (node (lf 3490073) (lf 9076861034940148318264) (lf 3490073) (lf 3490073))) (node (node (lf 319523) (lf 123157516910646) (lf 319523) (lf 319523)) (node (lf 1441187619047702560) (lf 1044920335768289302) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16443613413) (lf 1107963581577822222) (lf 16443613413) (lf 16443613413)) (lf 3457357))) (node (node (node (lf 4764803079) (lf 11677491246) (lf 4764803079) (lf 4764803079)) (node (lf 11142112669538808283150) (lf 774704903452196892) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388921925) (lf 1130538758749208632) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105583) (lf 9076843001849941131286) (lf 2105583) (lf 2105583))) (node (node (lf 96217938911367) (lf 138551552344104) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 918828887621337132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879364) (lf 7305577260705321746440) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2072701) (lf 9002839860469435924516) (lf 2072701) (lf 2072701))) (node (node (lf 18143619751945) (lf 112160789856286) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466539) (lf 1130517865075179532) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 9003056017858387312648) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 1153049061109858372) (lf 3309861) (lf 3309861))) (node (node (lf 8412526040113556504708) (lf 14362001492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 108862053597216) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 8781587005880947834894) (lf 6912794663) (lf 6912794663)) (lf 3408215))) (node (node (node (lf 13356032135) (lf 14362001443) (lf 13356032135) (lf 13356032135)) (node (lf 1581229) (lf 6420241643651337650206) (lf 1581229) (lf 1581229)) (node (lf 121510062301381) (lf 1130533262130511942) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852679219) (lf 1107976775717404704) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 109956800512067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 9298023804341949300790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038103) (lf 891787497707929608) (lf 14967038103) (lf 14967038103)) (node (lf 210014640652350) (lf 8560118003799113007142) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 85837127663781805736280084) (lf 95669054717996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107757) (lf 1130517865209397262) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942032) (lf 6789140486433576091660) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522863) (lf 1153056757825585222) (lf 3522863) (lf 3522863))) (node (node (lf 31338833174565) (lf 774706000279355416) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 17181925408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 1098959680723746836) (lf 15638241481) (lf 15638241481)) (lf 3162467))))) (node (node (node (node (node (lf 548871) (lf 3211625) (lf 548871) (lf 548871)) (node (lf 57727112241161) (lf 900806791724777496) (lf 57727112241161) (lf 57727112241161)) (node (lf 963880284776317062) (lf 891802896575283236) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726091) (lf 7231952420594004721684) (lf 15906726091) (lf 15906726091))) (node (node (lf 9740205143286557491204) (lf 15033720928) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148170899) (lf 7084333437505344225310) (lf 12148170899) (lf 12148170899)) (node (lf 121509793800333) (lf 1044949473161969744) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 1071957873766367264) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 1135019264605519939) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 9298077857433082495048) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1107960283042938888) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304157438144) (lf 8560181054193896308774) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 990878240020267148) (lf 112161729380396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058221) (lf 1071941932995690510) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 1153012773467504652) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 1153049061915164752) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 95663149137944) (lf 59926403964965) (lf 59926403964965)) (node (lf 12101532530700077006856) (lf 1130504672680280102) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 139104127639725) (lf 1153049057888632852) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476787339) (lf 117653516083224) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 819754091852234792) (lf 101716973740181) (lf 101716973740181)) (node (lf 1504246260973486094) (lf 140753058881640) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 138554908639412) (lf 140750776483872) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 17044108140551) (lf 12885426200) (lf 17044108140551) (lf 17044108140551)) (node (lf 35737953443865) (lf 747682759421771784) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810587) (lf 7305739390291907379208) (lf 1810587) (lf 1810587)) (node (lf 3260681) (lf 9076689898154307928120) (lf 3260681) (lf 3260681))) (node (node (lf 18144022470681) (lf 109963242962996) (lf 18144022470681) (lf 18144022470681)) (node (lf 516127) (lf 1130533258775068692) (lf 516127) (lf 516127)) (node (lf 7852597349) (lf 7674521152677973508110) (lf 7852597349) (lf 7852597349)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 10469531676) (lf 10000375941) (lf 10000375941)) (node (lf 15906218149) (lf 1135017065582231576) (lf 15906218149) (lf 15906218149)) (node (lf 128106595131529) (lf 1130512370469748792) (lf 128106595131529) (lf 128106595131529)) (node (lf 909359) (lf 9076626829067826954262) (lf 909359) (lf 909359))) (node (node (lf 774704907278172292) (lf 107212987596830) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002839869819446395028) (lf 1135019264605519912) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933395) (lf 140754334695542) (lf 5704933395) (lf 5704933395)) (node (lf 135805122822326) (lf 140753998102560) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 819742003734659206) (lf 10469670940) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 417835) (lf 1130538755527983112) (lf 417835) (lf 417835)) (node (lf 8389369941) (lf 8707754990291166740488) (lf 8389369941) (lf 8389369941)) (node (lf 3490077) (lf 8560181070686570725444) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 117660629778496) (lf 1466531) (lf 1466531)) (node (lf 12953559225) (lf 1130537656955863062) (lf 12953559225) (lf 12953559225)) (node (lf 15369543845) (lf 8560036925811680657422) (lf 15369543845) (lf 15369543845)) (lf 3457359))) (node (node (node (lf 4764917767) (lf 12886237248) (lf 4764917767) (lf 4764917767)) (node (lf 12819226791) (lf 7896026204447548293148) (lf 12819226791) (lf 12819226791)) (node (lf 59928551661581) (lf 1062957274601717828) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248919761) (lf 1153055655092715542) (lf 17248919761) (lf 17248919761))) (node (node (lf 95668115988614) (lf 900818886352986164) (lf 95668115988614) (lf 95668115988614)) (node (lf 135802102669491) (lf 864786791604420654) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 1153002877594271752) (lf 1761367) (lf 1761367)) (node (lf 141304224719085) (lf 8560226089090658467876) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428900450345582600) (lf 11543085096) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 2056347) (lf 140754333827084) (lf 2056347) (lf 2056347)) (node (lf 1585320401323032608) (lf 1153051256106614792) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326247) (lf 8707800060372300988486) (lf 3326247) (lf 3326247))) (node (node (lf 88859811120682653817520134) (lf 138553498501216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 138004279394336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 9076861011850404134926) (lf 16577847527) (lf 16577847527)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 94560953106456) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 1130517866685792292) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 9002839851673342902292) (lf 15772246187) (lf 15772246187))) (node (node (lf 9740205152083657170948) (lf 16912449603) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16308920467) (lf 819741999237611550) (lf 16308920467) (lf 16308920467)) (node (lf 8117504253868195217548) (lf 1130534362313244752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852679253) (lf 891820483057057824) (lf 7852679253) (lf 7852679253))) (node (node (lf 83417800140907063963435012) (lf 138546787287107) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825655861) (lf 138005084799003) (lf 3825655861) (lf 3825655861)) (node (lf 1753288) (lf 7305649318299359805448) (lf 1753288) (lf 1753288)) (node (lf 3219847) (lf 8707908129171172032550) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 138550008840236) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 140754333843470) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 1153022669072302092) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 1153055658985029712) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 11068316684945203691532) (lf 98961684070424) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 110514274869385) (lf 1130517866820010022) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676909) (lf 828744798566613014) (lf 15906676909) (lf 15906676909))) (node (node (lf 42333143932939) (lf 878288799225069596) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702322573461) (lf 98961684070440) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448841) (lf 1099008061853302892) (lf 5436448841) (lf 5436448841)) (node (lf 7986896951) (lf 1098992666072973344) (lf 7986896951) (lf 7986896951))) (node (node (lf 47832446984211) (lf 14362001432) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719541) (lf 1130511267736879112) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 8781478916191355863048) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 8781587028970692018232) (lf 3244301) (lf 3244301))) (node (node (lf 53328528793625) (lf 123157382692916) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819292335) (lf 140747891441684) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 747675606019473422) (lf 7315693605) (lf 7315693605)) (lf 3293511))) (node (node (node (lf 13221666949) (lf 13087522846) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 711654505716105244) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012041) (lf 1130531062167699512) (lf 15638012041) (lf 15638012041)) (node (lf 16040960233) (lf 1153029266813255702) (lf 16040960233) (lf 16040960233))) (node (node (lf 918828892453707908) (lf 107213926793256) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339772698647) (lf 7527082324569524437036) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 6124958618387998687240) (lf 16309182611) (lf 16309182611)) (node (lf 7986815033) (lf 8560036937906308562980) (lf 7986815033) (lf 7986815033))) (node (node (lf 963870386419851398) (lf 10603528222) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548459) (lf 1130484879725854732) (lf 1548459) (lf 1548459)) (node (lf 8389369885) (lf 8560226073697495678984) (lf 8389369885) (lf 8389369885)) (node (lf 3440927) (lf 1153030369411907652) (lf 3440927) (lf 3440927))) (node (node (lf 88255274378863047984037892) (lf 13422461000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 137999715434528) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 8781478919489890746382) (lf 7047274567) (lf 7047274567)) (lf 3293523))) (node (node (node (lf 11208302727) (lf 13423370312) (lf 11208302727) (lf 11208302727)) (node (lf 16040583343) (lf 1134992876326518812) (lf 16040583343) (lf 16040583343)) (node (lf 100344827939107644646129676) (lf 1130538759554515012) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2105577) (lf 936838887815544864) (lf 2105577) (lf 2105577))) (node (node (lf 5570207763) (lf 1135007169977540662) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 864790090139303988) (lf 101717107859607) (lf 101717107859607)) (node (lf 1540295949585891398) (lf 8707538817509052563464) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 9445872513900345000124) (lf 9076734923155465437220) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286299) (lf 12885426216) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 137998239006734) (lf 4362575917) (lf 4362575917)) (node (lf 15101321425) (lf 8781289767206029213708) (lf 15101321425) (lf 15101321425)) (node (lf 3440941) (lf 8707908146763358076998) (lf 3440941) (lf 3440941))) (node (node (lf 127005338427527) (lf 783712100156669976) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026932878649893058) (lf 138004682096672) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781927) (lf 7305586274501646270484) (lf 16577781927) (lf 16577781927)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 7181017131) (lf 117653515862040) (lf 7181017131) (lf 7181017131)) (node (lf 57729796874311) (lf 1130533259848810532) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792429613) (lf 8560181044298291658772) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 109960357789828) (lf 107212987154456) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864357) (lf 9298023791147809767454) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 140754334384208) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852433461) (lf 1098986069003108384) (lf 7852433461) (lf 7852433461))) (node (node (lf 810733704834072708) (lf 1135030264486920288) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655849) (lf 698139315229851656) (lf 3825655849) (lf 3825655849)) (node (lf 761931) (lf 1153011673687425032) (lf 761931) (lf 761931)) (node (lf 3449251) (lf 7674728341350577111096) (lf 3449251) (lf 3449251))) (node (node (lf 10551816850933027127310) (lf 109962840309806) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4362592303) (lf 1130493676355878932) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 8707908114877520871436) (lf 1925315) (lf 1925315)) (node (lf 3506497) (lf 1153052362060709992) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865973856010252) (lf 100061195714584) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15638012103) (lf 1130533259983028262) (lf 15638012103) (lf 15638012103)) (node (lf 139104127590605) (lf 1071939182068498454) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887797121271134789636) (lf 918841536836894748) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 101716973625493) (lf 963870381587218472) (lf 101716973625493) (lf 101716973625493)) (node (lf 1513262256791060552) (lf 140754334613612) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986667575) (lf 1108013059601661984) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 10469310492) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12886417590) (lf 1130517864806744072) (lf 12886417590) (lf 12886417590)) (node (lf 1663131) (lf 7305793433487435923464) (lf 1663131) (lf 1663131)) (node (lf 3211543) (lf 8707908139066776682552) (lf 3211543) (lf 3211543))) (node (node (lf 53330676293661) (lf 112162400469046) (lf 53330676293661) (lf 53330676293661)) (node (lf 11806208975238779568160) (lf 747682760361295894) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443580645) (lf 1044913185855111182) (lf 16443580645) (lf 16443580645)) (lf 3375437))) (node (node (node (lf 1006706695) (lf 13087637548) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810471) (lf 810733698323644444) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 1071957876786708536) (lf 13758980235) (lf 13758980235)) (node (lf 17248936169) (lf 8781587010278994346006) (lf 17248936169) (lf 17248936169))) (node (node (lf 2080497671) (lf 112163272884264) (lf 2080497671) (lf 2080497671)) (node (lf 65425170161703) (lf 9298023798844391161900) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327672045637) (lf 666607513789169672) (lf 64327672045637) (lf 64327672045637)) (node (lf 2072827) (lf 7674674287159932289060) (lf 2072827) (lf 2072827))) (node (node (lf 18143619768329) (lf 100066161770526) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564843) (lf 1130494775330652172) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 1153035862943596552) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 1153035866970128452) (lf 3178789) (lf 3178789))) (node (node (lf 1026919682631049378) (lf 117661435084876) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 138001057775648) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 8781532962685419290638) (lf 7449927719) (lf 7449927719)) (lf 3490133))) (node (node (node (lf 13355835527) (lf 1335380) (lf 13355835527) (lf 13355835527)) (node (lf 12953444525) (lf 918821190502776862) (lf 12953444525) (lf 12953444525)) (node (lf 130305886871749) (lf 1044943975603830854) (lf 130305886871749) (lf 130305886871749)) (node (lf 1990771) (lf 828753594659684384) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 1135014321366990912) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 7527136373262611120182) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577650899) (lf 747672307484590088) (lf 16577650899) (lf 16577650899)) (node (lf 25636552814) (lf 9076861023945032040484) (lf 25636552814) (lf 25636552814))) (node (node (lf 1286173) (lf 14362001448) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 828747553117241358) (lf 4094074909) (lf 4094074909)) (node (lf 17248821469) (lf 936825693675978764) (lf 17248821469) (lf 17248821469)) (node (lf 3408175) (lf 9076861042636729712710) (lf 3408175) (lf 3408175))) (node (node (lf 1035923583015338118) (lf 918820090991050776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026932878448541828) (lf 135250333057056) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047028777) (lf 891794094777696276) (lf 7047028777) (lf 7047028777)) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 864785690750451736) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 1130538757407031332) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980484331) (lf 8707800032884510294036) (lf 16980484331) (lf 16980484331))) (node (node (lf 1006739467) (lf 107215269134360) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 900814488306286632) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449747471) (lf 1130534363923857512) (lf 7449747471) (lf 7449747471)) (node (lf 138554908754148) (lf 1044943972181000224) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 810733704834072708) (lf 11543085080) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543157) (lf 85221278220296) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 8560036922513145774088) (lf 1827037) (lf 1827037)) (node (lf 3383707) (lf 1153029269094957112) (lf 3383707) (lf 3383707))) (node (node (lf 999886538786652302) (lf 123156980039726) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309023) (lf 936833944576983060) (lf 4228309023) (lf 4228309023)) (node (lf 1597603) (lf 1153055654421626892) (lf 1597603) (lf 1597603)) (node (lf 3195205) (lf 9076897092324469669996) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 286744) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 105558753935384) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 140754334040102) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 1153011674626949142) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 1134992876326379548) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322458773) (lf 109956800512040) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206729) (lf 140754334629998) (lf 15101206729) (lf 15101206729)) (node (lf 135805928259798) (lf 1108016358136594464) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100615985488007) (lf 100066027552796) (lf 100615985488007) (lf 100615985488007)) (node (lf 499755) (lf 1130533257969762312) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 9002893888271801679880) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 9003083065844430651448) (lf 3375389) (lf 3375389))) (node (node (lf 417827) (lf 138550679928886) (lf 417827) (lf 417827)) (node (lf 1441187619047669792) (lf 1130531059885998102) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15906676933) (lf 140747018076174) (lf 15906676933) (lf 15906676933)) (lf 3490125))) (node (node (node (lf 1543626759) (lf 12080930868) (lf 1543626759) (lf 1543626759)) (node (lf 11142328850567594852390) (lf 9297933718055750565916) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 42336231399437) (lf 140754334187576) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958097) (lf 1153049058022850582) (lf 1958097) (lf 1958097))) (node (node (lf 783713206178758790) (lf 900827139401121836) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104703966975552176150) (lf 963864884029325356) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544200348022960848916) (lf 7674512142180183867400) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1711436585663037532) (lf 1153022670682914852) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 31338296188949) (lf 10603888670) (lf 31338296188949) (lf 31338296188949)) (node (lf 1466523) (lf 1130531059214909452) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 9076842994153359736840) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 9076861041537218084932) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 15033172052) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 138001997414432) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 9076734911060837531662) (lf 16040927463) (lf 16040927463)) (lf 3424599))) (node (node (node (lf 7305658333200028598407) (lf 14362632278) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12886327468) (lf 6715389548831227346974) (lf 12886327468) (lf 12886327468)) (node (lf 130306155323589) (lf 1130534361642156102) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986896947) (lf 140748628738080) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 1135017070347386952) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 7896107283534492270646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577650887) (lf 936823494652723208) (lf 16577650887) (lf 16577650887)) (node (lf 17249050849) (lf 8707691956389057855526) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736280076) (lf 98967589650476) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 1044920335231418382) (lf 8389107741) (lf 8389107741)) (node (lf 843811) (lf 7674584201973245181964) (lf 843811) (lf 843811)) (node (lf 3326259) (lf 8707908152260916215888) (lf 3326259) (lf 3326259))) (node (node (lf 22542605918217) (lf 783713199668314136) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 747687708499165220) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108541542600) (lf 1107966880112705556) (lf 128108541542600) (lf 128108541542600)) (lf 3195235))))) (node (node (node (node (node (lf 286739) (lf 3309929) (lf 286739) (lf 286739)) (node (lf 31338833158153) (lf 918821190502694936) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035937878814244998) (lf 1130512369127571492) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726059) (lf 7305739396888977145876) (lf 15906726059) (lf 15906726059))) (node (node (lf 9740205152082650513412) (lf 15033172035) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308936883) (lf 7527055295275178770462) (lf 16308936883) (lf 16308936883)) (node (lf 130305886822541) (lf 1130531063778312272) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056519836713138) (lf 1098979471933243424) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801155093) (lf 117653516222531) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558581) (lf 1135017065582329928) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 140746615422984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 8560226090190170095654) (lf 3162371) (lf 3162371))) (node (node (lf 990895282651873428) (lf 11543412780) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 1130534357884059662) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 7231952416195958210572) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 9076861048134287851600) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 59926403964941) (lf 1135002771930857496) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455614661) (lf 891803996086911014) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307900154029) (lf 9076861015148939018260) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624270987) (lf 117660831105048) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025331) (lf 864790088797028392) (lf 134702591025331) (lf 134702591025331)) (node (lf 1504262754050588686) (lf 140754334580840) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 2023543) (lf 1044949469739221024) (lf 2023543) (lf 2023543))) (node (node (lf 30238650343447) (lf 13422362648) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543145) (lf 1130494775062216712) (lf 4362543145) (lf 4362543145)) (node (lf 1827019) (lf 7674674271766769500168) (lf 1827019) (lf 1827019)) (node (lf 3293449) (lf 1153030368606601272) (lf 3293449) (lf 3293449))) (node (node (lf 35736342749213) (lf 112162266251316) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575607) (lf 1130534358286712852) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 8781325797102559870990) (lf 7047258181) (lf 7047258181)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 13087506460) (lf 11074117765) (lf 11074117765)) (node (lf 12684992653) (lf 112155823800344) (lf 12684992653) (lf 12684992653)) (node (lf 15638077641) (lf 936849887965347896) (lf 15638077641) (lf 15638077641)) (node (lf 16040943791) (lf 1153022669743390742) (lf 16040943791) (lf 16040943791))) (node (node (lf 918820095354028164) (lf 963877533244899358) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857884217955877012) (lf 138546787287080) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102158438002440724053245970) (lf 8707493781512778776584) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1112522164304265398) (lf 6789149506826970382372) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963857191810515078) (lf 117658213859356) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11584834534455200006170) (lf 140747891343368) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241820701) (lf 9002902895471056437256) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 8707755023276515573828) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (node (lf 17248559289) (lf 1130538756467507222) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 1153012773601722382) (lf 1892455) (lf 1892455)) (lf 3539279))) (node (node (node (lf 4765048839) (lf 12885450816) (lf 4765048839) (lf 4765048839)) (node (lf 11745419407) (lf 864776895999770652) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114947140) (lf 1130533261996294212) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2105581) (lf 1153056754604359702) (lf 2105581) (lf 2105581))) (node (node (lf 783713206178758790) (lf 98961684193332) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015777091751) (lf 9298023799943902789678) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426781003847) (lf 675614713043927048) (lf 65426781003847) (lf 65426781003847)) (node (lf 141304224719037) (lf 8707800041680603316260) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269787) (lf 11677319208) (lf 1269787) (lf 1269787)) (node (lf 9224227824150015983770) (lf 698139315632504846) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556802080) (lf 1153052355618258952) (lf 193520556802080) (lf 193520556802080)) (node (lf 3457321) (lf 9002947965552190685254) (lf 3457321) (lf 3457321))) (node (node (lf 88859811120685952352403462) (lf 711654505045000216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 129752774836256) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 1153052356020912142) (lf 16040911047) (lf 16040911047)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 10920940896786378440740) (lf 98959536488472) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535120453701) (lf 1044925283906158628) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234301610) (lf 8560172037099036901396) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9195012228) (lf 16913031292) (lf 9195012228) (lf 9195012228)) (node (lf 1482805) (lf 9297978755151535980574) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 1130537660848177232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389566565) (lf 936856480001851424) (lf 8389566565) (lf 8389566565))) (node (node (lf 83418980840614172431630340) (lf 138551552344148) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953558553) (lf 1130480481410842632) (lf 35737953558553) (lf 35737953558553)) (node (lf 15034138824) (lf 7674584199774221926408) (lf 15034138824) (lf 15034138824)) (node (lf 3260675) (lf 1153049059096592422) (lf 3260675) (lf 3260675))) (node (node (lf 18144022421519) (lf 98967723868206) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091037) (lf 698140415546802196) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 1153029266142167052) (lf 1892547) (lf 1892547)) (node (lf 3408193) (lf 1153056758496673872) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059428) (lf 1135006070465789976) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14027399367) (lf 1044926383417786406) (lf 14027399367) (lf 14027399367)) (node (lf 16980484301) (lf 891795194289324054) (lf 16980484301) (lf 16980484301))) (node (node (lf 42334217805837) (lf 774704902311346204) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 1135006070465789992) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223437) (lf 1130537662727225452) (lf 6510223437) (lf 6510223437)) (node (lf 974951) (lf 1107999865461932064) (lf 974951) (lf 974951))) (node (node (lf 47832447049751) (lf 15033171992) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532897460) (lf 891797947497889800) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056403) (lf 9002839845076273135624) (lf 2056403) (lf 2056403)) (node (lf 3195157) (lf 9002947957855609290808) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293663) (lf 138550545711156) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819292319) (lf 140754333892628) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 882783596853854222) (lf 7852564549) (lf 7852564549)) (lf 3342663))) (node (node (node (lf 13221798021) (lf 1335336) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 6346391615862070296604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 1062950677531951160) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17248936173) (lf 8560181045397803286550) (lf 17248936173) (lf 17248936173))) (node (node (lf 1171471) (lf 109962102112296) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 7084369473998944649260) (lf 65424767508519) (lf 65424767508519)) (node (lf 1089988771729391762) (lf 8559928836122088685576) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852597305) (lf 8707610890496253411364) (lf 7852597305) (lf 7852597305))) (node (node (lf 18143619768341) (lf 94568603549726) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548443) (lf 85221546655756) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 8707800026287440527368) (lf 15101305037) (lf 15101305037)) (node (lf 3473695) (lf 8560226106682844512324) (lf 3473695) (lf 3473695))) (node (node (lf 88255274414891845003001860) (lf 123158724870216) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 91269867290656) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 9002839848374808018958) (lf 7047274535) (lf 7047274535)) (lf 3375445))) (node (node (node (lf 13355786375) (lf 13691543628) (lf 13355786375) (lf 13355786375)) (node (lf 16040452239) (lf 819741997224230942) (lf 16040452239) (lf 16040452239)) (node (lf 114912724082885) (lf 140750642962500) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908945) (lf 1044925280483049504) (lf 1908945) (lf 1908945))) (node (node (lf 3422740499) (lf 1135014320695902262) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669479) (lf 900818887158333492) (lf 135802102669479) (lf 135802102669479)) (node (lf 1540278906820018198) (lf 8781325793804024987656) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 9445872513899808129212) (lf 1153035864822644772) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302683) (lf 13422362664) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 738675560569667598) (lf 4362575901) (lf 4362575901)) (node (lf 17248821471) (lf 6124985642184786214924) (lf 17248821471) (lf 17248821471)) (node (lf 3457325) (lf 9003056051943247773766) (lf 3457325) (lf 3457325))) (node (node (lf 127005875298439) (lf 810733698323546136) (lf 127005875298439) (lf 127005875298439)) (node (lf 918844288368394372) (lf 134150821412896) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15503777959) (lf 8707538824106122330132) (lf 15503777959) (lf 15503777959)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 138546786926616) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 1071946881670430756) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792233005) (lf 8707754996888236507156) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13422895238) (lf 95660598911000) (lf 13422895238) (lf 13422895238)) (node (lf 64325255864341) (lf 900806792530427934) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436432455) (lf 1062977065811017832) (lf 5436432455) (lf 5436432455)) (node (lf 68727329169461) (lf 1107993268392067104) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85771907383428) (lf 10469212184) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825655833) (lf 1130484879457419272) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 6789149491433807593480) (lf 761883) (lf 761883)) (node (lf 3482023) (lf 8560172056890246201400) (lf 3482023) (lf 3482023))) (node (node (lf 10551816850382935736334) (lf 112161863598126) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 1130504671472320532) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 1153049057351761932) (lf 1925283) (lf 1925283)) (node (lf 3522881) (lf 1153055660595642472) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 2483200005) (lf 2483200005)) (node (lf 11611234469) (lf 963870381587218456) (lf 11611234469) (lf 11611234469)) (node (lf 13490512009) (lf 1130534359494672422) (lf 13490512009) (lf 13490512009)) (node (lf 139104127590573) (lf 1107967979624333334) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293049483) (lf 85767544659996) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025317) (lf 105558753935400) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 1130537662861443182) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986896951) (lf 140753058463776) (lf 7986896951) (lf 7986896951))) (node (node (lf 100615985488019) (lf 94568469331996) (lf 100615985488019) (lf 100615985488019)) (node (lf 12886417588) (lf 1044920334828765192) (lf 12886417588) (lf 12886417588)) (node (lf 9224371956932425629850) (lf 7674728314962298044424) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277079) (lf 8781695115361749106744) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293657) (lf 12214501430) (lf 53330676293657) (lf 53330676293657)) (node (lf 1441187619047702584) (lf 1130494776001740822) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 1062927584633028622) (lf 15638241477) (lf 15638241477)) (lf 3391821))) (node (node (node (lf 1543577607) (lf 11677319203) (lf 1543577607) (lf 1543577607)) (node (lf 34637770711055) (lf 918820090991149084) (lf 34637770711055) (lf 34637770711055)) (node (lf 1053954476615417994) (lf 1130534360702631992) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1958121) (lf 1153035863883120662) (lf 1958121) (lf 1958121))) (node (node (lf 3154370575) (lf 5637693480) (lf 3154370575) (lf 3154370575)) (node (lf 65424633159703) (lf 7527172396562072010796) (lf 65424633159703) (lf 65424633159703)) (node (lf 51132995510293) (lf 6789068426640514777096) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056435) (lf 8560118002699601379364) (lf 2056435) (lf 2056435))) (node (node (lf 31338296188951) (lf 105563719991326) (lf 31338296188951) (lf 31338296188951)) (node (lf 1564827) (lf 1130504670935449612) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 8707908112678497615880) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 8707908145663846449220) (lf 3195173) (lf 3195173))) (node (node (lf 1026915284114751620) (lf 123158993305676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 107762541953056) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 1153029266276384782) (lf 7986798663) (lf 7986798663)) (lf 3539285))) (node (node (node (lf 11208417415) (lf 688195) (lf 11208417415) (lf 11208417415)) (node (lf 1433773) (lf 963857187447570462) (lf 1433773) (lf 1433773)) (node (lf 112713566560397) (lf 1130531063107223622) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986913395) (lf 936839987327189024) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 918844280247222307) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 864791189650931766) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134423) (lf 828737101985218568) (lf 14430134423) (lf 14430134423)) (node (lf 25636552766) (lf 7305739406784581795878) (lf 25636552766) (lf 25636552766))) (node (node (lf 18143888187405) (lf 15033172008) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107765) (lf 1130504671069667342) (lf 8389107765) (lf 8389107765)) (node (lf 141302345474257) (lf 1107962482066194444) (lf 141302345474257) (lf 141302345474257)) (node (lf 3457327) (lf 1153051260267364422) (lf 3457327) (lf 3457327))) (node (node (lf 1035927981061849222) (lf 85767544340504) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 138005219033120) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 1044916484389994516) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3514795)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 1135001672419213336) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 140748495478820) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726093) (lf 1153035863748902932) (lf 15906726093) (lf 15906726093))) (node (node (lf 9597722763) (lf 112163272884248) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 1008900880973791272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449698375) (lf 1099005862830047336) (lf 7449698375) (lf 7449698375)) (node (lf 1135041812513980596) (lf 1062958370958917664) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 98966516703364) (lf 11677319192) (lf 98966516703364) (lf 98966516703364)) (node (lf 31339638497305) (lf 137997836353544) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810643) (lf 8707610875103090622472) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 7674737348549831868472) (lf 3178761) (lf 3178761))) (node (node (lf 999903581552459926) (lf 138550143057966) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516151) (lf 1130517865612050452) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 1153056753933271052) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227973) (lf 1153056760375722092) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 548888) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 1135012667535654936) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455598217) (lf 882806692436803640) (lf 114912455598217) (lf 114912455598217)) (node (lf 909419) (lf 1153012774138593302) (lf 909419) (lf 909419))) (node (node (lf 112710479093893) (lf 1135014318951071772) (lf 112710479093893) (lf 112710479093893)) (node (lf 6936804533563976614036) (lf 963880277192015912) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 1130538762775740532) (lf 123159329734856) (lf 123159329734856)) (node (lf 135805928259766) (lf 140753461166112) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118208171532423) (lf 105563585773596) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 1071941932593037320) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 1153029265873731592) (lf 8389402717) (lf 8389402717)) (node (lf 3391773) (lf 1153055657374416952) (lf 3391773) (lf 3391773))) (node (node (lf 1351843) (lf 109964048269376) (lf 1351843) (lf 1351843)) (node (lf 1441187618913452064) (lf 1062934734277804054) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 15906676901) (lf 6125057700878335901710) (lf 15906676901) (lf 15906676901)) (lf 3539277))) (node (node (node (lf 2617368583) (lf 12080144436) (lf 2617368583) (lf 2617368583)) (node (lf 11142328850567594852366) (lf 7084333436405832597532) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162629) (lf 1130512371275055172) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248919785) (lf 9076861016248450646038) (lf 17248919785) (lf 17248919785))) (node (node (lf 86871016292486) (lf 94563637682220) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104730989123407757334) (lf 1135001672419541036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262509879316) (lf 8559955857719852957704) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1711436585662906428) (lf 7674728330355460833316) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 31337759285257) (lf 117658348077086) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056371) (lf 1062934733606715404) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 1153049057083326472) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 1153051260133146692) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 16912449620) (lf 30239724216359) (lf 30239724216359)) (node (lf 55531042086981) (lf 114359611818016) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577798375) (lf 1153035863346249742) (lf 16577798375) (lf 16577798375)) (lf 3490135))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 7084324430306089467934) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 1130537660177088582) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577896691) (lf 891813885987192864) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496403) (lf 112155823800355) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076626847213796245654) (lf 8265105215404137693238) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430036119) (lf 1044909887320227848) (lf 14430036119) (lf 14430036119)) (node (lf 17249050817) (lf 8781478932684030279718) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663780156267462668) (lf 100067101294636) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 1130531059349127182) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 1153011673955860492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 8781695128555888640080) (lf 3391797) (lf 3391797))) (node (node (lf 57727112241189) (lf 810734797835190296) (lf 57727112241189) (lf 57727112241189)) (node (lf 127007083520135) (lf 1130494776941264932) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449976939) (lf 140747420729364) (lf 7449976939) (lf 7449976939)) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p30156 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bba892c7ed0ec5448e293848aa24310442fb511f8492121c06444fb89f613dc29b511d848e060486f511b8b261a7288cc07b2065445e1e58065082213ac884c5d7221204d288ac5c12125444e1e98fbea223015c09a80030111443e0aa8e6ca21b0b5c87c510b879a0fec0999109a1e61eaa2ebc5d709d60fea883c7ed0e4d0c062f5806f08110bfe17f83530601441601e90cca20701740c78132a20316d42fe507f837241fa87cc1bb21f143fe27f8408a1fb003c0058144a1f7002c0a350f98b9e018c0f250f787aa100a87ac1350ec243ce4078736a1e3113404b42c980ea101a162c2c906960b1280dc07b203543be27e8402829b00f40478015019105260a68017029143b687690ef1cde081c74150ef8416083473550ed99fe33dc1048cf2a1d706fc02381d2a1d30e5c83946a586560c9c51446a18d4a161435050e7803a02e47e250e58aa212f4871c6fd0af51dbe408876ea1c306140788fc48ee71e643b950df813e031286ec5c10d3d06861a783490aba068286dc2eb05ca0d9a0fcc3af076207e286cc3ad05f1435e07881468f87191425387b7104a1f0a86ac78b101107360dc803304560732869c0f10235434604f80e0a19f027c06e50cd813e0322362c6d50e091b06360858d0d893f6e0b78fdb0a6d432e2f681f88f0b206c3c250c987a617041fa418982da0622863c09f018d43160b9816d018d430e04f80de8433070c10c8024a183246448b81a9125d4286850808aa17f0b3c0f250bd8032167a85dc3d307e2003422b50b9879a019c1fd50b785060d9a85ac04d022d42ce0e085e90b3d42c60dd815505ae020c857c1e5215b039438f50ab81f213dc26750a982b6245a853d0a7135e1a444d450a78d261a544ef50a5810e1d5e3ab881f0e41428e0728802a1431e9c40e871e905f20bc41887cea13f005c00e80dea13b108420a8b30a13731641498ba8a1331a445d4509789b6425641387d390361f4a849c3d30886010c1f950918b3e1b5c3418536a11f0f340dd875d0f4e079435a83faa11b24d44b681a71299208e1ca83b68e27208c38987f10acd206641386d10e2b1c5440c46dd8a7e1b72845c3cb07c5422640e87a6a10f0b3c558508583720732841c06b012137ae48d832912d92e3e0ad815502c237aa58cc919034e249258acb8f1632053c58a4b8f82b605545c746818dae1a02840c3cb0b4e106c1f146818d0214da83fc2930b5200dc0e7507d81e2045a066c4510a7a11a2065c0cb001a0332839d0730acd41ee0b5839d024e064a83cc16b0742035c0ca507786f6185c37050758ad241ce1dd90718fea1fdc3ca419f82de067a837c53b0ac51bbe807874c823f155437741198232003c08f4099837e01042e182b703b1025e04c800b012d41b60358096a0d701341f7470d80121c3438550698c12115a833c0a308e60322281c5030a6d102e03c840aa0cb15a4831c6f920c33ea43f7473990361ce2205c3d50a0a17ac205505f8b6e0fb282ec1c105da07da82dc5a9039941061ea9040a0b313f420450578382178c0fa428b85160d9a82ac28305f5414e026811aa0a303c40a5504587aa4112827c3d3037e013c012472f903e1cba5c2cb87170a14da826c5c5009e0fc23d1c7ed0f45412e40f8756a09319fc3615047851e0cc2822c4ff085e1012218c4312087178481b504189fe10bc204503f89fa1b0a054c173015140f6132826106cd40ee05380dea0730f54202503787aa101a819c3d5206d1d2681987489f7b1c5c3a747c59f7a1f1281bc5ef080d40d62f681f68e33154c38c503390621fba818c5eb205f0f54205502d87aa17bc205500d82da4032815c1c10bde07e280bc633202d40a62a784b709191cb6409872ca01705b480547c190621f02813c7a10e63203c398480b9026202a812c67f0d39408e2a7848ca04315441c4901f8daa1bba80ec81f0f39406e2f781f6a033202c409879e8fb320c43ec50178972123a80ac73f0fe11c5e38b87c48ed720943b550139f661fc2808c7d9106220823efc7f70fbd403e38a87dca01305b4804500d8aae402e1c081888e8b155c3a250098ab2400a803c79d103e2012802c16f02e6037a801c38f0311400634983770dbd3ffe7d486f69ffb160435f4ffb877e20aa7fcc6f71fef3ea44104fe786ea3f9a7fac3b706760b6a7f9c3031fe30d6c1394fef817e06227f6c1c3038a0d9a7f5c3b91f4e1be27f4c71f010d1e0e36a838d0c721bc238ec71d0f060b6a7f3c54d0d261b7a7e1c3931f853f967e483b89fc71e3c39fc8250e7d3f867e483b69fbf0dc41b68ad89fbb036c0d04fdb81f2067a3bfc8250efd3f661eb83d90a6d3f5e436886b00493f5626184de9fa7130c2784fd1818207441274fcf85063f3610b838506cd3f2e0b4854d02f53f267d9878e9f8f249c0d889409f8b06240c2838702353f0e13f82da9f83153436f4fbf8b820fca3fdc75501cb20743ae40e381c60054072479790760edc38dc71b0f2d1dee38d877a8e131c243fd857e9f7b204441b4fbb8df23ee612f88370eef20443bb4fb781e200927dac16f03413ece41288229f6301a406f4faf8f1a3eb641887489f5720e43a8c7f70ea13ea6418882e9f4f20bc418878c8e8b05b40618719871606221dfc7190e89061e0b68186877b0efc19c83bc9f4b05a42a0836f036a05ea7d1c4530915) (ReplayFast.packedGroup 6 0x81476584031dda175c3d5880f0e6e13ac0e085f31816229c521844f009a43e40fa81f10b020b2c1fa813501d2009408b90e78aae439a87ccee11dca343c1f9820523663b2a2becee121f215f487f8eec8afb3b9468783f3040a3b2c0398dc102a21064275857ca1ff3b9468783f3040a3b2c0e0820d228a3b5287ccd0f02a203ac7728ee108320f341f982051d9607041068ed508063bb42eb84eb0f56203c39b8a15826a0b2c393c1f703e217a48a34403838245521f9cd0f1dca1c9c206841f08323b7c77083d307e6014c02c80571d9638ec2f790fe87e7343c7728727083e3b7c1e984191dc2103450a804d07e616042e08eeb080613f48d34a159a1e3b94393841f1dbe1064770840d142a13fc1e991ae942b343c701802b1dca1c9c20c8ee1081a38ec0758151221a139427e8eed142a04d439b880f0ec243e488c8ecaa21b3b94687872708323b8420f8edf081a4444776915100f63b2c8cc910ca2a33b94687872708323b84206841f1dbe0f4c202511187a643be2f590eea1431fc43e8c8250fa10ed67f183b4a09301e4816500384ce43427dfc07b2059285616582d723163b2a393cee51a1e1c9c2728a1509fa3bb427f8e3b0d9a3b546068c0b0d923bbc7758fbf1d96443416b875d0ec22074407871f0e6e443c8884fbf838201ec2f7901b03ea0b8481e86e785661b9c3504727942a343c85091ab0e4e456c71d90a11a1e3b946058fbf1dda1b247778eeb22ae03c415c850b023604643508575008a400a7dfc727142a456c71d80792142343c178915923691c9e50a915b1c7601e46878ee50e421ca43939151103e1e2c3f68ecb0f3a20243b181bb0b9e079416590510296380c007802b20923bb41ea8ee50d923bac8db8edf08523efa8dbcee52363169c2fb504980f241447018ee50bd6141482484291dd63b7c2d291a389b245ee1e583e4a2b7343c8ad910f2369456e77287270fda1d8c8a88ecb221a468c87c51518e521e2c40490a1142a0f5477281c100f617bc204901b08520bbc76f8eed0b4e172c2fb50a1a1423b528a0c1bb03c942868508a14a26306ec2e7917aa1433b943668eed0bd6450250acd0f1dc2016c8988ee50b9a0f3450a84e507f61e9c40e871f0f5a1fb43b190a10a0246d477686c91dd63bbc1e391a11d9606ec0f282cb22b60cc2850ce3b1a1e3b8450a84e5221e428211dc6070475428677285cd079a343c02d90a0a28b0bbc2f681f703e601cc8a2508f87120d9a50acee12262285471d91511dda343c02d8ee50b9a17cc3648eef1dd60f1c8d08ecb211e207438f91b51cda056c70182b901e21434829844ea3430bb419a4a15a2a23bb47708d0f09d6443c50a51519dc244c48a882f10d8145668289158a327094486851519dc244c48c98ecb1c76343c8878e3b236a3b9439387ed0ec6468487c5131a3623b2c76a8d0f00b644c439391510fda3bb43b1808ca2633b546879131236b022c68751519dca1734394878b101245428d8ced51dca467c77285cd079a343c02d91b109ca0fec3d3881d0e3e3b5428091b51c7546c676a8ee5233e46c476a51b582b2022a361c2f70d85432e03b81c105ee432a8d9c267228b09a48a246c39dca1b3c361867f1dd546c62f691419dca1b3c8a051a9838246a28d7c079080946b63678eeaa35701648d581c11d951f763ee881b0fc946ae02c80571d9638ec8d4c2ed2035469e3648eeca34b0bc489b51a39dda468616586c0a2ab17b48aa519f8d9a3bb28a8cee50bee1b3c2d085a31dd64544777519d8bda1af28abce030056455c04450d58e5243542fb519b881a40da8b5c07922d514161ea80790a0a1022203c3d500de101a87ac05b02a203ac16b84eb21ea44f2899c5b7226546663ae881d0e3e020a3c3c8310f0e0d1a392c737101e1c92857c201215d465e8498edea32b030c08b457d805603ac2be8084a3270bbc360457d8e3e207439987290f161ebc390881f0e160f341fd81330afa0344004510989d60b448845191859a44f28c7c03f012146361ea85e10872101a8c5c1c12035462601f808ea30f063c6e051859c063b5477582c5052e28aa8c1c2f10d623bb28c0ce03029e39b28bfc3d307e545468a88ee6a2fb2074399517b859a07928aec3d3009245728bcc50105e205228bbc2b90d4545d61318366a2e70ac41528366811b06ec04651718bfe186a813d02707c945be0758134a2db0a3c15882b31c063bac26c80eb021d45ae2f083d5086a43fa8b4c26720ad459e2c785910049459612880e0a24b44943d6515d890e0fc2242c48508ee14da82cc3d50bbe10d482c4ee5a2ba3b9211dc2630476029411047fd903e1ff42bf5163838207da8b0c5e10856457e2db85fca2bb19b47775127a24e0cd28adc2b922b3380c8abc15b1cd942fe0dd8059011b176485f408b81160004046515585de07da8a9c3cb005e0f92899c3d32265454633f86e50d39453e10f8366a29b06ec2ec82d703c9452e2f0914987aa10d4203514784ce45167749143894637028a0ceeb227f19fc35e5133809a44ca89ec1bb0bb6079289dc5e320b944e60988009031a026c06880e71b8144de28086c0a26b0f4c2db913388820fca857c1bb02b20b34857808aa263058473650a1a1420fea897c4e50d8144b6005801b1f7d08e6123823906cd44ae005801722530ae408d5127878e)) (q (ReplayFast.packedGroup 6 0x3b2e2f390f69cdb019c89e42c987aa0b220fcc1c103f107362d681cc9c770f648554e0387ae41a208fc6d5023d3706104907e9afb0f4c8354d0f80f24112606c3d320bd302e03c90408e3305b438c40fb82e203ea343c6d70d0d08860e1822083eb07040fa41f3838207ca22bc3d708ad060e0b68182830b05b40c2418b82da062a0edc1bf03b507660df81d883ab06fc0ea41d7837e075a0f8c1c103e10fbe1e983ee87eb0f4c1fa460f8db2183a376c6d50dd91bae36a86ea8dd31b54374440987aa1022267c3d9099d074e0df81d2833b05bc0ce41a382de068a0cdc16f03351bc636a86f098130df47e043f187a60fc21f6c3d307d914162f58504942b01dc89d423b838608ea40ec07322d11e0e03d902a8afb0f4c82644058aaa1e0a04dc47f07e10186012858f03e9000e2028ee10136019c76580030afa01ac0308dc1101f023c3d3c00d0f3b099c0704405800615f403583d5086e13fc202476580da070413381f48afb1d94001857d00da38ec03287271dc11d96001857d00da026c393c5ef0e1710dc81b457d9c763b2c031800301360f9621b80968603007406242e58bce40da159c43700de40ca0f2c43707aa13f4180409b80063b9477087270136104476f91151dd61b3c3648d0f1da9026e04d8ed51dca1c9c8d28eed0d923bac77783c7066e0acc19a82e305d23b843b2870a81371c9c090809b1dca3b842e6800318121b3c366832b062e3bac17291151dbe15f476581e5227a0f94701457d8afa3b92393c09b1c761c9c8c04765800601a46068c0b06ce098c80d475d80da023a39bc5bd22b91cce1d68fce8137026c393c003007e3b84777808f00d21c2e6e084a30cb63ba2383c78b0ec91b0e1e3833683cb0b9477285cd0406079471d8a432261079617280031dca173403580f103ca207440185f68afb1b3477685ed0a021b0a1f9c203226107960dd83cd0eba1e9c0f283fb059613940a543e388aa1242175c2e106cd0b960018ee50b42169c8cb42a781ba09f486780a50cce093a0fbc3c70669026e001809b01a7103404b409b87e607dc7658e031dca3b841e6857d1c76026c77586c91dda3bbc77580031c060f1c19a833705ca0b1c0698edf0263110c04b40d39dca169401c84d9204e45b204dc0eb1dca17346068c0b1236026c16582d703be0ccc19a8eed05660a9c1e083671cda1e74885818f1b82098c48f409b8006445476f803901d606ec77285cd079a445c776892305ca0bac06981e70ebe1d8440f880f0e161cdc0048131013606340688fb11b81034e00181bb04a2034c77482591b8208e60348a1481a7000c88a8edf01d600e41e682511dca169c00186531dce08e41f1879b103a1c1c39980092272034c393423980063034605845908ca08e46be479d859644ba2bece0300060ea476f80391dca17341e6857d07f61ea440f800307523b7c1e6912705d20b8c3ce8eee8afb13948c1857c8f3b3b942d38003181a302c3ce83e308b208e46be84650cce3b9a80dc0a501c115f6001806b0af9343e8d28eec9487428c2fb472780d237021d4c0430886420a0fbc00300da3b8477281f7081a104404a80431dbd07de00183f300da100c77681c11c063b9477085cd181a302c3648eeb222a3b7c0fb8e3b01d613ac8859117059607c4199833506fe0a9c1d483671cda09c48c341f79dca000c03684031dda1b2477581c11dc2303460582ed03e207dc19983350bd20dfc15383a91dd20d9c13891428afb052c007808e89af029c07043f39daa3b94770800307e6104476f911523590fce76a8e031dca3b842e68c0907e638ec2be8edf0b4e1c9c76581bb04061b3477683e503ca0b2c89b43e580720f343af8765103e1e2c3ce87af07c60f941fd84d709a211443eec51b0fba13c2393c00307e638ec772806b1daa1c9c8cf4a15811e202600680e0847308e40a6472783820bdc81a457d80064454221918487e73b547018ee1000603ac3938eed07e63b2c036857c87e73b9410183f28afb3b842f6857c8e4f0f34884457d838246cc0fa43f39dca173400191310d9e1d94775878b222a202476f85a72241000e7728d0f07e6083476a800300b646ac77040039a1e3b941f9820d1daa08147658003235238ec8878ee51a1e0fcc1028ecb000601ec2f7820d1daa302c606910d078a15f415883368afb3b9468783f3040a3b2c001807b0bde380c8cd8d0f1dca0fcc1068ed5040a3b2c00191a91c76070403d85ef03ea099c6e0901b059639b4075802b031e04c4392808480073b947708d0f07e6081476581c1041a3b5400187271c75000e687910f1dca3b842e683cd1a1e10642be84e507f61eac40787370f4e207438f83f3040a3b2c50a80731b8202140018a42942b3b9477085cd079a343c20c857d09ca0fec3d5880f0e6e0fcc1028ecb038243e40018a14a1f3343c7728ee10b9a0f3420c857d09ca0fec3d3881d0e3e0212521d1031cd915f67728d0f1dc20fcc1028ecb0382083476a857d0e4f0bb403b87268afb343c71d910f1dca38ec2be8e031a1e0fcc1068ed521f244ac7758017040a3b2c6068c0b1486414c15282b1207a469c87fc1c105de17b40f94a439a1e3b9471d8ee1083217cc2278a4321fe13ac77650f99c76343c88790f8a21b07040fb81f505c240f287ccd0f1dca0fcc1068ed50afa380c77083cd0832) (ReplayFast.packedGroup 6 0x90c0eb91850b86449c79d42659f3644e47c885c90896358c02d91ad07f613941328f87225e142a8d7c2671e2146b61328f870896358c02d82410f5e1ca4043844b1ac600b40178ef51eba171421d809a887b16dc21e809aa3570134889409b8092026a3e6c46b0f761f328d3c5b9234b0ad40ec5197852a465a8d1c0792085467e2d9908aa33319140f151978b62073a7d8c5b31f61183e229860ea3230a0c17e515780923f3a8a5c5b7088217f275cc2cd15611e762ea805904b2021c85681e284cb12647cd42419f3609941208f910016452c7ba866f09323e1a170c15b1d710906013800b001a112c6b1820504163c4477a804f00963d7471382411eea128c3ce8de48483169c2258d63083e082c77a820d1e7608147888cb31962465c8d485ef1bca397c886805502a20904157808503aa1c842e1901d23463e72132cf9b0896358c6598cb104ca366417091571dea46447c88205041a10647888f3b234a3dd28c8c44b1ac646443378f75082e3e1a8abc44b1ac6103410581fd1f223c448ab8f7500f6410a8c8c44b1ac645843378f5d083a3e1a8abc44b1ac6105c8cf42e18896358c17091911f22455c77a81fd040e3c4479d8a15231a397a8abc44b1ac632cc65885b903b2075c1c291991cbe455c78882011e7608dc8d3515780ee455a8d3d1991cbe32cc65882a306ce0f041748334a333112c6b1815902a23cec15a8e26a323112c6b18cb319620814106820b1e223cec77a843100f601cc8c84431a33644342c081d903ae0a8c11b903d06ce0b9c0f842e18896358c0148cb319620b847ba91991bca015404287210e5610c47c88205041a082c7888f3b1dea469603d85ef221a466e12082af03a510c62258d63013a466c77a81fd1e2201ec24e8430a337112c6b180290b72075c11180b308b2466c7ae8461233f19bc7c3519b88560fc28ccc44b1ac6465c7c8881d1e2207f477a85b90bc210d42fe519780ea112c6b182051e22099c8c3c5ef03e90b862258d63196632c424c8f87094637943378f91040a08341058f111e763bd4039826703e207d417082e70b0207640eb82af227708dc1b342658896358c8c38ef503fa3c441058f91103a37941038f3b142a397c7cd8eb902aa063c89d82650336246289dc81d2276415a8c8cf75094637928c6c1551d7144ee6f2807b2275461e2258d6323223cec8c38f11040a46328c8c44b1ac608348c6cf91048645628c3ccb319624616125824303ae43ac2c085830546443481e801503e60884173836684970abc1255183870e060a8c0d08b200e17da858c069013e42c28b6c069012145a601c8293039d459603182cd2281458e3e987e0a2bb170c0ec515b85060eb417e51598b72075a218c4311f0d092e12581d2a2af178c2dc9155a2c607d40ec873303ad45462e281d8887f010c21f8092a28f17140eb51458486075a8a1c06b011d444632d8f9e8897112c6f28097086e11248888f74a27b01040e9513b89463dd289cc66d1f3d44de825830d039d444624d8f86901f01bc8c6444b80d2023c4078f11012e4444034800d00823bd40ff8f910872112c7ba8f87093203841378f9a901f01a4407511180d244447ae91318086110c04951118fda025c2068437089a11247ba8f911f0e1734888512f8af23e7a895c01d0235449e3678f9ca24b0e1c2ab8186a24311fc1f75105807616a42fb8805203a412c845908508b2088c8825111807a181c6cc510f881a10a48d88f5c892b173c10281e2891f123c2908494a163176c03380e522ca078a777c025026e0372303ceef1dd108fe1b3823f0c0e42c2885c5670e1e1fc2884c0f120a5440e14182bea1f317b40fa50e9843e167a870c0fb004942c60508220a157117c84050a38e7e3e92171c2e302950fce03183f2a0ff179c817506b8a9e122a774c0351dd141a62d7917aa0bf0d24181505b8a4e15ea826c5df0bf941161c08186a0830eac0cd5035850a03ea819c06d012540ae2ef913ea04f155c0c2501b80da20923e5c7cb0f3d3fce3a9851a9fdf15740ce4fdd813a1c327e7c5b722fd3f1622a80a89f87301460385369f830eb47f94fb188c2422a777d00723613bb68d885a70072201480e917a9dd744947364ee988c24202773c5bd07e13b961d78ee18aba3ed276fc38703113b562a981849063153c2bd482584d2207e2f481f4903717bc204481380ae42c2408c16d21c120060d790e88fff05b47e2409b87a6026a3fbc07301251fd601e808e8fdb01a404745d7879a175a3f5c06723211fa60dc905a819b12bc066417b82d205ea0cac16b03291f9e2ab8fee839f06e40e7417d82d205f20bfc16902fd05e60b481788fcb0c1c7e1419782d6065a0c9c16b032506460b5819083cf06ec0f343fb879a0fea0f1c1bb03c507860dd81e08f330ec47ee47538f321d4a3a3c7990e8d1df63fb877c8fab1fdc3fa47bd8fee1f523c5c7f70f791cee3fb873a85031e2c14047298f161ca2263c7ed098d1c463f687108f5b1fb43d647bb90221eea3b3c8110ecd1e0640d87808e1f20943874347904a0d1a3dbc8250f6d1e2641887888f97204c3e5472b903e1caa2bfc8010afd1f8e3ff857e8a371fac28d47e18fca146a3e6c7e70a351e263f0851a8efb1fa428d470f8fc6146a263c7cd098d0d1e3c4834685031df414040098e1e0022388c7110011))) (q (q (ReplayFast.packedGroup 6 0x1e043b6429f867e0a7a913c55b0af548962bd92238ab61432910c3b7243f1e3490ecfa923f9137e3e984dea43707a486c462d8e221f8a310c62d0c42167a90cc6b1242f0e6437b4de78c8a379a90ac82d23a1477e8ef8958a4271f7c278482f89861ac426f882f0ded48461d291fc9ff30e943588ff923a147ae1c691eaa41f1144387520d8a4e1242905c5bd22fd1df63be882a8fcb1ad43f252098f1e0eda7f0c3711fc21b7a903c27f0d2e47ea8dac5450da246d436f52059f921b82901c52d0921119e2288466a3f70ddc8fd51eb8aa247aa900c5e903e547fe2a98186a3d71bf48f551fd8d621bda0cbc0d7032d47ee14f878123f3209c36f51f7a0121564124901ea3eb1a5436851f38d120b0a16cc1df05b12bf635886b315f947c635986d0a3df1acc4d951ed8d221a4c57751dfa3be249a8f5c631203d47a641587d50ac5479e35991cf23751b768dd869110663ecc36e51e5862e1acc8dd8691239d478e2a29000a3c30ae435051df835609ec4df4bc5968605545e24fbd9f7a129a8eec9590356249a8edc4510f89476632286f8a3af040c0bd47c58df21f1425351d58d661a441cf86f71fee30228e9c5450d221b7a8e8c6911811473e36891cd8e2a20d28e5cff7237547263be8838a38f1f4c26d51c58c8a1bea8e1c0fd2383154c82251bf8d721bda8decfa923770e7c8dcc6b30ded46de1cf86b31ff240023e3c5e303e51dee3bd87c6a36b1c5441347df8fbe20e28d9c5c303a946be22b8536a35b20a43dd846aa34f0134773518d8096074a8c2c1210d4e0bf28bac5b903a945a62a9900aa2ab154c0c4513980f240e2897c3ad05d609ca88ec91f01ae2462888c5b9221f01040eb50bb82be45a43ab808a9f6f01c47db508f8bb6078a834c283211d41760ed80c3023141262d4802d0e421c7c82580e50fd2073c24a837304261dd62e78059092a450413f839b068e1dd412f425789b241a2129c5a9005a173c02a87210e3e412c07287e9039e12548a0827f06e6094c12b87698f0e1da41194f9f808e075a1e1c3c306cd3e7602591a69f37157c7da4f918b8a013c8aa4f1180ee417277ac04b0b860af40ec4e5f80920fba6f2c42922fd36662e2804f07e9358e2e68419005a182e2d486c2889708dc305822084cb00bc044409ba222026a120c5930b061a8a04dcef51f3e397c132809b1b323e6c89c8f910b9209042258d63100e441c7ba8de500e23c442258d630482026c6cc82651f393d768838f869deb3e6c120826522723e447ae8ef50b5217242fb4f878052021a7bac02900aa021a659c5c519653d768249107100e09947cd91391f22172412091b10bee42ec7ae85a11f0e013c24c910f1ee941267cf8e5f04ca026c6cc8f9b22723e442e482410896358c82480531e23016402d8f111eea44747c386071eba449e27f8429103544762f78c0aa09309942258d63013636640148241010d3e7e132844b1ac6026c6cc80290482015c8248f9f1dea112c6b1805704ca026c6cc8f9b22723e442e482410e42441c80e8807223a3e1c24c8f3b1dd23dd42d08f5d009e443e887917ea2430adc0ec511da20e201c7cf8ef5217709947cd91391f22172412085f7236216847ae8cb3887632ca7cfc44b1ac6099404d8d991f3644e47c885c9048216a47cf85f6a09346340444f9f80ae3e760148807220e021a79dc0290b921b0e86a808684cb44e47c886c31cbe3cec77a85a904c93cee2258d63081a44e47c8841f1eba389e2e28cb3809e45fa361d1391f22112c6b184211f0e10646878f7484cb026c6cc844b1ac600a4120805704ca463404142e188de11ec09942658896358c89c8f91083e3d7420c8f7508423e1c206809b1b3200a41208cb319621c8438f904b01ca073c13282e10d8604cc23790370b02162c85d46c388f60fb46be85c11c4e0a647ce4265a2723e447cd844b1ac601ec03a826485c3112c6b191391f2210647ba840d2071099678891851bc904ce27c84f30a6d026e89c8f910896358c04d840d0842107c7c38f5d01e70124890409b8896358c04d80551bca016478880532005026e09991391f2203cc77a85a901363e6c2e482410896358c86a8088826744e47c880f31dea16a404d824104ca04cc390904b039e0a3c1918f9f0d863cea132c2651eea112c6b1805700b2397c78884ff209104ce04d82410896021c6b140f3813609042258d6301e6379402a808701e6449c6f240f381e6389c02381bf013609947ba83d522723e44120844b1ac6027c03a802501d2430c0c682e1225e022438f80e522fa447427281390266397a897c44b1ac6015c02c8e5f1e2204e481642e188960b846b140f384ca3dd48d680f31bc9447603a844b1ac6038481782510bde44ba079c04707aa06fc03a809f004a03cc6598cb1218603841d8911d22e946b62258d6300aa026c1208087224f112c6b18055008e44e47c88f9b0e3e03948938f11230b096424a409b84ca3dd42258d63005e3d740168ef50b8a026c7c3800122723e447cd849d1bca027c03a80e104a2461440180e5092a46ba8c2c44b1ac600ac713802f1eba00b477a82651eea171404d8f871f3612746f2809f00ea413c07980e121860ec489c8f91004e17241208cb3196217dc2d28f9d057a1a840ed838d047a0d9a04dc427013544be24a8f10a24f44e47c88cb31962) (ReplayFast.packedGroup 6 0x1c3494f4439809210e2386c0b5191210642088b3b18ca00f421cc47f2189094e05a866f191104b601e8092816b1cac5c092dd0e1a02d45af8049025a10b403792d6825b02d45af870d00920f4c3958b810872304c0b38b3b005a0154096896514ea30cc79d80870f3a094c96f8ca89e771c3405a8b5f009204b459d8421192e16dc6f2412d8e5604b253ac17102e6070403d80248e1b1cac5c0870d25b9259621c8a7518251c3625585250a6a122c632872b170210e460980b516be1c348628223007a2cec20e805512ca29d60fe820b1866452464b49658b6600ec85290848e571cac4b24a57a55a42124b2c16f12ca293613780e292cb31e424c8ca88e5702d45af84ab0e1a05cc0b7807504ee0372386c53502da14940b980cb018a01242454439816a2d7c023812f82da05cc12180c4825b4b745c040b588722e0409680b501ce30ca096cf3b12ca2cec25585350a4a02ac248840d083a15f463240b592ca2cec02c81dd08722e04096820125a6313c05a807518f2126496d40b59e763e745d185b912ca2cec014817102e6413c632846117ce05dc0ad80850e4240743958257016a32b4111928e825b3cec0df8965167610e45c084ab0a6a1494055849102e205b40b9812d209e319423088d514ae009402592e317cd04b60148059010e1c7c84480e50e4206ec29a8525015612440b6816f00ea01c463c8bbf079a176c73683fb025e04b453a8a4d015a1c3279dc965167600a421c816718263ec464b8421041616a496c8c3300b23cec8248086a5b310e496acb8101cf099c0734fb198263ec463292d5095614d429280ab0922103460652d582de110494f4fb192ca2cec0148439170210747d887a5103a1ca46198059259707f4043496588724b2c5c04439895614d429280ab092205c40b9809d25b22cec9708c33093a126c6548c7907aa179c03792e7206e319421c803508c2325c774879f0e5a02cc111896510de00924b2c16d00824b544b252e780de010c95b842d0b120fc2970d2d91676406c97052e382ee2e8a8a4c5e300f6452296cd2d925c64b82972c2ed03e14b8e134918725bb126c63c52d9a5ba4b62970c49d19514b6624e8ca925b2108496f52d980aa30cc24e8ca91eea1c8480e849b25b231e296fc657192d4b6601484ab0a6a149405584910cae325c7748c6525be4b6460952df885215f296ed2d3093a4b6e32b8ca8a5b307f421085cf0c154b5e8b39036a5ab07fc60952d39866081464b52d18f96422a967c5a3040a17da073c17302de039a960c26701cf01cc07352bb8cd2199c292852b0af62fe40b6816f258205b40b792baa59b25840d28948a59701a480252c98a9a0df437052c7a0f22fae7d783b896d72dac24e8beaa30f01ec8c352c5884216a41058f3aa51315349444cbb893a32ea961cc170416326a960d2c1126606bc4a452c1836a069c4b052bf82e205b408b52bda3763eac83d52bba4c6271a95cc5870b12009295bc17102e60f4c0218024a56b272c4a080af1305259649a8971015e2592959c15f052628aa08ac17102da012c15a8114a56310ec1f652af97ae104c5ed52ad8ff6078a0edc04b03b54aae057897aa55310ec23e83ec9ac7016c6b150b380b60fea08ec2bd0239180e30190b2a54b16f495252a785de1afa952c47d07e1459e0b8817322cd4a8e3ab8082a54305bc94fcde717cd4a7621782e4a537015c0a88082a5330bb487e529789ca0b2c8b7c05702a245ba94ac4fd05f94a4e1cb83b8a52317bc03d8f90a51f0adc0ea528d815e05f2945c61f0c56167a944cfe50dc14a1e2a091d6a50b40240229254a50706d40db8916a50304e409f8024a4ff05a42a0870e83b70af40ed527d87a60f5c245461d8c5218742cf527b8d321a6c2cf5279a37641842b35277875e157c0a0819ea4eb16342c086a2a19340242ac838f030e01141fa90c90c521bc2939c6451f7549c61d7813d033549be3178492a4db40542b3526ba02a15a2934c5c1235645fc933c0bf031549960ca82358e92159a118c235067a08c2931c93f0352255a7a7cf4f1a9a104c7b15261881e1074692525f883a106c6af51dd9eaa34fc2108f5a9bcf47746f3525d871e1bb28d6c549235a1b8a914c559245149562ac9254a3d315641c786ed0cce1bc2767cd131de2081476741db8b86076a22dc51908b6137283bc53d23d241da8fac62f0915473637b91cd063a47d292dc71b0a3549663588fd2a4af1f6c7d991d0a4ab0e3c0c34481871e4024240811e84bf035c322825e9bcf379c4df5253876e49467d386f6a49f15348db524d8d261a5458352378aa248da7dcc6451f721bea925c6632266122a924c5ed03e5491e0558182a48b14fc80052438706407a920c07303e148fe057823289bf137c413523d874a1be291dc37303920c8415052398b7e075a3bdc25f0ef6129a8f9c0fd23e548de380901ea4631a0c2674de792b2379c91852258d62206460451df8da2473437b4de7a3be256491b898304f226541d08de713a20dec32286f910663ecc8e989cc9bcf0e043818279132a154c06b80e3203e48943288de6a46f273c0d689268ef31de412f523580ee07c2919c5bf03a948c649381a512811de63a88778a45f3fdc8e9522d8dc63fec0bf429d868a0a72915c771077e05fa371c6170a921b8a914c38f203d1e062a490768edb)) (q (ReplayFast.packedGroup 6 0x4212287c5070af6143a4b2c01b21791d962d990ba8e5f1cbc490810512751cbe0858107122d1c9e3aa917d026911760df80470049100e2d3908a86af109c952424d808e0932086cbcb03fa2f3a073c04f016902c604280b108ba198c1ab80e702190d5e2018b37164a080c594410d8cd2043405a800b08ba02c441286630e5e1c9c1ab8c47041a3212393cc55041a326a1abc49d16fa08345ba410d88ba02c40868b2906ae198c59b410d88ba04343318764821b02c4331810c8e4725945908b2503f62ca222ec66901621174331872688bb02c40b8852b0a4a05cc0b785bf016a0914025800b03aa199c2bd8653257609e419681450e462c5422e47278872039c39388250e5e4b0c52b849d153d1c9e21c807b0e4e2ccc597849b16211c9e52b872709362a7e001820b190929d602692be8e5f2ccc588849d167d10e63978439166d295e5be820b16dd1c9e63a820b1809100e201872692cb2594103820117f9259661181fd1801204e0c789188ecb312c1058c00821b0834086472f8e5e30bc0fe8c0e8e5f08141058bfc8e4f312c1028c2288732c940ff8b20885b16f41f64403841a0804617435784120834590410d966e081c60740b1812e04342eb80b106ae100c226842c86af10dc2eb810d203601b421c866306ad10e60b9816f04ce03721abc35704122df463a84a319350d5e29a852b0a4a14c47e18b6f0946305a086c10d01621c9c0b7866306ae1cbc6f3435780da070495b835706ba10e48c5902d09fe4a52397c43720363154621876504ce1cba3b2c06d203631540b9816f01ba1cbe2518b748e4f02c42eb84030cc6312a21ccc4b1886104461f424d8b7e09340eb410d8cc60432216cc0f03f630ba201c4030412080c5fe4403980207fc611410d81622f4c5f182090219059e2168092821b175c5e540b18bae02c43338c1e816304340b9816f0e4e19a433386530cc64aec3978279080602c406e8167197610e2393c10d00d201b4037806b16d22ed45dc81ff177619342518bc0880714ac2988bbb03fe2ed420187270a0d1cbe0b8816f028e2eec0ff8bb520362f048168bb90eca07c4133872e8ecb406c5e08bb910261d94397481397722f040b9816f03d60374397c4a316d1175e02080b4821b0434005817302de175c0978653257609e4391cbdf01ba2daa2ebc5d70cd214ac29286670af5175e04b800b007e11740a7843708922e648028b9d09362d9a268cb19122d11760b7816d21810436086808e84a705c40b992b8821b1fb4097806f00da02d4878825302ce10e424d810d184d10e65be81ff16e1094e29585350a4a14c40018fc309362dba0b3cc2b03fe3212097c449012d043663a81ff180902d6122923881634a648a14085816202d46448439021a31e402d825318ca0214609803b0162103405a8c89088e325c1058087010a304c05880b51912111c64b820b021a31e42e6825318ca16cc08ac40d21a9043605880b5085e3222042c0b1016a3224097811500962e8c0208b3b008e2d7c013825318ca02c420680b51912059c1a7852500b6111c64b85a70b9a259412b917b211632b42a184d108ba170c04287210e3e1cbc84490b309ca1e243f788130e4603ac2eb8cb10cfe1a8c34e828f03a20adc80f810d189e15e4057820d0ac62a7a391c115016202d46448447192e10340208b3b0b9a021438f908921661394005817102de1c8a409c11500962e8c0208b3b001605c40b78812810b02c405a8c89088e325c08a80411676016c0258ba3004e10340b78087010a4b4c1068151189e4a645df4965816202d46448447192e173408a80411676016c0258ba3004e002c206817102de1e6c3d290890e5242cc272808510270544391c147177d045605a8c89016204542238c96822b02d464480b1022a10e62248b3a822b02c405a8c89022a04be2178c78822b17cc09792d3041a313c08a8ba3087232a425192d48e1b170c890443984a6319441285e904d201dc0f990ff177e0b2c04d80eb02a2445a097c5cd04a631942d380b1081a04bc21c90d51ee910e62e68b8100b6094c632802f016210347f4805b02de039480280e300e609440f18c32825f04bc5af4253816a322421d80b18162002c1298c65254210e45c0807500d231e459d84191f9e325a21cd2a1016202d46448439177e01ac03c8b3b18f21064386443997ce063c05a8c8904a6319421c8b5f02da05bc4998177174602c400592be84a705bc94f80b51912094c59d841f0e1b19bc64b43618bb2204a129c0b100de31e420890f1192d02c61298c9701623194950841f012e2cea058c361167602c4049436186c240145c0436182e605c41e980b1004a07046198253192e0d841ab80cf1fae106463c82e5195209cc12c885881631c345af817302e2413c609803304a6325c021804d16762e8c105896508b240145c0809d00aa2f9c0ad8177010602c439687228eaf1d5c6e04965809a2e8c1b0870d069e05cc0b8904f049e304c5af816d06ba25942e08cad058e0a6449d897d015e269a4b2c0b5256232223fdc5c125611c361298c97016a32240b7843918ca1c3401e8b3b083e4a7a386c253192e02d4644870d18f20b9465485c907aa10e463285a702e205b40b99167018a29d401282c9044630cc0df8b811826017c12c803b03fe295a395c7fb21091c361298c9702de) (ReplayFast.packedGroup 6 0x151408391faa6730dac996533786de0eea983d3070f19308e18d83b518454c962a69324a66b4cac3c6532d87324cb2999c62f0dd14c3e7d68fa9261248f4067933298570f4c1eb930f18554cce31e8272a6631844921532f8bc2167a933c3af24cd4cb618e83b8a6573eb49845325a64a3f9a994c3750a8e042c0bd532784163ce28a8c04f22a14c9641583bf18454c8e0078017011d4c86023915ca63f032c6bc531d87124b0c1e44aff8d662bfa96ed2dd0f194c6e1b6822ea41b4c4c90680c8a63316a40e75317a18601d4034844ea62b002c08b5313802a002c06453118d823d02987c02100260312986c3a503254c2e01e9032a6130e940ca530787323ffa8a7d14f00820afa6dac58f0bca36d40124d2184063482278c51309e13f1610e80b91f894c16064818aa60302ac98053038b7216d4162530181fa062a8a7c2bf25da075a79dc6b90df504f636c914e826f04f409b802485a70e7c5ce82d3032533d636b8f3a99e733fc67a81ff19e54bfe00580e0a5fb003404752c3a5862efa97dc7f5007a005406252f98d161c2287fc557070e43fa33fc67f1ffa1a7297bc7df09d94bd61b683baa5e71d3439c81629cef0e1c0b685570fce2dd473b8c4aa5e31ae460b84c30256484a8a2c3a522894bbe3599116a28b3eb47d49144a5db0afc2e182c2a5d71a9c283457f8f0e06f60de857e990b0a0c64252e99b6236cc973c4991b714b8e1bd91d2a5c3155431786f0a5bf20e43a88b68a5bb3ea45ce47438e8608ca96dc399077505160388144a5b33ea48ecc3a323b14b5e109822ca5ab157c0d152d39f923022967c45f181d48560829214a4cf157c0a081a29a3b17ac35f4d178bda1afa684cd171a12082468e4e83a4ce33dc73a82051d054b0e15c9254a563151c95852bf8ab2495415c86f0a573156480482490de14ade2a3836f256304140bd52ad8026008c08b52a9802a07c27e5c37d1f954a962918c4a95ff1ac457f4d4188223502950c28305f144861be854d22414a7e0cf80711f694a6e1c28113017a060a94cc08f0fea00fc0c1528fa1a2066a946c69d058146e68dc8d20a50f31746538209184149be2ef86bea42b0df47e58747242949a69348207040239a2934ccf503f633ca933d2670406080467f52679cf2083467a525d874647f28e2c75110724712925cf031a42081c7684da180e601dc6d0523980d6052a91bc78505b94836007814a9913322441642db824e0b6a8fbc121033d47ce1b8839923af0eec8dfc78d1f5247628dec00b03e146e668a81ff1abd46d609586b905b90a1614280f1057d467e1b886de8d8b1b145fd51958f1a3ea41cc91b8a28f0e641889146a2cf49441dc51498b7e0b1a12dc0cf04b5047e317811ea28f0ee48de878ca28b2e748c28192a2770c9c1de4b7187322dc2893c4651e2944863708ffb0905325e28e920c96e320844168b71192d3fa61b88fe90775447e20c8f289f9b05c41428fcca1d315341be90e902f5417606d905ca22f1a448da50ff8226499a877c07301c143a67fd8c088e871dbc3a150e79f6a027c6b150c580ee07d230dd0190c3543060888113004942f67f183baa1770e5c1948beb16d142be01080dea14b1364776508fa502067a842c0452329417606c80249fb7067c7ed814a850f0a1c343473b8e761e52827c493087612423bcd07907421de2816c557070e1f9c0c3879916ea39de08880249b6b08741394dad9d4e000c0ff8e769b5736b46d581ff1b693f5e0c38fd7031140167f690e906cd400e02391589fd31e3c7d986389faf01140644fcf8312061c02290cc9f633f8c1de4f3b850e0d9a627cc4f058d37965f5907a9ac7067c7da807101c132ee1c282a3227532c602483f4995b00740a546838d06167a654c69d1d8509761a2825c99370a8c1b3421b8436183a64bc71b0771322638d83ba990b0ebc1b34c79808e451263ac71b16d53196296848a98ab0c941de4c4f86b6093a154c2a9049d1e2e119846b0ee31e2c3b84c4b870e061a323c6470c92167a623c66f2495310e022905c8a2b173c967445b8a2a116a303c41b0c0d30fe02c90ae96eb00348734b218b822dd22d8c5b1164130ce0d99286985f00ac94d4c2b8aaa49ba613c38d23ed308e1ba91d685c7082c6b140f781ee0b8a263c049223d0a061e884c6837b06f41404bbb86f22eea60bc39f237d120e1be8482982701cc8014c0f8076467a602c067211d30062e1928e84af00e412b46e386f61b8a5fec04d1bc9092e023824a97cf01e48934be387aa43ba5e9c3ab1dc11f9e0b687e68f3305bc3cc4b2f8b822cba5e5c04f228d2f061c19236977f156492e481b80f6206a14ec29d04592eee2a5928c9773152c1dc8fe325192ed62a083750366159c80a92869747062494280c8973b0e9437b4b9986fa153439f8fb302f647cc6044b818a8a04141be817a96fb0e64358925116d52dd61f6855724d12dc67d68fa903260b4437b4b6f8a82159a5b5c32907792da6094819296cf15745afc7030af52cfe2b38b3ba0c21bda59bcfb51bcd18e61b891d2890715340be433f8c72047a16fc475090614da16ec2df067e0b72599c1f9033d125602c8494965f01341fa445d82e205cc22e4b2989fa1b02592c1a5035a2522590c299039d2c6626c829915592c468969036953f16f49544a439486078a52bc03b0b66)))) (q (q (q (ReplayFast.packedGroup 6 0x50ce31f87fca8634464181542fa7ce328294ad18b252a206aa16c659190550ae02b815904c950a65f886cf17a9509e9e88be4a84b00bc85553a18db21b5c1ea93a0a8471404a10c6d72339507e9a48c39283a1b2461d541d8dae5052a0dc4ff2071347636b8d1ca833104412b5417a6922d0aa0ac5eb09fa1af2a09c5a7083e454aa08c41f18c1503e3648cb8a7cb1b649f253498dae1b549a4540d80e24142a05c6d70daa32043648c7f26930adc9a45409811205845f24eeb8dae1af435f84e505963baa9fac40d27e9501e3588cc4a80b1ac4775ceeb21714cbe36c86d707aa4cbaa01c04704864332a00c6d90a660d94294852318da317c1ea9090a7ff126465b53fd8dae1b5434e411d809e04729fdc6d50d924d7462c53f988ca422a9f9c40d1c4d099620f8264a07f0f5436c86d7037e167c2e193f9207e4fca9fcc6d7207e328a9fbc419083e317a9face2727b14f6e6388413169149be36b926e98b74f6c62d93f38d9e32fa9edc6cd27b54fc664893ef8d9a31229f6c6cd1881498e9318961138e069c4a453eb98ba1b34662513989fe44e29f4d3e9082a106c62f53e998e6104463053e78b861a729f2c5e70c954f8e2c086bca7c31b6436b81bf07a617142cf53df8d9a32e29eec6cf195d4f6e3648c58a7b331dc631841316714f5e2d385a518d54b4622f85ab25a212d29e2c383278934460368d10a7ab15cc0994a438b9e290a734ccf30416081473451c58746471483c53c1873214fc9e053d38a76159a83ac39720e94f460cf8de696df04140d98fcb202a2dba9e7c55d0756067a9e6c02f0b5645ea990c2b72641492e925820103f63452715c293052a38aa965c02d25954f2e1218bcaa007090c80150b98bb642e273ace6b1cea07f467b53c98732494692892daa6bf4d7c90b4acd88ca08ac56653c7807e40ca98ac01726291bae1c186eaa11f0eac8474127824e0e7468553c58e021bb29e1c54d0ac6404c6045335a66a0ef29e0c3710ace2cfc3f887f91f661c6c8cf86cb07714efe1dc90710ad54ef61c186ff023d4eee2f090f6a65b150429d8944a60f1ac41b5930726594ee61b5831d2441188e311860e89bf478c34b84dea76f0dd40bd52b987462cfa619c38d25712dd60b68b7496d306ac5b445b1806e16c2266c37518650a3614684cca76b00b40014775840a1dd2824c20520910a761b9829c9ddf01c477751cd87324732952c16d056a4a9464d53b3873e2b829d4c36f2751418e8318566a74b13fc9d2537d87aa07049be53b1858246ac15f53af86f61b7a9d6c01d022d01860e08060a7572eec56753a9876a05f29d3c8b90d2222fa7fdcffb0f012da61cb8b68a74b01e420453a3802a002c06253a18bde167a9cfd31303114e76210896e9963121c658539b841607f47834c4f989e0fba9ccc36f20e94d7e9af883896772cec2b44d938c2e364a9cbc39920e94e562b5907107794e4e00e800f01914e4607a8116a71f21040db8868a71b1564378538b889e0f4c1f3859ea7130e648325387814a0d9a592c56116494e160d98846990b05bc64253839c4e090c24744b390e612cc4365381a182061a9bfc36f02f94b6e1b892daa6fb17bc945537b8a7a14ec4e953798afa0fb46be85c105894dde2ac9009013e2e8a88dc5bb223618ea9bac5b50b720b029b6d36d07dd4dce29f853b16054dc61cc8c888f7b1ef43ca4c4f809e313a592cb25123206cc4994b25964a06a448b4a658d6629925dcc37917714dbe1c4927b0de14db61c381130092060a9b5ccf50d39443e2ab848aa197443c4a74b338bda432c599510f92662eec4ad4aa187422a8211ac5bf221d064611a8190a6d30b14161838503ad4d9e29f85410a7629b2893d1271e553bee1028606996316f46584a5d86de0db41b88a5c9daf01bc688c0410125342e11a819299370abc64d4d099a223b3468581ff04163422766cd11041a080c6844d0b9a1608147634d119a223b340fd82071a113b3677d81fd1a51344676b8ecd04023442941d283127e06cc49253658a02067a9b1c5c10d39313e1c28049009a313a267c58d099d4d8603880732541498e93181b5035e24ca9afc7d50ad14d762c685810d394a360df81c5251932261b88c89233d4a362cd858925193f9631c83711fc91d261cb81958ad21d240ca42d987360b629adc53f0a7a14ec5845359a6b206b40db8956a6b324640d78924a6af0e5c9325355864a0c3c4b553538622248a9a8c36d06e226329a7c371222d4d3618b89b0995b005465651ad8c2e0dec8d64fe397763f8c97a5221873248826f2c1ab1bc94cc61d08b6889e313c48005233979648cc875848e89831304283476d8a4a4cc4058429b8eda0a6a9a4c5c30d3d3fae7f593490b3d4c160388146828b0074007930481bb03740a252fd80d24bf406f50c7807a431a97fc00d25fd4d2e006800b01bd037600e801701b91a0e7ec86830a6d4d264b2802101b909760ef831504ba0b628dfd1bf076d423e2af908e9a9b07fc6a64f3b873e3cea9a3c1c91ce54d168d992330dd54d0e3c692f4a6830124866533f899214da848c5eb21214b7e0838fd485b709fc18582daa2570e9496f91fc868f00348954291a4aa4a1408d422f8ed60d1c148822e867f0e3419f533d8b821a8a7f5c01f003203726f2c3a51bc91a1e1cc8fea899b1334343533b8d2e) (ReplayFast.packedGroup 6 0x19ac1fb85c30fd617343d590a5191d1eae85590070f551fae6438ca108be136456143f7829a16ac025803903ce19ac36b86d507ee17342fb8eed100a136480e90ab0fd50fde0a685ab009600e40f3944b07ee19ac6438ca708be2aec845844f0f3e010440581d7044645c432d8c9c829b012c0f3866b0dae1b540a68c8b0b7e0b3c64385cd1dda13643f5c69d191d053602581e7289619aca0c8ac5162e053426c8abd11b22ea43f58c9897531b6436b81bf049a16fc5ae8b638bf2167a58bc4611586136465793ff0c9a3282562c5cd0c0e012ca0c85cd0cd642940a647dd848a18ea3d5c5cd23610536657824d16c5012e3d58ef503ce512c1fb866b0daa012c647814d0fba2d6c562844f162d2b1677a8c8f0daa0b3c5628c8a8fbb079c12687dd19152e9e36a8b17957a2c363488ac08fbb079ca2583f70cd61b5463c82430b72113c5608abb0c2e2a720a6c04b03ce512c3ee8b5b048605323eec04b03ce512c3d587dd19163bd464786d5158b1194562869115852aae01a93f88fbb3bd464785bf234a312416786cf190d0b3e32f8c9480971eac167845f08c2012c3ee47eb8b7231e45b0404b809616e463c80b516c11f76230845f1dea1f743f58ef5049a31449ee8c988fd72d5c5b186cf16b91f7677a81e707ee19ac36a91a5056a16fc65787dd28b90b3e3d581e728960fdc3358abb15860b3c7ce87dda8b6113a167c1e728961b5456286910f56079ca2586d5158a15143358ef5161a0b3c65085cd0fba32bc126860716c51f762d385cd0bee2014401901d211242ac000849707f6130c8b18fd4859f316446a86d90dae0d641af81bf0b72167c2f185df05f630e465f82cf15651eae0f3944b173e1f743d58ac30daa2b149a490988fbb117c2308ba5049a2d323d5c1e728962e7c3d586d70daa1a740f38b9f07ee19ac36c86d706a21b541af81bf17520b0ca2e81d9002601042cf844f093217745d347ab86a21b541af85bf0b864bb45d28ba908be2b0c562869715551a362ef8eea83cf1a343ee81e70ce21eaa24fc49f0f111eae3678c5c8d1b514c3378ca318c61f740f3866b0dae14a41ac87eb0b0216fc35e86bf1932139428082cb177a1a3459c8449284d1a36346865d19391a366268159005e01942d783cd0cd6174c2ff83fb0f521eac3d6901d21e645ec09a80070d1a1f8a3f5d4530cde328c0f38c630fba1b6436b8b170096075c3f585ed12ca09dc0fa47eb989a19ac61887eb025e2ce23f5c067005e080477585e5193a128c5bf87eb0e3e50223f5c0e521121fac73690b9177a0b2c272940c962f313463186890db21b5c1a8835f037e0b0c5d081d9052e13640098041155a167c59c85ed040230c23eec66f0dae1b54a1787dd0b4e168c633866518e11f760f394530cd614a41ac93d7100a200c403901d2112441ca0c8c59161a31ac58b87dd16861124a2b93d117e11f762e6802f22a650ac859908b098611442a187dc8057016c015815f01114f5e2e681e70dae1b549f393d6a8934f445fd54198b864ff29ebc66b18b217dc58bc20d04062d0ca2c8c3883cf514c337866b2692079c6508cbf0b9a4f5c9538c392832200c58b85f6a8334a9c61c80670b9a039484483fb09ca1b041658e6d162f08140978b4283cf514ca22866f0cd62c5c0f394191741079e0f38c62962f4a9c58b867118795066338945ea54f1b5c2f692a6962f19c40ee934927ae1734335945f289242e427286c1059651847368205162e518ca0c901d100a5154224850ca8c704bc5964b17825e2c5aa24d4490f5151863af9449a03a51220f3c2570f36039484494610b8e17b42f28c31193a019c85c84e503ce1b02a30c6d70d7a1afc27282ef217230c2a2fc66f0cd61b5c8d282b5231a16842c085bf06661af417784e5025e517c6318b39193230c401790b90f524074121908b08ca2d72a2fcb49187a08147755455a8aa17da0f3c2cb0c8a079aa2ecac1157a1a5c554545b80820ad4991811aa8a7514c33794348d6f1adc3fe54538cde19c4a29545988923442a2bc0410892420aa2acb49040a30f2a29c6a727ea4d249f55449998631c4a0c8baea34b012c8d253f5994e1b2466150bf840242fa9e5cbed09462db2335c40d01a64fd4a24857d2796514433593daa8a3514420b841318c1514659a840f16594f2e069840d289215f49e593f51662317c20e8c73289b19ac6415449a7ea51345e5824328915136a2693f4a89f2f7458f841317b15136a2585330a4619a48018492a89714cc291848d049a122aa24c5330a4651245e5848d0cc2124aa24c5330a4618cc3378490a7eb512406993cb27e9512606993cb081a389c9fbd3f71662104459652cd964a4b344975447a6b224bc4e381ab12c15106941892f138e06c44a4509da13a2cd420c8c72a86f31dc631840f190d4f2e20693cb1dae51029e5d43728721034a238c630afa5124073c5330a46039c9e58490a893511ca1c9434a88f50dc21093fba82a4f84a2386cd0d924fec9a48c8f0ce2330aa23c52907aa06fc29186d90a660d942e29091192251163388cc4a82b1b5ca21941518d9510e36686c918824d246355441a86e4fcc596543f8d9a2caaa1bd437083e103420d8ed7166a19c45a4543d8d9e3122a1dd41d168950dea1c94371672103476b5439837e16e49975437883a321ca1ac671194d)) (q (ReplayFast.packedGroup 6 0x14548d885c9187a196c61b414d806a50e41ea8095013219ac36c86d7037e05341328c67193200bc2308b61008e079c65585e70b3e170c65782cf186a081402c824303a6021c390901d04ae1b3c5d282b518a10b3e132803503ce32ac15bc07b1049079e1328035287232640df82b703ce30d215bc26501320534633846116c200d4a1c8c99012a00bc255944b0cd608143ce94031705053604c84ab289605343ee8c66829b00d4a1c80990956512c0a68095005e0264840879b01ca099415b8035012a0b3c61a85cf00b2450416586b31a3a026a167c035037e079e9d085c303cd0ade01a8095013212aca25820d0fba31449a481e6806b0264255944b006a0adc3ee8c7a856f00d462f82b718ee169c04c84ab012a01fc22783cb289619ac36c86d508be509458288f715761e6c1068205188a30a49a48ac318fe31f42ff85c925f10ade04a803518be00bc04c866b0b8e31ec2d5845f21161e7c40582b7044610ca15bc03518be02642e38c7b08be0254017866b0b56422c3cd80e50b720f2c36c86d7037e45d48ac80130b3e177c2f182cf190230a463f90bf056e31122e3c0352872197c6414095812a00d4a1c8b312222088c62f85b9013212aca25866b0fba31e463d8b590b56117c555879f101610ce8b8865718f9025601a809516620104047803500d22de404c8035093a31f432d8c82813b12745bc4095813212aca25809d012a1f7459e4265813212ac3f5414d8fba326204ec09d012b01bc02084370129027604e83d50db21b5c0df8b391682179c2cf85c301672d0c364943a813b02642ff809d16722cb42d185c908be02cc58786071dd21e6c3cf880b0c321274589814d164e099c8c3414d965a0f2c0dd82030e122cac345941681670264255944b28061274589409d8166053402081d7048600d40df809d0082075c11185a300de026422f9171101a1e8c77490ab00722d3421b918e829b010404c85ff0cd6318c2d5845f0166075c63c82230c362d72059c06f0b021c2a04cc0b3013200d40a6826518ed0b3e2e385dd0bbe178c63e8c81185217fc33b81bb0e11099601a944c829b02cca1c9435013102ce04c8265016631a432c8c708167099404c814d059e02cc5a0865916910fde59b8bec859f00d4598866b0a520d64a2b844927a22f720a6c2650132053401a942d18f905361328099029a19ac16793490cba32dc36a83f7186e081428a8805203a10bc58693cc87ef462c177940e86cb081402c8a42859f099404c865d085e17cc335835906be315c10682cf18164a5417c8bc315620b4481f42cf8bd64f7a132c09907ee09941b2814d0b4619ac36a8433059e40742178655041a2b0433893fb005e2aac2018617153a090c5b24655829a168c335852906b231040178aab08062d5c22c9403166e2f52167c5c90b4619ac40285f70a2a08341678c2488672cac367941916850fde13283f7283a51121fbd3490be619c49fa426586ca05342d180350cd6317c598826507ee4074402851518524a9ca0543f78cd62aac5ac8243264243ac63f82b504ae2e6a132c02f0b92168c3358c45041a46c44028807203a441c555840316b21164a018b7900aa2f740b0826486cb00d40598449008218f4335836306b234448b68c2916f209cc12c8994859f17bc03d842f206d079e65786c9283a026a0a6c6690ce232d2059c4331dad0276a219400813300d46399439190e012c01a8c732872321c1ea86d90a660d942948523037e170c848934927e1012e64786c9283a324201ac1e7289602cc01a8b5b28062dec2518c8d0cb6325201ac1e72896012c0a680b3059e321c04c8c8f0fba00d464585cd079a19ac04e918d056a50f204ec5a715561e8c2328c8f0daa2e7c26c8adb11fe2c24309868b0fc500d6111814d03ce02cc1678c870b4e19ac6458035191a17fc12188d8806b02cc0f3803504862d6a01ac0b303ce322c111814d059e321c2d3804b0cd61b6401a846515561e7c561872d185a081459a83f7013a2dea04cc5a70cd61b642e187dd18f2322c5ad846515561e7c4058655044645c46468ac3185a081410180988cab170c0eb8c01008231241068b3481332cd404c8c48859f079c05982cf0b7202cc0a681e70cd61b6436b81bf1916195464685d30bfe2b142cf85df0bc6324461686ab20062d6a355c1bb0b560f34555879b21121c2435590b8958b02cc0f38c8b0caa32342ff814d0b5616e4335801322b2088c63c88d996b6119430dc61b1555195605981e70caa3252059c0b30cae02cc32d88d90166012c0f3944b0db22b0c653849b158a500c5aa820507ee2c3a562c36306b22dcc5a5820304862ddc87592a501952366059865b194e1b640598ac3029a126c774901d100a2362561c2690bd2192a46cc14d0b4e17343358b8d07ee51523f5d44b0fb902ce0f3944b093202cc3ee8caa816712640a6804b0cd616ac22f80b3168200bc845879b21121fac3368cbc8fd72d0464e85cd041a08148598c57186e1ac49538cb88167126429985290a4614bc1fb849b1709027604e80b28fbb1b6436a85bf0fb90fde02087ec8097012c0a6c1e718c231c432d849918d1012e0f3944b0cd61b6436b81bf029a0fdc2dc804b08be2aec46a8b6280970fdc2dc804b03ce19ac0df93fd0db21b5c6478ba709b223645b143f7829a012c01c81e72896) (ReplayFast.packedGroup 6 0x223c43688d90a12213442090bb1101116e261810508b61e22613c847036221025a7c31123cd186e6ba85730ada2d3c30d46598c7a196461388f710e621a429e8399188323fc37c4c39908e008400980c7111e21cc2ca858710aa18ec0578d92984f196433b4b5b9eaa3dac2098d5491ef16542c7889384f2192a32cc3d707a6196432e8653221d196644988f70cb22d6a449cc270c7a302c61c854120ca15a419c87f10e7e224c0bd4c399816309c31e88bf0a7e41942b483390fe23ecc9d386de97af34fc5eb8d4a9817302c4234c2787ae0f4c25588f70ca6443c44788470ae2302e0d9884097db0e5c97a4bdb97b62fb47cc86cb1e712fb636486cf1e812f6e79f8fa10d9a3e5a5ebc4111abd2f5646688d520ee236a5e1c1b510d12eb65bf8ba9a4be47725abc3d507a62d5a5d3d3f727b12e969358bba9747211c0d4884c973f2da47d79292971714fc5c4c37120e92e1e42681ad10812e162b8888e96ff0f541e98b7f1e9e10445c1c4191a6d2dfe1ea83d31e861c247b14b7791562da44894b09a45218c41c7811f16112d8e206851096c341c41dc4b5d815e35e25adc33f18552d66257856896af4abc58e4b518c5e48a25a6c16d0aae3f625a5c32d079122d62a0853d1169231646290089687161c2cc869c961b15641c79229023e2c32595c17b0e7e1e3c3554b178be61b4a47bc55511ed2c363188ba2961315640108ba28ef3084c06b8778960b1a9c8c84ac58dfe2a763189242922b4004484d2d9104123a63598f00918b004c01093bd0dfe309c06448b9871e062a161c37f058522ce3488fe0915b1b540b685591fb10b0e141832d0585228e45988f9015e2372449c571121e041445544d58746418a1ecc3d91fb213545fc479b921e15c445c45af912622ec09488ac89ab0f4c637816d02de008c0098117175a136446288b9034a228a1ecc6d50b1e16642d783d90d7a331434886b112250f662d7879b0a120d4401a835f0046004c1e98c7109b22ebc08d82c109aa1b542c785990d22245445583d90d4e1afc19688f5073206dc59f43d98daa0d4401a835f058230841ea83d90a0e33149fa8a15089a30f45a481fd11b51e6e36a8aab0d2223f22d7c3d318e216bc01a835106be2a7447482c112121e6c2068aaa8f3713941e98c71006a30841ea8c830b1e0f6412b879b211242e461e92a71e22141a484c58f0b322424561c6bd280d2aae1ea8c8307a6006c009809127b52a7601a8c210046004c147829902362eba52cc3d707b2330466185369217341c0fe8e7c920349a473a48ffa0c2158a47bc3d707a647d246cc5510daa0f5c1ec88d891e706ac5be48d982de2362470c3ab1f3523662ae8536918f229c47981ab118d227e85084dc901b04141eb83d3256205e41bc80ab202e23823f5c01b215d1e9624c8ebe8f3b15c436d85870b321e943ce8553274e32a23cec7a507aa3a942f386db0ae21e742c785870046006c1eb859907b214dc2ad855d0d7a1a740a38ec51d8638e4275869112111f7675784991d451e962b886db0f3a1cb42f3c5e707aa2fec5ee8be10cb612645f6479d82da161c2cc93a70d3a2fba2eac3d50baa1e943ce8bdb081e19523d2c3d517ba104420787dd17c91e7639687a50ca917561e9879c8ae315c420683d507a617543ee87eb1d1a3a4420c880d19f11fae2b887eb082217543ee840d082633fc406c01b002602423f5c5710baa1f7420683d50036004c74e841f012233ea3eec66d0cde3ac23d2c3d507a63a642078ea48e13107c6a0466b9ff62eea2b8c5711112175432ac5e717be2f843968eb08aef0ec40cf45718baa15342b485710aee21b41e987f10e7e3ecc24192c9015618442e3c4b9091d15c62b885c70fe21cfc7d9848308ca4b222e3c5d50a9a15a22bbc5d50a9a15a42b887f10caa24022b8c5d50ae2222443c8691278515c633585c707a615c42bb8bd917ae3f62335c3d31d1d17562ea866b07a61c24485879d97b23a645eb872d8aea15bc7ec47098db6161c2cc869d0e111c2e3a087d309b91c261e986911d2919ae257870a8bab19ac38485d512161c2e2a685670fe212ac1e9873f090602ac7d992c90c22123c43945d58956175448047098cd619543f887090a9a159c44447098956175490a889e8d570e641dc45d58a9e175233bc4af10e519ae230845f2241195639f8fb31f961364604461b96a23f622f3c57917f215e42b6857317f63f622eac3d707a649f42468611015644822e3c3d31d310bae4b280e085cf0b9c17545c3820e040c52c45ab955a29540828a0e80ab01542108086859f015c16744338b5217da167c02d02b2081c04442658b562aaa12bc03b22f502662a893c4806b00d465980990069079e1be928881cf126c24c8b868133039c6cc4095997a12646414035837e026401a9439012a461c2f7807b2742170c4128267205e13f413281e7196e12745c441e783ce1274a0741e78d922e2a0a6c1b7278102560a680352872025404c866b03ce318c618802f0b56117c0dd805921161e6c3d28729010e0804626934919420b3c64e82650baa095a167c65b194d09965bf849d1939095e63185ab0796095c64e85ff0e1219dca0e8ca284af09bc9f241e783ce505401a41e78132053401a80950cd6509480e88050a2a079c106941f1849079e3358095029a0264a12901d100a))) (q (q (ReplayFast.packedGroup 6 0x16dc426c66f18e214a41ac8c95083a5122423ccb5192a00d461083630a660d44291849116ca093c231822b15ad210692691ed15e11ee685e817c82f304140bc476d8daa1bfc3b683668e5b0df4057922c8ccb0d6c1a682be8c5b18b47168cf702a237ca316cb8f19ae053c67445e79a4a34a420a8d268b87170c508831d141d170e1918329154d16ae2e185aa8b5f003c87d449fa3b23eac83c43d5837216cc01d862c87a73ea490c40918ace1fe438d933680c30a0c8a240218fa61ee200dc4c30a76158c3f78fa90fb21bdc37a84ed0686127a009c02111120f540b680130bce1cb42d74013804222241ea855302da018400d801310d221040d5884d0aba23647ec888f06a2061c07e866501220f4c436466580c221a41cc850910f215c444043d387a615e455545718d22151441743d580422224030857110d10086030802110d1008e63a87f88043008400d8855108e21cc42093c1111e22b444988810abe037c426838f07320ca41ea802310f20a4429d935720c6128c58488c71cfe199495f489387321ac459f853b10f121ce030938e90ab01845e188691082203619487eb8a82159c83886548f4b428c3f8479d86d60c6c1dc479b87461b8632290628cab0dbc35543d387aa0f4c44945af8b5e195233bc3991771197e7518ebd0cb3126475745878a4614a42bd43d99b663aac2518e9a87af0e9c1ec42eb9cf63af412c8dba80c309ec03040c791fe46ea030c2eb018e22241eb93bd116a302c03084ab0b0d0f5e17580c71112302c17583d68c370de495843d9865a4642175c0c716c62224030886d07b20eac1c08061004212e47eb851d05d50f665c3867107b1166634893ae8b2b46e40fe820b1e1d163e4858e7281ef03dc1b343d984f20f622c3c84710aa30ac5d28872897f08341048d14896746ec258d06120dd0f662c785950b32161c7f583d907aa3afc75284a31b790f5e5c2884685d709e46b1406180c20bac1eb8841018e22245c39385169a157c28543d789620184063888907ae0f4c25f848d091e14e42ab85550c221e6c2b387f10e7e3ecc25988bf101a22aa25fc0c7111201849de83d707a6004c01080c5221e184425f45af87b20f543d28ea489671b84964837b116112c6259886d018e222403093bd00260f4c01080c5091e1844447884710f24b24258901320dd12ce03084b310d912fe42a888f06f614fc38986e089670f5c1e9910f0702155c06388890036061c8c784b107aa0f4c5bf865f16b5018606388890b5e12cc2d7858f0b0e17f42d785950b0e008c00d8013004212fc31d8279118a02d4064809300c2000c5bf88d31146235225fc4bf0b5e0f541e98f651ea23df4208886c897f186c1ec8611097e1bfc33944bf8c3616bc00d8013097e024c5bf461b8b5e163c2c385fc8b5f09e430d86ff0b5e008400d80e107b20f547b58f8b0946377a30dc61b0b5e30e230dc0c7111216bc2c383d50036004c1e988c50c36113c0eb800317aa09e433690571aaa07f4785461b8026006c047427184e20b9a2d7c0c70cee22221fbd3cb17b90bae17583f6897f23e446e861711f90fde2d786710b2a1b542c383f70c7632d41fb85290b5e00d41ac85230daa031c444858f0036004c01082790cde23340fa80c9097e11248058fb5174639a45f243f787aa16bc1fb867119050fde2d783f70ce22e321fbc5af07a60f642518c6909720fdc208866f19390fde294835907b20fda2d7c3d907aa16bc6468c73114e0bae2ca85870b1e166401082ea8b5f16542c3858f0b3200842d782eb84f20baa2d7c3d901ce2272063c70307b2031c2b985530a9e15442ca858f0b0e006c010827b0c7609e433980e10bfa2f4c28488bb10f216bc44a459d882a108469a40c78fd615b42ce8021002612ec063827b097a12ac00d80910c361e74423461b8c361964451479d919605bc436879d1fb122ee2c385990d3a163c35e88bb274e1ac47d047eb8af6156c5b3859d0fd616bc46388cb108d231e1ec83d51d3636c4460c49d1d4122561ea8895020a4ab44638df48fd72d9c3f545af8046006c0a383d91182126c24c8da70b5e36e2460c0230036051c4608da51b6616be2d788cb9082231e0d2884c9183008c00d814707b2128c72a8eab031e2132453c4a316f522761ec83d518fa02746394893a8a231cc598841d18bd1e761ea83d30cde2e9a32cc3d507a6513c5ab8fd88b3b09ec0b686591fb215b48b48013004203242ae88c50702061c1eb8c47002645a401080c90b3a16542c783d5003616641e987f52716223c453879c8cb345a400980210a5209ec2bd84bb01910f662ca858f11260f622eacff70f010f6632c88890baa154c44e88cb0db6196c5a183d8913b210432c88890ade15742ad80230036051c46388cb0b1e166435e889d11ea1e7244ec8c1113a04a43588e6691eb1964444855d03562132463c659111215742ad88cb118e1e72477c5450986041c26f48cb8cb2222447b8a5911ea22ac47e83990a12243c48986b123fa20d441c900f0ea23f4c5bb81210256232c477855d075e067a52cc6591112175437e8653245123de32c88890baa103444792231159236e35891cc87b30f6452c48a7975a379a44ac8a711563fe444a45d591ee175443448d59b0607fc6c848cd91aa236c30b88cc8bab19644448571984e211c1b785710baa) (ReplayFast.packedGroup 6 0x14bc5988fc318fa082c322849d1546099c5bc409d8526039c04e8c7c852701b43d387f6849f093c88c8257a7d250da127d1190492010c8194249a13a321c59c841718ed062e3368065849201941278ca7031600d46108097169207f461e8a1510990926032824f194e092401a8c210a52148c29785b7209a452c2f18c3d03fa2d241d4866f0a1d0196032824f194e092464182570bbe0a4a12bc065049e329c1248c830a5214bc286850704ae0ea45a48417059d0a4e8a58257a1e24f6a033c6d70bbe1af2032c24f194e01940338cbd0bba139436b8ac280cf093c65382490c7a02541674065849e329c1248c8303162afc12b8cbd0ba601943d78707052630f40339198852714a4297829280cb42e41fd8c3d00ca28545e4425780262afc1278ca70492320c0c5803518421b6436b85290daa14bc2ee88cf158244042cf8cc30b4216dc63882570f5242e461e8293942a4a9c28342578076407482582570d2e073a127c2f703160a4c127824919061734294835908320b3485984e50d820bc4a2442cd806a0b346104293849e092464185290a5e331404b8b4908320a4c5e4850709d62afa149c097169233141278293187a09246418419280a106401a8c210b9a1ad485982cd8f5a201c21942938492320c0c582ed08321acc558424f806a308410582f6849300d461082490526329c0ff824e8527092442a8baf283a331401a8c2106a20d641af85e12202330c1638299229631c426c916b0d6650c4575424980261b6436b82490526329c2f085b70b3e00448bf42938492507466285f3080e0a4c64a8421169244549fa4293849200d461085a905262ebc166875910165074662865d197a11f423f843f16c911f62f987fb27e910fe01a8c210b52116423e8cb5045645c2149c035184216a412485330a462ff42de8d7d196a11641498b65092208ac0e68759101645c432e8cbc852709246be8bfd0b02101c23f8c9508420a4a203c52906b244e4a2442cd806a308401b86d70daa073c2d8828f21ba330a124c2cd0492101c6878bc8880f14a41ac81212891092664a82cd18e2507466286d90daa101c5b2848b1576117c65a82490c76198c21f448b859a00d46108c710b6600eca0e8cc50a66148c22c848b0cc6329c2e59180887f16ec9fa4407992a31c429985230156118424689ca859b31c41668ca7083e0bde04b8b48859b31c41668b49083a0b3e3378c94859b1784638803518420d441af806f231e44045d782c71632330a149c4071691093e88c8c3c8317062c62e824f24de331436582931985093e62e86d5194e1b3c9f5867f1985062e21f818b1906206c1278ca709fa4faa127c43f0316320c2f782cd06b20d7c82c93a505f9062e009843f03821b6436b818b194e178c249859e8317317401a8c2103162d24103802d083216a417b8bc9059e1c84825824f039d0bde21f82f727d510fe1658c5d006a30840c58b49040e00b41ac835f187a0bec17c8505190639b43af904b232e330c1278501039e40ac2d48ca6859b317401a8c2103162d24103802d06b20d7c16682cb087e1a3461e82f9028601e46418e6d0ebe412c8cb8cc32056093c98c8ca68d1b0b3462e80351842062c5a482070db21b5c294835900e601ec03b81ef03d2068c64189650926329c20c8b370b6b2a8c24f8a728927317401a8c2103162d24103835106be16d42db937519864f6c14a8aa8887f0d641af82fb00ee0bf2166cc5d006a30840c58b49040e14a429782cd00f601dc6418bc9087e331428382d109d62ad221fc6d71a2d0b361668cc5087e3474641443f987a176c1668cc518ba00d4610818b1692081c01686d7087e330c8cb875501ca30148b28bc900e214045c686c704b2179465e443f8daa19fa166cc3d00a6317401a8c2103162d24103802d011a1d7c8259197198610fc03c8c83059a21ca21fcc5d006a30840c58b49040e00b461e8053011a1d8c8838bc902b2020a166d12d27b50a4e36b86d50b6a1a72127c03518421b5414782950d42330a0c5c293187a093c62e852906b20d7c0c5806900d62e345e482f903460b34537818f17f5062e1278c5d006a30841a8852306be04b40c580928527093c62e803518420d44291835f261640cc0c5cb65007e2ebc15f818b052629540bb8bfa849f1a3462e803518420d8c29983510a460d7c42a928703f62ebc15f8c3d05264c2c036866316ca10fc65a824f09262b34638468d806a20743469287194e4fac0098c950db21b5c4348c3d03824c2c80d85ed0b3e2d944238cbd0b7a17243038c7090d307946418499197a1794775468d903a317401a8c2110da30f40fd8c3d18ba21a464188730d1a3312439c35906be1a9c17d908690db4c2c331884690d331741ac835f22d607945e482fd198a0b44558481d992a317401a8c210a660d64291835f103a30f40fd886910da31c42078c8322d607943318bc905fa331465a848b05a2117c559486d992a20744348c5d006a308461e81fb0b6e317401a8c2106a20d641af9133222a0ea482682bf1c562f2417e8cc505a22a92434cca7082a320c0f293ea903b32541ac835f2036207465384150836320c63883a92529207665e8c95103a12745c64855806a308442a8c5d040e07ec5a493c718792156009803518421b6436b80971692082c0fe8ca7187a070450a85e30b3e)) (q (ReplayFast.packedGroup 6 0x174e9e7840717a516f61b89205077516d629d871323c5167e1b78b2a82cb059439d83b88a6715743cc452f8c8a4192287d2d90f1914161cc81b106d6153461140138aba3b84009819e89bf06ac1cb84d9a5e6064a249c32906e2122e0d58b9e88fb0e24376445d87322cfa21fc02d03fa01643959140880f027c022801287f73ed41a4818887ef15442ae838f030e45549428ee1033e027c00940b382a202ca1b1c07520710d861f480bf09190bf62f4826905ce07ca17bc6050146115a009c0131f6d0bb6009908e85ab004c9c042cf80264dba166c013218104de00981368583004c73b42a7802640b214cc01320b90a5e0099004852b004c22e42858026180a12cc0130c41095e009864684ab004c940424f80261872124c01325150866009927a81cf004c10c40898026167a012c013004901962e78059040e00b4032914101ce0c5c04440e78b5244dc390406580b216a4103802d0ebe1d8c8259107039e0c8c044405fa06e162c22b405b80b24124025400180ca000402d805f01ce19c4124913904920d641af82f91a3a095412782571922106c636425784ae106c9f74257849e4fb212ac24906b20d7c17c8d1d18b509261af909d0be6095c88a804306b2420c17c8c5b0dae1afc2c0909283eb3f1c4df40e78002016c02f809d12dd017e124800106b20d7c073800103ea0954124806500b6096402f82852846316a142c03506be0d4415f852906b24f445d98a2b163e05445c94259806a0d7c1a882bf223217cc36b852906b21b54338869f049e16042dd825921da43149e84259806a14a41ac82851bce4a7c599825918061b3460e425984b2311462f8b310eca2e6a12cc2e3287e2d120fac25504920194000805b223217cc01a86d706a214a41ac86d506be4f1c12c82c1235619c49ae869d0b7607d40398b3721da0a12149d2770a190a1601a8bdd179a2c7c5ec8be117d200b43d542598002016c12482550daa1a8429483592852379c94f8b3318b5095612480650002016c88c82550ce2427212ac35906be039e036906d01cd0926032805b223207042f983630a660d7c297826904ce19c412c806d2616463c12480a904aa095a12cd09d0491095600983a900864382124c52906b22cdc1fb418b8a8a137a073d0f905fa07c2059c02d00ae022204ec0350166027460140b3806a08241018bfe813b08240ff8c2480b7062c02d408d861e379202fc03500be300c60d82971729017e84d829505322e5a02dc035182200046268065012e2ce4103802d00b630c402c805f013a039c651808d0ebe412c8cb8ca1016610741278c6281cf1b5c1ac835f0a0a17ac17c86be80bf0194000809700b630c401a8c4d18222ce4103835906be21cc651805f0a0a2ef417c8eb880bf0194338865b01cd016e294835900b6509c59c805b013a017c631841d016719c4643405f83824e846268bbd02b2015c01a8c11005a081c2e08ca12546465a02dc05b09fe206a02dcc4d013a2ce402f805a813b19c4124405f806a0d441af809d00be46ac160905280bf00d46088c4d06a20d7c15f805e813b00d46088c4d06a20a14078805fa5662e8202dcb39174e2f940b0892680970164965400180ca19c4000400584ce4b92000c065006a02cc00085a90b460a4a000c00100ca027432d804b0166078402f8005059600d402d8255100a200c8259089078e0a9c12c8c1c854f00d468e86c109ca42e46038259805a411c0e742558b9e17da02dc09d016600040f086b300bd001616581e1006a2ffc61b81b90b5209542e48433000a016c4028c291a3a30ec356943283c300d4102820b17fd017e00080b30096019404e865b006a078460c8c370b9e016402f41e1800202cc0258065006a172412c80592282078407288030a2a0a4e3338c1484b302cc2e4800100960274032803517fe30b40168433100a201c825910700aa095402b8bb704b22d540e6866718690966009809d16e601941e3804b06a2148c04f8bd11bce26cc43589bf026e3f1c022818684ab00d45ff802d0b92182a0f0c5c900bf450407288030865000600982590166012c032809d0cb60c1401a8b35164e2d045918b0b078e06ec2e785a903fe10cc24c880510062cc480e904b01ca017c5898075052602ac04f82a7000a000403181cf0fd22c6c1b98505168a0b340f08255059e094486781410cce102459e8591259e3bbc0248b2c859f2bcc3798641076e1ff43c6867d0f0d0b361b9800503760b5413f86b70c0217fc3b442a7806a2c8c0ff85cf08662014825829300ea16a48c98a42852700d45918b0f039a199c59e42598166012c032809d0cb600d41b1852906b20a4c1398b3717a22f347da81ff0b69017e12c805f14850a4e01a83510a520d64034906d27a20f1c5d9819f17a22f3403182a70b5207fc1288a428167062c64380650cb63274025852906b22f9459b93d100e21264a0d8c768097062c04e803500963044618809717ca092459c941d03fa00b4651836122722ef2025c0970096093c059842108362cb2059d4111669012e84e80b30842012a127c6d70daa4d8a04ec0650cb6062c88c809d01cf321c64e849918ed02760c59119049e00d404e800318e63234073820b166a0a4c45340e78c8a128c551826716f502760c59119049e02740738035093230641718b4081cf00d429985290a46) (q (ReplayFast.packedGroup 6 0x46ac76085a50d8506e604b8d05009e001400b81b9273a3aba0dcc04d20a635f408b82b108fe11ec0c4404f800a013c744802b1ce2082c0ff8d05278e39ea015c5c5234900161148eb5000a3a240dc802b009f0824045402b800a3a241148eb5037606e40278ea3000a3a241148eb51bfa44546828e27083200ac3ab8e708373013c751843b1d5e126476280b38cb63af2027c429009e022e7138e70809f001474482291d6a013c1558d04809f013c0028e8904523ad40458e7b03c60192045c4292231013e0028e8904523ad46fe8bf50b9a173c2e48ea31cf63af4214872d17ce206c80d82691ce238dc2728d050f06370402b815101d60b2c393400584523ad400285cd056e3a8a002cbf517ee022c73d80051ce2013c2e2919b0e5a10c40eb8ea300e608dc6dd803785fa0aca002c08b1cf6073468282291d6a082c0028d770166209475e81b9006e10a421d87dc837308a475a81cd1a0a082c6fe835708421cd4757904b08fe16c43fd8ec0806f022c73d81cd1a0a02cc4128ebd04523ad410580051aee1cdc04d85ff0b5237f401b81b911a210cc402904b0ffa16c40e786751d820a3c99e40b384523ad41058dfd00e601ec03b8dbb1d4638dc20c849b01663abc390843b209644b411241cd8086110c8194005811639ec6fe82eb1d82445468281cd06ca02cc7ba8e371b76368400241cd84523ad46fe835708421cd4757904b03990bae0458e7b04523ad46fe85b10eaa45f417580d306af103420c8ea32352462c40d92971c6d0bae6fe85b10eb6441c0458e7b026234140598ec51c6e0f1c8d0408b86ae01246bb808b1ce208a475a81ff05d604c468280591f0e0d961148eb50b5243521abc08b1ce208a475a81ff05d604c4682805917e60d5c6bb83651d8217048bf842908763a8c7578499093623747c3436580b208a475a81ff1bfa16c47ae875a86af022c73882291d6a07fc17585a91bfa0d5c76085b1209620142fb435784523ad42e083f522fe11fc2148eaf1d46016e02d84c685d7022c73881e301a7034c68241e3881a08a475a81ff03ba016420c84211d463abc1ab800d0016012494e8d77039a1d5407281e304a2038417541cd839a2a7c04d435786ae026c1b2822b01e635da1b2c357013608a475a81ff1bfa00dc0ee87e90eaa1d64072880b03c6197475e82eb0b460d9422c858107e1022e9f982291d6a022c10285148117013c2e281d717ea076446583c10e1a3b041148eb51bfa022c28ac1311a09022e2d2851521aa022a28ac151066a0ba471b42b78b9e172473d82b71d79131e24d8dba833303840cc9386884f04cc1b14365884e0b2215dd1191d450ace2518ebc845319b476242258b623b0202dc05b1aee01241128d0500d208a42068092845301a402481ff0b9e16a42fb88032162059c751422580b635dc04f84c7013607fc2d480cf17e600b4210851506ca20144018251209603943f481cf045208943ba84991d4601d4868405b819e2fcc1598d0500b21084962805a856701a489842aba22a06ee3678ec0800f25946fe80071d8230048d982bb05563a248a7810f841a3412003c0390b92169c1e586910d161a4c36787e31d1206ec0038e7b021e46a471b8151056634124b2cef5231a3b0415a86cf1d11244e80d8ebd1d12082473880410bae026c22184491d2e3abc22f86cf1d823bd48ae82bb055637f48a78039044642ac80c85a28a371524228851a921f14fc34988192001242e1c7938c801f003c005814a85a303ac1688153026923fe18e88ba86c3155c1b0472d806a4a420bcc54702f11cae2a5872c8b47168c8b8470988361c2201fc03f22850fde39583f68c4f06c495b42f788f20bda10dc627043523f601a8b2291f300d460848f7806a3082117c373045d23d694f8fda91bb0164824425d8736097246cc5ed1b692356656920c91a710b462742d5870e0b52467c24527051d260d78748919b06bc9ab48cb806a32ea463c3a31f7123169f08f90886300d421848bf806a326a1cec3051d990b6e1ce82da91772d842b348b9872e2a8245ac49b1d4122c631e9062915b1bfc9de83830ab22a747eb48ab8cc619b491448a785720cc2451c5510b12166c31786a30dd122761d683029133127437c47638dfa1d8a44ac849110a06bc43248939a3207fc6a143c38382070c0e28bcf1cfa2f441e148798362223c93b8878911f069c4244889834e1952440c6b1279121e6359889890e706ac85d486d83fe2c9a435c27f267521a696983b8876b0dbc1da92b690ab3ecc922484d8ab222e2423c41b23012076445869310b91fde0ae8cd28f5b0d440c347ab9cd233cc73c81fd1cdd1ea60e081bf1ce639f40ff866f1d6d1e9e1cc8769a3c63f243ce47658252137a3b1c011003e47ac08f80c88e770dd40d88c228e5705b436a838f1fd91c1e30083bc8deb14fc2b346b782da1ada379c4991b611b1e1a482f88d6f0e9c1c08fec8d6b1acc4dd46ad895e256a11dc3ab0aba4a7c9e78bd302de1b541c18bc10e020f2411d80f68d1b2fac0c9467d88d2146426e464787623b82311c21f0c45190630b85bc8c770ec400946218a1e208a30ec3292525182e26e80fd189511b62a183dd08d918161b692208c074b643f745d38702154c8aa85d3030d180683885668bbf0e640d8832923fa3e9c32a4497892e126438788330de9) (ReplayFast.packedGroup 6 0x4763228778821f155499940e587463eea06ec213072a49ca069cecf01a63c340fe8d5681a7082c0ff8d1e81670e24351409da3ba2ea47c2841f1aa9024e0fd8f0e811716548dc8ed1040a3bca032c6b30009015619388b280831ac4002403b8c7200de1e9882080570c348f3401f9c7614da00cc54526e10046015803704f6213c428801f002221740e4885d0b12166c0df869f103a0c8476d4011803e213c0e08011003206fc01d866d011e342201dc03706fe007c0e281bf057e213c13c88590b2e16442c481c10b360f241d383ab10c221247f581df0786371c781818f249600fc71f401f806e09ec008801f00760314428884f04f221640e083c1078a0f1c02081c910ba0cb443081df00aa30f47f64055816208ac5a94041837e23dc60f8fec807700dc13d8851109e00ac0b68381007621740e4804107820f1c47b8fec808300dc13d8851109e00ac13c8859007621740e483810382010443086b7074e02741e4866d11f101060e081bf03be0c24763403b8702222c428837b10ea4a34182832d25de218201bc02b109e21944458399006e151443a403791160c9c7f0869110e900b61b683110c4100ae015884f002206fc00f802d10ca00dc1c68389071e2144062885d10860c640e48e6b1af606d4057888510de1bf4451403780761b5401b8fec807700ac42781c1002200640df816f0a561c8c01d90e5012500de01688650056213c01b803b07620ebc42c886103be21842c881c10b360c9c35f88e8807700b4015884f0382004400c81bf112a023c4804037872200b4432884f0dfa47ac3b1811f04fa21448aa832710de0ec4421888f177100b6015884f0382004400f827904f60e0c37f93bd115a216442880c5079221bc42183a7015e21840ef83151b0100ae42781c3038a00ac1c183c10ed900ae0158843060a213c432836f005a1bf42a8839924420edc43e878d0ab63ea42bd86f710f21ea2016c8650056210c42781c1002200640df8885036a023c3d5866d0b1d00ae00f88ad24aa47a415c8336804f1554378400785ea0bcc1b3400584523ad40028e97000e107c0694007800a3a5c1148eb5004e34140168eaf000e1c8480e94250136199c7624007845200140138065005a113c7578e971a0a00bc0038eb500aa36ec03a803700b239ec2f7802a806f00140138e971a0a00bc0038086805b08a475a80271a0a001474b802d1d46001c2e685a70bee200c84490b309ca022c285402d885e0192015c057205e13fc71b4027800e001474b82291d6a169c01b809b00563abc22f802d0bee211c3038803004e00e401d8d7701ca37f47388243227a00fc15a8e371d120fcc3ae8e7a805b08a475a85cf0b9200b473d4037806e194c75e4037800a3a5c2eb8e71000e08a475a85c900563abc3038d77220a12746dd402b88920192003c007013600dc0158d04806f010473d82291d6a2fd45fb820d04163a240598e708057001c04d8065005600da020c22900823ad2015c2291d6a00ac73d8041840a07fc68285d71ce100ae1148eb517ea2fdc06e80b3203639c41058d04800f01941148eb5000e39ec10281ff1a0a39c4020843708921fb4015400780ca08a475a80071ce2082c682901b006f10dc224865e800f019406e80051d2e08a475a85a717ea00dc4128ebd0bfe10c40238d7704ca11943cf87a10f46202c39891710c32088c003811d1d4503761148eb51d12244c087403784523ad45fa8bf7002a002c039806d00f636ec6828ea3041a3a248cd80dd046e00da06ed19b03a6075c15185810b0640f40f9822105cd02ce2df8245016a0754006800b055e0a8c886903d0b16088417381f080cb019476285790a21019676280971a0a001474b82291d6a00bc059901d08063abc2308d772156026c06e84592826169c0cc8ebd0b9217dc403910700aa36ec03294031ce1019682580051d2e08a475a85a7039e1a5476086e500c9037611480dd1d6906660028e97012e341401780b3203a08a475a8eaf2156193c04d40dd8416093473840b3812e34141148eb517ea2fdc3af80b3041a08141058e891cf639c488c8ea3023a3af441280dd002a002c900919b08960b9a08ecbf5094636ec1338073101210c2059c0b31d8903761148eb504a209a424a8e7a816720140028e9704523ad42d385f70b9202ca045c5791d89019680e904b181e295c22c82232235013e038819901b900b680d8ebc80573abc2638ea2800b00141148eb4800b00b400284431a090016002802b22663ad2015c02b1cf6013c75180651d5e126c6dd80730115019621d802c80b71ffc08b402b805a016c1f38065000a00ac8d28e70805700ac8838807040a173c016840d0865016e0168429087636647518eaf00b639c2015c02d081a00ac0258e7080570194015800480cb0814016840d000a3a240328e71023a06e46bb824303b606ea08ec0050e3e03941f986cf1c6e3b040788b2f03b61d1408e41b980b210347c3408b8116209475e408b809e3a8c016843b0cb1013e214802d800a46ac76086cf01163a2404b8d05005a39ec02784190575013e0168e7b0382013c00291ab1d8201346be917f24162af42c085830a22153c348869515820b3c554402d8372025c6828005009a2fd45fb8d7d22fe1604016841908423a8c75782e1081100b604b8d0500b2173c016804f000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0c4d54021880e05342a0802107a20f3c0b4910a8043008420383d1079e053493f8833237612540d9889b24ee229224ac14d080e06a4425447b834e0e5c9d4428789920a1a21fc3ab0abe125447041a38abe06ec0d143cb871e145459084ef10990c3605c80bf00490bd610980e4829b00844228407079620fc43f814d0a7e11ec425855f075623840cf887702720c3442f82f501fa044c26e81c30f9e4b6442d42f58abe0eac94f8877061a217c0e688710a7e10fa0a6c14d036e219a0a6c2f5029a23c21e5c02110fe101c42283cb111a131c270884a8a271a2416144e1a77a131c28988710a7a1382289c84b035a20fa1e5c88d080e144c07e8867079606dc41f4515809a46ac905890a8a27495442243cb90ee0f2c1e8853b113e4f4a179c3710c410b6e16d878505e513761e583d10a8a1372277ccb112150fce1b5869507e60ee2270c3d1079e05ac88544c78abe23841d5900924aa1256008819e88f70f441e7816b035a442a232c4cb0272044481a444b89f213fc0cf443f895e0f2c1e7856320ee1fc442987b70716491c23444338762070c0cd430d8a8a0c32218c53f0e264002010c4e50042142a1e6c6b10799101e010888685eb4f4c3f887d105e90b760ef82dc85db084c3bd402180420bb428643cd86461b42179c83517390b06348872a80430084160854b02d20f2c1e883cf10ee0bcc41f42c180420b041e583d110e221dc41f8547020a13743eb8747079a212c0d28b810c3622344298701067d0f3643b8021107e04140ba82c107960f349e7927709fe140409c88630d663d2c85a8e1885e704141794021804212ac160855b108a154c5af4021880e211416083cb07a20f3c2a99169208a02ac07e88770a8611a401084dc880f211443882c10aa6156c38184bb0af50bd61e583d105e90c5633487fb0dd10b0643382c106290fce3de82ea8583101c16083f30dfa22321f9c4bb0aa615ec2ad8b5107e62442160c55302da0b0417683cb079a24141cc84330dfa1b5480492552452240c17b91a70ab614dc2798f4c885b1bbc27744238092444a204c38b0e3202dc0c380bd04a90c361e583d123c61a5c84b42c18582102443b8459062a20fc1d983cb0356212c186832924ee223437e925521922efc4538f1c88130fcc43f436987da10b42e086e8862b10fc42242c185820f2c18a86fd1d310c562a8845905da0fb421685c10dfa1ba2160c2c108b20ecc17683cb079a143418a88c911521024194927711da1acc0028b291d1a39fc9b68330862b0bb428682c1073211642a48371061a230c450832907721e3c7d98781233e400446f868911ce234c1e583cd24ee3a34594806511d50bce8b184dc858305ac1cc83cb07a20f3c17982c10aa611943c4878d0f9e228426e80fd030e0da41dd42c18582152c2a188b685830bcc0b583d1079e1e24160878d0f9e20cc5ce83cb07a2228444884db0d961952179c16b07a20f3c18a82f30a9610c2179c16b07320f441e788b70a860bcc194878908121e348f583b906da22ba18ac2ed02d60e641e583d1079a0f3c22584650f120b0418a878d0f621f3c419879d173a239c47284db09ba1b240a8842288cb116417683cb0a86152448686fd245210b474c444b8aa60bb40b583d1079e0e1c225878d0f221e2438a85430a9223ec48683290dfa1bb434486d30bea235a225c3990896150c2a4890d065247ac1dc836d11bd112e0b5839907a20f3c3c482c1104220cc5ce844b06520c241dc890d06da47ac46f444b879e0f440b587890f9e154c1e5860a8813102445e43b583620ed2204c90d081222a21f9c39908650bb61f9850905da0e642198907114a10261e583d1081110fe1e583d110ee20fc204c547020a1c2c31342ed8a121024176884b111a21fc42283f7072210ce1e883cd0d624bdc8fe43c18e1e0f02218d25b078510261f98407861a21da1f9c86708620fcc4468409080e21da218c2ed10951026176884b10ce093c42244078a9a0f2c1e891d10d22425a201c55d0aa615ea1f9c50904750f4e308890a87870ca432a431582d60f441e78314878320cc8fe43b786520dc4949436586523f921abc69119110c6641c9210862b3fcc0c9430d87960f443488545212e18e2184c371233e1b2c94942ed8a120bb445283d1079a1ac417e84ec85db142443f82ed05fb403c41a921085eb1a442a284da85e70f2c1e883cf0d22471c3f042ed87a20f3409484ee85d7138428984e282c70ca40b191850da10b9e16b843e847b08f445f42e18386068a16ac2831f3e0b1a167cf391abe080478742cd859a3d6c2098f72859b107c20c8f4c85830f3c1e8870e857f20ac3ea93d28577154437841378aba04dc0cf42b786da0eda159c53f236d089e1a082270f710abe1c7937685570db49cb42a7843a02a214cc38b031109961a98ff084b3373424d8f2c84af095c12c89f30216290212cc103020e29aa12bca611456041457740118022101a12ac0110c75004e0088012849f00442e9424980220bb2114c011265d089600882d484430044167421980224e2a0f9c0110d05078e00882cc826f004409b41d3802223620e6c0110581071600882a68387004414c41c1802209620dfc01104ad06ee0088254837300441274199802209220c7c011043102260088088804b00440124127835a049a031c0632299) (ReplayFast.packedGroup 6 0x256c258c4af096247621e8c0a90e8a255c4c983a101ae1962054c27704f6193c3a2839b036e247c494853d07a249dc491838b0abe3ed40ce8355027204fc49580a9004a4a1405e929b1262060c490869701fa09fc18391fa87a30e543a283d112510e6e4928675019e264c93b89b107361d1432c4675a4ee26c42af8fb5033a0d544e180a903764a1494d89c90cbe268a054c0b70152148414c465f861621aa32cc993044a2702327c27b2505171649a893d0d6646ec0ef85c48c77005c005811a8c6f1bf46bc4625850618660f5889c8c2b0ca47d886268c271a54369460b9f8207ac14b460787620fda1f9c31b020e0fca2ffc36d20e517de3348eb08bdf02f401245d783d641522e9c135001343cc00445cd8c6e189404445c98d662be22e2d237106916f625d8c968b630d24873446987ba11a22cbc5970b35169629f856920261e022d1c20d1a41071e1bd81c68b3f11043394409812e3422145c6d705150f562a98408804300841ea4009804200222cdc0210fc5165e010871086030c040a345959cbe35f476a457f8af23a62295c3870a29101e191890e877f33d435e42119f522e743538fad261a048417f81e9228a0a2418641dd865a0842077c50b0afe14ac49680ef04ee266c4ba81dd138a0e644f18371064a46fa0eec27b01df278c2ca89c51312101c4f0892d073215fc1bd80ef03620ca44a381dd077e26aa203c407138916564f1857f13120dec13c899b0426142c12783bb128e275430b80af04661dbc41492c88b2349040f880772081163e06b88c68b133f14012457f92be24b407781ab138a09e413d899b1312158e06b85478c8a0bd2295c55d21ca143228ac55322aa061c022850483bb154c1c38c4b22aa276c089911703ba14161d78137013e3b8226ed25500224022203c0ef036e24b21e8c0cf044b191425791da83cf1564562414d88a241e406b86451f7903fe19483b481df03bc4af814d13c203fc0f3894707ee0ec44cd823b138a47ac1e7898883cf24b407f814d13c247ac4c486fd01de257c11d89c506de0e642a883c306521e445dc86870e2a275431e84bb0c5e1ba43398689162d03fe4f180ef12be05344f080ff128e093c4e283710aa624b40f3898907161c640c380bd016e0954009899b075e26e4107c30f057d079e49680ef12be05344f080ff128e093c4e2855d079e266c323879901b203bc4af814d13c203fc4a38553044a26ac12789c50732278c3b489da81ff278c20389c501fe262449683d101fe262428289ab070a0df48ec864510661a1c182830f17320a0c4dc40ff925a00842a6839906fa05a443d8505041e0f0c194878d10d2079c2cf86870d1e1a2c309822701fe190c2bf440784f6278c4c480ef12be05344f0866b13aa0eee2a784bb16cd0cfe1949394829b13740a642bf8c8a1a1a0a6c2bf029a101c19f83ba880f137420344e1866e0bfa203c14d057e0cfc4e2898907320db40a682bf067e2714496832911750f3e1cc836d23ad0cfe2ac80ef12be0eac37f8ac5208a2efc98e89751dea26249a389aa857f278c29f814d057e262419f83bb938a0f4427783ba867f0f3c15fc37b057d0b4e29f82d2857f276c0e3c2bf23a505360a681c7265a251c37f89c50ace1fe438d83c3125905364f18947038e158438284070fde1fc47d4873f1f6646ec7e58c091fce26e407e86890299071e0e3833f07a309dc4cd433f89c2278c0e3833f13aa12bc1d184e113c6071c318833f13aa4cb44a383d127322712277c4af0c8a4e22270c4e104f6071e0e389c5073226244a38379265a41ca0e3c1c709de4ef44f141c79312071c4a344ef8906266c13c84e1a7822712241d32d0f350eee3a289d485a71e048098b5881df03bc24f899a853b0e940b58fad1f520b4c3c3421186fe0a0c5cc8494841f0dc48a341dd8d6626e20e3c9d501962d72084d30d02124c22077c0ef038e09e44e2848313c60e944d5836b07761e347d486f90c7a3eb498480cf261a048437b87930ece1e3c3bf876b071e1564353831d237626e47e0897503ba083c13b8988841f072410786c924764c0414e41c781de26ac1d2894706ea09e44e283bb0f1e1cfc99489da837b4d149a340ef874a03bc0b68387037a27842a9892d09c2278c36a92bd13720eb41418733027a0d9c4c48211043a13bc4e28b6b06520db43c6878f266a1a1c3468fa90ed6033c31e81210dee1a9c7e081eb03d208840c781e30c220b1c0e3931a89df1c0498e44e1925a0e9413c89c525b60dc4046878d13720eb41419145060a3f944ed41bd837a03ba26ec53b13b506f60de89e30daa05b41d28279138a13741de92f50622262439989b889bb1e543ea93d313b506f61d28279138a2e2c96d878d1f5a3ea444c930881df251c26e89e101de278c1c4827713120e9413c86fd023e1382077c27713120a3c43d80ef04f22712077c0210a9a0de41d2816b25ea16f4644878d0c2a184c1138fad1f521e1c98686f70df203bc169867b0ba206f2270c9d51fc6271226ec9470a8209dc4c4837904f220044e24483938a26ac1cc831d077f0ddc90483771f66474c4ed410980421a4c02e93251fce43a441580eb02120efc09a84831fba1cd224ac74b10662e7498686a702420f5a203c54d0acd0f465e089e113b64f4c3f8873f17760f3e13d898880c30e9c1968060829b)) (q (ReplayFast.packedGroup 6 0x3361c686310de102b634483d3045d008619487068013008400480ad036e24a2056c0210e46002434f89968153472c3c0405d93920b4c4c040098e520022010c4af00131b2c1f0812300121594054805d015a0e5c01093c10eb22b2a056ca87151216940108a7a80bb289c5c489fc801300243ab8122801300240918195072e05ac1f086cb1446225c29e85690e924e249af87ef0fe217443548fad0f6e1f44512819300ba114406684c50e1d002627286cb07c2048c0ca833f072e288c44b89ed0a7a4d7c2b487490fde1fc43fc8fad0e7e1c6c0c98fa526fe2224075805d05a200c40568008832b048c1f085650d960cfc4fe412387c21b2c571812315ce1694277412387c21b2c2b28ae30a5e297c54283a50a7a2cec3548a210ad21fc43db87d10fde3eb40c98123024a41942e8819511c62b94066c53d01a218fc1ef8467019a1844055890b109a1a2407e84e28a5f14f42b487f10e7e2eec277c02115910f8627786cb067e1594365852f0a7a127c54843df87c20f7c2cb452f8d9614ba277c7370aca1b2c24f84ef140d1d9e57d8781159d1d8e51d8a3f0b4a28722b5c56b0fde1fc47d4873f0ec649e457a4763a3761d6e9d58a628eb30db42cdc329277d15962b286cb0042166c3ac833f14451d66365869f879e26122cdc6cb0aca00842cd853d0d3e15943abc6cb067d1a7e1558a188b37159436584ef8a7a13ba140c2810b3515964e0853d0d9615943f78fa924ee1a7a3aac10515d91cde5108a3b0d961cd629e852f874614ba398c36d10451b2e9ac86cb036e49dc2af891f124624a418883950d6608948ec80cf106a20ec0ce87850e3604847fa46cb8e6249dc36581ad150a2a4429e83a30c8a3102365ca3b1442193c501469f8d3e1b2a398c9b1138214f4063472f8d6628c2396c6b326bd1cae5dd897a8e5312bc4e0472783c62132391c27b00411c864cf80d712c51c7e92289628b4749042d14713874e2d2a2ecc04307e9168e93392a90b450b9e2ec82e68e23355472b81511c3d1c2e1f4844e8ddf12fc6af468f8d923e32145c3a7051508260f582088a3b147489145f789920b7a2e6c5851ff9168e93391bd0345082635d82fe8127024c10182091da10b3e16785a31a66081478141fb8006173410481fb1e0d173679481ff1df1024e0498ef28493056466a40a7a5fe0eac2af816f033e092405384fa815314fc29e8ae8804309dc2e6802101524cb43cd89928bdf0e147e845db8a3e31922e6c021265a02a42b387f90e360ef41938dea8b970fb42e088d28aab1554110442f863a0e6e1cc88ba86b749dc49142e18a8214ec53342bd9282273499489a4855324fc99489a285331cbc4a2892b020626a20f7d0a71d0d07469a9892483230ca49a6407b8716061a039cd7d1cbe060a029c14302760092025c49d265500863a2937b032202a42b387f90e36008413b86ef26f61e6a010c04b0ac230cc34c8073032202a43a2937b08ba1a9c86485590716061c14c811105720af405585ef00a600840a182ff00da07bc03d85cd2452144433680e78ce2113a010c45d0d66159c3f887b70732418c2e88955136a248c9328d0b0c7e0334354832901a2048c0108e6a80e70644054874526f6159c3fc871b08ba01cc359927726722682039c1910e8a012c36a846526f602a422e86a7071605b493c81d124ce0ebc0a08733190a1c3497f807301cd07464da89b7096209dc4c841918e8a09dc0c841c1893e267a027c4af1251012e027804b0e8a02a49ad81c124ce159c3f88fb303761fbc7d4923d0ac21c1415481d1085e07e624e8eb083a33a94251923c838349e44d893c11379012e2b085110096158438284fd086a0704350833717b50706025842f086a10dc21483fd01521d149ad80cf055201d42b0870508ca17bc0e083b103f21c2c74c8d071d6e3ac46bc8e7d0b963bea0e0c04b086e10a40e081d1022601420e0c0a90e8a4d6c06782a908ca012c217843509fe0ff42af80750ac21c141c5816d05c2039c67a819103820e6445886728553159c3f787f11f5a3ecc98481bb92ba255c31c89628097012c027c5610a21012e2b087050096013a0c8c9c3138212c44c9404f8d420d6a025c0cf0e8a4dec0278191017a02dc20685610e0a0e2c05484e50096061c154851f0a3a4baa0c8c0a9024206ec0c842a981521c2c34182a8809700440f18ea51c7201a40398d071cfa176c85c8c3f0f5e3a2c39482b5009639ca027c04f0d421584382835b8152429c761404f8716060c3a2937b019e02a414c851f0a3a013c15486a70a0e04840c8c19112ae4f044b142a98ace1fbc7ff83a508ba255a027c2990a3a147c2b0870501523a94362811102261d149bd838b02da49dc0e1839b07321a3c831804f055212642fb42a986b60aa2386c28306051c2e22e92b913251bbe99c898e8dcb0e643ce45a38b460b3a367c44d0be11b2e37c864523762b8235bcf4f0e122e0c7a1469f87464eca0ddc0b703750b861d882e0859b0b345eb41bb817a06ea347c5070d4e1172345c01d099646ba2f7c0b70bdd1a0e2af83b11f6a067c09c81c284bb1acc12e43d1856624f2054c0a90ac20f4413d926287a302a41e8827526b10f4613d83d08cf70c5c8f3467592a206b448f4659925206b44ad44b3896626f2327c3a101ae08921e8c0a907a206bc4ae89510e8a) (ReplayFast.packedGroup 6 0x47f2096c92f013a24a409681f5125618e44108fa9007603bc93b91bb124507d6498812d0aba154437e91eb21ca15ec2868315059a24ac065862903ea0f746c742cd8aa21b540b7928520120abc83384fb1fdd04b6268892b0a860e6409682eb126104b62a9816d0daa1bf48f590c9201249549148bbf262603f417b8689105e03bc2ad857b21ca04cc0968661059a379a175c54909a2154c34886390076209c41480ef0fa61eec2848de707ba136c175851901fa3b540c380ab071611b430b891c8d1b1acc51b463f8d223f52234c54308a212b423443a78c8a0e9a08ec11d0df5097606b87c4823b20dc3bb88350f0a097204ec09d04f60274497827912521c0c08e863e86af029c11d411d849e246408e849f1431047608e891e813b027413b892f013a47ac1ab8a49144647cc51d4357924a24bc04e868d0a920e641ab892a8d1b47ac49845a38ea6146a04ec92f013a24a210ec34d043a3f5a04ec925123a02741cc92f50f1e3ecc3c08930813b1bf431f85a30dfa48a445586690a12432404b809d124d168e077868d073247f441d871b0b451a5e34c81b88d1b03bc1cc921f25e90f0626183c08cb31ac430a925c8c83152432044e386f2138a327c6b31b3d18fe314931e8b870cdc2b28334821727c451e810b14510c862e183210d4918c678e8d8d08c23cca314c917015e247230ed3932626051a184cc1702560c2230ac835201e3f4a22dc73d08b61d022ffc12b0d723f4a144c2fb0512051a22dc7d302d2116a2e8c69725bd17161c28c848b4b0cb4881459b928a2eec4c34597825604a44aa43bf9df2081479441d3843a074c1df456b843a15922b4c19f075e26c2257c5610a15101e2b0838d8012142a184c6b924250b463588406853b194c32d9228844f4a14869925480471b04020400980460024494404f87324d0c1b88b71053a089c964400980460b4400483290e4606dc027836d15a20c2493c404f836e1aac3c68fa9237626d2004c0090ac2119c16881b70d8a1c8c027816d00460e342ac838f20123f5c9c9821d0b890e360db93c113b10c2629d8ada80970db434386ab0b36012c3c6404f8046250c01182d1009e2032168c46700462702155c36f0a820e5c2b388bb071a342a084c36d0c3902a67f388211f5a0422027c1b31285008e168804f0046157c00482ab24ee1c8c16883b11f6a0b4c15780a885a7158413c9440855714f42b482ab0ad20b4c39182d10a7a1cb450d42d1895e0b4418444b386da0dac4be4309895e008c004856b0d0649dc3918597250a14f418490770966277a2cbc1b30a7a165a2b5c4af0ad314f416980230ad600242b484c7018e26c22b4c7230a7a15a43f88fb304f2031c3b3456b8e460b4c004853d04f215aa2cbc0c712790c26063897e85a749dc011c2d300462462169c30905a60022184c02308ce0c243918009009e0e9429e85691676165c2e887f90e3616945f6872e8ba30e3c2ac8fd7043a40249c9816d0daa17162b282908b4b28742d1d13b1419165e3fc871b0fe21cfc48e8bbb17da27c2184c7230a7a013c1d2856916761d8c3f887f91f661c6c1848bed143d14be1cc92f48047002401182d384f24d62011c2d30e4614f4011846712ae253c02ec3990bfd008e3fc871b0fde3ea47d680230e4614f4004907b08ce0e949869309247a2e742978121019e18f43538fc100ba40249429255027a4e4c08d405d8ac21c1402e831f26a2456c18286aa8acb0eb485b452f92fe17fc4d844ef926602bc4a740238ac24b3416985610e464b343f8873f2196158496680230ac24b3423386c50fde3eb483d87f10e7e3ea439180090eb648f45ce930d26120eb431e86a70242033c7e084ef04c21594394852e8acb2fe4834831e8a5f19c43368bdf1d4e1b343648e811d5a1b9c89744ef8e460172233c279001104f636a816d071e0eb41418367043a04f42ac81eb03d208840c7872703c618a416a43d386da293a18fc3371d1608962e1831f0d49002611283d30012196449492770366250c4da84c713b247944e943a781ae0392112c3d300120894233891f074e131c0d6895088cf08941e9891f0e4606b44a8897b133e49dc30b89910dba26621d3c91f051706cc49c422587a6002411283830dfe0a2c1d5855f098e067c93b827b0792032c09083050b460e9c48e89171246246c0578466874f06cc2e2428b89de002411286ff07a606b45928bbf0d120a2c33d895485171bfc59292290c52402458680a124aa2efc0b68383074e0a2c8bb83c8844b1c8c112852f24ee02a605489308a5f0894277c64f1231089600482250a5e0f4c39181ad0a7a15942778a8e8acb06b42b289090f01159629e84ef14f914be1e981ad0e4649dc4b1894f0d5a41da054c92301522472277c4af018d138e5dd80af0e850b7618982dc87a70f4c4cb800907a61e6c2a0935b1286131c24f895a898b4f4c80a861a87a712bc262873507a616944cf44c58e6a1c8c4bd422591c2033c112446783be36121f0c9e91426042c50743d3895e0f4c1f092290cd20f4c75843e18e4614f42b487f10e7e1cd4395893887bf4aac49c43d38dfe00221c6c1530f4908961d18224867f06c430a42d38a7a2d62168c1b7067d04de1d78136845f06b437a41c5836e1b920dac72301dd065603487f483270e5c3464123836a1faa075c16d0389))) (q (q (ReplayFast.packedGroup 6 0xeb40f4870c820301741d284d5051e034408082e10c5e159c6859063167e1fc4090863d0d4e1cfc31186e70c4a1552093c1eb0e19017602e84d508ca4f044ab405d88ca13540be912501fa0e1c14780d100ba14ec0938a9315024b84194836d0d120ae415686ab169e1e4454687390e2a0eb40b1405d82fa1354232828f01a2159c93c87f30ff21ce438a871b07a62a5402e8a8287a70e1c9709125055a0ae434482c3022203f487f8b75039a0f4c1d6921b02c619b402986a914e10f4e545852f14f905f626a846502f6159c3f8873f02fa0e64839880d07a5010602080ee8dcf1b9c53145a38b461b040328a368dcb1aec82a46dd88861472234c5810b0611a2354c14703d201ac741469ba13e4c1233ac5a301dd162613381e90b1117262e48e828c2b366430a451f8a3e480a0cdc19b033e437c64b4249992e012428e415382a6092230ac04d058d18066ff815f1a0d168e272802288cb08bc23244d5851e09e40684465851e034413c80ef09aa0a3c068855f07623ed43419277033e11949b2800512624f0439744d581de0a3c0688009034613542b087050abe0ec40cf84ff1d4a49dc00493670a2212e475885670fe23ecc2d193670ace1fc47d9872309321b948318b6f073e26da2d1c72302020e6424c86a90dc9135614780d10abe0ec47da819f0d061196004838925c20a3c068869b0d3206fc311818f0ac218bc16186710a0213fc28883e90bf2123c60985f083470ec423290ff03863f140d144c583c6060a258c615124512be2d18196877b280c504803b14150e565f1807c85170dfc38940d181a208be27284ae82fb29fc549861b14a1034607780d100c21c8c24f81ad0ac62472068c0d100124ef4030802d0e46258c8ec88331f66253c971895c81ab27ec50581c714110346016935901aa018401680ef26b203420bdc5410a76294a068c17b01a214ec4ae40d18e461804068417b952614ec322935909a9049e29f853b1535040656a8a3f1606131453440d5893e0182068c39525ea0ef419489fa80630dbc2a0839727a6233445d8d0b0fe2035406883110e7e05f40bd8031020101864c7802d0516101c48f89510cea12c411787ef00c212c429f8127132112c69de899e880b4f4c4cc428b89620a2a161c389023d0a2e4c9897b06da1012016c6dd005a263c20393bd133e247c378853f0516159c3f88fb30e7e24e47e58c0901fa1a2416187268de30734378899123ca2662393d279132100b636e802d13251b7636e87270e0e120a393c6dd005a268c1d58381080e40342ab871d8fce4114869863b251d1c1e49081b312751b9e567861b15ed166651f8a3d0b3228722e4d159120113b635885c8892f125c27646dd8dba00b437387070e1f4ef42034707924a1b9c20383a307121c1c07789c30d62497429d88352572403c92c92e1029e1a244174707880e0e24970868923b220d438a927713621bd618b91f08dcf1b9c49286e7127e1bd44e49277138647944d846f5880e155c1d180ef1392312c4e180fd0ae1119e21f84668de30eac196936124e11b9e203837f0ac21b9c21f850a8dcf09ec8ec88331f661b964a5893706f6474c4a2443f8aae411421f81888dbb101c36e854102ea0e8c3229063277a4a0a36ec64523b220cc7d986dd1262474449546dd874615040d990628d9714ec83946a98a82418a016c02d0ac210141b6897b0e46142a202c399123e06dc839853b133100b636e802d12420ca420386a9079e25f40da86cb08091b7601686a9005a4f044d746cb8d120bda016c02d09631c8c257402d87661b2c0db9283123a084c4958645096200b407289291246033c93881cc8d971b2c29d86d08d970e5436546d1879e261a366c36d126d1b2e839802106da2472363c567243a1fba35cc7052621185635c8615182d1ab652e936720e502462a080908d5306dc49044f18d261b4440a88170fb23ecc27841978742065a106c2051b7d080e1a5905e84031aa41008203041a347a100cf0d0402355a354cf351a56081477e469f80f2051a33fc0f1216917fe2ff87df1e7519861cc83b484130e2497086990d3618bc0df82090ca3188c2aa464f8426231a2e9c3110d66174a31ac2130d62231a2eac34b0d8d174e96e8888878746541e1425f8eee0e8c12f411d873e1acc322811c8a1f143c0b0815719dd143e69681551c850cee19d871c850f1a6414341018202174a234c6350aa90bde35891cf24b904b62878730813b0274497812d05ee11a412792770baa27d45198a47014e475452445d588d2093c13d80cb05ee1c0c93b80a7126218a449586910baa19fc6ce45d58c9e248a053cbd30daa09e42a880a688d324a423482f70ab617544988917125647444108fa923b209e448f45d584f247ac5e0831501c6447448f80cb0c5219443228d6c88d30bdc381855b0aa645a413c85090af602ac6f384ab1256447448f84510f8611a217bc9290cc203bc2ea869f125609ec17b93cf02421a963588fd32022474a34fc6610baa24ac07789191ff2245a2eac0ef04f2093c2ea892a8cc31984498468da41e1f6a330c279047624ac07785d59232247c28cc16b074a11b6228864508d9136e35892571fa50976322825c88db150c35884c323921bea18ac5510e0215ea17bc37d06f627aa175c6b10d190b361d181f4825b04b449241f58baa) (ReplayFast.packedGroup 6 0x24c49418279003605d49418383036603440d486ff277a09ec0658929123a4d1448d8629063100860158021003600b40bd8706805b006c592828f122e1b6c0d19277035900860168279005600840bd8091134500b601580ad036a05f41eb802d035b0b44077417d803606d40d680d112a625448ec88331f66478c0be41b58a7e06d448a891e836b034449040ad804200b40158091924a0244168802a812303bc93b82b3136100ae015894b0e1e24fc015c561005602440da801b12c606b44984091939200ae2b0802b277a0e32015d25501fa0e3c942802b00421a0c0778925080e1d14970817313021a244d186b106460dcc030c3cd102a205c7d4877f053e1bda015c38f004200b403080ef001249dc970802b136101864c98021005a07e44924021a6b2006e0bd801b00c2024401082750a82159c3f8873f015a25f430d89a8812302b426f4021803615042b380910fe21cfc010401b815a006c49d409187320242056c01b015a4d9c2b387f10e7e071400d80ad03da10c453641ed815a006c2da894a815b006c056932d0411071614c93b6815b006c99685670fe21cfc203801b277a0aa2010c2a9003702b41cc806104ee006c01084b30d9626a2056c0ad003600842b089a3036b0f5c28540ad80c209dc00d802112a602b44d184b3055626a200dc1b5003607143ca87d5042201840f6878d1f52485c35393d306d60ecc0109147136e499c0a0826709c107b600d81b5038a1e543ea93d303da2572108c249036907b60da801b06360dac94987950faa4f4c04689b7036a006c18d836b25261e341d98021080e01842b0831f03da402438241ed866e08420dac0ad0862272400d8407071e4b84344806104ee26044e1810727a61fc43bf923b12d902b613c80608037006c01085108037137c056801b01de4ef4004401b925614ec9e984c30d621b1c3f7801b06861f6424b40ad924a24ac1b5831d0a760e6a030c0ad036a0182056c1ed05ee06d4056802d08ba07143ca87d5080911760da899285ef247c0dac483036a07b60f680ac83f3101c1c792e10d1211920dac2f7015a00b422e81b50c064f4c0fc41ed880e00b414781ec88bb0a3c22e851685ef0bdc056843100590bde17b8407277a24c217bc52f036a0bda297c0ad005a1336983892485ef24741e7892483db0eac2ab83810e3a4032056c1ed12a207b405680d105ee24cc29f891912a649b426642f783da02b406883a3265a24cc4b1891912a61c3c39d8956815b07b40688953015a06d44a791d9079e20cc4ab8fb30e1e1c7a056c1ed074602b44b1853f0dc102b60f6891901a2254c1d182f7015a253a17bc1b50d8e14f43a2895a80c3018449c8bb5123d07b60f6849f0a5e01820f6c2f7277a0e9424f8061133207b44c9451793524c1c4e142f7801203bc1d2937b0d8d02b610983a324ba0c8c363883305ee145c05642a98552270a288c511124114be218899e8a2310c449844af82d612ba26fc021124113563588a64897f37746d284eb1bb112c6035814688d3264c06b895688cf43ac8c681848217042c3aa8103020e299a176c45105d9119619182f688bb4f4c29d869521424b7a0d4c0d108ba06a44f7445d81a200b44ff417382e6008221fc3230c2510be2a2863e8803151490343d78702119a1e9c5450ba10f461c0843e81a30a3c0684211875a08420b8c1710d1502a692780a8863307246bf42e1883e082c36142ad8f6e1f4433e42ab8a76200214bc7510631092698380ee84130dac2174207a4ba215441941f98da2270a0f6c36b0a7623fa0e3d27701dd068e49d83d1129500ae344802a833747641b68399060e1e5a0bec92b035a25720bdc4d50042101c0b9d283051e03449ac81cd034643fc00b80db24e203bc219812102e624944d892f1138505ce0db84b1125504f60cf82490335048e348810190324eba06ac5d312d9031e06386ef1a65031e06393271db9031e10384bf1de5017678f84eb1e61012e0b9856a8063166c4e9402180420a3c13b80d08043101c010803100ba119414780d101aa159c3f787f11f5a3ea47d9930d26122e7409080cf0d4e031c2cc8101224a3f140f1816300ba49e40254101874a1ab2063c0210062119406a805d0ace1fbc7d48fad261a4c245ce923d02421a9c1eb849d018e248a02ec53f0a76292a025ca39146a071c50d40318ac2142c1c492e1051e034434c8469037e188c0c780210062449415c805d08ca0e249708689009604041cc828f01a21a6423481bf0c46063c0e681230a762d3c51a4123880207b42b088cd1a162cfc06781210d4e1444367807c82032d3c500405d875a04f4372404ba77a2492018c4e507124b8414780d10d3211a40df8623031e4ef401089250096245c41e80311255012e232828f01a2279c0bd927908ba048c50086a7060a0eb42eb402180ba00841d2853f20c6499426a85610db61c142b08511097207e2010c05d257a44ac14780d102020ca40be8387224a03f426f8121004214ec14b804b15be4b8415c820915b9012e19483a500950a5e19492bd074a012c569417d80ba008429d832905560e940258a5a8203017426a828f01a204040b68387224a05f429d937315ee2c0436a92e108d204f41d682830d320ae4372829682fb449408890ff074a0a3c0688d0b24ca2cfc09080cf0d4e3f1401289b102c7)) (q (ReplayFast.packedGroup 6 0x57e1a792bb203d055e277895a82a718b40af815702a507260f5827c837b389c9d840a7814e08ea0d4c1ab036224ca08ec6c115fa0012081c4510efa1b8a054c0a9023a040c1688313257a0a7a054c1a909ca076c0e4811d02060b44155831903be0344054817b045a0acc1c180d1037a0aa2116c27b03b506a60ed811d020603bc35883d104a206a20efc1db03920a2a0edc173071a006c155811d0caa1e3c39f8627053d072608e810305a20aac0e4801b071a0e5c1b7822d03be03440e4838d02060b4400d839705560dbc08e83b90f1a3ea47d687050ba64844343930d062603bc31e8121013a09dc0ed862f0ca108b6963830683bf0aac08e81c9071a040c168801b072e0dbc1dc878f0e7e4ca40b941c987a2040c168849f023b4b34081c1030556047400d836f071a49dc170410382060476155811d01a20dd41e8827b05660aa40e491d910661dac7d992d71fce15ac9de817a823b09e41d583070746476441a88370f0a1ddc08e8305065a0a7c189835b0552077c16e82d9236a04841a280ef04b64b5208ec30723b220cc7d9822d06fe0eac15583c90dfe05ec08e854d06fa144c36f422d86fe0eac11683c901fa1bfc0bd8279060e0e8c08e927701de15c40b9411d85520c1c08e8312845b03f4155832d056a0c4c1ad80cd073e1bdc2a6837d10661cfc7d9817f25920f1c154831304f209ec18385910566077c1158ed083e30dfc2d241dba4c60acc155801b0cee0bda066c0cd053d040e00d82ab06de0e34189839306b6494a066c10302f6006c06682ab06de5104189830f00360d6c1f940cd80360c4c1c9830f0ab20d6c8ef92170d1220ec066871b056e0aca081c5ab02f6076c9de827904f607c418983070566093c068856b055609fc1858103045a0aa20f8c38304f24ef418982f7060e0b440b98123075609ec2a182ab01960f241598105015e164415482130466077c3088d6f05721baa0edc18d0b620b6c0bd85b3259a09e40f39229177e093c5869255258600540ed918903e20aa43318d088b6709e40c6835b035116c62d582db86260b6c95e45ab8dfe05ea2cec12b0fc905462ce815502a237d22cece2f02b637b22cdc15519c116662c293e28ad70bdc05782aa88c3118477487cb05a503fe4a089cd01fe26fa2b3c5b3039d15860ad81551be11556672814f19e115060c889d913824d3c4e9431793a226cc18b89cc8a7f1a8408c8299214e383229ecf151e3e104c693453b82320cdc705452f9cba357c0a88e24841b08346678dc503fa370a106c20d199a07fc665420d84160832290c5211e0a07f477145218416081476445178c121242288c0032736353468d450b9e6e07fc77f44f1916a36e2274c337044a18b2270c70d09c1137e1638283066913567058cd71c0e0b8c70043bf877e349a263c417223d119623286b70e12167225ace331a0205446fc44b39c6205446fb44839e323cac2308d8a88fb06c426a40558a8a015215dc5c1057511b645c8fe888cb1adc232841d081e350a232cd39082e3d12013d20b07de444c013443f8a42416a003c00724690a5e14b819688630484193819287af0f5c8fe43f38732459a170d22101dd0a86191843082cb0eb43054125820e1a5418d81ab072e0dac99c91cd09b21e3c3c883f302ca1abc092877f0e2a00bc150843f0b660b8222ec55108f90cee0168f40858304141604317862e0cea218c6b109e10cee359839f0d221bd488b833b102900663488018880f105c20e8f2722c23c721f0c12924220f5e3ef925887a309e4183423386f248ac119435792a2154436a835717a5057e316815f0fee339a0afc15f171e37a21c0cb1517222c740a88bb086e716ac1f042db803606ac14f429ba4aa4ef41c085590dfe1bb49429009272644a2127c0d10626048c168824f053d08b61b9821303920a6c116424f86b60b6a091c24f07ae49dc1e884c7001209ec17b817b02e60acc2a4831306b60c5c09144058d8234c2200c50f1d090f5e127850a879b1d14966438d871a0a7a1cdc49f060d0e36194801a868730bc392916e847f10741a1412792160e3c11f9008813b0eb435d81268013002404e435b80121ad21a1c00925a10c660048882862700244dd43078012267217bc00913ad0b4e00484b485a300244b042b38012262a155c00912910aa60048976853f0024497427580f201ac22742498c023a2a117c0d9026d0846683820982a237fa103c3a308d905e60d2817883f31b5c36c808883db4d5418989b0838b154c62541b7834e0e640b4854d26863eb47d4930d26122e7491e84e909421e2201bc0371fcd04062a28100836b00244e741b383662b1c3498aac83671a4434a8aae835f00244d689c713760c1c0d6c009135a27944dd840113b906a6004899d238a25820d1c6b1074a477a0bec639212a10ba0bdc00913c905ce00489dc81a300244d640ad9fde067c1a48fce8123154c2ae8ed50b62061a016c00915fd008637e8b508037271c004c01b004206dc0d783b32506246411780ef001249dc0b9892312420c1c016891f0d0602fc9429027126203f4200892a805b006c01081b7076608bc077800902e624840d7891924ee248c1838723025a2472015d3b901dd0086015801b004205d4169402b803600840d9891f02ea06a4592802b040e0acc1ad80ee8057008400d81b302ea) (ReplayFast.packedGroup 6 0x13a032ce0d1d0e056c697400f801e00b62ae801a801f00b40078479091218cc1d88fb5033e23d40bd80110f5900b6007847909120194027816f0abe00b42fc83fd035d00b631581ad0331003e13c81b7005a157400783b1033e09dc0bd400f805a15740db80ef001e3efc032804f21ca14cc075902f086e10d4198858118f205ca016c1b7066a00b2007c1b700ca013c25c83b1001e06e4066802d0aba153c77090e50d82067c06c81c3032a004407c8277018903e61d8819f01f2019402784b902de03ac0c386a106a20a3447a848508a602442fc85fb011103361d8813c805b033436d802c837306dc032804f09720ec419a813d824609dc0bd813c801f06dc032804f09720ec405f80c1001e04f2016c38d005906de032804f036b142400d41af80ca013c0d784b90e161a0a0d7c03d0d0506b60fc933e82f732b400780c481b717dc0cc406580ca036c1d8844a80cb09e419a80ff081a025c03281798976006a06dc279066a03fc36080db097619c419d40db84f2103404b812701b640e407f833500cb01943368d33080e3cca0b9cd09027f25cc4bc803b12d901962f384c700ca3c7a093c3b11dc2006a016c02d0d71047e29e92611a46105c78940ff83220742068c38901531bf408f40818102013a03cc07920fd02862418d8708be3622048c44f08ca013a015c3dd009d006e068801b012202840b9802b02f600ec0e3402b8152024401580a1075e034400d8399071a0a0c1c3816d0daa321407f8689025a477c07786a724ce05040529191060609c487740ff81420244054802b070e1b5464283af050630cc97085590daa05b410e81268143034400d8399053e0e3404882d1288e03fc36280fd02e63f9426c817b024202841d6839a814302a480480d100360e641c6802b01220a0c1c3816d06ce028409f868905722c148ef413f81521564015838718664b847eb40ff81a20e3400d80a905a2511c1cb925502e63f940bd40d184f603fc1e8409182e602440bd831323ca0a7a048c6db019900ae09f80d10122006c14f8173020e0c6c015817b035a23bc0e3402b827e00ac05486db044e0a4480480cd04ee005c1d7928e827f024400d817301a20a7c09282d0825b1ac48ef402b8122006c068802b02e6034404880a900360a7c083831b06d60e64096813f02f20ee43c7877f05661a5491d82a882f3511c9428682827f024400d829f01a205ec0b987a7020e511c93b81ae825b0acc18380910036034414f831b0259024613c8307012203fe15982130152048c1d382d0812309e418380a902460b4406881e702f60244800854905ee0f3424f409184f2242418340658842105c790406186461ac4030404f812206d4027894100ca379c05389d106fa03fc07793cf02421a944e640ff836a01946f383ab0abe4f440909277014e0c5c4934065836a019409f80ff009e0af209fc959027e249c07f804f128227340bc93bd036a013c8f592b4827f25640278941027e06dc0ee89b2836f013c4a0813f06fa4af48dd922f148104fe07f804f12822914583861b04f62b6207fc1b501fe04fc0538958827f04fc4d2873d1f521cfc5ce849523dd03fe0db8927027e1cfc02789410372485454b80ff15dd06e60db8927027e1cfc57880ff153106de0da8065a79e143493b850100ca26ca09fc1b5051e013c1168119027e1a844208dfa827f0a3c0278119036a08b438191eb277a4ad40658d70823b0484150404f809e04746f38123137d04760488279132a048c24f895881ff4af424a89b28123013c4df408d97720d04271404f809e06e41cc809124a1013e10786a7037203fc1cc8091036a260c4ac856302d6265404689410a9a4d0c0db804f1f5a3ea407789b326124c3437c855b019e1284090863d1f821e2488c84c0811b02440dc895901fe260c0ed89cb027e2694493811d01fe3f7c0dc808d136643fc0e68b7503be014c0b1413f8372024409f420f812203fc4c183cf132a0ec40da855d033e1acc35889b3028203ba0dcc11d13a103fe08e809113a203fc09fc9270f4e273207fc9a5023a27441b8822301220ecc49380ff12b202344d98233093e265207fc399076603fc1c2811d13a20dc404881b50a2a0f544d9820f132904760da811d06da47ac4c1411d836a1bf4127811d0aa20e6404882510712117480f86990372272c4ac89cd08a205ac09f849f0a860f044d9899501de0274218896e84a3093c08e8009134a256409289cc849f06d42a886fd058612ec913809101de4c1c4d2411d812206d41279009250a14144d9811d0d66001401091eb250a40242ae816f0aa21b5415780c91fde028c281424f812206d4127825101964ad431b4251a3d606d2127c1b5097606d42ae855121c508ee35880ee827f024495e800881233f1c6f381b50122181c11d40918a1a379c0da85530aba05bc048824f1fde3b841fd8139027e0d640228025014613ea127c0cf049e265406e8982849f06d48f5823b9bce08ec14989b284771acc18889d1269e2732119c2cb074a260c4d289bf12de0c9c4d980010e6605b44a0823311121e340588611070a012c1d68fcd042e17146f3823b001217bc01281e9261d08ee4d980010e6605b44a083b5139908ce4d980010e6605b44a082170b8a281419283b5152d08b607e91c104ad077e1948371091603ba0edc3970c81)))) (q (q (q (ReplayFast.packedGroup 6 0x29c453b803b14f10b6616c8227047e34fa16ccd4b04ae3d320fac1f51ece35441178f5285a73df412b8d5685a309441388d4e85430a8491042cd9a0e3a641178ea4859735947bb822f1ebd0b0698182c526ba17f20fac1f51e9208fc69e41f584ae07d215fc329057d03e61278cfc8143120c07c80a085674c5482842ab8a8e28720a7c4b50556056c0a78cec8557166c6f742a186de1b320e3c1c719f90a6e2a9801a852f087436942818e360c9c411427b9aaa08bc7b5427980121d14268425f8932126c6e64231897a006a10ac27708661a0c46a4019945a28a400c8a2e823b04740cf400f813e038400780de84272adc3488ab8840f39fc740823f19ed0636051818c838f3a9c1388e8e834b06940e341f59a8e089c6a841cb8d2e07420e3ccf919fe08b467d41b98d0a1af20d2c1a51d2208bc74e41a5849e09c47464197809202420c6c47308ad020e04190ad00c5045625b8008810f0454043417f801645fa0b4c0090356256a0abc6b30a81040e28784011a06056471a40eda3fa06dc41980fd1f66470415591d281d7356c7c0823f1edd029609093ce806303b4052803104f603ac06b8645034a191406b83a504b6476a075c031014a09e44cb825b01d609e413d897b014a265c30b89670062006c38181030cd219bc10e8f92820703ac13c827b12f602944cb861700361c0c08186631f11040e13c89670062006c381810281d709e4052803100361c0c0758967132e267c12d8bc10cc619a4081c21d1f0903ae07683a5031a0294018827b04f203ac4ec898d0e42055a075c27901da063407180a50062006c1c18bc10ca6198c33480d70c8a37846ed8251044637540758cd081db0294018801b04f609e4076810302d225344ad896304b619145e086530cc619a410e8f7e82d30e8c00d8bd3014e033c4ec898d02af191412d82ec8207006c1ab899e81db006c0ab885712ce265c4bd89510a92185c12d845106f6048c5e983df1272033c8d6846b02d2040c3da87bf0f9a08543e087470ee619e425384a502fe08c432180cd09a603b40e5828082af006c322815717a6033c0cb825b034b0bd44c2419780362f4c06786450746151c8ed898482af006c4ad894f0a92185c12d845106f6084c081893322d202ac3c541038c2e1524159877105410296018801b0e0609ec13c93bd0a9e0eec25d857b0036156c0778103130e25744cc80a51255040e00d855b01de130c081819702ae267c49880a5825202920abc15701dd065e00d855b01de24744bd8129019a10b40cb415786f6055c48f81290d49040e00d855b01de24640dc89508063006c38182790062156c2ae80ef02064ef40d2891912a225740dcc3a30c8a17fc4aa81b9243a1f3a0dcc01b0aba258c4ae89190ab603bc1e9828b12a506960d2801b0062156c077855d04f206e4094891f223a18d20dcc1a502064ef400d80310aba09e40dc81c7034a02940d2837b003600c42ad80ef04f21a944cc41b9803600c42ad823a814b084c0528196834b006c018855b01de157413d8279129e24744bd8129052d040e00d80310ab603bc2ae827b04f2002408181a5129e26144bd898d02d604a40cb83a101ae19143a787510ea61c5c41c81b90df50696081801b001200c42ad80ef0aba09e40d28129074a1ac40e3837b03ea1a944e941c7933e1c8432741a592a2258c166895a8207006c00480310ab603bc2ae827b04f22f043298103034a25444a6895b12ba0cac322820702d2314c14d8932834b0024094816b02ae26644cb84c30a861a3492c415784261ac42c741038036156c077855d129e26144bd8519130d029612f874e80630b2c00d8703097a09ec13c857b0a12439429c855301de00c44cc8939132e267c4bd84c302d21a44081403181de006c2bd85530a4a161c0048031014a03dc09481a51296250c4a284c3095d03de4ae896312b624cc160894e814b006c1d58bd3279e358c94f823925fe41f40528cad0516429c14c86a119c6058429f83c501ed00c6077801b0af6154c004803102ae0eac5e993cf1ac64bfc83e8cad0516429c14c86a11bf5055e065895d12b624cc8658157038e35d2018d33102521d2c3a6873f201e496401842cb80361c0c25e8830857b16bc9d1830085772f2c835824d20450ade8e18936809f087402742b386f248fa157c3270c410ab66b384991a950aae1be837b126d0aa648087c721d90a86057861708d50a7e4e189250036156c07786b10aba255c09482fd1fa506e6228851b09ce12a2027c02b009e06e43d94293873201520d3c293043a24d40d3896c852708744a64087881a021a148c40d05a509fe206908a809f10940274271883e013a12dc4ad009d095e20e804e84a3106c027424f8832013a11fc417009d08ce20a804e845f104c027422d8822013a113c40f009d088e210804e843b17d402742178ac215520bac2170439042e0ba810a84431104606420f883611820f9c3870989079e017823e83bf0e641eb41dd845e191a0edc0d904410346068801a83a3117400d41c78a86116a0e1c1f903e502ce80f80b30dd106e62a182ac836f15c421786910a8a0ce43e991f8835f0ca44e041a98352255c0d2893e835b142c76c40eb808603aa0bdc06b24723b940a3413da4ea40da08fc11f009d03e6231912681d73b9c15d83f081b3154400d40cd87f2) (ReplayFast.packedGroup 6 0x6c05689970c0e00244a181b10171011600483b3003602f44a1852b008a055c4da4045803602f44a1852b136a011433d40bd876606bc1cc83b513a502e61e18008815f02944ec80ad8036066c053d1eb1309029632f89d28133247401889810652026403080ef003602940d5894f24ee25fc3598987269e029a055c6fd0035029604c801b014a029e37e898c814b00c44c0839906523f944c34099930e00c44c08099131a4d4403080ef123a474c416871b104e1c54348832907321bd41dc897f035649dc4a740998062260404c8937130e0cfc48e40998062260448e806101de026400d85090652006c2a8922709020e3c5df8b21130e261401592c31e3902664c38bbf245216ec00d891d02da154403080ef0ab625f43518241020e1a0404c8471130a4324284802b08ae0d1c70840998602006a030c0991302261c261806100361c044c680ed06720e9435280a5129d0186030897d051625fc184891c813302644be80a712fe486441c87510156253c5b4891c8157006c29580aa814f247497889868133247404c898d06d6006c05580a70b3a25fc1c7851510e6253a053c785106a486204cc69300c2260418e83990259018648e83230132006c030898d014e068c4a740618132006c1bb832300c2489415b409980361a243498099131902ae49b85df123902a64ec894b015e2632038c0d7132d01ae0d48008806f0e9401b40659a4a34a411681ec806f114412e40198a1200c411880ef006e01c40358065099a0062032c0710b4614ac032406b8a1200c4077803700e2168c11880650aba0ebc0cf812100d628f44408a4a80d701ac0ef84db147d00de00480210dfa0b0c01b4071925600c407780a904f20ef490888331f6601c451f92e3143902a601880ef0d6215740548a3f036e03f405588211f521f6437b9259072247da055d1e323a228a40e289f0815303bc038c03b12610196495803101de0ef41d2816b0d6247f4002883510761664807871b204a019451f913b142d019635884c30a8a1a4424b8eac806f00242728031046200dc05491eb0dfa18bc872834b0692043c21f906b0b7a157493a8241227e1104339864b04d20af426883030b4500de0188065147a292c516803713ed019601884c300d601945148a3f0216062a032c03b00c901ae01889f9007627c2032c8db145d013e03a8090807f18541fa4013801200fc0d589c312da0a7c4e0801b070e455405581c501fa00242a9804f1392438c14f84ab21ca004a027c9c3003600244b6832b138200fc34880650a12013c077406580360714004809726da02040158d23057234f2027c691034500fe00d81c501fa0024007894d12ba255c01f850901de013c0be8962809f0c941cc812d008b1a2437e81d0807f003c4ad895d129a006c1c391550156071407e800904b6004e040804e801f006c00987450246155c00781870fce455405c825504f9003e009855d0692068494f803f017e1414007403f802612ec1c38013204e0d242ae819f01e2414c05b8402802701141c38123003645540e2852b0222044c19a803f042a09f40098180808b01c403580090246006c2a9803f015a003405e9285008e01147eb81a100ca0cdc93b80ef024609f41338901027d0196942832f0d4208948538064815b006c01f855300e201ac0918505065e060405690cd0342434c0c3418180360bcc1ea8243055101c6804806b0012048c3508337044a07ba035c013003602b401f85530012048c0fa84dd00e23f3c0358181033a0c3c19b80130036154c233812304fa1a84112826700ca34240d9430f8036111c187419d83ea067400d866f061f19b420141f58026006c091864704f90676009801b015a00fc2a98009024601c47e7806b03024d040fa819d066e348c0ad8e0483eb00240918224815b154c2ae80ac833b006c01f83db033a048c19b82f6833b006c01f81230af20cdc69982711e7101ae00d803f0aa6004c233855d02463b541fd80f100d6414c0a5827d04ce19bc25d82311a1e06740fa808b12e600ac4b841f5866e07b66918f13049e3c5a0cec2250011052e2bc801a80d7006c76a80f122aa0d241a5855d0aa60fec804803f0026048c20190530d4201ac0a5866d0121052e13e826708160cdc17d40b78cce123a035c14b0a1213fc85381f4807f02dc035803f0fea3b5205bc55d1fde067c03483492531004e00d838b0a2a0bcc0918745001207b438c80b7017a154c0c3801306b20d542ae819d07aa0cd4121830f010235f469986710cda0bda187c51502460cd418781ed02de08c4284835b080608ec0aa866d1c8a001c684430f8d8249242e68509209a3422179c745024600241c5851512d625b418783d512ce0bcc8f5897886b7048c28483350d8208ec698419d832a00fc0ce4357996202421a2c54f07c50d0666b8e07045e3812196c32d1d1d09ee13d8f5486773c5478f822f1a4d0cc627c90f6865b33f41178e9a8637394c75481551a9d0c6667c823f1d190c5e24e86f28627137c19b43118cd62722185c2f51a663ccc11f82231e4e458479c430799f2094467f43018aa2489a17eccdf0466336a17bc2fd05ee095c1288d2885fb3c5469382711e510bde69182231e2d0bd66998f1d04ae3cca176c2571d210a8619482a085c3102c7df82fa85bb3e2c6b38f95047e4eec7bc42db92ba)) (q (ReplayFast.packedGroup 6 0x143427f802703da389c0888167222607dc408867f058a03c20b3c1110a1a13fc00081ed075243f40b784fb03ee003c026812d02ce03c6018829901e1059e0b7804d1c4e4de4162866507d611d42f7816701fe03cc103827d09aa049c0ad82670812246a0b3c1a307560dfc9b5407784ce049a013c1ed0566012472f842308ee45fc2c28e3b0002009c03b8485005a052203bc16f0291009e8bf8e2709f605bc1ae816d069e29d41298027058e01dc199840903662fbc0b38c9e83db41b489c8090839f0cac6f54187805a061c0cf83af066a03fc202417f838e088c17641778296341a0a7ccfd027b33fc1198cfa826b0cd407f830a81eb04d415d80f5047e357a09acf851ed6093c6aa40f584660aea079cd271a4a08cc69440d383da0452042c319044e095c67d406786b2019c15b4033866e089419d4029806600a40428d451a9e08cc6ab4085810a088c11f8f6c810b3df41278f64806700a406980f3051600cc0bc8008806704d40878123010a056c07a8d7d08fe11bc019827a826b3a7c1278eb281eb38841278e1681e700a4154843d226605a40a580d301e63aec7148177215103ce21e814b1b35034e0a58d648137043c09183ef07da00342c285831c76115c13d4033809a03d43ff9390805300a4019809b02963594138814b1f25026e019802905a20b4a019c66d0cde4eec09684e52346410c88c85e1005204545f1829b01364c546b282571e12394c70e82d7068607f42fe85b9000500a609e8033029e04d488c80f302fe00a471380d280534464786808522722f8c72c809b05ae018c3af8761209643cc17884e5025a13cc8b784851c4e38846ca8ef117fa00a42d08581039e40dc147863a82ff03a4079c0331eae17841648dd32346392c0b58e9301e6204a09ec03302fe3d5c8d1813c82ff0fbc00590370b020fb20a7cc9918ce16dc114413d81e6002209ac0331a76355c074c5b702fe410a019c0e91a760bc427f80331afa053c004403385e2389c68985a909fe33b427e809b09e604b459e85f3010a121466391190066347c06980630ebe412c0e7828f0d923584896813c81d30b0c17880e90446021427f813505960c6a09acd7d029d03a6111808500120b2c17884e509fa13fc713809b1ca6000c9da911900ae16a41058f0905ae018c3af8761209643cc0e7916f026a0a3c70e80e920a50bc681c90f70b0205fa165c10f024611bc13d84f3207243dc00b84ce8587088c7a8814b1ebd0a2e1458f571a76093c7a3428b851609c41168d4481e7392c74981551a7503c619b83210a7638241198e06819f0bf466e4005812e001407880cf1a92088c7b440f182963dec0a5824f1ad500167b880971aba08bc11f8f591f06043c002815502b6396c711867f009a03c407987fe857b093c1198cdc85773dcc1118d4a83270dbc0c942b7866e1c3419a42b38216397a154c14b05950a2e7b6822f1aad0a1e0a5825d84ba3dcc7a682711a95097612e822d049e34fa13dc537019b0d44066425d9abe08bc7ad425b9c9a089c72b425580fe1c44111852e848325444c9899f13320e5c1b2417182e200343ff421f82de05ac0cf807506c60ec426b81328353096c02241a7835213420b3c031034d02ee5e58d990176006a021c04300de059a062c0c50196028c0ed4215927e252c4a283971fd1006e1a2801a83eb408400d40198032006a0f7c2bb003507b62de801a82f705ec00d41dda046006a0edd06b00350746913801a838b10fc00d41b7838a006a0d8c1dd00350086010801a835f165400d41a3862a006a0d0c57f00350676282801a8337100c00d4137826e006a0c7c2550035062e8e0801a830f4f3c00d4181a7aa006a0bed155003505ae7f7801a82d33b5400d4165a1ca006a0abd029003504b62ad801a824b15bc00d41238ada006a08ec4b7003504562bd801a822315d400d410f8ae6006a085c54f003503b600d85e90a9e0a1428b8088819f08cc1278d528023006c00880f10a1205ea066c0cd019e000400d8579089212dc004811916922ebc0ad8bfa819f006c0668579000214242248447096e0024067828b0d8203b411d8b4481db03bc358800502b605545d582b3178d033e004852906b22fec5a4806b02c2056c0cf929f18ba2ebc82882b927ea0bc466240cd8036148c0c381890002045400d857906b21b545fd80010892111c5a4815502c22f2462e801123c24fd47709179198902f68ff801a8173429c79f40af8d62165c72240ada3d6006a053c8fd10da2ce2052cbc517e1027606680ee80e301d481d404b85b209ea022c0a500e2012c4a1804512b60dbc05792930f1e1cfc4e992b1001101c619389708097006c00480af008a256c19480b913b2012c3c6929306da029a025c0ad134e002419480b913b21b54022895b015e4af44da8283225603bc1c3816d1f5a3ea49869309242e48f409080cf0d4e18f41438071009615940b1821f013a05940f1818f2292076a038c04512b602bc7d68071261102e6057804512b60e5c7f289d2815f01140b440ad93a600c400489c1008a04944ad4045808a029601889c0808b002402289a7014a0ebc1d889b5015e265a052c0a513b202b4077801b07ee177c4a140a5815a03bc02289a70036157400480a5136a0ebc08e40ad808a269c93b89b5015a27640528008815b49dc4da8045134e) (ReplayFast.packedGroup 6 0x9601284290085009602180cd014603142c083fd07fe009412681570a4e047409e4025a34a04742e381db0bb6011c14a845503b2075c01282a3047a03ec17480cf06690316021811d019a028c06280890b7e171c0da902f0496026c91982b5017a4e8a062c10b0189033608e810b0bc210ac2dc8089018b114c7d1824d03b9028e0188043023a10dc21481b51f7e03bc05185c7040231e42c08599205e09d417f80ff077e03140f3823b1e3503163588d308147010c08e8429013607bc293824d0279017e08e805f0b8d026e12282430b8d017e02380c4808700c402140558112086c0eb404380aa026c02191191dae017c5f1913905fe03fc17b814b059d017e89c8055066a44645f180a3000a233c13e4055813644645f1913900be025c2048335056e028c1d780e3041a447410e8081000a144424e80551ab1017e04d850d025a446408580970812017c88c814b0115028e1d682b6813719bc9dd812d00f7042c0a84043a2c2010a02fc3c70229015632d808a8087010c88c805500be10e4165405f99660156713802ba232010c000810b1a1200ac1e3801f17c6049419a80550f56087c101847702fa069a015c10b00550156021850d1c4e10e4099403789fe0522015c1d10a1900160a582310cde017c01b807f04ba00ac016816f02f214341f6809b24ee17340cf802b076205ac97f805f046205e4004802d000a08ec28383ef0a5a015202fc10f019a00ac01682312272087a02ac2310a1a043c0668055006e01fc015802d02de05e4004827b09f604cc0b581a525fe05540ad9391020e041202ac00f005500de11880970ce200c40158179001208c4286927703220cd4699402b806200ac03d81a7006e04bc11880550cde069202ac2310a1a052c0668bf9030100ae03d81a70056015401b812f02f208c433781a500be00349d6407b805608c4286807b029600dc097866f04b901ee0b6810f024603340bc8231206e06042c5805f031a05c2015c0550056005c005863b022e00540878179070e09dc7eb4055806e04bc0158179001208c40a58123021e01ec0d380a301e6054c1c0827b00aa005470182cd22322f8c03a810880ab048c0518231021e04bc0bc800901e60e0413d8153005640ec02a911917c60b94084cfc1066903ce1188108814708c428684c91c7600ac118812f0a1a13d40a680f302f200240a98335066e058c0518024829b132c28640a3814614c4296810f019a00ac11882a7084e0152051c07b005605e413b80ca80f7043c09180cd01e604bc0bc800902da01ec0c281b7002a0074051853709d213dc0a340f3846203cc084d13900ab00dc0978179001208c43378055034a0cdc035c01300d503ce079934b006e04bc0158179001208c40a983350cde19747e08337223206dc0d381a481e74d2c006812f005608c4286810f024605e400484f50a02054c1c0827b08ae380c2c9858b0c1a1afc1d682ef04e500de01b8179046206ba01bc23102f20fbc09780370462069c0bc857d0012002c026814b021e1fec1f683690b0240dc084809b01e6341a084c35d069e2fbc16390a6806f05e41188c0c805705e400484ab008a00ac0848031035600dc4c9410992a205e4004803112ae4764419883b1f661c6c1948731129e02b40dd402b805604240188956821300ac4a881790012476441d871b18aa2532015c179008a00c40f681c1001204240e38179008a05dc14d8231095602ac1b481a1005605344cc410982f2011401881ed00124c247d680990f1a04220e0c1cb015a4c247d6878d02f200241db81c0839702b401881790012071e06b824082ef071c0bb81ca83db12ac0a6899282ef05e4004823103da025c4b3808102ed07b60bc8045095605320e5c9330062255c1b7817912a2071c15f8008838f05e4018806a8347126c6d1419384de049a0c5c49d1b9105fe24c84a31b9505a60da8fbe82cf1c842348493269e257208cd1730231050e29081428153011404c86170152252c4b189c90a9611ea09ec10b091e199c08a40eb81d604f412782331aa104f66a382231ecd035649a894d01aa25aa07cc13d01f10216042832c82bb1b042f286bd0d0a0be20a8c66d0229053e0e581f4827b04f411f82231d39050e4498d0c8277071c0bf830681f33a6c07c8ea6826f34fc1118f5a80f701ec0648168820f041c117824f1c1d041e66f822d19b104167278ceb04e23922079c151049e12ca032ce5704a2397202ac1a500aa056c0ae8064803704dc0ce801a80930124026816881e3096c72840cf8756052202ac15322720d040d2816119be33641168cda804f03cc0138f1f04463c82013c24f047e3ca200fc1ed004e143409681430276041402a829b000206bc00f816880ab01540f683a90a1a13fc01381430276041406781411c4e03c408381f106e5041e846814e81e313fc0a1813b020a033c0a08e27053208740f881a719fd01560f683a90a1a13fc01381430276041406781411c4e0484078808112320e9402a8299122e07c40d38925064e064a02ac92b0796062c4988055124904166be867f221201340f1830d02cd03c607e891b12e604140838935036e25a2067c0cf01e2385411f8e1a81bf037c9a583ee803f012423b917f04a6161400f40dfa696430c06f8167a416006a078c0cf057a088c709402783da0ea428684ff01ea))) (q (q (ReplayFast.packedGroup 6 0x13e13e8065000a19b402d81b5012e04ec07c8e2700aa00ac027405b8cce196c03280e3000a1434077801900b602dc6d98db91b6e0c5c21b84291992079c6d74065815a09f2031c0d71325017619a80ff0d82017202dd12b16fa29c202cc95d12c600ec4ab405780d6021202ac005003e00c40048d7d0b9613a2027c94d12f225b42368972809b060c8c183370ba9012e360805502aa391201cc0ff030e015467b402f805e3c7c0bf8f2c805f097c0c58f228053025c0028002804b00e410b82108007000c2f980f5004a00bc6aa82511a7e17cc07a850d09fa35ac81b912d005100be13882231eaa2f8c7c786c916223e32012c0030be603d400085eb005e09c41118f5519263e3c012868e805f17cc07a85eb000235545a38d6b04a234fc01280298d9235a2012c5810b1a49d434e850d07da03640fa84750265000e0018d551abe0094001802903523552014c0031abe3554014810b009d00a68af82d8804b17742f082ac8007000401c802919263e1400191331c3e08840748f6b005e3e3c012858d0bc601bc87a8f0a804b03a404e812d01b60094283402f8b6e4132001c0391eaa012c01785e122322f8c7858f8f0006002402680070b0a17f2026c0570105000e0258be31f1e446478590431eaa00bc01c808102b21c4403182f50c761d7c7ce828f2096159c00140298052013402585e104ae0b246eb849d0cae3d82026c04d181a16dc2fe891b0b1a01ba027c3310229013601c9133042e0822014c257026e00a40048d7d04a900a612b813701ea00e401483631d96378c24e82dc8053329407a8001025a13f427984851c4e3e6416f8d971de644640148f0f0b5a08ac17340398072001472b403980723934026804f0b6e0164728823f212633c202cc04f009a00e40748e4c809f013401c8e4d1cba088c1198cf11ca244540f28e650d92399a026c039009a393201cc04f00720f6c255825701e2203c678404f807210d472884990cae398a01cc0391cba083c6b9403d80d2013a01cc4ab00ca0f6c02c803900b6431c0cd93168073016472e85a7095601941ed845905221f2480e827f007237c4255803d00b736a424d84371ca100f601e8069013e4c5c0c780e080b312ac0328e5d19e20164017845921021f2c148405999e200bc12b83db0956011422f8e61036a016c72e80910b4e3efc71f85cf040a0164043405b886a193472884991cc501362218e390032110472e84291ca210ec72b8cf1042e05840268e470136042c1f3849b022a36a401680b106ae427c02d40b1992e0b8c71e82b51885026e6cc82e31c7901de27f821e80db0264492891f223a037202ac4ed08fa0baa021c005022900d6190853e804b455c28f40078086009403680070037024408e8286800f0014018801b00da010c0128007006a34240518439008e050c2888335066e0e1c24d820d01c6098c2b24035806a01bc00d81b501de009402a80ab0cce006403b80e304fa02dc3a281a725d101de0da919d01de01b4021802504c2183c10c81eb01fe0cd402ec149015d015601a800700da01da01ac007003601bc1f3806d0086042c0df828501da207c00b865b04fa02cc0618247210a1a740d3831321d9001e00d806f07ce2f2c8a88633070a02ec02a92c1000e31e40764007836a01548ce80ad0c6600d40778025021631e411b8277209e00643a28535016e069c00384bf25ce36c202ac035008601b4012870b036a026c02a823700ba17c43a286c1034e436c741409b8c66042c32d8c7901a501de021867301360cd4063401b821600b408a806f07ce010c03680250e1606d432d866700361b0419a80771a1217c402a407780ee490491a816a80df389c286806d00860094018806f004e022404d86730156012204dc0310c6607240cc40898286144411f849904663562013c0ff066a009a024c0f924ee069c3a2804904fa444c0f480eb039a429a037c06d0086009432d80f480db01b4286812d000a01ea036c0050882022202ec043021605bc0b685350162069c3088b1d0922090c08640438086025c991805d047206d40bd816a8087025c02e806f021600c413e86330086196c36e8114808701bc02e8097008608e4018827d0e8a069c31980250262026c2e380c100da1fd205bc6b10656059a021c06f008602262fc85fb0111017604b81b500ba049c0378195012e1fb41f4805d005a04f202ed2fd0062025c226932309620314037802501de02dc01e87f50eba017432d8265243603fc36080f302fe096202ec0ef01a219cc136815d05fe03fc079805d0346390202ec4eb00ba126c6e840f38d623c92068c1990ca617c4132921b0d8102de04b844300de07740e2806f012e110c05b406180c2181414f40c5806209dc19b8305012e034407940c19b5a36ac24d88c0814f00d48a88fcd179501be08e80968087111404b4025808610d40218429008600c403780250b8e18cc317937d086e03ea037c06f014e031402180c1004a06d47df8d09066e034407dc39d01e706d407780cf813203349a89220819b270c4e486910d620402062c0c500df01bc3fa40c58086030401281b51f7e34241e381b51f7e022a044c10b0111030621a80428113022430f8fa2814f010c21a8043086e009402181b51f7e342406180c10062011c0ce83348147029c0f088f903fa30c2023c1a70f55) (ReplayFast.packedGroup 6 0x43c400983b102de17ec2fc81f9000209dc13180cb00520cd419b8119117e01440d8400d824e004a005c09700020014286812d001600340d3808501f201ec606400d801614340968097002600141d8819f24ee007c19a80ff023e303408580550229002e286812d002613fc2bb850d09fe2f8c88c8003012e00040098005034e002c81b82e52086160409d83ed1796037c0158fc101a9002e00081a70a1a13fc5f191190006025c00a800b00ea013c17f85c901a9000e13b80128003004c0008277000500061c3838f000200340d480970012001419b83210d42349c79780810365000e000829b273e003404b8001001e004c002850d00e605f4861801122320b948218be309fe09947e08003066a0bda008c00d000201cc0d480970012003c0028057006500360068011066e0e1c009827700020a6c9cf400d80220cd419b8283070e004c13b800d0002003c14d81b5205e40c430c803f0d3d0046006800f002206d400bc013075a3efc00b869b00f2099417040179f7e004c1d684e121b217ac0dc4011801a0004004800f01fe06d45948037015e03ba006c1b50036009c00b801101de003c009800504ee00f40068337064200bc32b829d04d200742cc815d03aa16bc0478172803b0a24270400d802609dc00d80270002003c14d8005070e4a64006801d028e00fe86b8144803b0a0c1c3816d00260014270826900b640f2006c38702da166400681e303e60b54064902b032d0036006801d03a500f60da801b004e005c000800f02da004c002934b213e4bf413182670d36430c270804d0b3200f419b82a522e60ac415c803f00ce024201ed2a10235009e0b68013000a0d241aa8359075a170c07f826b04da00ba00bc01304ee0004989829b002e002c3ff4011815606d4000800f0536004c01380110b5e204413b861c804f0004009829b02ea003c0b68005066e01ac1c381b70226170c0c4827717ba2f84866849b16d90046009801b075a000414d817502da0044190838722b64a84a108564802303bc007801304ee0042010c0ef1c5a04a402c401b81de0004004800f00b9004604c8059002218144924011813223cc066400792362534479896c8007004c18290d901fd00060008527000a04b4286836100060494077801304ee07bc0108063000e1d740498060800f003c0108001025a04940318527000a14341b080030032004c13b81ef0076004c04580c703d20122001c0050cc644d428e4001800605b40098005007a010c336865b004e001c1f28011036a13fc27e84f300023f04242833501fe0bda008c00f01de143400c805d000e0f9400180430cb6004c01382650cda008413b83ad04e60d3405e801105c20be2008c50d066e0ad407d8062800f000c021865b0026009c132803d017e008413b8069075a09cc1a680bd00a603bc286801b2312004400380ce8037010c001803d017e009c32d801304ca01a4029866d004209dc002801b1796018c10685110936050a029c0131f8a06d4029809700fa4364024c1cd066d009e021866d007a02fc01080050eba01942869119004e012400d40658086196c333801304c2183c01e80bf0eba19b40018021053605b400281b51f7e039c23b83e700ca01a42c481eb0432070c1464069800a0cd407f802e80870a6c0214065853605b49b184770d01013e2868013066a0cdc029839502c500f6001802105363b7c19b83210d42001405c90a70cb63cf4797849d1b9d001e0098305243603fa001c0030026099c0078a4d0536001400381510a1a003c97e909f269600840098277053605b4002801f00021ffc861803d00ea44b45e58485004e03ac04484f502c606ca003c0030026099c135800f25fa427c526934b00420a6c0b68005036a013c077869b000e02441f380190ffe11dc03290250d8248c429b835f06a2029405190d9017a084c16d830501fa1d92032c005056e0bfc358810301fe03cc24c8f30800f001414d81510007000c0078a4d000a04b428e81250b3e1432001c01304ce09ac007934b0cce198c05a8003025a003c84f934b0536001428687ff090e4c5a001c00f25fa001400381b5003e000a003c0050c56187c00792fd00420a6c0b6850d0d36013c048847500c6001c684858d03860ada031c13f01dd016e04a8c94809f01c403a84292186123201dc05d01dd00a60048005008a073c31840138062004c007804f005206d402d80ef024204ac03185df128a0a8401d80ad1295018e016856880b700a40da80ef0026013c007804b132619644e1403981de003c05580390242012c49f89c909b6270a025c5df03be251201cc00f005a067c1d7833501fe19d402580388053004c007802d000a025c00080290156016c2868111033e49dc03b835306920cd407f811f037a14fa02dc01300ab02ac04b800f000a143427f801f24ee04e419a80ff023e14fc85a8e27058100a604b8005005214340a08134809f004c00789251236245c48f836f055d004e018804f034e0154055802124aa2c34009834680ab015402d894d12ae254432291d901ca20ec19e828080b7015402d89c900c625b44c989c3065647641f08691106a03bc38a81b5052d018e13c82ab1441016e0d5827900d9015688e80550356018a02ac72112ba25341498956809f038c032804f1b7a447439081c712ba1514348937112ad)) (q (ReplayFast.packedGroup 4 0x4c00280ef002a007400b80910032007c0f481eb0046456c2cc9025004a29d44628006804b0e0446282c480470074009801f03d20014004800d0022000c00b8091075a03bc00081a7028e029c003d0ed000d007e0088003003a00541418013075a02ac00090d905f616bc83e8599204a4da200ec0010022069c01d85a2802b000c00080ab0069002600180010022069c00292fd0036002400b865b001d0026008801b01de00040d380228007004c13b800b0002004400181b501de069c0068013000a001c09280090cce196c00a80471796017a00ac2671f7e003a004c0010016001497d84430279000e0018009060a000400881a70156011404c80a901ee08540468310802302ac0058001002600b42bb80190242073c001809900220cd493b801501dd00460088001001600640e7800301960114002801d0cce02842ec81b50071007600080ab001600b400c81cf0a7e00440098003019601142bb80050b0a007433380a0803b2f2c33f93630589006e0da800a802b012c06640118006002c0da80190002004497d80388023002c0da802d0032001409e84430071003600584350002001400681a70022195c0074011801600348788001003206d49a5909f0d36045c3368024801f0f6418b84f0801b19b40068005005a0454085800b0882) (q (ReplayFast.packedGroup 3 0xe24324815f0b86098c0b2802d034e003c2f58040800f001c6f5800b000e0cac00c40078012001c03f8013001600340018277000a031c1678bcb02d20242004c001123625b449a866112e5001e0038001123625b449a833f12e5001e0018d33002600340018007000a00240c986728013004c0068277000a08d4329800903f606b424c83e51da63c840ff8ef68013004c0028267005e006c7df40078006002c00081a700320c7c000800b000600640da81a7000e16bc83e8249264612c2003c0010016000c00c81b5034e004c01d83ad22b64a842f6814f039e0082001c00b036a002400180010022069c055800d0016) (ReplayFast.packedGroup 1 0x31001606d40778013000e09dc0008305019d0006009800b000e0cdc0018001000a1b5406c81b5029e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30156 : (runProg 6 (evenMask 217) (s30156,get4 s30156 0) p30156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h39 h60 h63 h64 h72 h76 h80 h84 h88 h103 h106 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s30156 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z997,(R Z4925 u76 76),Z997,Z997⟩,⟨Z1811,Z6358,Z1811,Z1811⟩,⟨(R u49 Z2694 49),Z7204,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z161,(R (R Z4028 u8 8) u72 72),Z161,Z161⟩,⟨Z1278,(R Z5215 u106 106),Z1278,Z1278⟩,⟨Z1966,Z6596,Z1966,Z1966⟩,⟨(R u113 Z2927 113),(R Z7436 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z466,(R Z4596 u106 106),Z466,Z466⟩,⟨Z1411,(R Z5732 u106 106),Z1411,Z1411⟩,⟨(R u108 Z2225 108),(R Z6788 u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3306,Z7586,Z3306,Z3306⟩⟩,⟨⟨Z714,(R (R Z4802 u8 8) u72 72),Z714,Z714⟩,⟨(R u93 Z1529 93),Z6150,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2506 113),Z6960,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,Z7805,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1091,(R Z4968 u76 76),Z1091,Z1091⟩,⟨Z1837,(R Z6400 u64 64),Z1837,Z1837⟩,⟨(R u120 Z2764 120),Z7278,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4095 u76 76) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1333,(R Z5329 u84 84),Z1333,Z1333⟩,⟨(R u39 Z1993 39),Z6664,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7457 u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z512,(R (R (R Z4738 u8 8) u72 72) u76 76),Z512,Z512⟩,⟨(R u60 Z1428 60),Z5974,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2315 109),(R Z6817 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,Z7699,Z3352,Z3352⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4826 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1567 29),Z6212,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,(R Z7053 u80 80),Z2522,Z2522⟩,⟨Z3637,(R Z7852 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z3976 u8 8) u72 72) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1132 88),(R (R Z5014 u76 76) u106 106),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u108 Z1858 108),Z6496,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u63 Z2802 63),Z7345,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z292,Z4212,Z292,Z292⟩,⟨Z1355,(R Z5380 u84 84),Z1355,Z1355⟩,⟨Z2083,(R Z6706 u64 64),Z2083,Z2083⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7486 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z557,(R (R Z4758 u8 8) u72 72),Z557,Z557⟩,⟨(R u29 Z1474 29),Z6016,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),Z6848,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3454,(R Z7732 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4850 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1637 88),Z6278,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2556 113),Z7087,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4002 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1175 88),Z5117,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1937,Z6540,Z1937,Z1937⟩,⟨(R u120 Z2878 120),(R Z7391 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4364,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1388,Z5521,Z1388,Z1388⟩,⟨(R Z2160 u44 44),Z6759,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7531,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z582,(R (R Z4779 u8 8) u72 72),Z582,Z582⟩,⟨(R u93 Z1496 93),Z6084,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,Z6875,Z2435,Z2435⟩,⟨Z3503,(R Z7765 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z958,(R (R Z4889 u8 8) u72 72),Z958,Z958⟩,⟨Z1730,(R Z6320 u80 80),Z1730,Z1730⟩,⟨(R u113 Z2604 113),Z7159,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R (R Z4930 u76 76) u106 106),Z1004,Z1004⟩,⟨Z1815,Z6369,Z1815,Z1815⟩,⟨(R u113 Z2719 113),Z7240,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z165,(R (R Z4032 u8 8) u72 72),Z165,Z165⟩,⟨(R u93 Z1292 93),Z5233,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1970,Z6610,Z1970,Z1970⟩,⟨Z2946,(R Z7442 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z476,(R Z4652 u106 106),Z476,Z476⟩,⟨Z1415,(R Z5800 u106 106),Z1415,Z1415⟩,⟨(R u108 Z2273 108),Z6793,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3318,Z7607,Z3318,Z3318⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4807 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1533 93),Z6160,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),Z6984,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3591,(R Z7811 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1113,(R Z4980 u76 76),Z1113,Z1113⟩,⟨(R u108 Z1846 108),Z6416,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 Z2771 120),(R Z7286 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z244,(R Z4115 u76 76),Z244,Z244⟩,⟨Z1341,(R Z5342 u84 84),Z1341,Z1341⟩,⟨(R (R u39 Z2003 39) u47 47),Z6674,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7463 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z519,(R (R (R Z4742 u8 8) u72 72) u76 76),Z519,Z519⟩,⟨(R u60 Z1432 60),Z5986,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2320 109),Z6833,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3359,Z7706,Z3359,Z3359⟩⟩,⟨⟨Z781,(R (R (R Z4831 u8 8) u72 72) u106 106),Z781,Z781⟩,⟨(R u93 Z1581 93),Z6224,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),(R Z7067 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3982 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1137 88),(R Z5027 u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z1862 108),Z6504,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 Z2820 120),Z7353,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4247,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1359,Z5420,Z1359,Z1359⟩,⟨(R u109 Z2121 109),(R Z6733 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3054 60),Z7492,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4763 u8 8) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1484 93),(R Z6028 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),Z6854,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3460,Z7738,Z3460,Z3460⟩⟩,⟨⟨Z894,(R (R Z4857 u8 8) u72 72),Z894,Z894⟩,⟨(R Z1655 u80 80),(R Z6292 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2576 49),Z7119,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4008 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1181 88),Z5146,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1946,Z6556,Z1946,Z1946⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z7398 u80 80),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z406,(R Z4444 u106 106),Z406,Z406⟩,⟨Z1392,Z5557,Z1392,Z1392⟩,⟨Z2205,Z6768,Z2205,Z2205⟩,⟨Z3205,Z7542,Z3205,Z3205⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4786 u8 8) u72 72) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z6106,Z1500,Z1500⟩,⟨(R (R Z2459 u47 47) u64 64),(R Z6882 u64 64),(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,⟨Z3527,Z7774,Z3527,Z3527⟩⟩,⟨⟨Z979,(R (R Z4905 u76 76) u84 84),Z979,Z979⟩,⟨Z1751,(R Z6332 u80 80),Z1751,Z1751⟩,⟨(R u113 Z2614 113),(R Z7173 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,(R (R Z4941 u76 76) u84 84),Z1042,Z1042⟩,⟨Z1821,Z6380,Z1821,Z1821⟩,⟨Z2734,(R Z7256 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4051 u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1316,Z5259,Z1316,Z1316⟩,⟨Z1974,Z6624,Z1974,Z1974⟩,⟨(R u60 Z2958 60),(R Z7447 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z491,Z4687,Z491,Z491⟩,⟨(R u60 Z1420 60),Z5958,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u124 124),Z6800,(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u124 124)⟩,⟨Z3325,Z7625,Z3325,Z3325⟩⟩,⟨⟨(R Z746 u47 47),(R (R Z4814 u8 8) u72 72),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨Z1553,(R Z6174 u80 80),Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z7010,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3616,Z7835,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1118 u24 24),(R Z4991 u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1850,Z6428,Z1850,Z1850⟩,⟨(R u120 Z2775 120),(R Z7301 u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z269 u8 8),Z4132,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1345,(R Z5353 u84 84),Z1345,Z1345⟩,⟨(R u39 Z2035 39),Z6682,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7467 u64 64) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z533,(R (R (R Z4749 u8 8) u72 72) u76 76),Z533,Z533⟩,⟨(R (R Z1462 u76 76) u124 124),Z5996,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2324 109),Z6837,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,Z7710,Z3417,Z3417⟩⟩,⟨⟨Z789,(R (R Z4838 u8 8) u72 72),Z789,Z789⟩,⟨(R u93 Z1593 93),(R Z6234 u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),(R Z7073 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3652⟩⟩,⟨⟨⟨Z87,(R (R Z3990 u8 8) u72 72),Z87,Z87⟩,⟨Z1148,Z5062,Z1148,Z1148⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6516,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2869 120),(R Z7369 u64 64),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4275 u84 84),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1370,Z5445,Z1370,Z1370⟩,⟨Z2145,Z6744,Z2145,Z2145⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7500 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z567,(R (R Z4770 u8 8) u72 72),Z567,Z567⟩,⟨(R u93 Z1488 93),(R Z6044 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2358 109),Z6860,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3465,Z7743,Z3465,Z3465⟩⟩,⟨⟨Z926,(R (R Z4866 u8 8) u72 72),Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6300 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),Z7126,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4015 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1186,(R Z5197 u84 84),Z1186,Z1186⟩,⟨Z1953,(R Z6568 u64 64),Z1953,Z1953⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z7409 u80 80),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4527 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,Z5615,Z1396,Z1396⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6778 u64 64),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3209,Z7552,Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4790 u8 8) u72 72) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1504 29),Z6118,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2469,(R Z6916 u64 64),Z2469,Z2469⟩,⟨Z3533,Z7785,Z3533,Z3533⟩⟩,⟨⟨(R Z983 u84 84),(R Z4910 u76 76),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1761,(R Z6340 u80 80),Z1761,Z1761⟩,⟨Z2626,(R Z7187 u64 64),Z2626,Z2626⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),(R Z4952 u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,Z6388,Z1828,Z1828⟩,⟨(R Z2755 u56 56),Z7263,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4074 u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1327,Z5275,Z1327,Z1327⟩,⟨(R u39 Z1983 39),Z6656,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2979,(R (R Z7452 u64 64) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4734 u8 8) u72 72) u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1424,Z5966,Z1424,Z1424⟩,⟨(R u45 Z2306 45),Z6809,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3337,Z7692,Z3337,Z3337⟩⟩,⟨⟨Z767,(R (R (R Z4819 u8 8) u72 72) u106 106),Z767,Z767⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6198,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2518 113),Z7029,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3620,(R Z7842 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1124 88),(R Z5000 u76 76),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1854,Z6440,Z1854,Z1854⟩,⟨Z2780,(R (R Z7306 u64 64) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z282,(R Z4164 u106 106),Z282,Z282⟩,⟨Z1349,(R Z5371 u84 84),Z1349,Z1349⟩,⟨(R u120 Z2068 120),Z6696,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u63 Z3018 63),(R Z7481 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z551,(R (R Z4754 u8 8) u72 72),Z551,Z551⟩,⟨(R u29 Z1468 29),Z6008,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z6842,Z2329,Z2329⟩,⟨Z3434,(R Z7722 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4843 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1629 u64 64),Z6258,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2552 113),(R Z7078 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3994 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R (R Z5081 u84 84) u106 106),Z1167,Z1167⟩,⟨Z1924,Z6524,Z1924,Z1924⟩,⟨(R u120 Z2874 120),Z7383,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z340,(R (R Z4288 u84 84) u106 106),Z340,Z340⟩,⟨Z1382,Z5471,Z1382,Z1382⟩,⟨Z2156,Z6754,Z2156,Z2156⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7518,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z573,(R (R Z4774 u8 8) u72 72),Z573,Z573⟩,⟨(R u93 Z1492 93),Z6068,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2365 109),Z6870,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3491,Z7757,Z3491,Z3491⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4874 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6312 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),Z7137,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4024 u8 8) u72 72) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z5206 u84 84),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1960,Z6582,Z1960,Z1960⟩,⟨(R u49 Z2901 49),(R Z7417 u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4556,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,Z5657,Z1407,Z1407⟩,⟨(R u108 Z2220 108),(R Z6783 u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7580,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z693,(R (R (R Z4797 u8 8) u72 72) u84 84),Z693,Z693⟩,⟨(R u29 Z1508 29),Z6136,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u108 Z2478 108),(R (R Z6945 u64 64) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3542,(R Z7793 u64 64),Z3542,Z3542⟩⟩,⟨⟨Z988,(R Z4919 u76 76),Z988,Z988⟩,⟨(R u39 Z1770 39),(R (R Z6346 u64 64) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u120 Z2660 120),(R Z7197 u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z998,(R Z4926 u76 76),Z998,Z998⟩,⟨(R Z1812 u103 103),Z6360,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2708 113),Z7207,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z162 u8 8),(R (R Z4029 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u93 Z1281 93),Z5220,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1967,(R Z6600 u64 64),Z1967,Z1967⟩,⟨(R u113 Z2933 113),(R Z7438 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z471,Z4599,Z471,Z471⟩,⟨Z1412,(R Z5736 u106 106),Z1412,Z1412⟩,⟨Z2231,(R Z6789 u80 80),Z2231,Z2231⟩,⟨(R u120 Z3310 120),(R Z7587 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4803 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1530 93),Z6152,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),Z6963,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,Z7806,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R Z4970 u76 76),Z1095,Z1095⟩,⟨(R Z1842 u44 44),Z6406,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2768,Z7281,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4096 u76 76) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1335,(R Z5330 u84 84),Z1335,Z1335⟩,⟨(R u39 Z1996 39),Z6668,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7459 u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z513,(R (R (R Z4739 u8 8) u72 72) u76 76),Z513,Z513⟩,⟨(R u60 Z1429 60),Z5976,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2316 109),Z6829,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3353,Z7701,Z3353,Z3353⟩⟩,⟨⟨Z776,(R (R Z4827 u8 8) u72 72),Z776,Z776⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6214,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2523 49),Z7057,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3978 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1133 88),(R Z5015 u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u108 Z1859 108),Z6498,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u63 (R u39 Z2804 39) 63),Z7349,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z293,(R Z4227 u106 106),Z293,Z293⟩,⟨Z1356,(R (R Z5383 u84 84) u106 106),Z1356,Z1356⟩,⟨(R u45 Z2084 45),(R Z6708 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3049 u124 124),(R (R Z7487 u64 64) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z558,(R (R Z4759 u8 8) u72 72),Z558,Z558⟩,⟨(R u29 Z1475 29),Z6020,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2334 45),Z6850,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3455,Z7733,Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4852 u8 8) u72 72) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 Z1641 88),Z6280,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2557 113),Z7089,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4003 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1177 88),Z5127,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1940,Z6548,Z1940,Z1940⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z7394 u64 64),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4377,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1389,Z5533,Z1389,Z1389⟩,⟨(R Z2162 u44 44),Z6761,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3183 u61 61),Z7533,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4782 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1497 93),Z6092,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6876,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3505,Z7770,Z3505,Z3505⟩⟩,⟨⟨Z959,(R (R Z4892 u8 8) u72 72),Z959,Z959⟩,⟨Z1735,(R Z6326 u80 80),Z1735,Z1735⟩,⟨(R u113 Z2605 113),(R Z7162 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R Z4935 u76 76),Z1005,Z1005⟩,⟨(R Z1817 u103 103),Z6370,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2720 113),Z7242,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z166 u8 8),(R (R Z4042 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u93 Z1293 93),Z5247,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1971,Z6612,Z1971,Z1971⟩,⟨(R u60 Z2947 60),(R (R Z7443 u64 64) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z478,(R Z4656 u106 106),Z478,Z478⟩,⟨Z1416,Z5874,Z1416,Z1416⟩,⟨(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u124 124),Z6795,(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u124 124),(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u124 124)⟩,⟨Z3319,(R Z7611 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z722,(R (R Z4808 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1534 93),Z6164,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),Z6987,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,(R Z7814 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R Z4981 u76 76),Z1114,Z1114⟩,⟨Z1847,Z6418,Z1847,Z1847⟩,⟨(R u120 Z2772 120),(R Z7291 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z247,(R Z4116 u76 76),Z247,Z247⟩,⟨Z1342,(R Z5343 u84 84),Z1342,Z1342⟩,⟨Z2030,Z6676,Z2030,Z2030⟩,⟨(R u60 Z3002 60),(R Z7464 u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z522,(R (R (R (R Z4744 u8 8) u72 72) u76 76) u106 106),Z522,Z522⟩,⟨(R u60 Z1433 60),Z5988,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2321 109),Z6834,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3373,Z7707,Z3373,Z3373⟩⟩,⟨⟨Z783,(R (R Z4832 u8 8) u72 72),Z783,Z783⟩,⟨(R u93 Z1582 93),Z6228,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),(R Z7068 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3983 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1138,(R (R Z5040 u76 76) u106 106),Z1138,Z1138⟩,⟨Z1863,Z6510,Z1863,Z1863⟩,⟨(R (R Z2839 u103 103) u127 127),Z7357,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z297 u72 72),Z4248,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1360,Z5429,Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z6734,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3056 60),Z7493,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4766 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1485 93),Z6032,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),(R Z6855 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3462,Z7739,Z3462,Z3462⟩⟩,⟨⟨Z896,(R (R Z4859 u8 8) u72 72),Z896,Z896⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6294 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),Z7120,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4010 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1182 88),(R Z5150 u106 106),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1948,Z6560,Z1948,Z1948⟩,⟨(R u120 Z2883 120),(R Z7400 u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4487 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1393,(R Z5591 u106 106),Z1393,Z1393⟩,⟨Z2209,Z6770,Z2209,Z2209⟩,⟨Z3206,Z7543,Z3206,Z3206⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4787 u8 8) u72 72) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),(R Z6110 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),(R Z6883 u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,⟨Z3528,(R Z7775 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z980,(R Z4906 u76 76),Z980,Z980⟩,⟨Z1757,(R Z6334 u80 80),Z1757,Z1757⟩,⟨(R u113 Z2615 113),Z7177,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z4945 u76 76) u84 84) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,Z6382,Z1822,Z1822⟩,⟨Z2743,Z7257,Z2743,Z2743⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4052 u76 76),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1321,(R Z5261 u106 106),Z1321,Z1321⟩,⟨Z1975,(R Z6626 u64 64),Z1975,Z1975⟩,⟨(R u60 Z2959 60),(R Z7448 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z502,Z4688,Z502,Z502⟩,⟨Z1421,Z5960,Z1421,Z1421⟩,⟨(R u45 Z2298 45),Z6801,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3331,Z7688,Z3331,Z3331⟩⟩,⟨⟨(R Z747 u47 47),(R (R Z4815 u8 8) u72 72),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u29 Z1554 29),(R Z6176 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z7011,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3617,(R Z7836 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1119 u24 24),(R Z4993 u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1851,Z6430,Z1851,Z1851⟩,⟨(R u120 Z2776 120),(R Z7302 u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4152,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1346,(R Z5354 u84 84),Z1346,Z1346⟩,⟨Z2041,Z6684,Z2041,Z2041⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7474 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z534,(R (R Z4751 u8 8) u72 72),Z534,Z534⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5998,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2325 109),(R Z6838 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3422,(R Z7711 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z790,(R (R Z4839 u8 8) u72 72),Z790,Z790⟩,⟨Z1606,(R Z6236 u80 80),Z1606,Z1606⟩,⟨(R u49 Z2532 49),(R Z7074 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3653⟩⟩,⟨⟨⟨Z88,(R (R Z3991 u8 8) u72 72),Z88,Z88⟩,⟨Z1160,(R Z5066 u106 106),Z1160,Z1160⟩,⟨(R u109 Z1905 109),Z6517,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7372,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u39 Z316 39),(R Z4276 u84 84),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1376,(R Z5447 u106 106),Z1376,Z1376⟩,⟨Z2146,Z6748,Z2146,Z2146⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7513,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z568,(R (R Z4771 u8 8) u72 72),Z568,Z568⟩,⟨(R u93 Z1489 93),Z6050,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z6861,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3467,Z7745,Z3467,Z3467⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4869 u8 8) u72 72) u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6306 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),Z7132,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4016 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1200,(R Z5198 u84 84),Z1200,Z1200⟩,⟨Z1954,Z6572,Z1954,Z1954⟩,⟨(R u120 Z2887 120),(R (R Z7410 u64 64) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4532,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,Z5653,Z1400,Z1400⟩,⟨(R u108 Z2217 108),(R Z6779 u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3229 63),(R Z7556 u64 64),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R (R Z4792 u8 8) u72 72) u84 84) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),Z6120,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 Z2472 108),(R Z6931 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3534,(R Z7786 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R Z984 u84 84),(R Z4911 u76 76),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1762 u106 106),(R Z6341 u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2628,(R Z7191 u80 80),Z2628,Z2628⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),(R Z4954 u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,Z6392,Z1830,Z1830⟩,⟨(R Z2757 u56 56),Z7266,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z194,(R Z4075 u76 76),Z194,Z194⟩,⟨Z1328,(R Z5296 u106 106),Z1328,Z1328⟩,⟨(R u39 Z1984 39),Z6658,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2990,(R Z7453 u80 80),Z2990,Z2990⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R (R Z4735 u8 8) u72 72) u76 76) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1425,Z5968,Z1425,Z1425⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6810,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3339,Z7695,Z3339,Z3339⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4820 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1564 29),Z6200,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),(R Z7030 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3632,Z7844,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1125 88),(R Z5003 u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u108 Z1855 108),Z6444,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2785,Z7312,Z2785,Z2785⟩⟩,⟨⟨Z283,Z4168,Z283,Z283⟩,⟨Z1351,(R Z5373 u84 84),Z1351,Z1351⟩,⟨(R u120 Z2070 120),(R Z6698 u64 64),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3045,(R (R Z7482 u64 64) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z554,(R (R Z4755 u8 8) u72 72),Z554,Z554⟩,⟨(R u29 Z1469 29),Z6010,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),Z6843,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3437,Z7725,Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4844 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1630 u24 24) u64 64),Z6270,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2553 113),(R Z7080 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3995 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1169 u24 24),(R Z5095 u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1925,Z6528,Z1925,Z1925⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7386,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z343,(R Z4308 u84 84),Z343,Z343⟩,⟨Z1383,(R Z5474 u106 106),Z1383,Z1383⟩,⟨(R Z2157 u44 44),Z6755,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3158,Z7519,Z3158,Z3158⟩⟩,⟨⟨Z576,(R (R Z4775 u8 8) u72 72),Z576,Z576⟩,⟨(R u93 Z1493 93),Z6072,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z6871,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,(R Z7758 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z934,(R (R (R Z4883 u8 8) u72 72) u106 106),Z934,Z934⟩,⟨Z1712,(R Z6314 u80 80),Z1712,Z1712⟩,⟨(R u49 Z2591 49),Z7148,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4025 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5208,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1961,Z6584,Z1961,Z1961⟩,⟨(R u49 Z2902 49),(R Z7421 u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z455,(R Z4563 u106 106),Z455,Z455⟩,⟨Z1408,Z5661,Z1408,Z1408⟩,⟨(R u108 Z2222 108),(R Z6784 u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7582,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z694,(R (R Z4799 u8 8) u72 72),Z694,Z694⟩,⟨(R u29 Z1509 29),Z6140,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2485 u80 80),Z6948,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3543,(R Z7796 u64 64),Z3543,Z3543⟩⟩,⟨⟨Z991,(R Z4922 u76 76),Z991,Z991⟩,⟨Z1789,(R (R Z6348 u64 64) u80 80),Z1789,Z1789⟩,⟨(R u120 Z2666 120),(R Z7199 u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3794,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z999,(R Z4927 u76 76),Z999,Z999⟩,⟨(R Z1813 u103 103),Z6366,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2713 113),Z7238,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z4030 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1286 93),Z5224,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1968,Z6606,Z1968,Z1968⟩,⟨(R u113 Z2934 113),(R Z7440 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z472,Z4615,Z472,Z472⟩,⟨Z1413,Z5759,Z1413,Z1413⟩,⟨Z2235,(R Z6791 u80 80),Z2235,Z2235⟩,⟨(R (R Z3313 u124 124) u127 127),Z7599,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4804 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1531 93),Z6154,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R Z6970 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3575,(R Z7807 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1102,(R (R Z4972 u76 76) u106 106),Z1102,Z1102⟩,⟨(R Z1844 u44 44),Z6408,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2769,(R Z7282 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z232 65),(R Z4099 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1336,(R Z5340 u84 84),Z1336,Z1336⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6670 u64 64),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7460 u64 64) u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z517,(R (R (R Z4740 u8 8) u72 72) u76 76),Z517,Z517⟩,⟨Z1430,Z5978,Z1430,Z1430⟩,⟨(R u109 Z2317 109),Z6830,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3355,Z7703,Z3355,Z3355⟩⟩,⟨⟨Z778,(R (R Z4828 u8 8) u72 72),Z778,Z778⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6216,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2524 49),Z7060,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3979 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1134 88),(R Z5019 u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1860,Z6500,Z1860,Z1860⟩,⟨(R u63 (R u39 Z2807 39) 63),Z7351,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4228 u106 106),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1357,(R Z5388 u84 84),Z1357,Z1357⟩,⟨(R u45 Z2090 45),(R Z6712 u64 64),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7488 u64 64) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4761 u8 8) u72 72) u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1477 29),Z6024,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2335 45),Z6851,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3456,Z7735,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4853 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1643 88),Z6284,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2558 113),Z7101,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4006 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1179 88),Z5132,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1943,Z6550,Z1943,Z1943⟩,⟨(R u120 Z2880 120),(R Z7396 u64 64),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4431,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1390,(R Z5535 u106 106),Z1390,Z1390⟩,⟨Z2189,(R Z6763 u64 64),Z2189,Z2189⟩,⟨Z3195,Z7540,Z3195,Z3195⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4784 u8 8) u72 72) u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1498 93),(R Z6100 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2457 u44 44) u47 47),(R Z6877 u64 64),(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,⟨Z3506,Z7771,Z3506,Z3506⟩⟩,⟨⟨Z960,(R (R Z4896 u8 8) u72 72),Z960,Z960⟩,⟨Z1736,(R Z6328 u80 80),Z1736,Z1736⟩,⟨(R u113 Z2612 113),Z7165,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1009,(R (R Z4937 u76 76) u84 84),Z1009,Z1009⟩,⟨Z1818,Z6372,Z1818,Z1818⟩,⟨(R u113 Z2726 113),Z7245,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z4043 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u93 Z1299 93),(R Z5251 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1972,Z6616,Z1972,Z1972⟩,⟨(R u60 Z2949 60),(R Z7444 u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z480,(R Z4667 u106 106),Z480,Z480⟩,⟨(R u60 Z1417 60),Z5942,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u106 106) 108) u124 124),Z6797,(R (R u108 (R (R Z2292 u76 76) u106 106) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u106 106) 108) u124 124)⟩,⟨Z3320,Z7618,Z3320,Z3320⟩⟩,⟨⟨Z724,(R (R Z4811 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1535 93),(R Z6168 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),(R Z6991 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3614,(R Z7816 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1116 u24 24),(R (R Z4984 u76 76) u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1848,Z6420,Z1848,Z1848⟩,⟨(R u120 Z2773 120),(R Z7296 u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z256,Z4124,Z256,Z256⟩,⟨Z1343,(R (R Z5345 u84 84) u106 106),Z1343,Z1343⟩,⟨(R u39 Z2031 39),Z6678,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u60 Z3003 60),(R Z7465 u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z528,(R (R (R Z4745 u8 8) u72 72) u76 76),Z528,Z528⟩,⟨Z1440,Z5992,Z1440,Z1440⟩,⟨(R u109 Z2322 109),Z6835,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,Z7708,Z3375,Z3375⟩⟩,⟨⟨Z784,(R (R Z4833 u8 8) u72 72),Z784,Z784⟩,⟨(R u93 Z1590 93),(R Z6230 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),(R Z7069 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3984 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,(R Z5057 u84 84),Z1140,Z1140⟩,⟨(R u108 Z1864 108),Z6512,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u120 Z2867 120),(R Z7361 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4256 u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1368,Z5434,Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z6735,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3061 60),Z7495,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4768 u8 8) u72 72) u84 84),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1486 93),Z6036,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2339 45),Z6857,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3463,(R Z7740 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z906,(R (R (R Z4861 u8 8) u72 72) u106 106),Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6296 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),Z7124,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4012 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1183 88),(R Z5176 u106 106),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1949,Z6564,Z1949,Z1949⟩,⟨(R u120 (R u88 Z2884 88) 120),(R Z7403 u80 80),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4507,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,(R Z5601 u106 106),Z1394,Z1394⟩,⟨(R (R Z2210 u44 44) u47 47),Z6774,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3207,Z7544,Z3207,Z3207⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4788 u8 8) u72 72) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),(R Z6112 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 Z2466 108),Z6897,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3530,Z7782,Z3530,Z3530⟩⟩,⟨⟨Z981,(R Z4907 u76 76),Z981,Z981⟩,⟨(R Z1759 u106 106),(R Z6336 u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2616 113),Z7179,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1051 29),(R (R Z4946 u76 76) u84 84),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1824,Z6384,Z1824,Z1824⟩,⟨Z2752,Z7259,Z2752,Z2752⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4056 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1322,Z5266,Z1322,Z1322⟩,⟨Z1976,(R Z6628 u64 64),Z1976,Z1976⟩,⟨(R u60 Z2962 60),(R Z7450 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z506 u76 76),Z4704,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u60 Z1422 60),Z5962,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2299 45),(R Z6805 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3333,Z7689,Z3333,Z3333⟩⟩,⟨⟨(R Z748 u47 47),(R (R Z4816 u8 8) u72 72),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u29 Z1555 29),Z6180,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z7022,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3618,(R Z7839 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1121 u24 24),(R (R Z4995 u76 76) u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z1852 108),Z6432,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2777,(R Z7303 u80 80),Z2777,Z2777⟩⟩,⟨⟨(R Z273 u8 8),Z4156,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1347,(R Z5357 u84 84),Z1347,Z1347⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6688 u64 64),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u60 Z3009 60),(R Z7477 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z536,(R (R (R Z4752 u8 8) u72 72) u84 84),Z536,Z536⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z6000,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2326 109),Z6839,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3424,Z7718,Z3424,Z3424⟩⟩,⟨⟨Z793,(R (R Z4840 u8 8) u72 72),Z793,Z793⟩,⟨(R Z1627 u24 24),Z6242,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2550 113),(R Z7076 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3992 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1161,(R Z5075 u84 84),Z1161,Z1161⟩,⟨(R u109 Z1906 109),Z6518,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2871 120),Z7373,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u39 Z318 39),(R Z4280 u84 84),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1378,Z5462,Z1378,Z1378⟩,⟨Z2153,(R Z6749 u80 80),Z2153,Z2153⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7514,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z570,(R (R Z4772 u8 8) u72 72),Z570,Z570⟩,⟨(R u93 Z1490 93),Z6052,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),(R Z6862 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3488,(R Z7747 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4870 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6308 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),Z7133,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4022 u8 8) u72 72) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1229 88),(R Z5199 u84 84),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1956,Z6578,Z1956,Z1956⟩,⟨Z2893,(R Z7412 u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z441 65),Z4548,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1403,Z5654,Z1403,Z1403⟩,⟨(R u108 Z2218 108),(R Z6780 u80 80),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7559,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z671,(R (R (R Z4793 u8 8) u72 72) u84 84),Z671,Z671⟩,⟨(R u29 Z1506 29),Z6126,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u108 Z2473 108),(R Z6938 u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3538,Z7789,Z3538,Z3538⟩⟩,⟨⟨(R Z985 u84 84),(R Z4912 u76 76),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1763 u106 106),(R Z6342 u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u60 Z2648 60),(R Z7193 u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),(R Z4955 u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,Z6396,Z1831,Z1831⟩,⟨(R u120 Z2762 120),Z7267,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4080 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1329,(R Z5317 u84 84),Z1329,Z1329⟩,⟨(R u39 Z1987 39),Z6660,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7455 u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4736 u8 8) u72 72) u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 Z1426 60),(R Z5970 u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2313 109),Z6812,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3341,(R Z7696 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4821 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1565 29),Z6202,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2520 113),(R Z7035 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3633,Z7846,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z3973 u8 8) u72 72) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1127,(R (R Z5005 u76 76) u106 106),Z1127,Z1127⟩,⟨Z1856,(R Z6448 u64 64),Z1856,Z1856⟩,⟨Z2787,(R Z7319 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z290,Z4183,Z290,Z290⟩,⟨Z1353,(R (R Z5375 u84 84) u106 106),Z1353,Z1353⟩,⟨(R u120 Z2073 120),(R Z6700 u64 64),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7484 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z555,(R (R Z4756 u8 8) u72 72),Z555,Z555⟩,⟨(R u29 Z1470 29),Z6012,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z6845,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3451,Z7727,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4847 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1631 u24 24) u64 64),Z6272,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3998 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1170 u24 24),Z5100,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1931,(R Z6532 u64 64),Z1931,Z1931⟩,⟨(R u120 (R u88 Z2876 88) 120),(R Z7387 u64 64),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4332,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1384,(R Z5488 u106 106),Z1384,Z1384⟩,⟨(R Z2158 u44 44),Z6756,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7521 u64 64),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z577,(R (R (R Z4777 u8 8) u72 72) u106 106),Z577,Z577⟩,⟨(R u93 Z1494 93),Z6080,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),Z6872,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3498,Z7761,Z3498,Z3498⟩⟩,⟨⟨Z936,(R (R (R Z4884 u8 8) u72 72) u106 106),Z936,Z936⟩,⟨Z1723,(R Z6316 u80 80),Z1723,Z1723⟩,⟨(R u113 Z2602 113),Z7150,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3719⟩⟩,⟨⟨⟨Z139,(R (R Z4026 u8 8) u72 72),Z139,Z139⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z5210,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1962,Z6588,Z1962,Z1962⟩,⟨(R u49 Z2908 49),(R (R Z7422 u64 64) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z459,Z4584,Z459,Z459⟩,⟨Z1409,Z5666,Z1409,Z1409⟩,⟨(R u108 Z2223 108),(R Z6785 u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u120 Z3304 120),Z7583,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z695,(R (R Z4800 u8 8) u72 72),Z695,Z695⟩,⟨(R u29 Z1510 29),Z6146,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2498 49),Z6951,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3561,Z7803,Z3561,Z3561⟩⟩,⟨⟨Z992,(R Z4923 u76 76),Z992,Z992⟩,⟨Z1799,Z6350,Z1799,Z1799⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7200 u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3799,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1003,(R Z4928 u76 76),Z1003,Z1003⟩,⟨(R Z1814 u103 103),Z6368,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2714 113),Z7239,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z4031 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1287 93),Z5226,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1969,Z6608,Z1969,Z1969⟩,⟨Z2942,(R Z7441 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z475,(R Z4651 u106 106),Z475,Z475⟩,⟨Z1414,(R Z5772 u106 106),Z1414,Z1414⟩,⟨Z2241,(R (R Z6792 u64 64) u80 80),Z2241,Z2241⟩,⟨Z3317,Z7606,Z3317,Z3317⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4806 u8 8) u72 72) u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1532 93),Z6156,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),Z6982,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,Z7810,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨Z1105,(R Z4977 u76 76),Z1105,Z1105⟩,⟨Z1845,Z6414,Z1845,Z1845⟩,⟨Z2770,Z7285,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z233 65),(R Z4100 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1337,(R Z5341 u84 84),Z1337,Z1337⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6672 u64 64),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2999,(R Z7462 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z518,(R (R (R Z4741 u8 8) u72 72) u76 76),Z518,Z518⟩,⟨(R u60 Z1431 60),Z5980,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2319 109),Z6831,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3357,(R Z7704 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z780,(R (R Z4829 u8 8) u72 72),Z780,Z780⟩,⟨(R u93 Z1580 93),Z6220,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),Z7064,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3980 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1135 88),(R (R Z5022 u76 76) u106 106),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u108 Z1861 108),Z6502,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u120 Z2817 120),(R Z7352 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z295 u72 72),Z4232,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1358,(R (R Z5401 u84 84) u106 106),Z1358,Z1358⟩,⟨Z2107,Z6726,Z2107,Z2107⟩,⟨(R Z3051 u127 127),Z7490,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4762 u8 8) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6026 u64 64),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2336 45),Z6853,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3458,Z7736,Z3458,Z3458⟩⟩,⟨⟨Z883,(R (R Z4854 u8 8) u72 72),Z883,Z883⟩,⟨(R u88 Z1650 88),Z6288,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2575,(R Z7106 u64 64),Z2575,Z2575⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4007 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1180 88),(R Z5141 u106 106),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1945,Z6552,Z1945,Z1945⟩,⟨(R u120 (R u88 Z2881 88) 120),(R Z7397 u64 64),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4443 u106 106),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1391,Z5540,Z1391,Z1391⟩,⟨Z2203,(R Z6764 u80 80),Z2203,Z2203⟩,⟨Z3197,Z7541,Z3197,Z3197⟩⟩,⟨⟨Z618,(R (R (R Z4785 u8 8) u72 72) u84 84),Z618,Z618⟩,⟨(R u93 Z1499 93),Z6102,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),(R Z6880 u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,⟨Z3512,Z7773,Z3512,Z3512⟩⟩,⟨⟨Z962,(R Z4904 u76 76),Z962,Z962⟩,⟨Z1750,(R Z6330 u80 80),Z1750,Z1750⟩,⟨(R u113 Z2613 113),(R Z7169 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1011 u24 24),(R (R Z4939 u76 76) u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1819,Z6378,Z1819,Z1819⟩,⟨Z2731,Z7251,Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4044 u8 8) u72 72),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1307,Z5256,Z1307,Z1307⟩,⟨Z1973,Z6620,Z1973,Z1973⟩,⟨(R u60 Z2957 60),(R Z7445 u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z483,(R Z4668 u106 106),Z483,Z483⟩,⟨Z1419,Z5956,Z1419,Z1419⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6798,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨Z3323,(R Z7622 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z729,(R (R Z4813 u8 8) u72 72),Z729,Z729⟩,⟨(R u93 Z1536 93),Z6170,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2513 113),(R Z7000 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3615,(R Z7817 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1117 u24 24),(R Z4989 u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z1849 108),Z6426,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u120 Z2774 120),(R Z7298 u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z267,Z4131,Z267,Z267⟩,⟨Z1344,(R Z5350 u84 84),Z1344,Z1344⟩,⟨(R u39 Z2032 39),Z6680,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7466 u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z531,(R (R (R Z4746 u8 8) u72 72) u76 76),Z531,Z531⟩,⟨(R (R Z1460 u76 76) u84 84),Z5994,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2323 109),Z6836,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3413,Z7709,Z3413,Z3413⟩⟩,⟨⟨Z787,(R (R Z4836 u8 8) u72 72),Z787,Z787⟩,⟨(R u93 Z1591 93),(R Z6232 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),(R Z7072 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,Z5058,Z1146,Z1146⟩,⟨Z1867,Z6514,Z1867,Z1867⟩,⟨(R u120 Z2868 120),Z7364,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z300,(R Z4274 u84 84),Z300,Z300⟩,⟨Z1369,Z5443,Z1369,Z1369⟩,⟨(R Z2133 u106 106),Z6742,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3067 60),Z7496,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z566,(R (R Z4769 u8 8) u72 72),Z566,Z566⟩,⟨(R u93 Z1487 93),(R Z6042 u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z6858,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3464,Z7742,Z3464,Z3464⟩⟩,⟨⟨Z907,(R (R Z4863 u8 8) u72 72),Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6298 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),Z7125,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4014 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1184 88),(R Z5196 u84 84),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1951,(R Z6566 u64 64),Z1951,Z1951⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z7405 u80 80),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4508,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1395,(R Z5610 u106 106),Z1395,Z1395⟩,⟨(R (R Z2211 u44 44) u47 47),Z6775,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3208,(R Z7545 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4789 u8 8) u72 72) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),Z6114,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u108 Z2467 108),Z6904,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3531,Z7784,Z3531,Z3531⟩⟩,⟨⟨Z982,(R Z4908 u76 76),Z982,Z982⟩,⟨(R Z1760 u106 106),(R Z6338 u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2617 113),Z7183,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),(R (R Z4950 u76 76) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,Z6386,Z1825,Z1825⟩,⟨Z2754,Z7260,Z2754,Z2754⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4065 u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1323,(R Z5270 u106 106),Z1323,Z1323⟩,⟨(R u39 Z1978 39),Z6654,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2965,(R Z7451 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4733 u8 8) u72 72) u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u60 Z1423 60),Z5964,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2301 45),Z6807,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3335,Z7691,Z3335,Z3335⟩⟩,⟨⟨(R Z750 u47 47),(R (R Z4817 u8 8) u72 72),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u29 Z1556 29),Z6192,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),(R Z7026 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3619,(R Z7841 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1122 88),(R Z4996 u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u108 Z1853 108),Z6436,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2778,(R Z7305 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z281,(R Z4163 u106 106),Z281,Z281⟩,⟨Z1348,(R (R Z5366 u84 84) u106 106),Z1348,Z1348⟩,⟨Z2067,Z6692,Z2067,Z2067⟩,⟨(R u63 Z3012 63),(R (R Z7478 u64 64) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z550,(R (R Z4753 u8 8) u72 72),Z550,Z550⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z6006,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2328 109),Z6840,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3427,Z7719,Z3427,Z3427⟩⟩,⟨⟨Z796,(R (R (R Z4842 u8 8) u72 72) u106 106),Z796,Z796⟩,⟨(R (R Z1628 u24 24) u64 64),Z6244,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2551 113),(R Z7077 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3993 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1165,(R Z5079 u84 84),Z1165,Z1165⟩,⟨(R Z1920 u103 103),Z6520,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z7376 u64 64),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4287 u84 84) u106 106),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1380,Z5464,Z1380,Z1380⟩,⟨Z2154,Z6753,Z2154,Z2154⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7516,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z571,(R (R Z4773 u8 8) u72 72),Z571,Z571⟩,⟨(R u93 Z1491 93),Z6060,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),Z6869,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3489,Z7754,Z3489,Z3489⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4871 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6310 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),(R Z7136 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4023 u8 8) u72 72) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z5202 u84 84),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1957,Z6580,Z1957,Z1957⟩,⟨(R u49 Z2895 49),(R Z7415 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4553,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R Z5656 u106 106),Z1406,Z1406⟩,⟨(R u108 Z2219 108),(R Z6782 u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7579,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z682,(R (R (R Z4794 u8 8) u72 72) u84 84),Z682,Z682⟩,⟨(R u29 Z1507 29),Z6128,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2475,(R Z6944 u80 80),Z2475,Z2475⟩,⟨Z3540,(R Z7790 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4914 u76 76) u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1765,(R Z6344 u80 80),Z1765,Z1765⟩,⟨(R Z2651 u56 56),(R Z7196 u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),(R Z4964 u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,(R Z6398 u64 64),Z1834,Z1834⟩,⟨(R u120 Z2763 120),(R Z7271 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4088 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,(R Z5322 u84 84),Z1330,Z1330⟩,⟨(R u39 Z1989 39),Z6662,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2994 u124 124),(R Z7456 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z4737 u8 8) u72 72) u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1427,(R Z5972 u80 80),Z1427,Z1427⟩,⟨(R u109 Z2314 109),Z6813,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,Z7697,Z3351,Z3351⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4824 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6204,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2521 113),(R Z7036 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3635,(R Z7848 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z3975 u8 8) u72 72) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1131,(R Z5010 u76 76),Z1131,Z1131⟩,⟨Z1857,Z6494,Z1857,Z1857⟩,⟨(R u63 (R u39 Z2801 39) 63),(R Z7331 u64 64),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z291,Z4184,Z291,Z291⟩,⟨Z1354,(R Z5376 u84 84),Z1354,Z1354⟩,⟨(R (R Z2078 u72 72) u103 103),Z6704,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7485 u64 64) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z556,(R (R Z4757 u8 8) u72 72),Z556,Z556⟩,⟨(R u29 Z1473 29),Z6014,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),(R Z6847 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3452,(R Z7731 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4849 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1632 u24 24) u64 64),Z6274,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2555 113),Z7082,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3999 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1172 u24 24),Z5104,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1936,Z6536,Z1936,Z1936⟩,⟨(R u120 Z2877 120),Z7390,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4343 u106 106),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1385,(R Z5492 u106 106),Z1385,Z1385⟩,⟨(R Z2159 u44 44),Z6758,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7523,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z579,(R (R Z4778 u8 8) u72 72),Z579,Z579⟩,⟨(R u93 Z1495 93),Z6082,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),(R Z6873 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3500,(R Z7762 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z941,(R (R (R Z4887 u8 8) u72 72) u106 106),Z941,Z941⟩,⟨Z1729,(R Z6318 u80 80),Z1729,Z1729⟩,⟨(R u113 Z2603 113),(R Z7151 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3722⟩⟩,⟨⟨⟨Z141,(R (R Z4027 u8 8) u72 72),Z141,Z141⟩,⟨(R u29 Z1255 29),Z5211,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,Z6592,Z1963,Z1963⟩,⟨(R u113 Z2921 113),(R Z7435 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z460,(R Z4593 u106 106),Z460,Z460⟩,⟨Z1410,Z5693,Z1410,Z1410⟩,⟨(R u108 Z2224 108),(R Z6787 u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u120 Z3305 120),Z7584,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z696,(R (R Z4801 u8 8) u72 72),Z696,Z696⟩,⟨(R u93 Z1527 93),Z6148,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R Z6958 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,Z7804,Z3564,Z3564⟩⟩,⟨⟨Z993,(R Z4924 u76 76),Z993,Z993⟩,⟨Z1801,Z6352,Z1801,Z1801⟩,⟨(R u49 Z2682 49),(R (R Z7201 u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30156 ok30156)
