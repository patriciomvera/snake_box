import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s24015 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 123155772080156) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 7305793436785970806798) (lf 1614019) (lf 1614019)) (lf 7315693605)) (node (node (lf 40133315338247) (lf 864776894858919964) (lf 40133315338247) (lf 40133315338247)) (node (lf 11068532865973856059428) (lf 8265105214304626065460) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1663051) (lf 8707908120375079010326) (lf 1663051) (lf 1663051)) (lf 202317522370640)) (node (node (lf 96216999387271) (lf 14228676692) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593337364) (lf 140748495478820) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309199059) (lf 16509747288) (lf 16309199059) (lf 16309199059)) (lf 17248821441)) (node (node (lf 1237015) (lf 94568200896536) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 8781541966586139164680) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 8781541999571487998020) (lf 1827027) (lf 1827027)) (lf 3359031))) (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 7822239236948668891180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 675621313871790100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047274567)) (node (node (lf 84122371432581) (lf 11544059948) (lf 84122371432581) (lf 84122371432581)) (node (lf 34637770711055) (lf 7822338327135587500096) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 130853024677926) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443662517)) (node (node (lf 79724190736521) (lf 83572547584016) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 5534689829625983565832) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1153030367264423972) (lf 121510330671253) (lf 121510330671253)) (lf 3326217)) (node (node (lf 819738705199775878) (lf 109961363914776) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1548349) (lf 1153052355618258952) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 1153055658179723332) (lf 15101304989) (lf 15101304989)) (lf 3522881))) (node (node (node (lf 4630683653) (lf 954870333050617872) (lf 4630683653) (lf 4630683653)) (node (lf 15637733541) (lf 117659287601196) (lf 15637733541) (lf 15637733541)) (node (lf 40136939708425) (lf 1071938082557329428) (lf 40136939708425) (lf 40136939708425)) (lf 1908841)) (node (node (lf 24740957921293) (lf 864791194952532022) (lf 24740957921293) (lf 24740957921293)) (node (lf 106114751783085) (lf 116561923440716) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436399631) (lf 114361557975096) (lf 5436399631) (lf 5436399631)) (lf 13798700558169410289718)) (node (node (lf 12013707411) (lf 7527055287578597376016) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 114358336749576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419557713788950) (lf 1153049059096592422) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3391773)) (node (node (lf 48932092846089) (lf 8264916049926136627228) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548445) (lf 134149814779916) (lf 1548445) (lf 1548445)) (node (lf 1153045214564942032) (lf 8707908152260916215888) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3539279))) (node (node (node (lf 1543626759) (lf 900809545872900120) (lf 1543626759) (lf 1543626759)) (node (lf 1044936279761125512) (lf 8265060175009817395246) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333745161) (lf 1107982275423682582) (lf 57730333745161) (lf 57730333745161)) (lf 15906676941)) (node (node (lf 95118293049477) (lf 954873085252239432) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308936883) (lf 140747891376140) (lf 16308936883) (lf 16308936883)) (node (lf 6510223437) (lf 13288276038) (lf 6510223437) (lf 6510223437)) (lf 17248886969)) (node (node (lf 86321931657349) (lf 109960827043856) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639157) (lf 96766150770696) (lf 12416639157) (lf 12416639157)) (node (lf 53332287332425) (lf 135251742343256) (lf 53332287332425) (lf 53332287332425)) (lf 3162407)) (node (node (lf 1279055281468375052) (lf 8264961085922410414108) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 175926223028284) (lf 91268994875406) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 1153056760107286632) (lf 1876163) (lf 1876163)) (lf 3490139)))) (node (node (node (node (lf 286727) (lf 3539315) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 7822203208151649861676) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 891790797451083790) (lf 1613893) (lf 1613893)) (lf 15906709733)) (node (node (lf 9739988966106397196292) (lf 954848888547205148) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125901) (lf 8265006136212335362102) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 114360215797796) (lf 15772262603) (lf 15772262603)) (lf 16443662515)) (node (node (lf 95667176464522) (lf 14362894422) (lf 95667176464522) (lf 95667176464522)) (node (lf 103916265447589) (lf 17181311131) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 135255768875116) (lf 1744981) (lf 1744981)) (lf 3260675)) (node (node (lf 3691192343) (lf 7895990173451506008088) (lf 3691192343) (lf 3691192343)) (node (lf 516139) (lf 8707800026287440527368) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 936856480538820676) (lf 1728667) (lf 1728667)) (lf 3277113))) (node (node (node (lf 1335443) (lf 734172510832263184) (lf 1335443) (lf 1335443)) (node (lf 11745419399) (lf 7822284272944942678060) (lf 11745419399) (lf 11745419399)) (node (lf 127008023060679) (lf 101165002326036) (lf 127008023060679) (lf 127008023060679)) (lf 7986798631)) (node (node (lf 10268844169) (lf 864786796906020910) (lf 10268844169) (lf 10268844169)) (node (lf 97318524477583) (lf 7896161332227578953792) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301381) (lf 13154779204) (lf 121510062301381) (lf 121510062301381)) (lf 16443547861)) (node (node (lf 114908697059465) (lf 7084252365015470014480) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508503) (lf 1153002877594271752) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364884) (lf 96768164036646) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3457297)) (node (node (lf 963870386017198214) (lf 112160387203096) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094074925) (lf 78074720927756) (lf 4094074925) (lf 4094074925)) (node (lf 1810637) (lf 1153035867104346182) (lf 1810637) (lf 1810637)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 10939924496) (lf 13221568645) (lf 13221568645)) (node (lf 15637733513) (lf 7084369475098456277038) (lf 15637733513) (lf 15637733513)) (node (lf 57730333745223) (lf 91269531746326) (lf 57730333745223) (lf 57730333745223)) (lf 15638241481)) (node (node (lf 42334217805837) (lf 13087719478) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783057) (lf 117661971955796) (lf 106114751783057) (lf 106114751783057)) (node (lf 1504262754050588686) (lf 130854232637496) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 16577781943)) (node (node (lf 29139004497941) (lf 95667175669776) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 130851011411976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 107763951403076) (lf 135804116066455) (lf 135804116066455)) (lf 3522845)) (node (node (lf 84122774184073) (lf 7527055294175667142684) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 1153012773467504652) (lf 532543) (lf 532543)) (node (lf 140752589668560) (lf 1153055658985029712) (lf 140752589668560) (lf 140752589668560)) (lf 3539285))) (node (node (node (lf 9597689991) (lf 954870333587488792) (lf 9597689991) (lf 9597689991)) (node (lf 3154485291) (lf 116559910174766) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035271) (lf 828744800714293270) (lf 128107132035271) (lf 128107132035271)) (lf 1957999)) (node (node (lf 7526974222789667537028) (lf 13423370312) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482805) (lf 140747891392526) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 134153707094086) (lf 5436416017) (lf 5436416017)) (lf 140753999036600)) (node (node (lf 117108257235077) (lf 117657408552976) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639129) (lf 828737104132898824) (lf 12416639129) (lf 12416639129)) (node (lf 12691760790363645214744) (lf 1071986465498316908) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326247)) (node (node (lf 846763051944411276) (lf 8265006121918684200988) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197695665) (lf 108861181181966) (lf 141300197695665) (lf 141300197695665)) (lf 1892547) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3211639) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 7379508371979579588652) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115941660810297348) (lf 8781587005880947834894) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676933)) (node (node (lf 9740205143287027277830) (lf 10469531676) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130303739076749) (lf 112162400469046) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 11812519974) (lf 1679437) (lf 1679437)) (lf 1675403390463279156)) (node (node (lf 9346855575561) (lf 5756068777307456864272) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460757) (lf 107760394633284) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972254741) (lf 17181868148) (lf 48933972254741) (lf 48933972254741)) (lf 3449251)) (node (node (lf 84023517546404981246148614) (lf 7084369463003828371480) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564861) (lf 1071931485487562760) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 1044942872669519940) (lf 6510321741) (lf 6510321741)) (lf 3473723))) (node (node (node (lf 872488965) (lf 878300893047848976) (lf 872488965) (lf 872488965)) (node (lf 15503515783) (lf 7527172396562072010796) (lf 15503515783) (lf 15503515783)) (node (lf 963880284776317062) (lf 127553281785876) (lf 963880284776317062) (lf 963880284776317062)) (lf 15638257863)) (node (node (lf 7379382255801213173892) (lf 819754099167117364) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131403384938639) (lf 117660629778496) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 15570698344) (lf 130305886822541) (lf 130305886822541)) (lf 16443547829)) (node (node (lf 114910844559497) (lf 6641602564839673528336) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107957927) (lf 7674521149379438624776) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 8707745999584586399782) (lf 1761367) (lf 1761367)) (lf 3195157)) (node (node (lf 31337759301653) (lf 123155503644696) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559213) (lf 90169349013516) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1153049061244076102) (lf 1843297) (lf 1843297)) (lf 3391821))) (node (node (node (lf 11074183301) (lf 878287699444989976) (lf 11074183301) (lf 11074183301)) (node (lf 15637717129) (lf 7379562416274619760686) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874309) (lf 114359276273686) (lf 57729796874309) (lf 57729796874309)) (lf 15906726091)) (node (node (lf 112709673787531) (lf 954870336271843392) (lf 112709673787531) (lf 112709673787531)) (node (lf 12953460881) (lf 96767426232328) (lf 12953460881) (lf 12953460881)) (node (lf 663629) (lf 114362363281476) (lf 663629) (lf 663629)) (lf 16577896681)) (node (node (lf 83418980732527781374738436) (lf 98965710602256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953558553) (lf 738665111585325064) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108003719927611542) (lf 1044943977013116998) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3473695)) (node (node (lf 101165338640532) (lf 7527082315773431414812) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953575607) (lf 140746884317196) (lf 12953575607) (lf 12953575607)) (node (lf 827459) (lf 1099008059235991640) (lf 827459) (lf 827459)) (lf 3473751))) (node (node (node (lf 10134610055) (lf 10939990040) (lf 10134610055) (lf 10134610055)) (node (lf 11745452171) (lf 100067638165556) (lf 11745452171) (lf 11745452171)) (node (lf 114912455598217) (lf 7674737329858134196246) (lf 114912455598217) (lf 114912455598217)) (lf 131407344877742)) (node (node (lf 7527046286980976582788) (lf 13691543628) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 33538930286629) (lf 13154345028) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556881) (lf 127557308317776) (lf 123709085556881) (lf 123709085556881)) (lf 140753864851676)) (node (node (lf 117110136348821) (lf 6715317487938654404632) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 882780299661443080) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 882806687940509752) (lf 761931) (lf 761931)) (lf 3506477)) (node (node (lf 8117414155484147122316) (lf 7896125283639350624284) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151792) (lf 129751902421006) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1925283) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 8264952087519248678956) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 140747018534926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15369543845)) (node (node (lf 110510650499207) (lf 864785697394393132) (lf 110510650499207) (lf 110510650499207)) (node (lf 8707709976289488486540) (lf 123157516910646) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551661581) (lf 114360350015526) (lf 59928551661581) (lf 59928551661581)) (lf 1675403389523623988)) (node (node (lf 1224988445433233416) (lf 7379382255796850196496) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857885867424759956) (lf 17181139032) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 7305793448880598712356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3178761)) (node (node (lf 118207768879239) (lf 7822284261949826400280) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564843) (lf 8707908112678497615880) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 8707908145663846449220) (lf 6241755165) (lf 6241755165)) (lf 3375425))) (node (node (node (lf 1409392645) (lf 900799095143686160) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 8265060173910305767468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 17181081620) (lf 1646665) (lf 1646665)) (lf 16040911015)) (node (node (lf 13624254603) (lf 954870335466537012) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 117661166649416) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132620) (lf 16510222454) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1684411689229664310)) (node (node (lf 936845489248239752) (lf 7822194185559232315408) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015642742935) (lf 11812274184) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 1153035864956862502) (lf 47834326425623) (lf 47834326425623)) (lf 3326231)) (node (node (lf 48932092846103) (lf 7084324429206577840156) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685058205) (lf 108861046964236) (lf 12685058205) (lf 12685058205)) (node (lf 193520556802128) (lf 1062963868517204048) (lf 193520556802128) (lf 193520556802128)) (lf 3539277))) (node (node (node (lf 1006706695) (lf 878300893584719896) (lf 1006706695) (lf 1006706695)) (node (lf 15637880969) (lf 105564793733166) (lf 15637880969) (lf 15637880969)) (node (lf 57729259970569) (lf 135249997512726) (lf 57729259970569) (lf 57729259970569)) (lf 59930564993069)) (node (node (lf 95117487743109) (lf 12885426211) (lf 95117487743109) (lf 95117487743109)) (node (lf 3557187603) (lf 140747891343368) (lf 3557187603) (lf 3557187603)) (node (lf 6510223377) (lf 134153572876356) (lf 6510223377) (lf 6510223377)) (lf 16577798329)) (node (node (lf 117108257235091) (lf 7822284257551779889168) (lf 117108257235091) (lf 117108257235091)) (node (lf 1405158271937314840) (lf 8707610875103090622472) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 48934106603545) (lf 1062963873080770640) (lf 48934106603545) (lf 48934106603545)) (lf 3195173)) (node (node (lf 1286299) (lf 98966515908636) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 792714907807285262) (lf 1581121) (lf 1581121)) (node (lf 942147) (lf 9003074085033454960744) (lf 942147) (lf 942147)) (lf 3359067))) (node (node (node (lf 13355901063) (lf 783715955829489692) (lf 13355901063) (lf 13355901063)) (node (lf 24741897609229) (lf 109963242962996) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 9076734915458884042774) (lf 936859236700815496) (lf 936859236700815496)) (lf 7449976937)) (node (node (lf 3154255887) (lf 1008922871206674499) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299813) (lf 16375832692) (lf 64325524299813) (lf 64325524299813)) (node (lf 123159329702032) (lf 15570108504) (lf 123159329702032) (lf 123159329702032)) (lf 134156258083004)) (node (node (lf 7822230220957885309074) (lf 85772107743256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526425) (lf 1153029265873731592) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 140749837107256) (lf 1827037) (lf 1827037)) (lf 3506479)) (node (node (lf 157234323701774) (lf 8265096193911231774748) (lf 157234323701774) (lf 157234323701774)) (node (lf 565315) (lf 792723703900438542) (lf 565315) (lf 565315)) (lf 7852597349) (lf 3178857))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 6715398563727063498796) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 882783598196326414) (lf 1630403) (lf 1630403)) (lf 7852564549)) (node (node (lf 40133852209159) (lf 918823944650850332) (lf 40133852209159) (lf 40133852209159)) (node (lf 11068532857727317475340) (lf 117659824472116) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 630859) (lf 91270471270436) (lf 630859) (lf 630859)) (lf 202317388120144)) (node (node (lf 783705509597364358) (lf 1008923977362178134) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973740197) (lf 140748629696550) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 2097240) (lf 14295916691) (lf 14295916691)) (lf 3162371)) (node (node (lf 1677910035) (lf 7084333434206809341976) (lf 1677910035) (lf 1677910035)) (node (lf 499763) (lf 1153030365385375752) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 9002902928456405270596) (lf 1827019) (lf 1827019)) (lf 3408183))) (node (node (node (lf 1204363) (lf 1597475) (lf 1204363) (lf 1204363)) (node (lf 10847144912192639614982) (lf 8264961094718503436332) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 1153003977911222292) (lf 1630279) (lf 1630279)) (lf 7047274535)) (node (node (lf 110510650499205) (lf 11543273516) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026049777679) (lf 7896125303430559924288) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 135251071254566) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2007269)) (node (node (lf 97316511015053) (lf 6346382602065745772560) (lf 97316511015053) (lf 97316511015053)) (node (lf 34638441930791) (lf 81372987424776) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704470204565) (lf 140748494929956) (lf 134704470204565) (lf 134704470204565)) (lf 3178765)) (node (node (lf 963853893275631750) (lf 7822338305145354944536) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362575925) (lf 1153055654153191432) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 936857580050448454) (lf 14832804045) (lf 14832804045)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 963859940119330832) (lf 4630814725) (lf 4630814725)) (node (lf 12416589991) (lf 123156845821996) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852103) (lf 140747421188116) (lf 48933703852103) (lf 48933703852103)) (lf 1621353597059760200)) (node (node (lf 42333143965709) (lf 1008913531129298998) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524526737) (lf 8265105227498765598796) (lf 97318524526737) (lf 97318524526737)) (node (lf 7449747471) (lf 12348751928) (lf 7449747471) (lf 7449747471)) (lf 16577880279)) (node (node (lf 7748434236364146507923) (lf 7822203192758487072784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 9127526408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 101166881636408) (lf 135804116164807) (lf 135804116164807)) (lf 3440925)) (node (node (lf 10330573011789929414664) (lf 94568469331996) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564735) (lf 135249326424076) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 1153049061915164752) (lf 123709958095056) (lf 123709958095056)) (lf 3375445))) (node (node (node (lf 2617434119) (lf 900827138058944536) (lf 2617434119) (lf 2617434119)) (node (lf 1044936280432230536) (lf 112161863598126) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 114912455614661) (lf 140749300744214) (lf 114912455614661) (lf 114912455614661)) (lf 15906676909)) (node (node (lf 112710479093893) (lf 963880282359513160) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 698139315632504846) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395921) (lf 127556637229126) (lf 53331750395921) (lf 53331750395921)) (lf 140753999134952)) (node (node (lf 99516339658901) (lf 7822338300747308433424) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526455) (lf 1044931879700856840) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332377) (lf 17181311064) (lf 53332287332377) (lf 53332287332377)) (lf 3211559)) (node (node (lf 1279072873654419468) (lf 100066027552796) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 175926223028280) (lf 11812323342) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876131) (lf 1153052362329145452) (lf 1876131) (lf 1876131)) (lf 3539291)))) (node (node (node (node (lf 548871) (lf 3195253) (lf 548871) (lf 548871)) (node (lf 10773132750418740527108) (lf 8264925065921484406828) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412161093) (lf 8560181040999756775438) (lf 46734412161093) (lf 46734412161093)) (lf 16443580645)) (node (node (lf 79791760533807327459983364) (lf 954870333855924252) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 105565330604086) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 11006574628) (lf 13758980235) (lf 13758980235)) (lf 1108019665060905138)) (node (node (lf 95667176464518) (lf 15033720928) (lf 95667176464518) (lf 95667176464518)) (node (lf 101716973625493) (lf 891820488761327684) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369477) (lf 135255903092846) (lf 48933972369477) (lf 48933972369477)) (lf 3285391)) (node (node (lf 5838675991) (lf 95667712540696) (lf 5838675991) (lf 5838675991)) (node (lf 1007679) (lf 1153035862943596552) (lf 1007679) (lf 1007679)) (node (lf 999920077649821850) (lf 8560226106682844512324) (lf 999920077649821850) (lf 999920077649821850)) (lf 3326265))) (node (node (node (lf 1597587) (lf 878296495001272336) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 7896071249239915102252) (lf 15503581351) (lf 15503581351)) (node (lf 118210990497927) (lf 108861583835156) (lf 118210990497927) (lf 118210990497927)) (lf 6912794663)) (node (node (lf 110511187435657) (lf 11678277678) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403519221927) (lf 8265096213702441074752) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323589) (lf 13288996934) (lf 130306155323589) (lf 130306155323589)) (lf 16443547829)) (node (node (lf 114910844559503) (lf 7822122127965194256400) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424633159703) (lf 82472499068936) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 1107982276497424422) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3490065)) (node (node (lf 963870385950048390) (lf 116558433779736) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074909) (lf 81373255860236) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 1044943972181147718) (lf 14832738461) (lf 14832738461)) (lf 3162439))) (node (node (node (lf 10000375941) (lf 9664225296) (lf 10000375941) (lf 10000375941)) (node (lf 12416589989) (lf 7896026214343152943150) (lf 12416589989) (lf 12416589989)) (node (lf 48933166964745) (lf 11812388886) (lf 48933166964745) (lf 48933166964745)) (lf 1908965)) (node (node (lf 80999653353768227677749252) (lf 900825489529700416) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953460909) (lf 123159530176596) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 135252279214136) (lf 1712209) (lf 1712209)) (lf 16577650871)) (node (node (lf 46731190542357) (lf 7084360451406527102992) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 135249057988616) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 1044942877501489220) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3359007)) (node (node (lf 101715094462613) (lf 7822203199355556839452) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309039) (lf 140749300662284) (lf 4228309039) (lf 4228309039)) (node (lf 140752589652176) (lf 1062977062656868440) (lf 140752589652176) (lf 140752589652176)) (lf 3359063))) (node (node (node (lf 10134560903) (lf 963859940656201752) (lf 10134560903) (lf 10134560903)) (node (lf 11745468587) (lf 8265105211006091182126) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614601) (lf 1153022669743390742) (lf 114912455614601) (lf 114912455614601)) (lf 909419)) (node (node (lf 7527046280383705464964) (lf 954875276826345539) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339638579237) (lf 140747891458070) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223377) (lf 135253218738246) (lf 6510223377) (lf 6510223377)) (lf 140753864818872)) (node (node (lf 117110136316053) (lf 123154966773776) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515703) (lf 1153022668803866632) (lf 1515703) (lf 1515703)) (node (lf 12691792317210438467608) (lf 140753864360052) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3375405)) (node (node (lf 990878240020267148) (lf 105563585773596) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 869299194305118384) (lf 114358739402766) (lf 869299194305118384) (lf 869299194305118384)) (lf 1892515) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3277175) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 7527082324569524437036) (lf 11611185285) (lf 11611185285)) (node (lf 117111747322053) (lf 1153035863346249742) (lf 117111747322053) (lf 117111747322053)) (lf 15906676901)) (node (node (lf 9740205143287027277828) (lf 13087506460) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 6936768500368374268044) (lf 116560447045686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 101166210285606) (lf 42336231399437) (lf 42336231399437)) (lf 1675403390463148084)) (node (node (lf 44531361898509) (lf 6420151563962208682000) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322458773) (lf 108862053744710) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610133) (lf 17181884534) (lf 64327403610133) (lf 64327403610133)) (lf 3482023)) (node (node (lf 100615582834835) (lf 8264961083723387158552) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548467) (lf 1098953083654438920) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 1062957271447437380) (lf 6510321693) (lf 6510321693)) (lf 3506491))) (node (node (node (lf 1409359877) (lf 819744752043212816) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 109962706092076) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 129752305074196) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15638257831)) (node (node (lf 1006739467) (lf 864790095440904244) (lf 1006739467) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 123158187999296) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132676) (lf 15839133804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443416757)) (node (node (lf 792713258540826760) (lf 6715389541134645952528) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 101717107859607) (lf 675614716802023432) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254343) (lf 1153029267886997542) (lf 65426915254343) (lf 65426915254343)) (lf 3277077)) (node (node (lf 48929945346069) (lf 6420241642551826022428) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559197) (lf 91268860657676) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401323098192) (lf 1153055658313941062) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3440973))) (node (node (node (lf 13221666949) (lf 774708756306296856) (lf 13221666949) (lf 13221666949)) (node (lf 12416589961) (lf 7527136368864564609070) (lf 12416589961) (lf 12416589961)) (node (lf 44535120437257) (lf 10067050518) (lf 44535120437257) (lf 44535120437257)) (lf 15906726059)) (node (node (lf 95118293049483) (lf 963875879145463872) (lf 95118293049483) (lf 95118293049483)) (node (lf 864788446912544912) (lf 882790748243132424) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436448785) (lf 13154058308) (lf 5436448785) (lf 5436448785)) (lf 16577896633)) (node (node (lf 83418980840614172431630340) (lf 7084369458605781860368) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 8707601867903835865096) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553853078) (lf 140750777352262) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3490079)) (node (node (lf 828746454143238280) (lf 7822230220953321111580) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 1153049057351761932) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 140753461166168) (lf 827427) (lf 827427)) (lf 3539287))) (node (node (node (lf 11208351879) (lf 10201096216) (lf 11208351879) (lf 11208351879)) (node (lf 15772016811) (lf 7896071253637961613364) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 891795195497594902) (lf 128106595131529) (lf 128106595131529)) (lf 131407344877742)) (node (node (lf 1171471) (lf 13690830915) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 13288562758) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085524113) (lf 130855843250256) (lf 123709085524113) (lf 123709085524113)) (lf 140753864851644)) (node (node (lf 117110136283269) (lf 7084252369413516525592) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416622745) (lf 8560172030501967134728) (lf 12416622745) (lf 12416622745)) (node (lf 1007709) (lf 1153029269094957112) (lf 1007709) (lf 1007709)) (lf 3522861)) (node (node (lf 19193315342) (lf 8265060165114212745244) (lf 19193315342) (lf 19193315342)) (node (lf 1153027620231119024) (lf 130851414065166) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1990819) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 125906229436549) (lf 98967589650476) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 1153052356020912142) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1892455)) (node (node (lf 10268778631) (lf 918828892922937388) (lf 10268778631) (lf 10268778631)) (node (lf 8707709974640019669132) (lf 7527172407557188288576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 11140792358) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2007283)) (node (node (lf 1225023080250851340) (lf 7526956208386795044880) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9002839869819446395028) (lf 140753058881640) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319301) (lf 882795692824231972) (lf 134704470319301) (lf 134704470319301)) (lf 3211529)) (node (node (lf 118209782161559) (lf 7896071238244798824472) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466539) (lf 1153049057083326472) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 1153049061109858372) (lf 15101305045) (lf 15101305045)) (lf 3408193))) (node (node (node (lf 2483134469) (lf 900827137522073616) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 112161729380396) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453701) (lf 1153030366190682132) (lf 44535120453701) (lf 44535120453701)) (lf 16577781959)) (node (node (lf 7453250302387237781643) (lf 12080930868) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 123158724870216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854107422429315212) (lf 2097328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1684411689229533238)) (node (node (lf 1543675923) (lf 94567664025616) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 101164197019656) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 1062940778773020710) (lf 65426780905495) (lf 65426780905495)) (lf 3424537)) (node (node (lf 31337759285257) (lf 7379472334386467536924) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548469) (lf 9395961868) (lf 1548469) (lf 1548469)) (node (lf 193520556769360) (lf 1098992666073038928) (lf 193520556769360) (lf 193520556769360)) (lf 3359055))) (node (node (node (lf 1543577607) (lf 819744752580083736) (lf 1543577607) (lf 1543577607)) (node (lf 828759099600830600) (lf 7822320302841473335342) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57730333810761) (lf 17181098006) (lf 57730333810761) (lf 57730333810761)) (lf 7315497005)) (node (node (lf 95118293082253) (lf 12886237248) (lf 95118293082253) (lf 95118293082253)) (node (lf 7717937171) (lf 698139315498287116) (lf 7717937171) (lf 7717937171)) (node (lf 663569) (lf 135253084520516) (lf 663569) (lf 663569)) (lf 17248985321)) (node (node (lf 99516339626131) (lf 105562780467216) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 1153012773199069192) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348809) (lf 1071971072335528016) (lf 53332287348809) (lf 53332287348809)) (lf 3260709)) (node (node (lf 1269907) (lf 7084369465202851627036) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 82472901722126) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 1153051262549065832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391835))) (node (node (node (lf 13356032135) (lf 810737553593761820) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964965) (lf 112162266251316) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044945627757707400) (lf 1153035863883120662) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7449976913)) (node (node (lf 122891) (lf 1008922877850550356) (lf 122891) (lf 122891)) (node (lf 64324987297813) (lf 16375570548) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008921229187940496) (lf 15838576728) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2105569)) (node (node (lf 7822230218758660702340) (lf 6420241640352802766872) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1581241) (lf 7674737322161552801800) (lf 1581241) (lf 1581241)) (node (lf 1810643) (lf 7674737355146901635140) (lf 1810643) (lf 1810643)) (lf 3522863)) (node (node (lf 303139) (lf 116558702215196) (lf 303139) (lf 303139)) (node (lf 581699) (lf 792724803412082702) (lf 581699) (lf 581699)) (lf 7047258181) (lf 3211625))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (node (lf 1400995) (lf 7084333445201925619756) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 8560172033800502018062) (lf 1663171) (lf 1663171)) (lf 7852564517)) (node (node (lf 40133852209157) (lf 918841536836894748) (lf 40133852209157) (lf 40133852209157)) (node (lf 11068532865973856059404) (lf 123157382692916) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7181279307) (lf 11812503588) (lf 7181279307) (lf 7181279307)) (lf 7986913395)) (node (node (lf 79174434898054) (lf 14362632278) (lf 79174434898054) (lf 79174434898054)) (node (lf 99517816152213) (lf 11812429912) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 135255500439656) (lf 16309215443) (lf 16309215443)) (lf 3187075)) (node (node (lf 47830433718291) (lf 7379481339386699038744) (lf 47830433718291) (lf 47830433718291)) (node (lf 499755) (lf 936823495189987336) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 9076689904751377694788) (lf 1826971) (lf 1826971)) (lf 3178809))) (node (node (node (lf 1335435) (lf 734170311808974864) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 100067101294636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839069255) (lf 91269397528596) (lf 5839069255) (lf 5839069255)) (lf 7449927719)) (node (node (lf 10268778629) (lf 13087637548) (lf 10268778629) (lf 10268778629)) (node (lf 11142328850567594852366) (lf 8265060184905422045248) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724082885) (lf 17181229094) (lf 114912724082885) (lf 114912724082885)) (lf 2007253)) (node (node (lf 114908697059469) (lf 6420169578360718196752) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772698647) (lf 666607517547266056) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364932) (lf 1153049058962374692) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3375377)) (node (node (lf 963870386017198226) (lf 7896125281440327368728) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4362575917) (lf 1153056753664835592) (lf 4362575917) (lf 4362575917)) (node (lf 1810645) (lf 8560226107782356140102) (lf 1810645) (lf 1810645)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 963877532305375248) (lf 10000343173) (lf 10000343173)) (node (lf 11879637129) (lf 7896017207143898185774) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874311) (lf 8707908119275567382548) (lf 57729796874311) (lf 57729796874311)) (lf 15638257865)) (node (node (lf 42334217707533) (lf 12215148598) (lf 42334217707533) (lf 42334217707533)) (node (lf 12953460911) (lf 117661435084876) (lf 12953460911) (lf 12953460911)) (node (lf 7449665551) (lf 127555697705016) (lf 7449665551) (lf 7449665551)) (lf 16577880247)) (node (node (lf 1220629) (lf 7895990169053459496976) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 127552476479496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 1107986675215024184) (lf 118211661586583) (lf 118211661586583)) (lf 3473693)) (node (node (lf 10330573028832560988180) (lf 6715398554930970476572) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592311) (lf 17181016076) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668572) (lf 1153051260938453072) (lf 140752589668572) (lf 140752589668572)) (lf 3391829))) (node (node (node (lf 4764917767) (lf 918841536568459288) (lf 4764917767) (lf 4764917767)) (node (lf 1044936280432214152) (lf 7896161322331974303790) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128106595147973) (lf 7305739397988488773654) (lf 128106595147973) (lf 128106595147973)) (lf 15906480301)) (node (node (lf 112711552966797) (lf 963880284506996808) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308953267) (lf 10403037198) (lf 16308953267) (lf 16308953267)) (node (lf 5436448785) (lf 129755660517446) (lf 5436448785) (lf 5436448785)) (lf 140753999134904)) (node (node (lf 117108525703317) (lf 112159850332176) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288719513) (lf 7305739390291907379208) (lf 106115288719513) (lf 106115288719513)) (node (lf 48933972287513) (lf 1062977067220303976) (lf 48933972287513) (lf 48933972287513)) (lf 3260711)) (node (node (lf 1279072875734867988) (lf 7822284264148849655836) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 175926223011896) (lf 101164599672846) (lf 175926223011896) (lf 175926223011896)) (lf 1925351) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3277173) (lf 548883) (lf 548883)) (node (lf 10773348923200854310916) (lf 95669054717996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926090784102505085681668) (lf 936826793724870670) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15638241477)) (node (node (lf 9740205138888510980100) (lf 963859940924637212) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577765) (lf 109963377180726) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772246155) (lf 135250937036836) (lf 15772246155) (lf 15772246155)) (lf 2007157)) (node (node (lf 95667109314694) (lf 15033172035) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025301) (lf 936856482887630916) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 17181818990) (lf 46734814781461) (lf 46734814781461)) (lf 3293443)) (node (node (lf 47832447000599) (lf 7822230218754297856024) (lf 47832447000599) (lf 47832447000599)) (node (lf 417835) (lf 1044909887320686600) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 8707800059272789360708) (lf 1810525) (lf 1810525)) (lf 3359035))) (node (node (node (lf 7158066364012550996100) (lf 783715955024183312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290311) (lf 8265006130714777223212) (lf 12282290311) (lf 12282290311)) (node (lf 127008023044231) (lf 114359142055956) (lf 127008023044231) (lf 127008023044231)) (lf 16040927463)) (node (node (lf 13490069641) (lf 13087653934) (lf 13490069641) (lf 13490069641)) (node (lf 131404458762415) (lf 116561118134336) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724033677) (lf 13960085584) (lf 114912724033677) (lf 114912724033677)) (lf 16443416757)) (node (node (lf 114908697043081) (lf 85771570872336) (lf 114908697043081) (lf 114908697043081)) (node (lf 93694038668630720082395158) (lf 6789077433839769534472) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 140749300875302) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3522833)) (node (node (lf 1253401) (lf 8265105198911463276568) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 666609716570521612) (lf 4094009373) (lf 4094009373)) (node (lf 1810589) (lf 1071965570348023878) (lf 1810589) (lf 1810589)) (lf 3293511))) (node (node (node (lf 11074117765) (lf 13087408144) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 8264961095818015064110) (lf 11879620745) (lf 11879620745)) (node (lf 57729259986953) (lf 101165136543766) (lf 57729259986953) (lf 57729259986953)) (lf 1908937)) (node (node (lf 86321394720907) (lf 918839888039215168) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879686289) (lf 123159664394326) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 17181376568) (lf 5436448841) (lf 5436448841)) (lf 1112522164304265398)) (node (node (lf 46732801155093) (lf 7527082309176361648144) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558581) (lf 17180983304) (lf 35737953558581) (lf 35737953558581)) (node (lf 999917328870719638) (lf 140750643134532) (lf 999917328870719638) (lf 999917328870719638)) (lf 3408159)) (node (node (lf 101715094446217) (lf 8264925057125391384604) (lf 101715094446217) (lf 101715094446217)) (node (lf 516151) (lf 1153035863212032012) (lf 516151) (lf 516151)) (node (lf 843877) (lf 140753058463832) (lf 843877) (lf 843877)) (lf 3408215))) (node (node (node (lf 11208302727) (lf 963877532842246168) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 117659421818926) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 8707745990788493377558) (lf 128106595147913) (lf 128106595147913)) (lf 909359)) (node (node (lf 7527046286980976582794) (lf 954875284275494988) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 29140480991253) (lf 1441947) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 17181491270) (lf 123709085556937) (lf 123709085556937)) (lf 1007731)) (node (node (lf 99516339626117) (lf 6346382606463792283672) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639129) (lf 7305793433487435923464) (lf 12416639129) (lf 12416639129)) (node (lf 12691792317210304249880) (lf 140753998577782) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3391789)) (node (node (lf 990895282651873428) (lf 109961632350236) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9445602264933595545776) (lf 9530179598) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1990891) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3309943) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 7822230229749414133804) (lf 12148056197) (lf 12148056197)) (node (lf 125908377247941) (lf 1044913185855569934) (lf 125908377247941) (lf 125908377247941)) (lf 16443547845)) (node (node (lf 84122371432583) (lf 810742494416699427) (lf 84122371432583) (lf 84122371432583)) (node (lf 8707709976289488486564) (lf 8265105215404137693238) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162629) (lf 107763280150566) (lf 59928820162629) (lf 59928820162629)) (lf 13724904574675183108148)) (node (node (lf 44531361898505) (lf 6641512492847125954576) (lf 44531361898505) (lf 44531361898505)) (node (lf 6936804533563976614036) (lf 108859906261062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 96768029818916) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3514795)) (node (node (lf 118207768879251) (lf 100065759117336) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548459) (lf 1107960283043397640) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 1071964470836396100) (lf 6241820749) (lf 6241820749)) (lf 3522875))) (node (node (node (lf 2483101701) (lf 864780748316999696) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 7822338316140471222316) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 130851816718356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577847527)) (node (node (lf 9597722763) (lf 900818892459933748) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 112163608428616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 15973351534) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023543)) (node (node (lf 936828446616682632) (lf 7084324422609508073488) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802102669463) (lf 8707538817509052563464) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 1153030367398641702) (lf 48934106488855) (lf 48934106488855)) (lf 3162391)) (node (node (lf 31337759301641) (lf 6641602571436743295004) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581245) (lf 11812306956) (lf 1581245) (lf 1581245)) (node (lf 1585320401323098192) (lf 1153056757825585222) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3457357))) (node (node (node (lf 13221798021) (lf 878296495538143256) (lf 13221798021) (lf 13221798021)) (node (lf 15637881009) (lf 7822284274044454305838) (lf 15637881009) (lf 15637881009)) (node (lf 57730333745221) (lf 127553416003606) (lf 57730333745221) (lf 57730333745221)) (lf 1071986469458493610)) (node (node (lf 112710479093899) (lf 1008911880586788928) (lf 112710479093899) (lf 112710479093899)) (node (lf 1466419) (lf 891797947497889800) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 127556503011396) (lf 6510223433) (lf 6510223433)) (lf 17249001705)) (node (node (lf 86321931657363) (lf 100065222246416) (lf 86321931657363) (lf 86321931657363)) (node (lf 1405154423445291032) (lf 9002749773083725561864) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287348821) (lf 114361021169744) (lf 53332287348821) (lf 53332287348821)) (lf 3522847)) (node (node (lf 101165338640520) (lf 7896017197248293535772) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819292335) (lf 1153055654421626892) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 140753863868504) (lf 942183) (lf 942183)) (lf 3211609))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 8265006135112823734324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035209) (lf 1153030366324899862) (lf 128107132035209) (lf 128107132035209)) (lf 16040935598)) (node (node (lf 3154255887) (lf 13691805772) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864357) (lf 1007704) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912656949392) (lf 135253889826896) (lf 114912656949392) (lf 114912656949392)) (lf 140753864720572)) (node (node (lf 6641530511650192507012) (lf 7526974227183351070744) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515701) (lf 8707745983091911983112) (lf 1515701) (lf 1515701)) (node (lf 680011) (lf 891813887195267128) (lf 680011) (lf 680011)) (lf 3359023)) (node (node (lf 19193643030) (lf 112160655638556) (lf 19193643030) (lf 19193643030)) (node (lf 1153027620096901296) (lf 135249460641806) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 8929278100447367282850) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 7084369473998944649260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 82473304375316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449944167)) (node (node (lf 110511187370119) (lf 918841537910636588) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709976289488437388) (lf 7822320312737077985344) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344237589254090412032012) (lf 127554489745446) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443662549)) (node (node (lf 1225023080250851336) (lf 7822104113566684741648) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9002857884217955877012) (lf 140753864188020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 1153029267752779812) (lf 117112149942421) (lf 117112149942421)) (lf 3260681)) (node (node (lf 118209782145171) (lf 8265006119719660945432) (lf 118209782145171) (lf 118209782145171)) (node (lf 1400987) (lf 9003074032256896827400) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 9003074065242245660740) (lf 15101305037) (lf 15101305037)) (lf 3473729))) (node (node (node (lf 4630618117) (lf 954852740864573456) (lf 4630618117) (lf 4630618117)) (node (lf 12416508069) (lf 8265096202707324796972) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964805) (lf 1153035863748902932) (lf 48933166964805) (lf 48933166964805)) (lf 16577781927)) (node (node (lf 1155085) (lf 12080144436) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 7896161338824648720460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 107764488110136) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13798700558169410289718)) (node (node (lf 10109185075051545919507) (lf 6715398548333900709904) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 135801968320663) (lf 107761266884616) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104419557713788998) (lf 140748629147686) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3490073)) (node (node (lf 48929945329673) (lf 7527046286976412385308) (lf 48929945329673) (lf 48929945329673)) (node (lf 12684992669) (lf 127552744914956) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490641) (lf 1107999865461997648) (lf 141302345490641) (lf 141302345490641)) (lf 3408207))) (node (node (node (lf 2617319431) (lf 864780748853870616) (lf 2617319431) (lf 2617319431)) (node (lf 1044936280432230564) (lf 109962840309806) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 48933703852041) (lf 792724803948953622) (lf 48933703852041) (lf 48933703852041)) (lf 15906726093)) (node (node (lf 112710479126669) (lf 12885450816) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282405043) (lf 10403020812) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 17181474884) (lf 53331750395977) (lf 53331750395977)) (lf 17248985273)) (node (node (lf 117108525670547) (lf 7527172381168909221904) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639157) (lf 882802293115224072) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348761) (lf 127555160834136) (lf 53332287348761) (lf 53332287348761)) (lf 3309861)) (node (node (lf 1269899) (lf 7822239228152575868956) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 792716007318929422) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 1153052362060709992) (lf 1892581) (lf 1892581)) (lf 3440987))) (node (node (node (lf 1122313) (lf 819744752848519196) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 8265096207105371308084) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747592) (lf 1062931982679998486) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7449944145)) (node (node (lf 385039) (lf 14228414548) (lf 385039) (lf 385039)) (node (lf 93089501971846011145191444) (lf 16509788278) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 15972810840) (lf 5839167571) (lf 5839167571)) (lf 2105537)) (node (node (lf 7822230220957683957892) (lf 6715389545532692463640) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526425) (lf 891787498916200456) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 891820484265033796) (lf 1810635) (lf 1810635)) (lf 3391797)) (node (node (lf 319523) (lf 8265105201110486532124) (lf 319523) (lf 319523)) (node (lf 614467) (lf 828759097989333006) (lf 614467) (lf 614467)) (lf 7047258149) (lf 3260777))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 7379481350381815316524) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 7674737325460087685134) (lf 1728707) (lf 1728707)) (lf 6778560549)) (node (node (lf 40133852274697) (lf 954852741669879836) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068532865973856010252) (lf 7822284278442500816950) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5167996939) (lf 108862657576996) (lf 5167996939) (lf 5167996939)) (lf 111830139851395719213236274)) (node (node (lf 783705509597364358) (lf 14362001475) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702322573461) (lf 127555161251944) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 17181769832) (lf 14430134419) (lf 14430134419)) (lf 3219847)) (node (node (lf 1677910023) (lf 7822203197156533583896) (lf 1677910023) (lf 1677910023)) (node (lf 1007677) (lf 8560226073697495678984) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 1153030369411907652) (lf 1728715) (lf 1728715)) (lf 3211577))) (node (node (node (lf 1597579) (lf 878285499884830736) (lf 1597579) (lf 1597579)) (node (lf 12282355879) (lf 7527136367765052981292) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821732469624815622) (lf 11812372500) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7986798663)) (node (node (lf 110511187370117) (lf 810743601377476654) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318524510375) (lf 112163071557696) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082829) (lf 12349472824) (lf 114912724082829) (lf 114912724082829)) (lf 2007221)) (node (node (lf 97316511015049) (lf 6641530507245635469328) (lf 97316511015049) (lf 97316511015049)) (node (lf 65424767508519) (lf 8707529810309797806088) (lf 65424767508519) (lf 65424767508519)) (node (lf 990909030104334484) (lf 828759099599945766) (lf 990909030104334484) (lf 990909030104334484)) (lf 3408145)) (node (node (lf 7896026202252887867526) (lf 8265060162915189489688) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575901) (lf 5460875833932270125068) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 9076734941847163109446) (lf 14832803997) (lf 14832803997)) (lf 3293509))) (node (node (node (lf 11074084997) (lf 1008885487811190800) (lf 11074084997) (lf 11074084997)) (node (lf 15637815463) (lf 98967723868206) (lf 15637815463) (lf 15637815463)) (node (lf 44535120453641) (lf 1153055654958497812) (lf 44535120453641) (lf 44535120453641)) (lf 1908967)) (node (node (lf 24740957888517) (lf 12214362166) (lf 24740957888517) (lf 24740957888517)) (node (lf 11879702673) (lf 123158993305676) (lf 11879702673) (lf 11879702673)) (node (lf 1504246260973486094) (lf 129754720993336) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 16577781975)) (node (node (lf 46730922074131) (lf 8264925050528321617936) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651826838) (lf 129751499767816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 140749837828152) (lf 135804653068487) (lf 135804653068487)) (lf 3490077)) (node (node (lf 10330573028832560988168) (lf 7084333436405832597532) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592303) (lf 1153011673955860492) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 1153052360450097232) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424597))) (node (node (node (lf 4765048839) (lf 954852741401444376) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 8265096203806836424750) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 7674674279463350894614) (lf 110514274869385) (lf 110514274869385)) (lf 1067481769849749676)) (node (node (lf 6346382602072256233604) (lf 13422362691) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8929043885775664726162) (lf 1071934784895041550) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223433) (lf 130855172161606) (lf 6510223433) (lf 6510223433)) (lf 135256306679992)) (node (node (lf 99516071190661) (lf 116557896908816) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526455) (lf 7674674271766769500168) (lf 12953526455) (lf 12953526455)) (node (lf 53332287234073) (lf 1071984266475061352) (lf 53332287234073) (lf 53332287234073)) (lf 3309863)) (node (node (lf 1279072875734867980) (lf 7896071240443822080028) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 141300197744817) (lf 107761669537806) (lf 141300197744817) (lf 141300197744817)) (lf 1990887) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342709) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 6715425585324827770924) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681079912863791333380) (lf 8560226076996030562318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443613413)) (node (node (lf 9740205143286557491204) (lf 10940022812) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304007577741) (lf 8265060179407863906358) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053954476615417994) (lf 17181212708) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1675403390463279188)) (node (node (lf 1187857) (lf 15033983072) (lf 1187857) (lf 1187857)) (node (lf 103915996881045) (lf 107762542116932) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610181) (lf 135256305746036) (lf 64327403610181) (lf 64327403610181)) (lf 3350935)) (node (node (lf 5838921751) (lf 98966247473176) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751533025017898) (lf 1062924286098604040) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510321749) (lf 1153035866970128452) (lf 6510321749) (lf 6510321749)) (lf 3391803))) (node (node (node (lf 1089541) (lf 878297594512916496) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 105564659515436) (lf 15503646887) (lf 15503646887)) (node (lf 1035945575462789314) (lf 9932832788) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16577798375)) (node (node (lf 13490135177) (lf 819754091852234787) (lf 13490135177) (lf 13490135177)) (node (lf 131403519221903) (lf 8265105220901695832128) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 1441880) (lf 130306155323533) (lf 130306155323533)) (lf 16443547861)) (node (node (lf 114910844559501) (lf 6420241635954756255760) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104730989123407855638) (lf 7305586267904576503816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653250196) (lf 7305793449980110340134) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3391763)) (node (node (lf 13745439023113) (lf 117657945423896) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559221) (lf 1153003977374351372) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 140750776631366) (lf 15101321431) (lf 15101321431)) (lf 3375437))) (node (node (node (lf 13221601413) (lf 734172511369134104) (lf 13221601413) (lf 13221601413)) (node (lf 15637815461) (lf 100067235512366) (lf 15637815461) (lf 15637815461)) (node (lf 48933703852101) (lf 108861718052886) (lf 48933703852101) (lf 48933703852101)) (lf 16040960235)) (node (node (lf 95117487743115) (lf 954868679756505152) (lf 95117487743115) (lf 95117487743115)) (node (lf 106114751766673) (lf 10402988040) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223437) (lf 108864805060676) (lf 6510223437) (lf 6510223437)) (lf 17249001717)) (node (node (lf 46732801187861) (lf 7822230214356251344912) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813337) (lf 6789140484234552836104) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951382) (lf 108863463030854) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3440927)) (node (node (lf 84122707067016) (lf 95667980976156) (lf 84122707067016) (lf 84122707067016)) (node (lf 516143) (lf 1062926485121859596) (lf 516143) (lf 516143)) (node (lf 942181) (lf 1071986461069115480) (lf 942181) (lf 942181)) (lf 3424599))) (node (node (node (lf 13355786375) (lf 1008913529116033048) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 123156980039726) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 1153029266813255702) (lf 128107132035269) (lf 128107132035269)) (lf 16040935654)) (node (node (lf 7527046286980775231620) (lf 1008918473160097859) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987412517) (lf 12349038648) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724066449) (lf 13959364688) (lf 114912724066449) (lf 114912724066449)) (lf 17248985325)) (node (node (lf 117108525670533) (lf 6420169582758764707864) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288703129) (lf 7674728314962298044424) (lf 106115288703129) (lf 106115288703129)) (node (lf 761939) (lf 7305793459875714990136) (lf 761939) (lf 761939)) (lf 3457325)) (node (node (lf 990895282651873420) (lf 7822338307344378200092) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151800) (lf 127552879132686) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1925315) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3342711) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 7896017206044386557996) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289221) (lf 1062927584633487374) (lf 117111747289221) (lf 117111747289221)) (lf 16443547813)) (node (node (lf 9731907719) (lf 819749701120606252) (lf 9731907719) (lf 9731907719)) (node (lf 8707655931444491223180) (lf 117659958689846) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 108862791794726) (lf 44535388872717) (lf 44535388872717)) (lf 13724904574675183108148)) (node (node (lf 44531361882121) (lf 6715299469142098378768) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424759972) (lf 140751448268880) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 140749300858916) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3547567)) (node (node (lf 100615582834823) (lf 7379562404179991855128) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564851) (lf 140746615881736) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 140750642413636) (lf 6241820701) (lf 6241820701)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 900809545336029200) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298439) (lf 7896125292435443646508) (lf 127005875298439) (lf 127005875298439)) (node (lf 1035945575395639430) (lf 135249863294996) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040911047)) (node (node (lf 11476770955) (lf 954862087988478004) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 116561655005256) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707800064226900869260) (lf 16376004724) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1684411689229664342)) (node (node (lf 936845489248256136) (lf 7379472327789397770256) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 100617327796375) (lf 1153003977105915912) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 936839987864404006) (lf 65426915254295) (lf 65426915254295)) (lf 3277079)) (node (node (lf 48929945346057) (lf 6715389547731715719196) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058221) (lf 101164465455116) (lf 12685058221) (lf 12685058221)) (node (lf 193520556802136) (lf 1044949469739286608) (lf 193520556802136) (lf 193520556802136)) (lf 3490125))) (node (node (node (lf 1105927) (lf 810737553325326360) (lf 1105927) (lf 1105927)) (node (lf 15637815433) (lf 7896071250339426730030) (lf 15637815433) (lf 15637815433)) (node (lf 48933166948361) (lf 130851950936086) (lf 48933166948361) (lf 48933166948361)) (lf 1941613)) (node (node (lf 86321394720901) (lf 1008913531800387648) (lf 86321394720901) (lf 86321394720901)) (node (lf 3691421747) (lf 85221278679048) (lf 3691421747) (lf 3691421747)) (node (lf 794705) (lf 129755526299716) (lf 794705) (lf 794705)) (lf 17249001657)) (node (node (lf 99516071190675) (lf 7379562399781945344016) (lf 99516071190675) (lf 99516071190675)) (node (lf 1405158271937331224) (lf 1153011673687425032) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 48934106603593) (lf 1044949474571255888) (lf 48934106603593) (lf 48934106603593)) (lf 3178789)) (node (node (lf 101165338624136) (lf 8264952078723155656732) (lf 101165338624136) (lf 101165338624136)) (node (lf 105565935550638) (lf 81373390077966) (lf 105565935550638) (lf 105565935550638)) (node (lf 843843) (lf 140753998102616) (lf 843843) (lf 843843)) (lf 3277145))) (node (node (node (lf 11208417415) (lf 774708756574732316) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 105565196386356) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747652) (lf 936831191771381782) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16040902830)) (node (node (lf 139279) (lf 963886881576763476) (lf 139279) (lf 139279)) (node (lf 64325255864341) (lf 15838961772) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329734800) (lf 17181573200) (lf 123159329734800) (lf 123159329734800)) (lf 140753327849660)) (node (node (lf 7822122132367603810436) (lf 8264843990133075312664) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 8781532959386884407304) (lf 12416622745) (lf 12416622745)) (node (lf 1558312547454173258) (lf 936849883469054008) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 3408175)) (node (node (lf 19193643022) (lf 7896161312436369653788) (lf 19193643022) (lf 19193643022)) (node (lf 1597507) (lf 17181032462) (lf 1597507) (lf 1597507)) (lf 7315726437) (lf 3195235)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 7527091331768779194412) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 6789077440436839301140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7986815079)) (node (node (lf 13490004103) (lf 954870334929666092) (lf 13490004103) (lf 13490004103)) (node (lf 1433647) (lf 109964048269376) (lf 1433647) (lf 1433647)) (node (lf 100344827885064449117683724) (lf 129753513033766) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16443662517)) (node (node (lf 1225023080250834952) (lf 7895891089861657165840) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9002857885867424645268) (lf 76974940848136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206597) (lf 891802892078989348) (lf 134705007206597) (lf 134705007206597)) (lf 3293449)) (node (node (lf 118209782145159) (lf 105563317338136) (lf 118209782145159) (lf 118209782145159)) (node (lf 855787295240175770) (lf 1153051256106614792) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843421) (lf 1153051260133146692) (lf 1843421) (lf 1843421)) (lf 3506497))) (node (node (node (lf 2483200005) (lf 954842291477438480) (lf 2483200005) (lf 2483200005)) (node (lf 11208532105) (lf 116559775957036) (lf 11208532105) (lf 11208532105)) (node (lf 57729259987013) (lf 1062930883168370708) (lf 57729259987013) (lf 57729259987013)) (lf 15503777959)) (node (node (lf 24740957888523) (lf 13087703092) (lf 24740957888523) (lf 24740957888523)) (node (lf 11879702701) (lf 8265096220299510841420) (lf 11879702701) (lf 11879702701)) (node (lf 7449747527) (lf 108863999754296) (lf 7449747527) (lf 7449747527)) (lf 1684411688424226870)) (node (node (lf 10134659219) (lf 7084333429808762830864) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 108860778528776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12617969311018801217558) (lf 8707908129171172032550) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3375389)) (node (node (lf 48932092846101) (lf 7822194192156302082076) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548461) (lf 129751768203276) (lf 1548461) (lf 1548461)) (node (lf 141302345474257) (lf 140751447720016) (lf 141302345474257) (lf 141302345474257)) (lf 3457359))) (node (node (node (lf 4764803079) (lf 878307490654584856) (lf 4764803079) (lf 4764803079)) (node (lf 1044931881714614408) (lf 7896125293534955274286) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729796874249) (lf 828759098526203926) (lf 57729796874249) (lf 57729796874249)) (lf 15906726061)) (node (node (lf 112711552868493) (lf 13087801408) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170899) (lf 96766419492876) (lf 12148170899) (lf 12148170899)) (node (lf 44535388905489) (lf 114362497499206) (lf 44535388905489) (lf 44535388905489)) (lf 16443580601)) (node (node (lf 117110136283283) (lf 7822320286348798918672) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107974297) (lf 891809492369981448) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106505241) (lf 134152230699096) (lf 48934106505241) (lf 48934106505241)) (lf 3326245)) (node (node (lf 1286173) (lf 7896026204447548293148) (lf 1286173) (lf 1286173)) (node (lf 1441187619047702584) (lf 90169483231246) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 1153055660595642472) (lf 1925349) (lf 1925349)) (lf 3473755))) (node (node (node (lf 13745036271623) (lf 864780749122306076) (lf 13745036271623) (lf 13745036271623)) (node (lf 11068316684945203691532) (lf 116560312827956) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044949476249731208) (lf 140747555405846) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7315726417)) (node (node (lf 96216999387275) (lf 14227767363) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593337380) (lf 2097275) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 16375513176) (lf 14430150867) (lf 14430150867)) (lf 17248821441)) (node (node (lf 7822230220957885309060) (lf 8264916047727113371672) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515673) (lf 8560181037701221892104) (lf 1515673) (lf 1515673)) (node (lf 1810587) (lf 8560181070686570725444) (lf 1810587) (lf 1810587)) (lf 3424565)) (node (node (lf 417827) (lf 117658213859356) (lf 417827) (lf 417827)) (node (lf 680003) (lf 1071953477867782158) (lf 680003) (lf 680003)) (lf 7315693637) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p24015 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c6a64fc6770ff132763d5881b0e311f1e40c87c699330f1c1ee4c978fd216da207c3f9081d312640d87aa97e307ec106491f80d602c248bc91f031e245a5f7c3f90bf611442074be784d60e7a5edc2f30bfa00fc10747fd8bf61154321478986aa1d8440d87848e771acc37a470f827e05da078c4830b221272076c0ed002603c2385c5410b6d1c1e2d18413096919ce1e6818903e918ce1e780fd03ed15ae2dc854187c2128e3f787f10f3d127e24f85710945147e2c785610b6510de2d286a50df110362a083f58e221d3a0bfc5a90ded05e60bc801502fd0fce1fa839107e50d5e029841a867b008c00e810480af01e402b42b1858238aa085c8190e75015e20185490c7610da004c60d0831001e02e805f00b2043c0038be91956325c02b8008810317f41064007821e016c02e805900ae001c5ed8c4918960026154810a800f045c087805d00b2015c0038009195a2fac158810a8013001c03f8081021e017402c805700120ac419e8ca10c6e15ac730846319290cf602b863f048e3924085833d17de2fcc5fa861f1cc219cc231864f17ce38ec5f842b185622f841578ca085630aac1548bf280132f8c6488cb50562042a003c633022e01fc040810f00ba016402b80090002001c6568beb19320aa41238e4919e20ccc11d861d198232242fe86430ff61ff4383870b0eb21e24106835704ee0f641694007821e017402c8057000e1034387851f048e042c5f7470f9cda327228fc2a9048e2fba206c0070102043c02e805900ae147c206810b17c1103608780570c7e042c206451f800e01fc040810f00ba016428f856b193d147e154863f00ae1036730846317ce1c3c11d8bde800f100c03f808100ba017c02b8c910c7e39b421b8e61196232bc29884630c3a32a4387840d000e3214284850f184e32dc09f8051062605ec73c819b1c9d146e28d851f0b1510360058001081939ee172839e9ceb1ab43734e7185ba0d02732c7d70f0d398e40d87f89cbf200c3c4463380b6017402c8057064218cc7318bdb1892312c1548e488c670c8408b808100ba017c02c80570012000466f8be91956325c1548203047217742f2861b0c7218cc11d8ce719c6321c2fe870f0c86397c3fd87070eb2083413b827d1cea3392731c10f00ba016402b8e7b17c2398c085456b80ae326c7368c9d0806043c7328ca10c6e10dc2a4856b0c3e328a731ce7b00ba015c08b8c9900b22f8464d8e6d193a324403f8081021e0abc6508e65193f398c2318e710cf2327a732c0571cda327430e8403021e15ac21b85dd0bca18ec6518e65092212643878c9f19060a34333456b80ae39b464e85fb0a6215242b58ca29cf70c8408b805900ae392473d8cad05522faa73dc0570642392431f805d00b239ec73184631cc139ee19080571c92020402c8e7905560aa4123823b17e62fbc3878bde9cf318fc201807f0102043c02c805717c60ac47368437196a32c429885490bf618746578cb90ad73994248856b0c8539de27f858a9ceb12ac3334e7388ca391a738c4ab09e939be73786428e6320743984e6f8fae1fea0a8c61900aa1072003c511000e00040a847d7903a1d622b5c7fd0e1613dc3eb85b10ad539b62348e478c62398271bc141073d1d7e028831302f51c3e30e85fb001200047238643018a200410685698e1e1d7a05dc1dd017510362fd86431c6e10420a8c569081a1f5440e80c30e62054271dc4991c7510c620184309cc3100c2194e558806398238bc7550b721c5c3f9474b9caa1d2a735c4c71cd31c4c3a84e678c9e19ba732c61f1c75398e5f38ca905523252730c63f0865397e6678e491929397610182389cb704fc0d04e5989da170a6f8c5a11be1395e13582bf0571395641087e69ca705bc0ae802c9ca305640b4802c9c9f32ac7248c9083db169c0f64e4d8b46149a725c403086d390e0ec8e429c93080c31f82389c8f187471d4e458bf617fc3414e4183b239023ddc8210f751cce40187328f9f20743d247cb90421f2a3dfc72b0fd11c4e38987be8edb207c3b647118e221f3a719c1d91c65390e2d58e41876607ba3d3c7a70fca1d7225dc5a9097510360058001081a15a43d2881d0fa937ce2d58df29c7f1dfc40c87429c6716b47194e3d86f619343744e3b801600042fd840f1c73190c71bc7a5103a1fea71ac1dd020938ce1e081ee9c530b147144e3184d60ad2717c5e70bda19ba716c5dd0bbe19ba402c713100938ae1d883ea9c530de41f54e2786de37d2712c39b0579388e07181ee9c430814103839e9c3f09ac14c4e1d877e199437c4e1b8e261ca408d47418f361cae40f87408e2b1c543954e1984220edc1494e178f361df640f877c9c2b13f42a04e1385ba384613583b7073d383e1dc816307c938360f781eb077205ea705c36903a938260b581d69c0f185420f47f58eae19de40d87608ceb19d42f286768213042400d810a8f431c5c3d0477b8e2e1dea382c7050fea176a702c3690136380e0cb81d48eeb20843ba4e01827e00b26ffc4ff0a5137f61e483e11bf707dc6fcc7991bef20843a547538fe21d4a6fac3af07d537ce0ec80e51be30ef40f74def878e0e9c1f080c10f3e079c3a3c7150e8d37b626b85b883db07640b281ec87cb07640f643e387ca0e041f14deb8b260e9c0f24de9879207d26f3c0af03ad37961a883c507c5) (q (ReplayFast.packedGroup 6 0x17f47374f198fae083a76ec06f1db91d6e399875a9e2f058c1dc8f158b560f9276bc0691d051eae0218411041e14243d547838c460882197c7090f060cba25ec05d1dd912de25b857d09792fbe31580670cee3b5c11045218ff61f3c2698bee80cb01942904f138d3617d2788c36507d50a261cf80b78512194c05b4f0f8b6e1cbc3f44f0d85ba0c52742c2e51d093c2e13985f49e1314dc35e42758a46108205bc0b704e93c1e36a85c89e0b18b474e4f039c5e1b323eac72b1bd51e8e03187d48adb15b43d146378c6e392a780c5fb0c853bfe3fd86429dfb1f3c3fd87fc9df717e43214d1f807a347a1a4c39106913bde0248ee78c1a107276dc2dd062d3b061d983e49d73160c2e14eb58a46381a751c06f0861388e0378806892f125c2074e0d80d6068a409c8131911347e24b8bee9a37184420e4821819a00b240fc70107e5206e2d081ea9033160429448139026347c21d8d1a9027113c2218d18901318fc21a48078c6210d2401c05d1d6920062268eb88fe3076475147ef83b238323f2c0671d811f8e2008ee68fc3112440045d3864e3b6a0fdc0630ba502060fd808081e3133c07847df8b56388a105c1fb0415083e0fd820e844b07f4112442787f6109a110c1fd04411e8e22a8ef68eab1e8c3aa47498f461d22396c7a30e591e3e3f8878e8f6f1fc43f747978fe21eda39ec7f10e791e2e3cb878a8e1b1f9438647ad8fca1eb23dac8070f691ca640387288eff20643bf472f903e1cba384c81f0e1104f640f813c8f63207c3d8479190421e423c0c8210f011f7640188128e07206c381468790121a1a2bbc7e30aed1f6e3ee85768fb31f7c2bb47918fb215da3c7c7e10aed1cbe3ed8576871f1e441c747098f1e0e3a09ec72f0279003e384800e8e071c0c007470d8e1a003a40ec1d910393be631b842e9d97019c765431f88060c7a74fc2011d3d0836300820c86af10041ab42b187a60ac2004c401001137c60ec8df08287076c0a14275840a09d2247c405091d07a60ec81e883d707640f541f183b207c210ec2010439106e200841a884310042104435880610d2173c20705cd1076200841c8833100420c45498c761522724c07b1c91054620081509c3b16a470e4ee7895a1072761c39b07320d02111c62303fa327c111429d827e3b0a14bc297072a0a72759c4671cc11e4e2bb838f0f261f82758c06303fa3b9c7588eb29d77115475d4ef780823aea77ac1750046039a731c06f1c2718dc73047618c421d847318ea08f4b18443d2481787aa384a3c9c7f10f251eae174817a8ec307f41fd87610f56088c21383210a62069a198c331073d0d661ec83588e73205c39c4c9f993e190a752c5ab1d493bce3f487c5903e1f1275dc3f90bf63aea390c05d0c861c847764eeb8e820f6a290c3fb1dd51476290851c88230fe42084ef183fa088a3eac1fd0c461f52777c11101193bb601981bd011d3bae29a84269dd31fa42d948018bf23a82390c8010e413b9e09d81b30321150e2a385428a93100c03c854908693b962d185289dc718c4219c40300de10ca76dc05d0c523b6a3c6c8210f1a0e3a770c32103493b0629a8ec08c1318240484ec187f618ac76083251d953b7e32680b09dbb100c318846d08653b6e04986850ed31af440b87688a5f1b2c1a2452b8a5615ec2974ed58d96154220fc401083d3b067608426903b169c0f5473590361cd22e9c5d30b9a1f5619282228f4b10040278ed4812707f4049456d8f4a144440e87d50ad93b6609d81909daf0a7c0834ec19d821eb276ac4b10839150e2a1858a9da7066c0ea48178f2e205a73fc0b50246041a001c0030321024e3148e7e8123193c3334001812200040494ed187f200dc2084ecf8e561d32650c273073d1afe65087a48d771afc2ea86ba9d9b07f4314832b04453b2e0fe862b04453b2602981d29d8f0abc0844ec58ffe190a761c30d02f53b063f287669d7f0a3c25880ea8bef17dc321455387f2180c28784108aa315442c085529cab01ec72a4ebd89fe153a75dc5110821381e2008e069d733a8402f87ff0e3f023c1a3c7e50e3d0d161a28397068d2f6e0fd8bda9d6f00440d14eb583fa0884715808e9d67188c0318222885f100c2174eb18eca1cde4018736863f01d42194173842a05cc18dc31f07260c6a757c59b1d5b16bc2e147f782ca169c29445db8bb61adc3fb881d102106a60d48c29037a330a0d4c1bb038230ba0d2c1a9003a0692755c3c90e153aa67548c2f198606c46294ea99d5230a40dc8c1c9d5306fc0d98c4c9d4f04fc0ba4ea580460354706476f900e1dba751c1eb027e38323b9c7a30ee53a8631086429d3f186410e451d8a3a162a74ec64f0ce13a6e05a80e69d330f5419f4e97827e068a608c4db01f219b46084e95818a27ca400c797100108360fd803b04fa08326adc13f02f5356605a80ea9aaf35646ad86791aad3a360ae8e8c8473080c31e82389d271c042e44e918802166c2ce84209d1f0b2c2e5c37b07e517262e585790b911e561c787a30f293a362d383e483df07640f74e8b86f60faa744c0b501d13a1e0ee81d901d13a16280868a901720744054e83816a0412740c20504da00b273fc327044539f61e983ea9cf30fec03384268d2f1a5c406c75b10062032727c2dd073d38ee10186390be938ae33b87188eb302343ac8ca1903a) (ReplayFast.packedGroup 6 0x10340fa411d83ee3d5c08e506f877207b2836c18b03e938562aa8e149ec30f547b0506b890616542bb4fb38d5a3eca834c6a70de53e6615a82b9016a3e62833c4e502351c9608d87251bee07da832c5ab03dd418e332817ea0c3030c0f3505f809a0a4410e47d189fa1f4429f4801806a17f4400468982821a223c1c05d0f051eae3e787d70f5509d602982749dc711cc77144118086181c208505d95ba0444572505b85f6083a82cc0111cc1415e209847ea07f0c941114bf186f2096a3aec0430c0e2fc238fc46f207d010602081bb0e3e1d72020c6070081244648889150296249a488c14f029a244282ac5fb081d414e231903e9d3b0d841bb81a48c7318e41558e9ca0a319bc15e431d8d4e0c72820c52320811d6e30282fb0eb5413e09884f4929b24c4064894ca09b1fd45f847598eb22fc2825cdf907bd41263b7879c8927124c3c84f55836e14d47aa503b8c220124238903aa08f1a6c37a50438d361a2a80fc4a31bd92c4e1b08318961f014480f4845908a15544204b0b9616110422b8b1296172c2c2258b0e9e030d1c3ff8f009ccf184482146358c6a399a822c0531d4d410e2558090884f017c2135041862605f271dc64f1c751446288888aa07f184481d503d8bca199a30fc61f0c8540ee255841ca0730704047503785ea0c9c4585035841a1d741a380069db3016c0d78ed8a0670f241ef5031825238d2817c18b03e51cee2d283bb0e7540b606481e6a057089c1b48262a05305ac1b981d29ed7133c2c880c903ce3dac35850278c22183c2925025840a080c15950238b263e1a810ce3300963fa280fc3131ff11ac62c88fc68d431a8435885f4a03b164c80447d1898e1c4c3e8501b8b26406680490178f7e16da80ac4d92027164c80490118f7e16e2807c74b0b751cb639687f2a01b161c2c1854ea01707dc143c74b0b6d0a0e1438385050540261d680c103cd401e2d386fb0d4a400a802c5a10b89400e1e086f4a00313f42ac85189f9b16b47e64fe98b5a3fa27ffc37f058e0aea7fec16306353fee32086e69ff3185c10e4ff78b5a383a15dc22904b50ade15d8399056d20760b2881c9fb70ee47ed4ff589fa1e427f9c2270689142e28587909fe306640ea4fef8b42383a7f6c0dd1c653fae37d85c89fd30f041f24fe7878238cc257817e9cb7167c72d4fe586fa3f8e37e83ee9c530f4c7144fe1876a1bfc7ac4fdf86fa1c041f74fd786fa3f5a7eec3b50ded0a9613480fd05490fae1e982c907d53f6e0b181e88ef70a943bd84c89c4f0f4c7134e5b8dfe1bda199c33300ee396a7ecc6a7062d1d4e3a982a49edb0f3c07e866d090613447b64f7186f63dc23bcc66d05491d4e3a987789faf0ecc1f74fd58c2e184c37c4e4381ba390a7e9c2c507e13df61da86fd1ef9389e1648e269fa309a41424fcf80fa09827e6c3c10ded3f2e1e081ec9f93051428b4fc7890612822e3c5af0b8d3f1637d8f809f8708cc74c4f1187a23c4240fc37d103d3f061d88fad1f2d3efe37e83f281b313c42ce85c2819f0364067802c9f7b0b34108825a9f771a947db4fb98c22107a7dbc3bf0df6167c37a4fb58906126a7d9c16b0a513ec62d08df107ca012c069815500593ebe2d083e48287140c0a147c98e921f227d6ce330b5a0a3c37b4fab82c60c627d4c2111f4a3e9e37782949f4b084418b4f7b87620b047bd4fa389fe15327d0c0db1c653e7e2cf8f769d73120c26444b99d7212e27cec14506353e6e0b583189f3301cc0164f9786fa0fca7cac4f50b913e4e3db85b29f23037c14c4f8f9cd21322781c6351e053e361e8836707d53e2e1e8836707dd3e2631d842e83f3063c2128e6b03f13db67b684c89f0f05240f24f8589fe14927c1c17107c93e0635386f49eff1a9437a4f7d85923dee1e983f09ef316847604f778b5e17127bac59b0b893dce1bc8f7185a20fca7b7c2d10e02172a7b6ce6903f11dee3bd87c09ed71ed43a24f6981b607ba7b3c5291ecb14947b1c0531a3537d61e8835b1be93d8611382b29ebf16847204f5d8b4207ba7adc07908613d661e8836507dd3d5e394875086630f5419882bc9eab0174225862b011e32742134e2383923a5a236c46d1c453d4e79a82f51cc91e9e0218f350f4e154a700c0711c013d4631582209e9f17f401a871b0e321f5c33b8081041e1e0c1d482691e9d001e047800700013d3e311805d0f063bc416b83cb0e121dde3bb82a49e9b0a7c0844eed80ea384a75dc0331dda1afc75d47d98e261f627a5c6230c851ff631187fc922703f44894f498f320f827a0c2f30415186630c8f408f57181c3d546898d120b9a7a3c04f08353d1630c805508413d0e01b808e9ddf00c402c8eee861704fc185817a9e83015420f475b8eb6083a154c2a91cfd3b161a38ec49e7f183423787e29d6b014c75a47e3809e1f8a79ec4a10f6a1f6279dc07b1ce53cd617a8f349e7301e47234f378c0e103a796c6311e593cd6302820e892f181c24b4f3385ba0d0a798c20f1ccb39941aa475b8eb6054a312c62504413cbe312805d022a0a8c0468e2b04413cb6234831e80830104179820e9e57018c1928ef09e333c643fd4f2985ba0f541a14f278af2153a792c5dd1cc13c8e1db8e1e9e4305ac6ff4f1f832a050a78ec5810b851ea602186071e3a0bcc2b4c7a90ad2083a78ec51108213c6e3118e6f97b6))) (q (ReplayFast.packedGroup 6 0x2a2255fc0111d35125624a8f368967168c25949f387962a623a9c66d0ea5230e1d69077157d21be07b91008c5b439413f417394020304521406d86ea0edc72b821102e6076440b85ad0d4e1be432f8663224e3ff47d2806d11ae230c4f9886e80db0b7c1cb820704d60afc87e83b704220a4c0ec806d1f3218b47084e5786ea0edc0b986a70422449c7fe8fa505ba16b437c8e1d1566195c72b83e30f3a20145378ac709ca42aa036c0d3051e01b40164e5793620d4454c49f3a2720d4465349a79f5a32ea186c30d1fd105ce1ba81730d4e38744f984e5226e449c4f4810f1f4a0b744bb910482e7450433186a71c3a043c4d3913f06ea0edc1358211057e0a4c7d28173072e0b8474480e9225a395a89fc9a7057e0edc135821105261a9c89b837504223e9418d82df227d269e1ba9143074e1a9c70e91371f4a0b7452683e10f321e6c6fb872b134e2a3a8a1d1410cae1a9c70e912704222a942cc80c3219644940a28375063545063539137076e1be42d2837504220edc7d2831b21ae0b7c14d913f809605da89ec4fb19ed44ee32b90b0934f0e9c8308673134d44ce2cb9132a27316b4719828f0df144de8938a3d156544d62cb83a72267052c0f2513195da205a897c4f719593f0e0cb8fc2a25b0acc0138e3aa24f0dc4893512b82964002894c4211e8a013c14950fd876e086487e51278dfa3efc1db83ef072e0edc353905f051a0c5a892c0c303c5288e28286c30d3e288a891cca5064e3332890c1b31651447e07c8bf4a23b32445f182a319692ba65748ad902222b82182c305073d446e6bc8c7f223306d45cb51178cae1a0a87ec0e1052542d62d390b4a127051484949e187c60f841d3897792ee0d444f050e9874e0e944e05093817a0782547c9e1074e2a3a7d5c6ad02d60c6a51ecfab1fee290c1d283bb0d4e0ddc50080c121261e6c8748a9905ba0c6418b8a3d04121d143b7827f07120f82874c3770d4e290c50090930f360e9488b50cba1961d12849c0c1074a0eec395876d21fa28f48494fab87761a9c1bb8fab02c616b47fe81f105221be27d5cfab0d4e3874563837721d2043c50080c322322a6440b8e8715b944663538e1d158e0e9c830872b0f36445e1e283e09f570ddc88b82dd0d4e0eec83f8fab063205145008a6f15960e9c1e3859721c2079288bcff7149a1a9c1dd8a0114de445c521826901820e9c1f08def0f3616343b686f90cae0a1288bca01074e1a9c70e910d158d444e26d9112a22b13945615113a14e444607b8e1aa21f1394392510da1c24182885cecf20c144260608bb4a20f085418a4a3d828a05ac0f281e10b2e030451e510589ee330287ec5a90b4a43f2849c6f90636195c84951038d664272880c4db02352ea607b8ba8a1ff059c18a50fd874e2afc8309077147143ee2bd854ca1f309c41cf50f7833210ac2a84f99872e0e6c7cc50f584120c6a867c207219d43ce26d8caca1e337dc8624f23817a195c79150c981ca4322877c0f51399386e70d87508e2b1c543b850ed9bf207d2875c4ff0fed43a610c8167063501b612e806d04c9439e07a83cf03ed43963b78744951f27848308a8e82b7056c0b6802ca1c70e6c15a50e18e820f8286fc027020943763cc90db9bee18ca1cec39b072a0e7478550d9831e26b286bc39b072a0c5a54ac47d095611ea4c9c99303162a52511c2e10d151cf60e2873d0f3d25fe511835112fd43561db81710b4e07c4148831aa1a70f843cc90d19bee429a867c2df0059433607b8ae49c230edc7088e2105c217d2850c5a30826428429247538c660f3c3a950cb8f6a42c2864c5ab03e1431e0ad802c9e173884785839e823b03dc08e4a4d878e2932862c3c9214d430e3a083e2949b0f1452650c185c20e7a55fc9f920c22afa85fc10901ee2f8a85ed04b0ce542ee0278420a17316ac67b84af03dd42de27b8cf686070c0c1cf50b582e207c2859c0c52163134c7e350af8fea3bc2856c3c903ed42ae3368680a15303dc6fe4299877a039414c50a781ee07da852c7a107c119560c081d084df09bc32a4f8387723e0a851c18f03e942862c384b2a13f05ac295509d882614aa84dc64d0dd508d62fa9091046a0d0284cc2dd1f49425e3d0909587920f82849c2090505424636286c90be9423e0628284a11b01f408f508b89421e5e3cb8770a0d30ee41f241f9879a07e27b5c3ad1ed540e602e9038a06b00ec81a4ebb88aa3aea2b6c4550ad93a960098ea496271ab4589505b8c0a416a7f2c3b51fc91ac626786b09f570ee47d54fad877e3eb27c3c3ab1f0d001e01880069f4b0edc7d244bd88c212f27a0c03f1e81125e01d84969d7f013c75f46878dda1a1a816c3ad2059417e1dd9068855301cc1544ec782563b1a79bc0431e6d3d460338f50a06301a4818433383960cca711c06b1c453da61de8f689f07169c7c147df83b21f7a801c3b303d91a26309905e860f0c1c34442758c2a09d272dc3b51cb53bde2d6900288e711cc77b480980f6202274fc0551d3d42262c884e10b7140b62cc902ca10f16641ef8741205942160a887a50525420e0f7902101d542060b781f096270b740b88b12a0ff0eec83ec16b0d660c6283dc2271d3141e61d283da8c3f1fec30f50778b2e4022830c59920c13ec61de8fb09f330b7c7cc507581b63f6a839c7e70b6d41c62c985b6881b) (q (ReplayFast.packedGroup 6 0x42ce15f8a43078219545658fcd0cae242c487912d158e1654859514787b2451a8a5c2d7229528661d183a514310ad61ea822706d6011c516839d0c120ad28a7c28f05a5453616b83db0f361df48a5c7470601137e26f811ea003053480049f393e62aca364c37f0d9145261b5907aa28f3eb416949f393e609fa8a0c14506011c5638a828493e70f044e691411c6602f44f991128463191c04d823104c145161a78300a287004c011817aa2830f047c5513f9fd240840bd512d86d61b261e0817f0d9208be32386e8808f0dac323822f04c60974023821c8e131db438482ef0501449e1d390a8a0c70efc83150f3821e13dc879510ba216429a823c3bf208d44361a6904aa19737e43c650ad877e0e7a851c025003e040a083c023003a041a71fce3f1f0d09fe13f90cb21462acc0368a851402443439f8df7215a2a64393834d224d42b655982bf04d63d8407990aca21b0efc0368a85075627048308acb221a2b1a893c06d150a0eac775510d8cca10da718c2bf044e0f54718510788d602c276fcedf04b543e62f585f10cdd43be01180e8a197428c5378ab3140201b454283ab21570f3c86950a39f3a09fa7dfc3a707c13e761658f7f86f63efa55fc3a722192a263528e1c85ab0b5c1a682d493f305344fc4a7586a63bac7c34a3d8402080c12e43ed86ce0fb232ac5a51efd134e24184d309910d0e3368a6e85db0b8c1a1427f94862804176827f151203041d683c907c21e6c39581e1028a1e646fb8f9d06fe1952393c3c5153109fe176827f01820eb41b58a3d0e4e0f241f087990f3637dc39581e1028a195632a81f4947b01b454247279f02043c0368a3c84ff0bb406083ad00da29d48518369157e03dc88984db0712046c13f8726957f043c5db80f7157e2f92851c06d14ea26740a481e10e8a1ca44375079831607127e9c44b0c56200a7cec0c1075a01b454c8a85156626c41e2912d029241e43a081e0945b097451682629f032acc1a989b09e271a943724a3d947a26c2364c6c902fd0bb637e82ed1deb0ed44e64e958b3242c24e6c3d31fa50bb61768a4282ff16a40bf86f50cba198478942ed939a01b45428a6f01ee0f3c33682ec9c9b19b426447778d4a1bc213fc72b0eda0784179827e85db09a41768776947b052451e42ed81821cac1768573201138a61e38ab293e727cc53742ed875a1cac3b6870903c20bb413f4e118792444a6f7cdf90d252a965528f60939b2734877876e954b0e6c83d4a0b94161d0a547c34d153128f65db8c2900963bd2516c0471ff127a619b82b293c30b8c1cf42a7854e3b0a4e0c3ab0b2e053c0f2478d878a0f7a3bfc04502e91a4e1e690a285ff1cac0f242d587b6385c17f42178efe1d3a0b9c025002e03a2036c17306c20eec03682d502e60f5416e81d91942388411383410d4e0c5c10b890f212101b60b9836100d908562c184b480db0b540b983d505ba0eec036810f0d261e3483d822706821a9c18c83170402085c10a870f0b4a41dc4f48add138219744f049e987aa32844f0d09112ef101c200852491af0eec7c0478d821e01b416a83bb02e60b741ea86931c5241ec8558a3d032e064c46b88d50f1a00b456e90f88d2737bc70841738d4e2a3c349837500da3a547198173176d1e3651680c113d11a4e1dd85a90df2195c03691071d2a38cc349834b0f1a2a9487483c912ee278489380c10f360a0c39582091f3a0782552c06d220e1a4c3c68e951c6627a4544cf9915112a3e03691071d2a38cc34989c106ea2edc3c68aa5079244b4547872b1c992a960368e951c66270488389e9154a166432d90cb205944de08a8b38a25b0d444d84e95817a3a5454c51278ed61db46fb879b13c226743398a88a20f0b547f1c3d30d330eec1b88fe28d27441c51e8a8900da28f45168ff71f3227a22e7c6990b9e1a4a883c2d5220b0f4c7f25101874a0a0287fc3a5050943f60088176a1eb0c640288316a18f006c00880eaa17f009c00c80e69c23384407381dd073d42ae10a90fea0ef0eec35985a50df12afe55f8e82a0d310946704f9981823a52726c79b13c11aae27f821b882639320b6c16d04360c6a34fc2dd0d561a7c11a4f1789fe3a6e2d184130a493a5607b84db1c363a261e690a69cef168c6ff4e11873609c40738def8096441a51cc5a31ced0b561ba82d4938337bc4e080c314710c361868ef69bdf030474a4adf8e5640224bfc5070b151e364bf8a2c85ab01b408782d50f19299e1d283e085ab1bf416a4a618e9e282e08581c48fbf3e0c1dc81d90b563c5c3ef8ea5218e41a20b8c6ad0b4e05c2461c3e717c51e36169810f217d185e18a861706310b5616a86a71ded1dbe13487528e8f05147f4462d862e0e7c1048267050105c60b88dfe82333d5c08c42d585aa28021c7c04502ed0b561dd86a700da043c4618a6f05a6282c1d680c104d2384431682d514c21be432b82850ee21dbc3a390090ae61e341e3838e94c309a406083ad021e16342d48def01da2b7c3c64a0b80da290a461c6fd00da282c1dd86a70e761bcc37a86570b52230c5214a0b8dfa01b450580c107761a9c39d86f30dea299c32b858d0b5241dc8658a6091870eb40608269118643941424e5780e20682708c3ad0e7e1dac0f08e1104fd18b61d68317063208240a2862d03c138460a290f48f1b0b5416e878d0796) (ReplayFast.packedGroup 6 0x3b8c017841f0a1217541aa81b9223117563c38785101619dc2ea4aeb98f631fc22e8ee3166d2b86244851c805f00bc02991d71ea500ee570803b087215248e386d10daa2ebc58e8aeb163206e479d8b0316122b6412b8aec96130c940188f531612093c5804baf887200ec647803b087218bc82c4ae180763cfc36a8ae11e762f22570cf3f0daa2f448e38439007615245d781b915c21b445ea8325191e00bc02a8f53178d323e5e5864b0da218bc20f841d0952129428e91ca9797151c7c4403b9e7e1b548ed82571796476c12886d51a2200ec6474d118c9610e48ed8049083e1b5436891c723be344428491c4a3bf094436a8c8ea3b7476c36a8d03089633b28eec10f09e9476e36a8b4c8f131e2476551d9a3b2476c6d784471b7d476e225845d1b5147665cb8b8b08862e0a8ebd1d7172e06fc59451d7838206ec6214f2b9e5636a46c3844f1b5d311e17982f5188d47566b18d53087a35328e9c4571ac547466c384571b5d473e8e78b79172e113c5c551cfa39e117422b8d8ea39f365c2298dbea39b47345cb84411b2d473621e844b16f13cae7958d97087636fa795c42308863caa8d6d1ad1a45472e6ff842ea39300d40464e798c5639e28e3c6d50db23332795cd8f087a36a26b9cd731b4234746378d3303720c9417a83548bab1a542ea8f2aa38b0bd48d98f34901b203410751c3884a2df26b7cd751ade115c5b251c180de39b28dfd0e11bd546f639591bb8fd237b22c3c5870afa14927d1c5af1f4546e62c085c092bb168c29244e789ce13ac4ae50fd803a43f28dbc441036a36bc2a48c7ea36b0ebc8bf83ee9f0b166c7c251af8b3646ba8d9c80d0b9d46c60f187bf0b6946be29285810b8946b6690843d1a3946ae0c483cd050d46a637d8ef6a34f1bfc37a51a58b3637fa8d1cf871d9e41b27cdc2dd06be3e6a8d0c6fd1fb9460e3539182a33f1a0440287eca33b164c496519b894616ea117c6fd045d44e6318842e9f1f03f47c7475381fa1d4a892c3ab03c9440e1df9138a1371664892505b86fe426a811c16b22053a960ec8ea49c530efc7144b1387722c4a7d4c03f20b52a761d590228ec3019c3b04999876e3ea24cbc999153a158c4cb49998ace15844cc5191874e46428ccc6cb0a95465e5b88451171946561e1839e91cb464c472855511c13eae1bb8faaa327156c2b088f6a3233bac0f3450782ae141a8c7c6150841463607a912ca3170f24836518980f210d28c3d1370b7142ee027841c92bf12c485d4945928a257a8c2c3ad03c9460e1dd86f8a3032a7c2b08aaca2ff0e5c1c88316a2fb16ec25183e2a2f7008c00a80eaa2db08048b651798b5a1be273ec3af1cf942d61dc90b4a2ef11646c45087875a421a4afc95f123145d61488ffca2e706842a6517182b60f928b7c3a703cd45a68b48d91088236aa8b6c205052945ae8b48b71087e2df28b4c44d08b235f2550c5910b1e2a824a2c5670ac22472283c5071289459e2c8858f12c545962d68e33016a420a8b1c60d083d45866fc8a66a2bf27ac55380c312b545764fd856312f1266e4cd89990aba2aa24cdc5630aaa266a4f7c5930b22163c4f7515b8b22163c47646a187761a8437c50cf8772433c18c83170402056a8acc201040609828abc37302d6379a8aac20122a93c7e38b81f2928b0b7c78f493d927a1a4c4a251558406096a8a9cda31b6e11345c251518c22106285dc611217544de3a581f486132f8c89b8cac850f0a1c0fa430386120c0a4a9ca1d12a6406c4ed503f80c640fa8a6c34b03a9452e0378136a0cb03748325147879245062dc874b03ed44b61e7900aa21f0f2480550f38f6e16ea4afc56312bd43664e08ecf0d25432600e801102f91d06816874114cd1dde2d28776a1671a348a04bff8cda2ffa847c3a3215142360cb823306893e360b281f093273e344c94041806e0102840c5a703dd3b0e1b582271d863d82833c07103453f4e01a8fd29caf041c72b4f8d831243620f4c0e102c207a27c0c0130022041253ec14b14f938a633186a30de508de0cb836d208e42442fa8237068927e632a913e93e70dfc0ea47738b4a1492364c0f5056a419a272c3bd21910fb62d383bd01c2420216ac14913f10ad605e8e3284ff0f441f64273876a3e32117c3b50ca908ae1d18300808f27cc1ec827f00da2a14487890b04560d2c7c0834d15323bdc7e686a30d36011c32f85f5212208ba023c3c11dee1a8c485890f07b201b4087827305a6011c0bf90f284e7290c7e68ef70d46242c487822707aa1b243338ac70c9e09cc06282bd01e60f24887422b93e601b454283a31216243c13f83c11dee3f3434686a30d361dcc7148a6f056a418c135865f158e17d42728647045644b43938a9907b60b543ce82090e520a4c12f80bd21190ad61e08fcd1dee1a340368a850746242c487908f0d361a8c15a804702fd38a63b98fcd1dee1a6c351868d00da2a141d1890b121e0f6471483db0f361db43be90b30cbe17d4896914b153144b6323836b21221ba2859cfcd0cae3bdc351868d078216b4485890f150a290c7e880bd018a07c4563814502fe0c0402382d715311dce77b868d00da2a141d18773211f1c9c8a68a988ee7043c0369147057e290c7e68657150a0e8c485890f22a20e24859912d0f722b1c3b9908ea2a3043c0369147150a0e8c1ed879b0f62)))) (q (q (ReplayFast.packedGroup 6 0x84418d45d38ba6052c06488548ba723b40a588648a1f1fa43d88fb487ef03cc0f9425989d616e2124c7e71bd909061208403080216dc2dc84cb08f22114472424191ca16da094c14b236103a637d85c904b221347f58129012611d47f5809309da09047f5809309da03a401080271c6623d44498105049103a62cf8129080600642028407004e3a1c07580e90b163eb477b85af195632bc48486d10a6632e2120c02100321af4743824084b313cc049424981862ea2120ce3520ba2b3a094c03b11d21004201847708f604a44268c3d20624332094c4030802024c2798476812700ec474406786de39f201dc03b0126112403384010a1e3352049c40100ce100c6674067807610f422a84030a1e338a01dc40119a61004335803b04820fdc12c812904a2174c12484030876010c69b80671e56000c36d8dbd012636ea094cd71087635da01dc7f5048200ec09447f5848204a412c824904a2095c33584010db61b546a48d431a2a34a46af8d610086019c049c7f5012504a609484010cd633e421f8c030bde17a4200866f098a3652094c2410252008486f466b880633822e9c4030802204a1fbc3f71b1210fc6db43f7888a10ec6c84241991e100420183f70cd62b4c2258457104635bc2a380030db636146c1890f0d0a115c22584030802156c2b085d31a5e090468c80350c0a3cd417a86969047100420183f70cd61b842a3466ba2d2112c23084571afd189e352877287ef100c20083f7120645ac56b8b8c8bb712bc71943f795a60fdc29885db0ee623ea2edc40323860fde2f4890308062e4c5be8ad50bde2c2c5ca866f17221a14313860307ee208c33585da9617240c200840322d6000c5c647738802101c3b9490388062b5421e8b3e91f7464c481855711f52b5e36d854695ab100459e4ad38802100c56b8b6d15aa10f42258ad319292b5656b8b6d0802100c5858ad519292c2e56b8b6d0802100c58584570d7a361a5b8c4af051e03aa56bc40108062b5c5b88c958d7a151a647c4030802334c670844116852dc62018401191e2dc45be843b1709323e2018401191e111c2298d7c991f100c2008d890882368a56bc40308022c2c56b4c8b879a461a643c403080e4662637c8ed0ac6219261ec5ef0bd219bc27984030042009c35e8ced1a1a13140828bf68d7b101420385bd0b7e162a287c4030d7a30f467686db00061b846748ceb19c232fc3428457167e094464382f50a1d30f635e843d187a340a3fac7f51e6930f635e843d0882000c36d86e1168633fc6808cc30c4e09441248c8b1936010c0338327215e3cd235ec4030802337466786db00061b8466c8cdb19a632f4342862708962cf41248c9500ce0c9c77887650fba1af25b6cc3d080610046378b6d08862dba637c44f087a2dea61ec4571879318e3f485ba91ef14343c8486d8806100432680af08f5211663188f70ac613ac422886c98c715542ae886909d621160558844989f1d248354c3d8806100422e844b1af520362ee903c8a1f1814021880d0a1d0226088808897db016408a845f01191d6602f80350eb117fe3598f9a881f17fc2074bd597aa313c29b8cea97ab14d42998c5897931a9457d4bc797da130467747878b3e1e1a5d7c4671d452d5e14f87828aa73bf42a9440f807a103a58ec05f006606ec047430b80a20c2a58bc5fb08b23b42584c1231ab10d661ac82d2960301548204aeb8062045c046440f8932103a570c4591e8527a630c84ed1e891e1e1da91a68f0b18548d246958bf610fc750450f8a1e180c34a46bd8a66189c35e476f873627a239ac5b709461e32317c3c90ad5175607e876e886703dc26c914683f70eec2cf8fc4805f0624339834f14c1000e36a8003005e0924652402f8daa00bc00181fb0866091c69e845716b5151e8e691d1170510ce36a802f000607ec8e98b4c83f734cc1238d4c80071b540178cdd0daa1b448e3802f0a8e10e422b843d000615245c1825723a9000e36a86d1238e00bc2a38457000607ec1288b4c80071b5436891c7005e1b640018547087a115c6d98dc923822e8a0fdc6d50da2471c0178547087a143c21991ad18ea0bd40fd44338daa1b448e3802f0a8e143c22b843305ea07ec59b825718c510ce36a84390c5e10cc5ab45478872365c6ea803b239a2e5c6d78037236e152463f832523a63d4c1278d228077095c6b140038872132c8e78f2b04a2095c124846d0a9214c401d8d63089e368468e8d7318de1e14192806303721cd40018f52807734cc2278d3c805f1b5401d802f0baa151c69e45d58baa110c3c391d9049234d23c3cee308ba3cec5ad45d59a72151e1248f3b23b100be01d86d5005e33da0fdc1b903f500be36a8d030daa00bc2218cec805f00ec36886d50f0e00bc2a38b1716322c0422e825115b1151e36a86d100761e1c01784390a922bac8e3864b0c5e3b8c2ea8b971a4606d4100861902a214240fd82f70a8e310a2eac6d50da200ec3c3802f0872152457591c70c9618bc0dc85d508ba3224100861902a214240fd82f7187a151e21784010a8d175677186d50da200ec3c3802f087215245758401238e192c3178b57040218640a8850903f60bdc594842f0a8f1b0c2a38ae10be907ee19283550f0a175433b81fa8f0f37546e4845d1dc62e8a017d1c70daa00ec21c854915d60c9432582f50c0a) (q (ReplayFast.packedGroup 6 0x10c2456c0590062022208accf517ea04545a548a58b1e16da40cc8191ee9227e89b85b49127013c4af84210c2a1be200cc0191c01222e00c9170910b006486746a180321a820adc01902b508de00c823682ff00640bf469f80321a7a3efc0190fbd21d600c8f0a873b00641ce486d80323ec211ac019046921a600c909090bf006472848598032394a067c019019d215600c8e808beb00642fa402d803200b224ac45309292146311805d0bfa00d44288ef110aa023c1a78f191e9521562fe8ec490a3188c2fe8c9e909b0a3c58448459cc21794247484180ba3d3c413483180de3aca415c0490835016e01a805b011d1eae09f81c9008a1eaa3c6c4ab1ec51afe1a6878c892f125c35f8aea904f01748e448218cda29b2409c2f511691f561a98d108ee7052c0f1439b87360e5418a40d78032035c410462d989a2cec0d78c288bdf266c2f746138032184c71d4627802a3ada2f7caab155e15644ce45e9947e158c4c045e18b2637b22e9c6a71ff9024e2c784328033024c43680188b1b0e9c2c9803b89b215aa015cfc91fd100863e387b280332384010803b003221442b1858d1115006601d801912ee174a00cc6a700560064313817b1fd103be275917c807703bc010803b109a21d444981d90b5a0f0427585bb0fd21fcc3b687a11bca0f8c464834b06a622fc353918305ba195c7d288a5074a299c1e1862c8bb71e7c3db84068b1b00ac00c88130ee61acc0ba40218042077c01580190c4e05dc2c6885f11a2052c2b18c2e8b1b189c2c685d390ea158c480458d874e189c01d884d10ea2404899872b0fd2101e27585ba88071f543f442b984d60b0c15c424187460d4c1ef40e98d9633fa01dc03b11c203a4077c02111bd03a64748627080603bc203857901d2100c6f640ef84821f9c6fb887523162422074c627120221d43f4872b01d203bc89a889281d31fa4395884501d2174a077c02b1ed203bc89f4403a2b603a464a40ef8bde17845ca40e989de2db2010c0ef00420b3c18680ef00423e844498d61080603a448785b90fd21cac3f38df701de008416788750ce62a744648df5117d100e01080ef01d2243c2c685930b223da442288848043008442644018aba403a013c6fd20c5008601086fd08010086456802101d2243c1e780f503ee37dc3f384eb0b72164c44940218bd203bc0138021020a03a448784d7080637cc27b84c597d633cc2628cde86b70f441ad452d9946342c1518bf4880b062464544019ef603ba128c72d0b6903be2ed889301d2243c20285db01de10042c982510fd21cac54e8827106220ac1d681e5226605142968840904f03a4487859304a21fa4395900911490946074890f04a2132c2dc440190aa214480a882681df08bc074890f0bb632542028251099603bc277840110b2227c44585a90dfa2c2c46b88b890b303a448785db192a09442658405080216d43f4872b10a221a42d486fd11ae216244fc0e9121e176c64a8251099603bc20284ef080216d43f4872b0ba7174c4494863859209ca2e9d133075a2292288c3ad2265100601d886281df176c20280e9121e23d46378019004e03bc2f785e10cce00ac0bb8401179a174c619851119ad174e2f785e10cce2f346198bbf0ba6032444f4bcd979a158c32d889e979b196c42a48f581d2243c2ed8c9504a2132c2da87e90e5623d2569c6fd20bd0d6e1ad8f3290d32a744e088688bb717bc2f085ad15a616b48d085db04a12b7e56f87e8913b0ed4745440590da101412880e909f1101637e8f72861b1bf47cb425181d2243c26b8251080a34741da80e90dfa2734186440584a210142f4840319be33cc2628beb024632b2202c405080212d469c84b689330ecc78842518126100420184771ac21004201847904a232242f785e10cce1bf400c8401004e3f346e280ef093222745e648f5912623d481688a49ac303a426b890e913b09f444e48e181d2243a431c8e10ac6218a6acc365056104a62b1812896db10142008b6c9a870f245334d398bde17842d486669a6f467c2dd4d3587120e041424d338cb63daa2f4c5ef0bd219ba697c6fd1f1534a666f8cef0a6a314268ec405080242fc2d484b496db16ac5b649778b4e25da610c3c91f7d06ee0dd8c209a330d341d190cb0d2534562c98b0a9a23462c6fc903299ff0dac7f94ce989ae20ba66cc593197b0e9c3174ca5a12e1fca64dc3a30b2218ba64ac5930b1e222a273c4e109cd323e3da87ec905f1574417918a990f15740c58286987b0f24251c4a307bd00be0a6802e961716d43df8a9c905f1d2c2da467182920712186cfcd1616243c1868671105e27e6275883b9f9a0f0485c4671861a3f3458589f910da38cc2578671007620ea4fccba913f119c62f485ef0ce200840138103182127e6015822f227d0c367e685ef0bc2199c7d68f971f9a17bc2f086671f5a0f0401583f3061a27e25d4c6a70dfa3bda5cac66723052e4e356909e8f9327043e4851896db037425a4b0b8bde17847218ad79f42199a56ac4d11f8d2b4e33391a09207037485a4407880600ac0108407190e45ca47dc5ab01ba07c2476c6a711cb0eec18c452d8802101c35985a50a5921962208b44908b1014200866501be12ea411c0ab03ad204e20084070b4a149a24ccd8f09322f323fac7e90f621ac235ec2dd06b60f4419f466b86ea) (ReplayFast.packedGroup 6 0xa400b8175184e20a42848201190a0bec8d98fa88c3f321465b8cb9195e309c30286850a260bec34b8fa8862b15941ba83bb0629159600b801f004a15941ba86a71109159643885650a12216c41b8203002e007c1008cbb196e321436b86e10c0a32e412f8cb10d0a02c434784391016187a438c5650b4e216c433486b8f42350a433c5f10bc60f0437c90650ccd216e01486a5227d214e5cb8c7f035e310a427c563114920a6414884f10cd20a64148853116d179e2d681ea886b08048e38003116a311c68b41a1886a22c4460835310b5040e43581030722081c10083711fb1029e0d085e7014e317a2f3c32b0bce349a0d0cd450bce3182081c86b07a60f44101801f0402009445d88c5115606844418379110e040c42480f517f22fec5fe832517ba0bcc0e48bd8834321ac1e888c510e20624014801f0342312a443c0a9110521ae1028207076a21aa0e6c017005207340ba4883840608045f8486b95da0e7a42bc665077e45b2427c857029e213a430c3670341214e0a488868973167425c48438a6633b208cc2030402046465d8ca71922321436d86d5196e40dc65c483d8152455241bc203002e007c1008edf14791f561d187d4906b0dac32686e69053052c0a6887a904b062c47443118df6167c00f802506220f047e685c903de12bc41286fb1f9a17c42f18ad6904b04148418fad040643e415b8585a23a22aa2b2c029227d0c4645d801700520c440ba8585105223f437d814f0aca209441a8c2e904b05cc0a7801f004a20944e0873f1bee041441b80f7077e214c5d348358ab220d241bc205040e03dc8538ae3232920d637d859f1eee24122b2c6fb0b3e20d441b85650ab23ddc2e484f311c520de41a86fb0b3e3ddc2e4886b09e6155c4304835829e30ba2c2c6fb0b3e1a942948585237120a6188884f0052005c0ba88bb0df6167c58f8887029a30bc2ac8f77111917ce43b80c51105161637d85f30b091bc627685c08b0b1bec2c245f38eee1a94255852a82e7005c01280e720c605ca2c2c5f10bc619543bb83bf0ccd0c46188858506da229a2c2c59f0df63ddc48286fb0b3e3ddc2f585f30d9a00a400f81ab1c960cee5ea8ce11a0214ec629431186960c4419d88bb0df6167c2f58203002e081400f8207004a3ddc2e28fe50b0a0e7c0828e4b077e1bc40578835067e04640e48829108620dc53a8425107a053c61548358bd6005c00f80290be606ac36681d11e2605f2378c5f10bd6080c102915520a20b4a19dc6fb002e00a42e484f309e21bc40be80a903ad0c461a586fb002e007c01483910caa05f457c85c903a2075c0d5833b0dd211d40548f9520c60e4437d8f8b0b3e1bd43468311106a22ec1d186fb072219541e190e1111e270447e4b1f8df6167c00b80290d4a401c0ba881895f31bec7cf4add8d4a37fa53ac6fb0b3e1ddc352852b0dd614a438f91b8914f1bec6664549875629d221ac435069e0d3442e443590ae0d444594315802e00a41038201062e0c54356817684b713b42e4411986d610d412d807d1a3a080c103833f030203dc08c81f2886b10d4188868d06d608048bf88ba886b043c00f8025020a0dac1888549086a0604102820307aa0acc16288a111b61e261e490ed1a8510d6100810f086915261b58203040e043c18882011d3210d685180f717ca0bd45ef425b86220dac68e810f0402080c12d82610d1a005c10380250c9a10d4169829f07aa41ec1a085490daa1e2477b80e68f13080c1008bb117662edc5dd8b1f177207047e944358406005c1038201004a0c841e88341067e1b542a48f8b0766039c5d88bb3176e2eec58f8bb905ea07043c4431186d6043c101820106220f441ea8add06d62be418883d107aa043c1018435068a1b445de44359a22043c00b801f016206b41908d1d06d60c441ea83910bd6081c10081c903360c5421a88a717c22edc5d58bb917620bcc3c44be1802e00940738f1501d5229e08790a3040608046498c8317c2229c6124d11821e0c441e883d506d619345dec2d314792b76169825a914f0bcc453431195f20dac68e810f0406005c1028207004a0c841a0833f1782039c56e839f176e08045d880170da22eec8ac8bbd17b62eac18881c91d4d2f6e1798bdb037e39925e0c207040a07641e0839e95f332dc0878017004a34745e080e71a222be41e08d2b1c41229e07a88a69a2307646884d6182222d3268ecd1d11412fa625f8be89a7306e45a14d2b87aa0b4a68ec2b50182223a688c3d107663882429c84f0182214a66bc4d11d710296052821304b532563598f20991f089c7384c6f818a030c4e14c5da09607d25e6cb9302a23eaa378c59b0d4a1bec37888191ec646ba5dfc2dd06be0c6214cc66505312e5624e85750a2d2db686d873e9617429c26c911096131acc86a907695d71644271862e955716bc530c6fb0b891d2e3a58258933b1574838499b9de61462309c2b50d610ae613582b905860acc70f8613052525de1bb81d0921f14a48228524921337dc6f44901890623d62dc8c8f093523a61e48a6103e923867c786328f93165c3e448df89e617223e4c14f0f91234601a805d209a3bc22f3c329064a34aa053cc61064e317204ec0a7013a00b200cc0b50096006211ac5e506c20b742f385dd046923268619008917f0efc8238e290dee197c2fa48b980ea))) (q (q (ReplayFast.packedGroup 6 0x32e40198d05186e09141298ca31e36332a105ce551945048e0198d050892116c6758cf5207617ac3fe8d088117093465c40739a1e34243778d12806732e40198257169500ce680807317ea30dc03e8059006606f412a824f048e332c0eb8c8d05e6022467a811508ba022c260871b19d61f5c232820f123218043d281348113328c5fa80591e7e2f0c044871b0e321f5c33b820b041e083413b85cd1a120884733852c80e7048c0398ca306b21d6a091c1230eb7323438ec24f1971048e61b8123097f328c157c2471971048e65c82571696048c6758465100e3cb467a82551996215c3f241239972095c5a5803f016a33d40958f3f1786048c41e805d011e40d438c8d0917de004c38f4123837a340205accb904ae2d2c05a8447021e048c41384bf17861c6c68587d7055e3c141068d0886b332e412b8b4b006a01c403a8c5919d63d54680411782761d6a05accb900d2341412b8b4b10ae01a46828cb904ae2d2c12a8ccb024e00d402e808f0e361c643eb86771e6a343c1ac8c371d6a11946758bef1ea202d408b435980d2341465c82551996095c5a5803500ba049c047871d1cbe1c6c3eb82f31e82083c13b85cd10060a7c1ac47e59972095c5a5803500ba049c0478719189214c473c8e7319d5049e0e08d00822f0a7c25f8bc31a1640d47828d0880d332e40348bc3016a048c75f87aa80d303cc57e80691696117c08b867d108101a631185fd197201a4093886719d6111442e8d01015e094c66587e51cde316461b813f0ec121760248cb90162094c6658d010c461f94737885c90cf012465c812700d2188c2fe84670162094c6658d0108b639bc81f885d986e072462c47a58f4a342242bc45d1a01212622b8d00907b112c68047fd8cf2342a3d5c67f1a111ea62fd8253049a09146658c8d194640fc3d487fd18b230dc3d587fa8f83160c2c087072126086a3bdc3c122f1069e00a8011034d1dce09d83290362064215cca9d0f7e2672159c3d5058640941ea826b056608cc1df82b9019e076c4f042b9877e0f541358aed1cf60ae23b7d1bd13811d2e1d3870a8e1302ac0ea469f89ae18ba337c3a70f321e6c6fb872b1bd206cc0f245e386c2178a30fc5970ee517fe1cb876e8b8f166c2e345f18b4a2b72185c3bb0bfd072e0e5830a873b0e9c830439987320e722f5c46b1cc508de1d48708803f007c11b45e387aa1a7a2c2c3b9111513261bb907c8947159c2dd44018802462a188c6a521d5097e1d290a8840f059427242058d4a0f040b284370407427429587a50bcd0736281852683430f1c2b884c90ef61f041c290a4824b128c2db410da1b61f9a056c3bf0cca3e42012c205040e0efc576839f0722005c2f885eb0bc6080c3378025056e32d4056888f1c663e8483281250cce32b433d8cb2815b02b400b83f1197600941ea81a1021a23c442b8002821b0f0c1c882050402212484380bd05262282012c5f10bd619bc101801f004a04342c240ad9976005c056820304021b8436e86d706ea187c12f874b039902b61f8801722aa20f4056831110ba232c46a8567195d06861a58205040e000c41e8999034121262cc91908e9716b47d0886687e31bf47b88016868b0f248868692802f005c424429b869a0b5c1154017802e2f041e181739c6602f488941038e561fa412c4017820605cc14d801707e242a200bc0bd002e08141008345077e0afc14943f182060e8c43d83a510ee0c763538e1c853738440814173820605cc2c983a7053646f40f3429b820605cc1d383c919b20f840898dfa820705cc0818205040221fc275901311320efc18e80bd018621c414d431d820605cc275887f202622641df85930b721fa439582070402079c0f183ab028a0c74459401782e6040c00b88a910fe164c1d0c74b21cd005e0b9831102060fc408790a3040a081c07a90ab15ca2f8c5fb83a1073e005c16943f1805221e20b9c3111215040e1888103121613ac1da86fd1c66043c2f885e3110a269c85c8666820705cc162810282e705cc455810f214603d44618bf682e71bf41da8e21021e428c0b983f107de41741298ace910f0e9c8df48859f9a05ca416c5910be70e8c01d45658b1e16e21f3c3ab20c10d162b285f2862307ec1884017859a0f9c44283d511b6005c4858887111e20b4014c4eb19b1005e1b58203002e00a48818fe90d4e1a9436786db02f60d140e49158910f212485583a7111e38cc27580bd10b522161f382bf07ad220e1d18aea90fb0e8c86948718cca233242dd0e701ea386a41bc4d719b120ce1d3859903c920a62aa82869027138466c47c9879231723d3c72b0fd2213a2b2c0c10186226a21ac4fd0f910cfe1ae8c8e864f13c425c431586a242f208cd01f07c5029e8918d128007178c1018017003e081c1008025062a06b41bf883d147a4554326811905d23eac20f8327110a45fc18d81c9067e10d405386d5238e000c68b8d6b1a9a1e9c6b14435802e0094073887d1066442444b43278406080436d86d11a5a345c6a38d6d1a9a0c9c30380431e61046618a837f147a193410085650232051421a86d50c3d10d621a86e48acb1b6c65d4119862a0dfc51e864d0402046436a91c70006345c4098d6a82330c541bf883d147a45541018c2703920d14053811910650c5665d83151052159465b48298db61b7451e45658aca) (ReplayFast.packedGroup 6 0xb6001802c80c710443038568804b018c76640178a2600fc08b4003802e0094001401787e2005a034c4d70cda03f40d0914680cb19cc6fc8de480bf16446454017802e236a02ec6a51e2d005e1e48017115618cc3a98df7070a3d2200bc2c7002d016e0dc81b5168501665fb8d61178901062d388591bfd00de37e83b502fd00d62d486f880670ce419b839e800f1bb43604001806634140008cdb000e1154680400780660004020803508fe01040038001006611ec01a40079972000466d8041169600dc0198d051a02001c311861d0246328c6858ccb0c72070411d8d09191a3b1c5fa805915c2016c38d40078002336c0198d050bf6327c68080331a0a01045a58cb900ba2fd4095807500be01945e180070382332c1218ca31e9a1e0a032ccb900822d2c0198d05055239fc5ab8ca280bf000466d80331e02341202ecd01006634140008cdb00822d2c01b85531a1e17ec02e8b170a123b140208b4b006634140008cdb00b23aec61b8eef15c22f0c0d681c1036e012c665829d18b101760198d050002336c2fd8e38806b019401a8ceb0002336c0208b4b006e00cc68287ff068e01740348cf480bb01745e180331a0a000466d8041169600dc3fd87cf20aa124465c812f09e901760198d050002336c0208b4b006e1fec3e7905509221ffc1a3803519d6347c7778cf517ea0c7c31f8ca300ba477404640358002336c0208b4b006e00cc682805f0d2a1fec3ff87cf068e41540468491021e148401a406997da2fd4776807280cb000466d80331a0a17ec750864319d600cc68286230415016e3eb80810f9e196c82a40418066341465c800119b61ea4680403589ea33d2019c03500661d6c1578ca300ba000466d803715fa181c02d8041186e019438d87190f9e1f5c33b8c491e6e10443ae820f1e6a165413b82eb05e201a467a80711e5a33ac7a88ecb1cf209a419184fd09061e4a038cd0f0c1609dc0008cdb1e6e12442088c490cee0abc6518cb90c0e07f41fc8afd17ea01c40488d09081e09ec32c8bc3025e431c7368ceb0c563d4473c8705054213f43ca868680e3328c685852d0c4901a60008cdb1e6e12441578ca31972017401b8497092a2f0c684804b0c1221346858f2f17e901961578ca30002336c02d80370479016e000884919b500ce66586e11a2500060198d05000200d65a58257197100ce0198c8d00022d2c045847119ea00d467584c117ea01a46518245197100ce0458001169600cc02d8d0f0a4609d458783131be602bc0bc405b811610e401a8ceb0c42340402d8c5900ca1eb43ff87e080b700045a5805b047e328a02dc0011696022c019813f0392016c68785f900d610e401a876119d5016e291875e806b00045a58ee308ce022c6824001806a3234000871d1a0900d60008d051a02016c67584651e76328c79c8c59036e00d41ac8e46806b00cc0008d0500b633ac79d8cb908ca3ad4687803500e233d4044825505ea332a038c0330002341402d8ceb1e76328c65c805d08ca3ad468780351a021174047871b0fae3cd412a8cca80b7000468284bf006600046828d01089600d40298f550c56316402d8cf51e7e1c7c5e18d090c02083413e90350eae23443ac81ad0cee0c8408781111ea22fd414f8e5680b700d40008d051a023d5462c84c117ea01c405a40018002016c6514001811610e401986230002045438d87190fae31240938413026a118c25684ab1a0233ac5e18d0900ca083462c81cb191904d6000822319ea049c08a87190cee1e0c14f871b0fae000403e8035010201a465c82770cfe344c68483e9096204d41694127822a0d1c3ff808b087200cc13a8d0f0bf23d2a08ac05d011610e403e8033024e32342fe8035104e023c0d6811508c6340467581b718b204fc10082751a1e1f843fc87610cee01c488f8782840304fc0298413095a12a43f7870e822b33d40348114824f0884000c08b087200cc66588511972323410082ef05562f0c1458e9f161e343c2fc903f18b2006400084ad025e3d147c180ec800310e403e8115024e0002177c623011610e40198719068e19dc3ff87a31df63164687813f04ea2c3c6f98b00855700c421c823da072340202dccb9055633ac310808b087234041778ccb047a32341798c59036e019464e805a85e70ccc01942ef8382200411d8c8c8557022c2318cf500e6022c2318cf5197218e43d5424b80f6384a045c08b069619040198eb50dcd022e665808b04473234110c24b1971022e665808b1946090c65c408b9996022c0198eb51a1e17e457e86231972094c5a5803500ba34047a582230ff61fe43ff87d70cee0d1c040820f0442023c17782f9079609a40db832e811732e41298b4b08c23402039c67d1a1500ce65c807319960bcc0198d05197201cc66581231a02022c5a58461186e17f4155872119450aae65c80730486332a091c6230486328a039c12319d600cc6828d0101162d2c2308cb9186e01cc64688511cde2f6c651861d0642342c1558e4880e700cc6828d0101162d2c2308cb9186e08ec6518623097a0d1c3ff8efb0bee01ca091cc371a02022c5a580331a0a118465c84230c42048c66581d7163a39bc38c8c8d0cee3124213853117aa08ec6518ee11d95048e0198d05186e34040458b4b1972048c179c24b1919048e0de8800811734040458c8d0246)) (q (ReplayFast.packedGroup 6 0x2c2eb83290ee61ce4003424995fe008414e8593049108d61df90630832454430a86f28227185420c4005800a044c207829c8227001414e80210b260ffc1fe822f053e15dc11a87550f421d243f485b911ba241c15583a70792462c1ef8deb0ab6060408988730696051447382a110950a7e002829d053e156c1c3838b0d4a08bc14e802111ba239c19788f3213a05148df432f853a10bc32d865711460efc21b429f845e0a74010883711a5001648380050a12008414e8593053e16dc3f387cb0bb20ffc2eb85d107f60cbc29e86b91022202c3478bc8800b008414e8593053e0e1c2db87e90e5607941c587c50fce1f2c2ec83ff0bae0fec4838c87065e14f435c88110e62202c00289c111fd0016010829d0b2617641fc800d000a0ffc2e881530d22145225ec6ad1e2d12d626b829c85cb0b9482144b38d8e1b92254c6c70d8601c224bc1450be112561d3818f18b910e63cb8fd087d3198c37c42a58cda0f3c15241918e720642010c021053907c61de80db03e100ae0cb80e28043224421c802b07f20fec47f85630ac2155443988e7120e00841f4884b1fda0a2c66743e99c660fe41fd84eb19be333c256828a804310ac26b88ff0b1e00841fc83ff07fa3fa47198155041602f407183e9051613dc3d78b0d0f21038e06a80e3005910e601583c10d4a10dc32b8fcb10e6159c2ae88e7120e3c5c479842f87f20ff42c884e111e9109e20984ef0b0e12d2124c3ff07fa1e44124441186fe379a207c9070aaa23fa0fcc1630a0e3f6c06b8199012a073a01dcc3d0b7500ae44881f90056103c17588f3120e008448683c1079200ec47f820502e221cc45e84d72336090201dc021121a0f241fc83ff0b1e229414f87e9070e1f1401d85171096051447d440f80560f0401083f907fe3bdc32a868d121a23cc47f858f0a2a1f143f48021121a101c7f6884a85d71bf446e402b878200841fc83fd121a1644270802b11fe10dc32b849b0f62318a015c59107f20ff401582b5093900ae1fc83ff0f661f1c01541f9912207e47e582ea87eb064c0cb80d687d30fe407888f285d70bac1f483f50b1e164447543f585d60fa41f8d07307fe0ff457a879087d300841fc83ff07fa23e44778fe9051616540a285170f862bc43c842eb9fda0baa197c3ff07f60cba1c2d0d10fcd0bae0fc82eb20063fa40a2838507f20ffc47f858f0a2e1f1464b43858042211c177c6fd008d0bae010890d11ba07e47e583c910960ffc1fe84eb0b761f9c3f987a107c20e1c3c8858f11fd07e60fc8872853f0ffc1fe8f0e83f3062c0fc829f05390abe26b85ba853f0fec1ff853f0fa61d5417781f507160abc2c8829f111208bc440429f83e60a7c46788eb1c8603dc41f429f845e0aaa14ec02112190a2e1e085ad1126179c0298275084218443bd423f86c208fa0fcc02107fe0ff40c5829d0fa61c443aa81f507161f6c2c7890c80430e14207828b07ea0fc417583e9053e0fec1fe88e7112216847af8ec1076602f40a2802111e6419442580f703f21f44463818b1eb221ca010c3f907fe0ff4010440f87d20a7c207838485170a2c1c2c385120d0a2e208828b084e062c439442785d61044145818f1fc2231a145c3e90b2e0bac1fc83ff07f614fc3e687c505161452208c3e9053e103e2ab88e687eb1c0417543f185d61c0413d43e987d20bae17588dc87d308bc47f43cb859e37d2010c595093a008428b438585d60cdc46e43598e02401219bc5af066d0ce61958eb0866f167c37f85c4855f0ffc1fd82ae85e31acc70e42eb85e20bac7f543338df61702197c18f0d260fd429f42eb85d613c447943238df6418a178c29f064620e426d82f08647212c27482f0862710bc21885dd0022107217cc41d1f090bc61e482f085eb106c20c80111e490bc607b82f085e7012403780b085d70bac17984d10df6401c8d48fcd0d1a195c2d088ff05ea3ddc48342f587f20ffc1fe85950aae126c010851485e70a7c47342ef853a0fd48c542eb91221bec57f8599074e0f241ff83fd0f1e1e7c1f042af846a1f3429f429f9fd613b426582ef05e6212c2cf83f905d62374479838b1cb60a7c32b87bd055e1ec4448849f017a3902179c2ef09e63a4c46e42f187f60ff473581f685d70fec1fe82ea85df0f241fd83fd1fd60bae26584f3109603dc73590a6855f0ffc1fe859901863cf2155c1f507922372154c59d0de10a9e2ce8e5882270ffc1fe85770eaa1d240fb811303cd0a8605581d2853f0fec1fe84c701ee212a14ec3ff07f6062c29f428b8d1a1e1a13dc4cb0b9109de1d78e4e84ab089c1b583d51d860a9c15e42458c7620c2121c32b11a1080e35282030ef508fe16e88e4847b1efc1f3423b8f42379211ac3fd07fe1cba111c3a302923bac0f042218b461a942c385250966140432e80708417055406b404b809643bc0bb4201857e3d820e5c4ab22a1018e021806283430f048b24175805a05d40bd80d3210105fe1de81ee82b70e5c7124135a22e1dea091c2fb0245049e3428f0882471a5c10740418c1e194403840038006010201bc003006d00660018018813b000c04e4117800622fa08ac0030469035e00180d68223000c2c240cf80061a8205ac00302b5024600185e2811f000c3ef408d800621a2045c00310bd022600188588103000c0674073800621b2038c0030be9) (ReplayFast.packedGroup 6 0x403424684a88c8718c437346398c1226541a6898e8c5736fc5c581b718f51896322864900e1188636186cf07d918466bc8c6b036e2daa282c5050a9d18261a8835314e1181e2dd872d023d17f6361838c8ba310544ae43738ef6198c32f84a906e601c21f6c38d0ef50dce282868a85770dcc15f821101360aea1b7c3a30d7d0ca60cc860681c3034c07043098b1e0dba145c2e3215905d6145817507920c242d3817f017a2c2a184c28b02ea37cc2d88329144616b471986a72306034c1844329879237cc7f4913f02820fb42e8884f06de0ca22e8c3c9077a07643f387f31bee1e848738673048229c452383d517cd0fb64d4882d131d0ca642785b909c62b020bacdf3077a07644cf8aa709c616442dc87e71bee1eec873867314b22a2c13586cb07aa205c19485a71d1a0fb41f28175033e03dc24184c708461542194c1d91fd2174489f43098222440c331865f00e21b1c2168551065201ac18444fb80de441a145c1e9077a07b46f985b11fd238cc304828b02aa034c01685fd09f6269a184c4f706110e161c285b889f732b42fa84fa8c171b4c77b436f8b222b02146c36f0d321a9c569830d051a45fa285c4ff0b463eca24dc7b50906142c24d45f5805a43dc36b85f48c1307a471980d31fd2055401681991f5a440c36e86cf03aa01bc2a84607832a00b22fec4cb09ce02742fdc42b08f117e626789648bef1bf47e045f5805a02747f845cb81a602ec2be817e89d317ac4b485b120c613a427b85eb001e25a47bd829781ee04245f5423187363e9c18d40e38422386414b86ef21ad029e2e5800f0bd63bdc34d830d1f5a16b47208e0f1fba1a241da8f59006e203436680a71d2638f427a40a7801e172c2d68e411c1e17ac7ee8689014e00de1be8fe902aa16b472080370462038a053c969001e172c7f283d30bd60c347d68ef70d360df41da8f590b5a3f7472080bd218e13a4406885b0d9a39740538a4a8bd71bf400745cb801e2ea4117913f0b5a468472085cb22f612bc37e896913f2172402345cb801e1bf42d68e4123420a3c2e545d9803a00440bd45d1828242b21fcc563159105ce7fc86890ef503e67f385c8801f2ac407c817303f60fe4007458789da104c23c417395620f240b989688a7b0efc32a450d818a1762217c5630e150fc62c78591157908ee3fa85b881f303e456640e181c200b207cc0f912d213ac1f8823b0ba10fe61d383a313a90fc607c896913ce164c80985b914561fa41df872b07e22a8c3328e1d086e1a9c55489c114e50fc607c89e70a1a25a207cc96901f20fc455884eb07f208145208ac9074a14f21fcca410b0e2b121f8c42f04922ac41fc83f08bc7190436d813489bf16b40b186a706ee460c8ba85e6885f137c169842e89bf25a46f984de8bb3196c250450d8b2609643f387e90e561ec42c980c320c20f9c84d86b101e2120c1c38a730cae1e4483b850d1551175e204849e81f303e456645cd829a146207cc96901f217342e8ca41202a27fa2e6c96909b203e455889af1c6602f41e489691482299c3cc879d0f3e37dc39487b7023e101c0db8de884ab19a412a41918a0606422c3d089074a1fa43f9876d0f420a141c48a668b0b05340e24285818a196c14240f992d203e42c28aaf224e27f22c2c0f912d22ac411dc4eb0b0a164c2c7823b151227da2c2c3c90ad60e9c4ff44e586c23ca211dc5930b2227c207cc96901f209ac124823b135a2abc0368a8109d20d4c1f1879d0e5238cc05e811b01e60afc10081a51326312a11dc0f9049225a455889af03b208ec1fc82590fe61e841f18353150508ee40b823b07f31644562423b84b22a5c11d87f2871b198c32f807081f325a41c689ad155e29ac0368a81078e0d4c12087990f361e743ba877d0e5203e456186c912d10e364b484d907f225a47198df3220602f43538acd09b22ac442d8a5f11062912115c36b0d4e426207cc3c704560e3407c877884573874272868d028a08aa2bbc66d19ad15a61d581e68aa71c5c873453d8b1e18ba296c06b03551276205849c84cb0b1413241e9877a07a2033c2c100cd1486767901c8a03084413086db063513a6275911489bf13dc26d8675104233ca25fc1890f1112d61e28a96885f19d44108cb4801f42a44b44005800a003a207c0050e050ffe002870487fb00143864087810e137a1fdc1b718b50fe66f9912e87e310cc4b443df8312227a197c0af20550ca67f480191c650bae1e9889c855719b407e86331cd2335a150c7410cb60324816838921ca43fa14fc26b1c623d8433480f319ad0a761e3856a85330f248b08632849309ac15f8298848b1f9c844419182ba086a010c6ff1ef5003616083711cf9001e3808f8a800b09240038005053a00842c9800d0be205140f284b5202100360c88020800f0084124800d000e06461d382ea801b09241e482ea800f092417580071bd2002e6fb87992129001e124829f05d60a74010859307f20ffc1fd83fd0302001c005834b037221cc0e881d5028a079439f879115e20914579400b853a00842c983ff07fa0f7c3cc87910dae2bba003c249053e0bac0028531053a00842c983ff07fa000400583df0f321e6c3c8872b000e0792005c5d9001a002c2eb81b90652064435b40078002092414f80050a62001c57786dd11fe144c57d429f853a00842c983f0800f))))) (q (q (q (ReplayFast.packedGroup 6 0x387c32b8e19115e164407d86b11f6a00f420780ca8fa342243e882450fce37dc3e9cde9030203a23e8d0890f5b1fa43d887bd1f421eb43e3ca2f0cb6184a3e1c40b1f691ef63d682450f861f34844873387921f9c3f487f31bee1cac3d086731bd209040c087330f7a1f1c3e7cd43136d1f1e36587c71e511f3684487e90e561e0a3e3c34b06c240cc1d289b48f871eb412287c721110c3e1d387c3061e40cc39f81b912111f1e3f387e90fe637dc39587a10ce61f1c1e48de903ee1ccc07982b313c51f1e3f38df70ce6164454587e90e560b0c4f58f87226229da3e1cdeb074e0c3c0df90328f7b0f2412087b39a8626d23c1c78313d51eb67be82448e5f1f9c3f48df70e5619cc39747ab9f0e40b450d47a98fce1fa46fb872b0ce63e1c5384303817a0c0a3b8c4e10f521dc47e847a98b223e4a391c567151909462b1802e810f159c1288086848b091453187230e3a1e9611783088f4708bc4f743cb941a0f2c523477993c646ac4bc452f8a5e159c2b18a5a8e5f278c8168a248ca3268420589aa8aa7154c53445e98e5e19448ae90130bd11cbe27185f884ff196c0628d34848b133c39186fd048a04242d884f70de6304a122c6fd048a33dc719812f1975091612287790e5d091637e822f076a0b3c13f8591048a05d453485630e591e76637892d019224ea3cbc5b10cea13dc6e3866d0e5f273c6998a0c8e4319b44c542458e420912396d1ab149d1c866fb86331315100e0d884028de703dc397466f80a61bca2e9c8550e5912561e68494884f168c213422386a6088a187c5930cdd0c161d5872082e70c3c182404d809a05ca274c555114909de1e8827688cf0ddc2e943b1812613a2172c6c505c90bce23382f2840309ac100433f87aa0cfa08ac3d502290c0e158826b07a60b0457683b10605007e714801e8f2b166c40c479389b2246a3c7c593074e049226ac4cf09aa2a6a391c4d70e451e0e8168a2e8e471e0c391878f0f261644531479393160f242dc87f30f42090452383c90b721f9c6fb86730fe61e841e086a7149e0d8416e8a67062e0844506478f8f060f24391878f0b721f9c3f487f31bee1cac3d081f513161ccc4e7478f8b2616444e4478394b21c8e03487228e670e9c6f581b120651c8e0ba8591154d032e39180ca800b1ccc00247798b2205d61e781748ee716442c789a28edf0f1c533476192f640b44b7475f874a32623aec8d722f605ea3adc0811c311d6636e8a2c80a30874028804d0bcd1d5636b85508a9f1b5c2a7472f81fa25221efc56307bd043626b810d0b75024e049872f1d1d1d4e1179166852b05448428294848718a4121430386060a4a094c59302511d060da8c768df326a48d58a908de7346c75a86f88463084411845fd8de617f4372473b83ae09d423d454b9e72152a0d4c1a916462cec0df8b428e73330467781c116811cc60ed8e368e5f1bf4049452f930e15844c2419f8466067c29742978b62136427b82968e5b00b407080ba8b9709b42e5472185ae05248a246d388c211545b746c78da6341a34ac5b1216d05d607e914081271a54363895b01260c740ba89ef0d8e13ac2dc87e70fd21cac3d88aad13d603c4553471f81fa402a38ec10d1bd91c6e2d28c9486331a9c18c471988ee012423e46c782ea1b1c26b8cd912591c5e1c6918286330c6487a870e8e1b135c87946c189ae1b02381c38d20bd1bc627f854b00f23af2363c7030d2b024c511873b20ee1bc42d2838d0d2a1b1c1ba8e748e07024c18e817513de10ca067c5a9019d024e0ba8093233a1c0c4a589290ede37b43f4872b224a05142f889588e071c0c0ba809307460f242a0919d1bd91c0e4a88093812605d4381870d0e2e27ac2c982590fd21cac1f39125028a1aac55347178e1a1c0c0ba89eb0b2609643f4872b13822ab2386c70314ed03c62c990610186120c84d838711ee03c2381d08f0e051c161e285488e0705d401484330b22163c4e88a8913a5024e0ba8093233a1c0c4ab894b125213542dc87e90e56270437889588e07135c0ba8093233a16e43f38df71bd21fcc3d087e90e561c0c1d1862e8e07060449383a71bd640cc0a2834b0362074448a409381261bc627f85a5077e1a942f884371c3a3d92049c4d902ea16c427c8cef01264602376c5930b1e2792049c093005227ea369c43f19d91b265568a77138227aa360c4f919dd1afe5538a7707ce27aa345c1790d1630e235cc4e30aa51ade0248d1a8d67370c33c8dc489cf139c89e46a18d421acc21f88648d67338c22c8b3e8d43333c66a844d16791a5e0ed897e87d30efc35183e88d2b0efc32286db071a1be2347c62508ed1a2e488892b123a05244a7429d87460a72072c0e50cca12da344c3bd07c906560cc81950d1119de1308f4508f505fe0cf819d005905d61de81751be616b44b2859102fe13fc35284370a4a195c2708409120105fe0ba8df312ca16444ad817f0cee25441d1829189c218ba0bfc1751be625942c8895b0c4213842dd87f30f420f24143818102fe25441d19033053a0d344a48cff12a905fe2d683bd23061a9c26f8921235605fc4aa829106c23b6a344c0e11c6518862d686c70c42045a343c79f0f6e422233bc5ad23061a9c26f8a230cc6197c4a2838d0952191432cc3750dcd1946490856312cd19262bd8f268a030dd4280448d8176) (q (ReplayFast.packedGroup 6 0x2b142ae8175154e0614548815d031a0d443c789f5078216b41f283e3028a1cf20c2c03300062b140ba8aa707921f541878c8714f627d4589830882eb000c0198ac502e615743d286f8828f0d4c338413d89ae3452094c1491415049635686ea81f7164414840db87024182065c4cf02e9025e07e912c807b09c407d4033806600f400183d9021e003c2718591105d01fe1e48240807b01fc01985910006025c01e8ce9152e29041a883a5096a42f454b40b5874a0e8c50d403d8b2202d41e483d9007a003c4aa855d06a206342db81250fce1fac1c1878102160cb40e381c5043e16b403e81450a02235a01ecc8701b642d401e40b5879218242c880b50aba04941d18fa112a102d67d08968812f01fc01985910006025c05a8ce91482350c3cf87b71626213c56440b5800600cc2c88ce915060f2406540978b2233a44b483c901962a0c06d82cd06ba084470c839b04da02d404b822d1f79032e343824080ff000c03f8032810f27fc6998a4080ff1644674807e80c71fa4395806280ff0c3c4ff40639bd6010e0a2814a8067164400180330252003c2ae895b11b2138c2da87e90fda1db43d88729100a067c1748185019628bc062865b0942127c3418d370506047c0438e450aea1214243861d00c6010c107807f0eae0ffc207814705b604f2065c5ad03b20eec1748591001e15744ad84e30b6a1fb440287e90f8a1f9c3e586a72306195c0658a8b031a08441ba917f21ae2c2418d90c1155a05141c684fd1c2a146428b861b0d0a180c205869110163bfc34140cb902e032a0c2c0330252000c007819f0b2215744ad84e30b6a1fa43d8872b22be0614556913b20ed067e01981290006003c2c8855d12b6138c2da87eb02161fa43d8872b0d7e079c0cf84d3145d079e1e08a77151606341a78585038a10dc35281450cae179c29580bd0bad067e2c8800f0aba256c27185b50fce37dc00780cb205e03cc100419d857e0a7a0c2c9eb22be187a09ec1850279052e353823e825300cc0018129014e06740a585910aba138c2da87e90f8a0ecc5d486fd045e3bdc0cf868d139a40042a9419f8b22157427185b50fd21db450d827f190d052e094814b175225420a5c0030252029c2ae85910b6e1fa43e2814a833b000c09480a70b220b2c44e83c3190d052e2ae85910dfa08bc77b89670d1a13f42e641298252138c7ce814b075e1bf44e687968297000c7ce879d029627fc4ec89c30aba0ea432d8771076a1bf44e689ce829704a47ce84e30b221eac39587e90b7608bc2f441298b22000c4968969133a15743f387e90e561f142fc822f12ce04a427e814b2266145c1c3849282e70ed4697416d86ce0ac2019c00302da00cc558855d0b2213842d987e90f623e843e3403387661644001817309c2067c01983eb069616442ae85b30fd6042c3a3819c806716440b984e1033e1574019872c833f101454b419d8aba41e20b9c3b31a5d05b62c8800302da15742db81730fce1fa40658df70e5640bc8d5878301e60acc545417382e616442ae85b70fd21cac64380330ef21cbc3d483810e5a0c0c0f341738b2215742db87e90e561f9c6fb8033205e03cc0b98863139d05ce2c88d331f0e0f2c16482b31bea286a0b6c591156227fc8448d330fce1fa45208df70e560b3c3398f87152e37d4541403d87f200f2065ca5900662ac201ed1ab152d00ce1e78c86800700f44d4800301261ac4201803d006605b44b28ac115220d44065416d82e21ef40b6415d878a2a42019c0030126100c01982448197158c0774033878216b404886cb1fd238cc8bd913f09fe1a9429288350cdd000e3e6824508061ac401e800314760e940b64003879202443de8003061210bc5604003878216b41ea81d909fe1a942f8843705ca057440690270cce0e6432780cb057a08cc019800301ae12320b6c3c9062a2a42048c6cb07aa07641dc8361022a0b7451184e5033e3284038819d0122185c0b6802d062e09c40b947cd9f42100a3dec3a50746284a3d6c3c906291d768de8a9c88071ac401e89f5061f0e9c2c983c9061e16dc0928403050d1ac601e86b1154d1cce37e88d68d6317fc122469595be16ea094c92d0252259a2c2ca8b155a29dc1a785848a1b0e941d1893087ef288489a89b6807b00f42c883f70a1a024c27085b90fe61e844cf86139a862602286c3f7007a1644122899f09c242248a387f301e61e846a18981056609ac161899506de263c66c897901b638621fbc4e1007a0fdc37e869487ef42243f4872b0f620fdc4c0902d0cb6184c4bc43f7a1121fa43958245001a263c7d0822f12f227044d54255878216b471990211fd219543ae403d89ae00f40498591048a16e43f387ed0fe637dc40287a10ce60fdc28686b11a862a2c32d86cb0342095434046b18ce628943e98a2e87ef091404986b10b220fdc2dc46b18b2216e43f987a11276350c4ad85ff8dfa3bd2286c7330f990fde27187e71bee19cc3f487b10b220fdc51284830a19134e062865b21610fde1e987e70f7637dc07b84d303e619a40c082c506c6089c871907a82df089c7f9834103020fdc2ff40fb87aa393a065c16f02ba03fc080802c807b42243e887bd0b2209143f387f31bee1e8433984e10f5a0f246f48d43228e09045128183030e1f9c6fb867309c21fa43d881df021e0ef413580db0586) (ReplayFast.packedGroup 6 0xdd6270835886bb1e841a1434987920a7c16d85db06a10446523811113160b8e05f815c8223262c088815d063a0d244e78593061e0b8c2ae856714ae12f4528434986920c3c4e7411182ba04444818a690b1e158c171c31d0b6e1fcc3d08a591a862832088c5ab077237cc7c18ea503de0b4c08891830cba12bc2588caf0a5e0b8c511842b0d1d0d0e1a18a4886b3063c6454349930629543d3834886a3350c4d943499306281452a8511138d0d0e6a18a02867f404c4e3432d818603045094315943a144454342ed8aba15544d542eb936a285c7e5855514290b8e171855d0ac62992171c9870aaa262216ac2d50f3d057e281815f1dc90b6e8ce829f0e160e9449142d9874a163c2b542d58f6e13a2167c70b0aaa259a159c6ad1ced0a7e2c9874a8527075c58786ea8513064c17642798cfe3312051c213014508ae1c98348802b005400881aa8427084c36982328427113c22d845d16e507c667d8b47037a30ca0d3cc2f183a06dc59141a3970e454c2248b7a8147465c5c2409980a61072048c0790345020605180990059013604880810cca16a470e804d035a460c35281a70122020470e9063009a1b741df80df0cca083c2d483430d4a19d48c181f104f233f40df8c34834f3e840bc40818122069c0268081153201945594081812208ac0488081034f0b3c17582d48203069c753408195662a14026828905aa0204393829e81030244161826b077e0acc07f810115da087c040802d04260a4a14fc29f158d0b5653782ab158d0a7e14f8a0084f306b40bc8279185229f44eb429f8b321522108c19304450136026809113622acc052c2cf0619013604883bf014a3e84026831d01be199470e820f086e1a345268acb1532280416d8a85029e0e9c14d8e1707b9029614f8091077e013418e8665086e26c454280a5042101361ec804c853f2804144cfa101210566183828882870b8c0ac814284f305e416a8c28844702a470541ff86da3b4a0f0c4ff121d067e37e8f70830f13bc85040918122290a063c3d1033d02fe2d48732812302447be827881232acc521829f01220f2453387991bee0cb2048c279053e0c548748091017e2b1c2d491830cba198417e40bf8792299c3cc879b1bee0d643658001017e0d4c54240bf94020c848368a850292088c0f081f5017e031c0ff82d9030e0ff440a86ba8603015c37342fd811a0cfa14fc3c9053e299c3cc8df703ea06043cd872b06020c548748a0113621c6c565859703ca0aee0a28976853f0c0413c83c9062a43a450089b1150a0a7c54c82fd05750a7e1e482d7069a0f6c3cd872b053e078215dc19b05750c0613c83c914ce1e646fb81f703ea03cc0c089b1159a1a4c15d8a9885fb03cc8b081f684f3175453742378d5e17420f0c77d0e5607940f082fd060215cc13e8279046d0c561e0906501222b1a067c661019d0c0e134876f20924402048ca4301220e941ec8491009a1c9c18a8a9881230d441ae83c90782196c533879b0eda0c0c16e86a706c2024418b8209220209a453743038792299c3cc8df706ba1b2c1d283d9092201340fa818119fe2a141a9830314dd0d761e48a670f3237dc1ec8491009a0d668368acc86a30a84500432d8ce62a62028c3c10b5a3f54028421194de08445654303a1ba40ca026c04d158d0aee1638302851f0db414742b186fe02a4147c3f503a908a635382bb045219ac0118156809b01345594231903a05941fa81d081c70254016404d809a3e840e38a01065a0efc0528a9901c60ac432a8a8515961a9c1bb828f04622b32052c2c315da0b0c159821f06d2089c08080ff014a00b2196c2ab14dd08c625985fc84530b0c135832c809b071c02681e7148501361148a010b5a38cc7f48e0f041601340b3422989a2120c5378a43074a196c1148a010b32032421c84a08453196c7198fcb017a2b2c7e885952115059e04a8ffe82af055c0b3802c81c7079c52182b1150a0ddc1558a6f058608c456685070152038c7de8229010108c61bb83bf051e2b2c0b5823085630d3424a82b115990cb615d875a86070da455242db951e2a12158c36f0f361cac419829f938205142f88aca851f1a4c86c874d150a1cac3538833028a19aa145cdef1a8509fe2d7835884330864016426d8b2a120c266849c84ab0eac88542458b3614a2120c39504e2420a11fc4fd189e2702108cb6d1381079e2cc865b03cd083e1618e1e838f26c410881c700421bfc10741c7847e09044d489810baa071a120c6ff1ee2095211fc6ff1de90846108823e838f196c4b781c70ec108fe37d820f133e26a411f82a1130108fe4bc86fb1f9a20348d486a30d360e641e090070df607ec2cf8fe920423ddc89f8d5b0bb21cc472583d50d9a000462d823f19d9071e3a285990192071a108c9a90df6084211fc53b135d08ce6c58db708ae2e1a116ce61063e452a108c9a70421087e13583d50515084610783bf0caa07ec0bc859f208e1bdc32f86f50c1e09ac108821f0b921894119828f02f21a2c116847108423e0402c4233a25208b661c8cdd1a0e15b4681421f9f2a0846135859f077e195437b86f50c1e0b0c89488df0ca23372107c6750e423432100c47f0c6211e20f3d02d01921d140e3c7b515a9067e168889c82530d3c0948f868247181409141858e1a1e7a0bad17b218e068a0aec0330006))) (q (q (ReplayFast.packedGroup 6 0x77651f8555148104565148555145500d604d8115145e070c0068377006a422451d41c3879200343f387e91bee1cac0fa8deb03020aea0b1c09b1386164c2db87f30f423084006809b145e389c37e80bf01da2f443ce8a3a822b4414006409b813604540abc2d913f5045641b809b8136003488289ea8137026c0068d33202a038c7138aac81c7256405f8962819f1894373409b822a15842aa800d1a664054071809a806b288c35383bb019e00d432e80710952058a071ce270d4e0eec5538ab1153e033c06880350a0e288c32e80710c4a038a08ac00d06ee164c80d85b70fd21cac8c2902d028a23b40a582e1001a026c71385b70fd21cac3f38df70d4e00341bb83bb00962a2c0678035079a1a4c32e8287156201c425481810c86154204dc965017e256a032c4d90709016616e8fc302ae00f60ee803c80971e0c553400d80ca0ba40258059058644c403282e900960164161826b015a0034181809b1f0604544d581c309d1026e0f2811503c6267c1ba809a822b000c4d7400d80ca0ba4006804a80b30194174804b00b2205c08a85890afe0b9438b405986060bf402c82e90096019400683b1062a3e0c3b985b90387070c3f3431580b207942dc81e3133e1f9c6fb869301350c0e0ae82fd863a019216cc3a50b1e1a7a159c5631d5509c61e6899480cb0ba40258fe300ca05744cf81e321121fcc3d0861283c705744d4409b902625c2032c0bf00ca026c7c1899f079226044d584d705b1026e05f8065133e20dc4bc4065819e0ba402583bb0d4e00d432e82fd017e026c7c181e300ca2a4c42787f30f42350c51241e3951619cc6fb87e7109e2ab204dc0cf05d2012c1dd86a7006a197417e80bf0136078c187806513be26dc8c58df91a85078e54589eb0ce637dc3f385e08137033c174804b07761a9c01a865d05fa02fc0f182b3028a09c4187809a84e309c418a8673060628ba18ac5e113b50c0e3a6872b010e27aa138c7e70fd21fcc6fb872b0f4219cc138830f0f9d09c64ed80871439078e0f1884f155a0c3c4ee84bf137d078e3f387e90fe637dc39587a10ce6078c6a183f683c70c544ed40ff8b26405c0f140d184e203fc24580d101750bfe2778706819f17742ef80ce85c716c436042ab867a419a126c3cd068507962c9859112e906ee17f87e882ef36fc63d85351b51041e2238daa81c702042148a94818f31dc29d8da2810f0eb42c981e480b313843c9404b80c600cc04380e3009602fc5d4822f0f46031c4d585550375012e2988371075e1a9c05f869917521bf4117839707a245fc1f9831911da43d41268c5b009605dc48b810700b10a7e07b891283770f3c143818f132905c60dd8b3281c70b8c043c0630066021c03480e3070225ca071cf8300d214c42d885ef0219021e043831d02b9021e01980630776021c35383cf01c60a7c16e836102960c5c0a2820902e215544d5899f20ee221c32b830312d905c60b88978853f0f3c4bc899f074e0f843cc81c39bee1a4c4ca4171853e267a071c3cf0d4e15740c5906d050e1d3c6fb856f0b26042c38887e7081a14fc2dd86b501c6052c0a281c3088e20d44f640e393d6026e03289e2810f00cc031809b1626021c4d583cf09d21fcc3d0899f14ce260204dc063079e00cc043809b1f0626aa04dc58f0aaa026a043c0330aba021c031409b8b6e0a1c3f9818f0f4226446a1897c810f0f3c146906c8067018c0b880e30066026c15583488067038c1c180331fee021a019c491006626ba1c1c17101c602fc5624349817e0d221c0c5930e390d760c0870881c7038c0318ff706ba1c7438d89ee86bb02fc0b840e381c605c2146cdf70519038e05f8002814302840714351803207521a4c15d13490b6e1e782da8687163c1ef433f8b26163c4fd42d582ba26ba0b8c17100c601a4558417180c601a40b842a199b218bc0fcc3a5138505c6031817100061c6c550871c82e3018c16a817103f21c6c150417182e21c742c989ea82e30eec35380350cc2288c32e84a902e204344cb86250cb10b5604982d302121bcc5f142a18dda1c72146c7e7055d04461d290aa813702941d84063948e010e0888043051a067c031809b09d6404c506409b925e02fc699894080c72ea44e740438222010c0318a5920ea0c744e7881314c5018e021811100c602a4814818120de29641e4833e80c7044404d8a5900c629b44e782d5141a0a8453142d58d4e0eec01a86610cba0d0a031c38105aa018c5344283828a221a031c3c909d2018c141434387920ddc51184a90dce01c4318855103020cfe6f48df70f323efc1a842838aaa13a414387f3031e0d720b1c6470dcd026e7fb8110808704441bb809b076e024c021816b0d5a13245df82df02bf07442968e088087026c0af83b100860f240b18943124a155414f416380860e042194043863a0e041d8893f14aa271c52984e901861f9c3f48df70e560e0c02181e282bf026c26f8110813704441bb816302d61ab470481d122ae026c5e6850b02be0c2c0d5416382c60b4c1c086a7196e0cfc2758283140a32f44d9433f927e24941e48349110e144c4a142838b721fcc3d08d43067e24fa0b1c111141a058c35384670bce052c3bd8209017a195c141876d0f360d0c1e68a6714b10e0e1d886930126271449e802914910e062c9858f13950b561a882d51395) (ReplayFast.packedGroup 6 0x2764114800482d300144fa83bf01be1994107806900c501661af805882bf165c89540d1879203420aec773038d055e0ed821e824706b4181403385d200ca021c2e90085038e0d6815c807f00fc091409d8cda273a01bc09d1c0600b2002c005045e038c01b800502be055c0718939137e164c1d091051411058e271901082bf038c01b815e82a70eac0a9415f82ae163c0b18005006a3f941e980e302be05a41d089b302ce281a0b4c923126e059e1d5856102a5058e01a8a1a82af055c0718037806a014400286fd0b62032401b415782ae058c80a89fa82c7055c071896682af055c002803502bf032437e837d076a3f9469783d3015e38f43268de705260984864823881931bf41be83b500a238cc7eb8fcd1a5e0f4c4af80c882af038c0ab8005006a16c437e8051006f00dc273415781c6055c2b08961202a27b20abc0e305c5054e2c7814f0129050e173887481f70d440eb40e3833e001204ac1bb0b6d022e1be81d4800b03ec51780e30cb603ec002808b01c6164415a895b09c608ea045c00501c6408471980cd012a0ca40454095800a3fa4719820b1f960254002859101f60a3c0f28ab081c703ec0718aa681f703ec030814281f703ec0718a3a8287050c07d80e3006a284c49885910865050e00280fb01c600d47e58fe91c66051410580bd019a02540af8199051e07541a5814302c6054c1d1815682a700d450a81531421058e3de8a35143e28c42c785610e69057e0af84cf000a03ec1e4815f02c60e8c2c88e331fd2082c04a85b90fce1fcc6fb87a11bd240cc0c0914c82c716447198fe9041602540ef803505d6285c143818f051e283a0afc0051c6600d407d80e30f7a284c51b83450562287a0abc6872065054e2c884dd0816158477487b10f8a2e520a1cfe902aa408487b85f50c1503ee07d80050622038c1d283090d3d032e2c880ca81f703ec7e5800481f70e9407180fb07e20a4456240fb874a03ec0b184e9158104ee1b6823081c7038c09d80050286081427585b90b1e2ab20a1c0e3000a1fb439482b510dd038e09d80e312b504ee00282050276050c0a9803502ae37dc3cc909507462854275856482af43140a14153828643c43f341438276038c49c858f1bda0f2401a850d0a8104ee12f8005040a038c16c896681c73fb400240d1879e296204dc13f02f9025e2c886b8811702a44f940878326050a025c4e301c50016002804b13d628bc80a895a8097001441b89c304be24b2002c04b000a021c4dc83811409021e02580050baa2962025c08b000a012c5178d33154d012e0028a2f0096022c0028157012e1a940438ab10ab62a7a043c5a30b2637fc26b81450b721efc043404b8116164c2db87e90e5600140258157000a022c517859301a216dc3f4872b0fce021c0a28df70d4a17c404d8ee50a0600b404a813b15161a4c558413b86da065c0e9408b93d600160028837011601a44d9408b9a861e646fb8633139d00160028837006a022c4de89b500c30184844408b9a861e7c3db8039a11227d2002c83702ae001401c89ff006a1a9404d80d109fe17c411b808b043a059a01cc1570ab6025c4f6400582ae00142c98039055e01861d18ca4807300d40c287b2800b14242db87f30f421fa439583c9050e443c0d68d4302be018401a87b3112a37ac8b780390276054c059800482af055c55681570dda27ac01a91bb0e56270453b40cb8196018a0abc83702ae270a0b1c86b0fe5057e1d18eaa82970db484683d5051200b208ac1650b4e1fdc29386a92175044649684e313e9038e11e85b8819302bc32682611c9211ea05fcc791b7a14d46d3409b82d2105c29540978d4a02ac0c3841309de08043308220806b00347fb80bf019200d42c9858f0222270a01ac0e305d200d40198043017e026c04b855501920446174803500860f3c00689fb02d606040fa8df70f321dbc4f540e385d200d40198043017e026c04b8555001a038c185814b028a4614395879b0ede2ab2071c09b075a0ba401a8033008602fc04b855504d203241e7800d01c63eac83b816b0412195c0c081f50e9a1db414040e38532058c543409b85d200d401980e30aaa156c05f800d013626fc4dc89bb0542138481189bc81370ba401a803301c614c4006809b0616077204dc2e9006a00cc071855b001a026c08890231465026e1748035006602fc298809b01c60324174800d06ee00d40198531038616e4265811120fe05ac5e680a905be06ac326807908f9044629881dc81c70ba401a80970085032605f82e9006a010c006815f0192164c2c78111137d03261748035006614c405f800d02be09dc2aa81150d4e0ddc02181ad05a6329c65b85cf101e1e2c064849101c60c841aa40e381c6279414589dc81c70f3c15d83ad059e038a064c0ed176a27ec15d80c912c5045608a8939005226fa13bc0bf05d200d40198043231a16dc17087e902961cac16d8145126a461449440bf85d200341bb8035006614c4399857f017e1bf456986a70dca1bac325880d0cce17b432982770d990b861e7918d0b6e0a1c3f9818f0f42254c3b789328223163c376811112550aee29090e682d702a48144035801a00d40afc71b061616940b583771f66140c0af41e59516058e1e6818f10522ab201ac00d1fee00d204dca1d144e0dd451540358136270c0b1809b006a)) (q (ReplayFast.packedGroup 6 0x29fc05a858f0565014602c80030246038c019895114ee29fc275824900a20934427809314e10166079800300ca0d4c1d190330f3e1edc3e481810f5a1f5407181ad01d2037408d8059023e0774157411f80b203742d586cb1daa395411581ee8237038c26b85bb0ace2ae4352842681d3000c0328353074640cc3cc8df70f9206043d687d507b2029c07481e312a903a6074803281e7000c0328353074640cc3cf87b7109e1f240c087ad0faa00cc54980e9159103163be80ad8d5642cc78b406580ca02b426c800301c61bf441d40ad80ca043c00184eb015a2a2c1a780c5014e0f040718251155a38cc27f86a5086e0356258895c818b2a2c00180e3024615740c685bb0fd6042c2c281c5028a080a056c10f015a029c00180e3006638cc81080d502fe03a2056c4eb000615742dd87ed100a038c019824902460144719883b017a178c113836b1f9e181a032c00301c63fb4032800312b625541288089845e259a032c0ad02e6256a001c0030b5602240c383c100ca267c0f281ee80cb02240c380c501e609c403240c581120314079c58f02b903160c380890066000c12484eb001a01442dc80938fda20143f38df700660f4c1628363044e09740b786410da204d2001c089030e043c00180a71352164427185b90fce37dc34989950fe61e843f688050e521fa43b6800d03b200cc1e08093130201446a1899f001a263c1d480c509c600cc32d82850236047c341868104ce03cc03e86410cd20cc413240938b22263c0b681f3133d022604981870112164400283bd0612400c0e98aa703cb02f40f24089886602220f9c3c90be506465538a8b09c60d62044c163000a00cc03284d901ee09641c583cd1e3e1f9c0448483154e2a44160849881131eec0448790830f02b44908005030e137c4a84187806600142fb824902d3256c2fc8c9b12c9058e00280a50761053e36e890e81ff038c15c89fb0b520ed410780fe821b06444f540ff829a0802031c06100c6256a04bc5f1135d02064b382051259012e034806112f226a4025892080d3164c2c889f480c701844f5915f154e164c0b1856880bf01844f58aad22be053c2aa80fe808708bc4cf403380660294021898b00c6017c0fa89ce80bf010c01980a51316018c03081f314b21f5403f8a6d0f3e1edc4278a6900b2135c2518a5c80870e04021803300be018454485d51385017e05283cf067e457438f4043806607cc034804280b303742778080808719b40c384d702d100ce02c8043079e00cc02f90e701ea0e842758df70e4a164c2c780970fce02f410b405f821a00cc006803506160bc44aa89650bf2063c02f410d92ce043418e8034821b17e4019858f00860f3c2aa8287031e25540c0800d006a3fdc4968cd912b61af41ad863d0dfa1b143814059843a018c086821f14d201641d88a0d07521bcc6fe822080b3087402c810d043e29a427582090b26273c103898b080208861178a5884130874086821f14d208bc104421f80c6163c1048221076200144c58563005e087a110c4eb0b1e16e43f38df704121a4c10fc173149d087608690e70ea21c4c07a83a109d615c472642178b76157410b82191c6625e210cca890009085e4d5809313f504360868948840f081c002410d80b204341d885d51275083e34686fd0de90436107810d1241083e002871d0b1e4674103896680b30a5c02c420980c603442f98a58812f439c3a8872901ea025c07189a9074213ac00285930612046c1df820913e901664a4800312d20f3c02c895b0ea608bc4b38555050e063c105c17312a901664b2859112a217e414e403d876e0d7c01e805905ba3c347e18218841302f40e942058aaa054a100c58f09d213f42aa899a82330d4c08c419186a603ba049cdf30009022629c84c681030bfc24580808007000c049800481031aac2098191010217ec04441f58b261d72086c55d021907ce721806083cb0f2458541e39d12431454541dd8e4626520edc36d011a1ba20e9c5a71f19070e07b811b1eae07ca0b3ca9f00ba2ab20accac102ce2ad204dc3d702b1005600a809a8377163c26e840b0b6a1fa43e285170a2a0bec6448f4519a104a60c6812882673a8c21880750265067e14d82170d25064e2418ff50f5e1f0a08ac115103906167f680e282d708bc4f540df81be19941df820e82bb08bc4d540cb85064272056cfed00c3018407180a5019608bc0ae80ad03c60dd44ca40cb80060b52056c17300c30294071800d1352267c030898e814b0014052800503860b0c065826b0159032e0b580cb0b2606ec26b85b90fd21cac0c9800503860b0c0ef86c922620ddc545835d191505ae06585930376135c2dc87e90f621cac0c9800503860b0c0ef8a9f155a061455386c91e4605aa0c9c0050326074c06f819e83a7032c2c981bb09ae16e43f487b10e5600141df84370d4a195c5538fb508122e4c0e9852a832700140e1826b058602b40658593037613542dc87e90e5600140e182c3179a09ac2c9819303a705148928a76838706ec0658593030d06ee26b8cd90195067e05584ef0826109c17f84b704021a740204193877e1a9414a852a830f1c7452c4185954e09b4556416b89ba147c205850e8197001405280051f42032a0b4c57111c1032e4f580cb02d200142c889f51c3a1a9419f416987461a7a065c1690196) (ReplayFast.packedGroup 6 0x1dc03c8676800b00cc02390050b0200140b2801f08220452002c033008e17247f38033008e0db400285a11f2a00dc12080050a6238cc0d090c7008500de0398df103d2034c00e8036808f1bec019404386da0f5411380af0c9a0af431b86768067000c5428033220a001201cc003008d00ce0068003211e25aa006c0031565001600280331fde291c01980390e023fbc07c800c807b1bec08b4039807a00cc7f7800514ee42ac37d8039016900f60198fef000a254201cc0331be202f41e380f504f61c92019c0051fee00ae0018a848053000c036401f82ca206c1b6808700560742002c005003e00a41e08f5d07b21bec7e6914f197500a600183a32152251a00fc00500520e8c8558fe907823d741ec81d9003e1bec77b809b1f99007e1e08f5d017a0e8c37d8fcd0cae007c49d8fd10ed61dd4152401f9f9a16b4039865f003d00a60028003074642ac4b5400d8dfe400c0064005805200cc00286ff1fce3a4a019c0291be6256c52c80f505a6042433a8bfe805300a4019400d8bee0032014c5f7005100d6001867509ee25ac6088a6e80673f2c0848a59155a2a9c37986750cda13f42ca84830aee2b9c3ec4029a0060ba400286ff001b03247ca400580060bbc4b54003800a00d418e80030b2600140068163014a00d40198067007600a40c8895a8053001400680a50052204c4b24003800a00340b18035000600cc01d89e30d2637dc3f3831d007100ee0ab803c800b010c01d8005014a263c025856300a229fa025c04b007600cc00280a5131e0b242c991ab04e629c2021c03b000a02940258a77061e263a002c005045e010a002c043007601640028051931e038c2b3855d14f201745414005800a012c2c9804300762544081805080b3012c021803b00b2164c4a8898f09d6038c34a8a891435016602580430076001483887e90e5601464a88a77073a2a2453d404b800600ec4ec4043807625442758003067e276453f8043131e038c2b185bb0d2a1fa450d87c507623874346815e8087000c19f803b13b229fc4a8800502c6155483884fd0fd21cac3e280431c3a199434685150812012c0138a76809716348b7838b017a3c3c24084ba8087000c01d89d902c6155483887e90f621cac3f3895101e229ea01dc0650076012c0528061008601640288063153a158c2b3872b00be1e6c03f406380b2164c4cf8995135e0dbc3cd872b224a27040a285f11355016600189e313d645744bc82d706de0d341d1855d0ace1e6c4ff80c513d9010e02185930eba016202fcaad153e017455840598086029441b899e80a30184052855d0ab60bb44cf89a10d4a0f24065404b8076016402f859300962a74395879b0fd20964028404b8076016402f85930096058c1d8899f124218e4031404b8076016402f85550095018e46489808097164c001804b000a01a45448063005205a2034c003010207cc556405f8006278c49689eb05ae0e8c1b783c5069a1e6c3be805f22ba25e4071855d0ace27fc05689ec80bf000c00281630aaa27ec54480690be5016601d804300b20ae42b18567001e038c187816680b300ec021804b000a058c2aa80590052259c544816880b3000c0318a891559012e4cf80291241010e001804322ba25e4071855d0ace27fc02e89ec8087000c0028163077e15542ad89fb13da0db435284370cc6197c0468e85019d00ee01d804b014a010c2c983ab02a602542db814502921f9c4ca89ab1bee1a4c04b4043814a000c4bc89e3051a19ca01dc03b0b26017c021804b007601641d58593014a26bc24b80948087012c01d805900c200cc06f80a5057241c44c087f30f42350c02140598b26016402fd017153901660528153135500ee025800300b205ac001803300c2037c4e183a9014a25e41a984d70075016600180330096016443189ea80b3000c19f80a5023225e2028c95b06de2552025c051045e014402c809301aa164c025805f0c72037446489810e0a289206ec59312421c144aa40d5800a41c43f487f30e561e8411780031512018c1b78a91073a2552049c05900a2024c06a80dd027a164c4909019130103760b6803281ab012c02f8029061e2482025c00307620ae4544804a812700cc02c8051000a356401980050b2641c43f4872b224a1f9c3dd80031512018c04980ef05ee1a9415f8d5e81270014019819d12c90166028822f000601644bc810d12590166001892d080e1fcc02c87a113c60dbc0b54059800a0efc00185a50fda201410c86a5086e0db41f481110cae197c341808d1ff5014602883a300060cfc755405180a201641d8805f00cb17fc019405f800627ac4ad901b145d0166001833f0b6e1fa439586c901fe01644bc820513550166013800480a3000c4f780e30096058c04085b70fe61e84028805f06de016400189e3040a2a4a02cc00301c6012c0b1808113de16dc3f4872b0b6213dc02c806501260f9c0ac409381c6000c025816313f627d427e81ba80cb000c4f68205156d01660028033057e1934197405181c6000c025800500660b044f781630b6e1fa439587e71bee1a4c028827313c5014607180030096058c10283e71581000e001818500b2000c071805100ca0f0471984d908021a94053843709fe035202cc00300b2048c4a8406580a201640018123045e29da028c0590006038c09180511be6)))) (q (q (ReplayFast.packedGroup 6 0x1bc473041639676330c0db8c4c82bf057c6718cf9023633520afc15f027a055c667415f99c2047c669415d82ba16bc04b854f08d6026a06dc0db214d05762d785c90b8a11ac87d40978b5e15342bd87551eed01362be804c80ff025c03f406980d23152042c04b00c500be042802e82b7115c017415988b200ba0abc455005d0556229802e82a711440174083810600ba0a6c45d005d052e2af802e8293155c0174147889a00ba0a2c44b005d04f6224802e826b111c0174129888a00ba092c443005d048e220802e823f10fc017411b887a00ba08cc43b005d045e230802e822b117c017411188b600ba03fc4f100fd043e0978b70821b183404c40e9889e00ba062c0e90189042e75e84ff0a95041e6608279198d040e0fd8028820317ac7ee800e815713cc05581d5104602b423f8275060103fe3618504800f04fc380864d01fe07241bd80070efe04941c740ff81fe040423d80ad09da09d2080c701027e015c03c86e906fa218207fc7010dd60df41b3837101fe001e13f8007034903fe0bc81010b36078206ecd5701ba355c33e867f1ad101ee31f807b0b5e392a07dc5af0d2d03e6336894881df075c0d4800280eb18b4077807480b343f402c40f58df6012a01bc037196103a607481c10e8103ce0c5882081e303ec09c4043808611fc01740ef836206e40da8b2481d32e140dc8b308053012c01440e582a218642528a3881c713c47f540cd999a033468140e1805e1b1c66e40cd837e070461c8e231699030e212802e815b11f4056802e814301e431b40778d4200ba014c02900c500de656867d196900d60618e94805f00bc01a40338df6207c1688f94805f1bec2cf8f77006a00dc4f69007006e27b401989a1157200bc55b405d849e46d2017c559006a07ec53c8077005e2a7c0038a8c806f00cc4d08ab9006a167c0fd86fb14f20eac01b8ab70ab2165c899843502521d0c395868d151a042c3cd87871f6e1bd454f8a3307260d4c0a3875f0302452452e4037817a00d2019c05d153e2ae401a8033006e46a47198fe91fee1a34066814502aa29e4050819f051e2a32019c00512c227b41e480350066444c06083231465017655c80351d26207c07089ed1fc208bc0fd805c81c300140978f5e806700cc55a40df865a253202cc093000501362c185c480670f24026800300662afc4f6404d806a07ec1ec810f14f21f54026800e80670f640878059005200ca026c4f5009902f637d86a50eee1e548d7878d0b9102de20e8785083502d671f8304815b02b405b80b5017a2df206ecd650cf6359a06ac2f91f0a014c8d240d3973e19e45d0408d811a1acc33d867d1bb5033e0df8cbe8197032c6398d75036a2df2065c0cb18ca06dc5b240cb8372070459740c980923b22026c5af009903166338b67036e35da030cb550d1a051418d8b51169e144c03040bd816e11145c640b7815a02d422d844316fd02d622f845d020d02b60d1915308c2112c6d2406d80da2fca052ccfd169206dc62b40a398ae33f40dc8cc8813715ec78e40979f720c9a04ac1c118a5024e0d38093035e06f46294093968606cc595401d9c8e3ce400e801103aa073c1bb817c806f167c0fd8aab006d02366f18ddd0cfe371a043c66d14b102067f5804a80ff167410a80d8800f0ecc00340778ab20d4c0a6882480cf01dc16882c500ce00e637e803880ef0b141688949058a396c3c386ff076a01dc03f89cf03b23d7c7bc80bd016e3e2c183839f0786444a03fce5b0cae0eb4060911310de0e2438a407785960b14506407580ea05c40e081bf164101d65968c69037a307a039c475209d01b62608ce680d333e429a8ce28007000c0e340678006251a032c0031361018e001896a80c30bdc0df898c80bf2d341fd8d0280b31684707803280a316bc153404d8b3e0cca01ec59f0079012e001804c806f000c026801f806e167c37d85c90b8a132c27884f30b02012c02c805103ce2b14560801f156901464ff89ed13ea27ec212865b0b2a155c58a8192806f00dc028859f0df617242e284cb09e213cc2c0804b14822a0c5628ab915920efc11a85990816270437b8af119a61cfc3a286570935014601b859f0df617242e284f109e61604025805900a1017653c8ab721b22a32028c05d00be014451f405f846a02a42a3405d94f22ad455b8aff047d01667ad84311d4643240e740518aae340a025c6a51ece1dda01bc9ff0b3e1bec2e484cb09e213cc4e189f513da0efc29e86f7046a27ec32b85950aae102c5888192806700cc00280a70b5a2aac0064033800a029c01985af0b422982019c033079200dc8694047895a3d1a021c0a30426010c11984531b21010e22f9176806f000c50c403580062aea019c005014e188400280a7006a00dc0ca8fe91c661544806815501c2010c019403783d20ef4365819b0296192406981ee806b001405386210212001405381e9077a172c194900d0c920f9401b90f7000a029c6f984f51d5a07a41de81ed1be6106c01a4043833201d42a8403782c205542e940338b5a0fa400e842d00f601bc08b803702b600cc1b940378b5a045c1f483bd03b238bc1f681430dba1b6c1568262806b13e4072803480671a6c377826f00e100167fb8004803f155c83440058066011c2e48fe7006600140238f950a623f2c1bf8411015e19340aa81d50356) (q (ReplayFast.packedGroup 6 0xae00c8039038e00ac06c882a805700740e84019803a002c00c8136805300a40158b83024a2e2a015c14d028a36a2014cdbf172e04d46d7401980720074014812b00b2012c0568ee70056026c0dc800b0dc21b6c0788ee501c6006406580c5024a016a02cc1c502d63d1a01cc01d01d2007401c801d00b2031a07ac01d037102e6342802c80c7060c0fe83fd0ece0624112404b803a002c0d381c702cd007600e804b0016018c0fa813280c7012c0e0800b195604bc0b14059801604e40fa8ea2803b012c09680b9003a071c0c781a10235007607a8193038a063405c812d0382012c031819f1c8e3ce400e805880c7064c05c812d0096010602080631b9a05646cb411b809604b405c811e823304640d9811b024504f60dd81b481eb03d40da40b99e7e012c0e08f4700161f8c2ef80b90bba04b409e4155968a33e40a28ce2827b071409e8b0716c635740a281651aa104f60e2840902aa2d84568813d16be0596730831300f2071c2a18ebc82ab071408b8147160a05546a781c70a8605920adc627123d04e609c8d4b1aba056c5b1411f823e085c08b815919a5085e67c815b19a906460c88117028e3382091c1231721046610b8dac81d303a408c42178366056c5c042159d6a075a109c16b083108460b584f4841f03b437440db8f12256a01ac0350f5e1ee46fb874901b5082e26884db12c908260e3851a8233334c670811919dd081e0dd81b8801b3c1c006415d82ba003204bc097001908167d1800c82d305a4006416d82da003203dc07b0019001e003800c80a301440064203848a003203fc07f00190806154800c816f02dc00640d581aa003205ec0bd001907fe7dd800c83f70c8c00641f9866e003204dc09b001907d657c800c807b00f400640d981b200320f9c4b9001907be2e3800c83db096c00641e98f0e00320f3c9e9001907968d7800c83c746a400641e19cb600320efcfb7001907767bb800c83b33dd400641d39f2a00320e8ceaf0019073e748800c83933a4c00641c78b5e00320e2c59b00190706278800c837b13b400641bb8df600320dcc5c9001906d62e2800c834f170c00641958b8200320c9c5bf0019063e2de800c831b1684006416f8b3e00320b5c59d0019058e0058cae81d303a466f811b19a103a609280e9199d05860a1815799be04446714143824a04f46784139827235240ac8b608273045c0ab8b5c81c70034071800281f700342d785c70daa042a076c7010019037e2ee841e81bb1b3c19d40b5a23618440e081b9166d02be7d7800c812b214c04a9121166d02560de81b7184501be037863680ef11ec03b4085812a02ba027c587001900e600586310459003600680848057458c014c00b0092013a006c039001a0f2443e8029005502be5958d3902c5025603e8163036a0252031c11702b6366a020c18d172d00ce71680dc8043082c117810300420f3403189650b32253c1da8af912d2468c0c780031fbe0f4c7b689428043040c0318701004200cc32680ae804304e40ef850902f22444001832100c625942cc859f23421e1c1da860f0d1a1a6c0b083d3004203b44068041016a2eb456d8559028603ec4b440b5816a037a0b0c06301f231042ac8af912d104e6031859f23421e1c327860f0cce008433a40ab98ea14dc6da404f809e04e202dc0cb0156031409a805b16d105566a483131a9d04ee25280530a3a458a097c145027a046c59c8cb108e632a2025c4f3009504ae005813881df35346a9811b1ac5035e06b8b4319a6048c67040d782de056c0a28cce805b18a40b5401f8a863e2200accaf195a0494655400b80160554097802d059a0f2400a801f034d00560168015001605541a981031505033e2618be88133026428e801b8bba065400d8e60817701e474b81a8815731cc63b81351665013661580cf19c1002e005802d858e0b341688a590baa28ba005c12f002a0b348c581930015005600a801f81c6012a00ac103000600541b480a900963814108822303fe03bc00f813b01ae05840558f5d083600b47ad839307220e5403b824706823c1c09580bb0daa0132055c0ab009506ce6ca8d81028a2dda0d3ca4113fe421c562412f810204bc71941a39c5622b20d0d139033d0056001837f0029067e5a68cdd024633b20cec19b171e2dd40ab8b988337066c6c981171b31066e0ac815b1b95055657c804a826305540a68d92802b012c57c800300961bec08185c911be04c409780bd03aa03bc719801483332d24673814519f906562ef8415091d064e1d381f883232d0c09e8b3e830f373408a8dbe82a7054c6cb8dbf02aa2e5a0a9c1531b1e05345bc415381d2056c5c5411f968a061c5a140c7818e047c66a811919c5047e0a98129199d031e66f8cd1023e33c2061c0c319d9019603286fb076a3dbc4e68f7f0cea019c084829f0cda306a057c0af20b60dfc37481d500ae1cea05fc0bf018e14dc2998c70831b2e6c0ab8b78830f055c59e4185830a061c60781251815061e088813d180d06166068c09025230520bfc17f1806302408f8c1482ff05fc6008157181505fe08d813d180905f65cb8b9b027a2e0a0b7cb3f02362cf2002c005014d02e605c816e82e32cfc2998b4282df129c247416d8b5e28e20b5c02506561da20b4ceaf19de33e40b3812919c1059e75188b9026d02ae32680aa82cb) (ReplayFast.packedGroup 6 0x20a00ac0150016057a00bc00b002a016a005c1f51eb606ec005401586fe1b8400b86e10029005e1b581a50015004e067806c8023002c23581b88017002c00b801300220174001816b036a03840e38ea28017004400582531975002e0d680170372002c00980110032011427d80e08033316c66681b11871005e0088edd0026004412b80ee8027002c0dc8011007e0044179903b03a605ac0da81c701510046008802902a6004c00b80191b8605345cd4019822e04445c540178052054c0098187172d004e89c81c703de06540b580088023316c00b80410032004458c8b971b9a051c6d7801b1bae00bc25284ab095a39540098bd11a7a00943b187670fae0d1c10688ad1a4630640f3816d1171006e5cb81471b5e2c640154011802e004400d817d022e05146d8401b803600ac020401b95b2045c58d40118032005c020800b18b6007429b8055038e154475e81e70396011c009801b1c0e004472a8e13003e034c5cd401f822e34945e98d410c0209f4121401b803a14dc00d401d974a045c6f0401b9caa006c08b8d410172377a00dcba300ee2d6a00cc0170082316c04a8eb500a600640db817d15b200ac37140198082002c58c8b971baa37340a38daf20a6004c33c8dd3049613d477c8d3d003e14c405c8dd6802f002c00e8423033e005c04a80b51d6a014c8b182050102052c04c86d91bad005e00e8423033e3cfc62d800b002e006402a80991bae1b448e38dd50036348c1278d6280372e5c5e880311ea60c946b182471a79006630681c70035005e00e8423033e002c62d81450a6a2b6402a81c70aa2081436c86d122c603245d180191652039400b806080ab0194007401d8016316c04d80a701562e0c0cf81b700a6015461d8d21016e019400780b300390196003806481672e0c0db80b2816f316c2a880b38da2005c6d940ab8136004473640a7813600447368dae8137026c8b1860d039e3b9c255800b18b6029c10280a980420402053cee722c6129479f800b1e5a3cec89c81c7021605b48e386cb15d22c0c19289548137002c27a819f02d6077489c40998a7614cc63f408b838e0802041c00b0186003a040c1e9001d01fe081895080fb07fc33340778a6e02e2039c05d03aa071c038c09b0a9d018e4f9805d837600fe0fa80f5037200fc23580070042003a01fc00703ea03d40078ea30043340c676853518b500760558dae800f072400e800706f201f426580ed076a0fbc1e1811c803b072407681f9000e02a4186800506f207847f2903b07a603e433a892d021201c4010820f03da3e240bf80fd00cd001e1be80ed003a001c0fc803e803b0df4031400780e60074076837d0dca075c0ea80071d6a035a00ec30d00ee00741b281d703aa03b4003819e803b01dc0fc81c9003a0014076837d0da207940eb81d5027e017486481aa80ef07242378067058a19d4336819880e701cc23481c880e718c40fc918901150176076805c80e303b4186807103da44e412b811880e30c340e484f500e6018e0eb800703a9016e0c8815480b3210c681404b803a020201fc6e90dd63e2410a8076807300e40a180588073055c67040338d1203ac2f3402d814e27fa009c01319f5006e0ec82130369004e5a381450026339200cc13b0219004e00c80130812067200cc1f5227100560e381b9003a08440da40138026005400d802d0032395469f816b15ee002c6e5814d1b82129400f8d0900663d6c0808537190100ce3148af70a62071c2c5854519020cac01287650e6e1f7476c8127188a3ad46ec4019805a0064009402d802a36643188f3918da44e42988e551a62004c0b58af70066150c684802d0d0a367436d8d9e8067071c07f84890c9601c2009c01b15ee004c01781311b1900be00e84f480270c4c0e38033016e004c0088e61108a177420c851b01a9006e00a8b7517321834318801920b2107200cc60d15ee44e47238011083e05b425280fa802b2bdc00a8b7500162e3c0888b8900322e7475a8b27005e05ac252801f1caa34245ac801b0a62071c2c5854506722cd2017c615022610740098011062621141044019971e04445c48af700323424015cbcb003e18ec7c480331cc2004405b401f82d6129400f4019971e04445c4800b15ee1a1400c816b094a39545ac801b0a62071c2c5854501722cd200dc1011eb614dc59a401995ee05445a982f50a1200fc5938313038e00ca00ac015022e0064041802f022a36e400d81c715ee395469d802b03e200ce04c83568057071c2988117022a36e457b816b094a162c2a185451a1231f401681af0d0a30fc75a8dd08037202469d86231eb60c4c45c8ef918fa12b460b8dcf179e0a8c05980628033045408b8db90032202469d8f5b1f120c4c45c8c7d1a1212b460b802503462f3a00cc117022a36e457b81c70032071427f858b094a006c20e80130022211200cc2f51caa34ec0238bcf038e14c457b816b094a162c2a185451a1231f419580250eca1d9c39b83471db222b461f8c1700a6037c18f40158c82066a005c01d007200ac00c86b70092107400a800b006500ae00c802b1d46005400e8161003200ac751800b1a9e005400e801900563a8c0258121030a016c2608db680b7007400581291aa9016667c812919dd012e0058015003a00e400c804902d201fa00ac019003a00ac005846d0029))) (q (q (ReplayFast.packedGroup 5 0x71c004800d02f2004c0498ea91d4611ac36e81b8802700040e381a500f2015c7ad8e4b0c8a06ec1b586e8801b00240018579001a1a240f580130352024c00586dd03da00aa009c04b001a02bc1ca83910af207ac3448009000201ec0e38ea31dba01bc2358ed703720af41698758801b012c000807b0006071c2ec91431d2e18dc218810503763f348108e330372043c23582b7014a03cc625400983c6000400181c702f200240d28057106a3d6a004c1c701263aa47518edd00de11ac12980368003012c00081c7001e00240258001038e003c00680dd03710036025800d0002000c0e3800f003206e419d8d290dae1b5475480690e32004c0bd81410cfa028c33a91491e05004e02580190372071c007800106761b54056800d0dae000c75487191a52082c04f808f071e008c19e81411f4a039c0f98635002500660258001038e003c0dc833b0daa00e2006c04b0002071c007800d0096160419d8d2903721b3c36a820b1d3600e2006c04b0002071c0078009831e0082000c1c7034a0004265801b031e007c0014001803200240e38627000606e401280010d5a3a9c00e40018096071c00785810406388c39c80ad0416003474d8001029600a40b84025838e15e42c08e9d029d006600481c70c4e000c3878019003b012c0e381a505560dac026801d178e00940df84c117c900962608bd6803b33bc61681bf198100660e381a5031e000c1b5801e801300740128009005e06f400c402f8096007401281c70012193423b81a506d6388c1558627000615e43f8804d12be2f1c08381bf185a30c433f8c328013007401281c7034a189c01780090c9a02b2004c18f037a00248c786e3066a1baa017c01d004a071c31380030af211e40c781bd0fe200ac3448d5b1d3a007a015c04b038e05d2012c04b038e189c0ad80d722c6016a00ec01d0016000c012804b038e00740ad80030016003c0a58b430e7200a609a8ce0803b071c2c0801d1c46086c00c401d8096013c10581c7034a000c00e8739004b063c00fc1c701990076025804f0416006e19a804b038e003c000801d0a66006c677401d8096071c0078cdf0037063c02c40198096071c2bc86271c4638340118032802f0dac0d24003840e071c0dd8003037a020c00581c7179644e4374400988de0022009c01309890056025837f00060054105837b001e005c31586d70002314429b8cee802f012c105801506f6003c00b81bb0021005e05f86d702ed0056025800b002a014410540158016057400a80730371005600581c700e236fc62d808b171606dc001400b802e012c005837f06f6005402480b100d6025c007833b0dae) (ReplayFast.packedGroup 4 0x9c32b80351589000e0258001021219d45f9866d00cd000602580090de6071c00080050cea0424001809d17e5000e02580090006034437981f71bee1e64610400380961bcc33a81090005002602581c70002001400483c912b627ac26d800b145e030400881c2801700241e483cd151606ec025800112b603dc0e3800500c62fdc0cb8e83178a07ec8af4009801a002c081804b038e0004002895b214e1d343958a770d920eac12a8aa7001202f2006c04b0016071c007800d002600544aa8d1900fd005602581c70002003c2bc803b12a206ec1f481ff007a077c4b385e50d1a076c21a86450291004e025800d1276036c008c18100c60002006d1270017012c0e38001000a24b44f580f71bfa0e8c08189d8801306f43e04003810e2fca000c1c70af216040008009002e0064005800300f202440508e971c960734294821b0bba179423186dd00fa0232001c0010012005c00c8011000600340059057002900460e385790b022ebc00985250dba004200cc0090002071c2bc858100322ebc35285248033005c00480010006071c05d804b038e006437586e7031e3e2482b820b0189006603a85230086063c05a40178012000400181c70af216043188edd22721194725852500f21b7c0424013838e005a006c18f00bd002608180010006)) (q (ReplayFast.packedGroup 2 0x314c2ac8088800b05cc00040038002019407b8003000a062c165804b0002001c0e38c4b05562f8a002c04b038e00140164003838e000403280070006069400580090316312a004c04b038e29040168f99152d000e07b800100120b14001400b81ee000c1628000801309cc0004005809600040e385790202) (ReplayFast.packedGroup 0 0x102de04f2000c04b0006071c000806512d2062c0038005034a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24015 : (runProg 6 (evenMask 217) (s24015,get4 s24015 0) p24015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h24 h39 h56 h63 h64 h79 h80 h84 h103 h108 h120 h124 h126 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s24015 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5186 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7128,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2529 49)⟩,⟨⟨Z148,Z4147,Z148,Z148⟩,⟨(R Z1117 u24 24),Z5638,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1871,Z7383,Z1871,Z1871⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z332,(R (R Z4672 u63 63) u127 127),Z332,Z332⟩,⟨Z1330,(R Z6398 u64 64),Z1330,Z1330⟩,⟨(R u109 Z2115 109),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z512,(R (R Z4965 u63 63) u127 127),Z512,Z512⟩,⟨(R u29 Z1468 29),Z6852,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z7737,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z959 u20 20),Z5447,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1763,(R Z7181 u108 108),Z1763,Z1763⟩,(R u49 Z2578 49)⟩,⟨⟨Z178,(R (R Z4366 u63 63) u127 127),Z178,Z178⟩,⟨Z1165,Z5718,Z1165,Z1165⟩,⟨Z1948,(R (R Z7419 u16 16) u80 80),Z1948,Z1948⟩,(R u126 Z2979 126)⟩,⟨⟨Z380,(R (R Z4750 u63 63) u127 127),Z380,Z380⟩,⟨Z1360,Z6748,Z1360,Z1360⟩,⟨Z2180,(R Z7538 u64 64),Z2180,Z2180⟩,Z3359⟩,⟨⟨(R Z559 u79 79),(R (R Z5020 u63 63) u127 127),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1500,(R Z6880 u64 64),Z1500,Z1500⟩,⟨(R u109 Z2359 109),(R Z7767 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4024,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1019 84),(R (R Z5498 u63 63) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1822,(R Z7274 u108 108),Z1822,Z1822⟩,Z2628⟩,⟨⟨Z261,Z4470,Z261,Z261⟩,⟨Z1229,(R (R Z5801 u63 63) u127 127),Z1229,Z1229⟩,⟨(R u39 Z1984 39),(R (R Z7436 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z3025 u63 63)⟩,⟨⟨(R u65 Z440 65),Z4817,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,(R (R Z6785 u16 16) u80 80),Z1408,Z1408⟩,⟨(R Z2212 u47 47),(R Z7622 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3452⟩,⟨⟨Z585,Z5097,Z585,Z585⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z6943 u16 16) u80 80),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2482 u108 108),Z7803,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4082,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1039 84),Z5554,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1838,(R Z7341 u24 24),Z1838,Z1838⟩,(R u126 Z2777 126)⟩,⟨⟨Z290,Z4564,Z290,Z290⟩,⟨(R u93 Z1287 93),(R Z6098 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2044 56),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u124 Z3096 124)⟩,⟨⟨Z496,(R (R Z4867 u63 63) u127 127),Z496,Z496⟩,⟨(R u124 Z1443 124),(R (R Z6822 u24 24) u108 108),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2253,(R (R Z7671 u24 24) u108 108),Z2253,Z2253⟩,Z3498⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5133,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7069 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R Z7842 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3841,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z883,Z5424,Z883,Z883⟩,⟨Z1712,(R Z7138 u108 108),Z1712,Z1712⟩,(R u113 Z2549 113)⟩,⟨⟨(R Z162 u20 20),Z4163,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1131,Z5658,Z1131,Z1131⟩,⟨(R u109 Z1905 109),(R (R Z7403 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z4692 u63 63) u127 127),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1344,(R (R Z6490 u24 24) u64 64),Z1344,Z1344⟩,⟨Z2136,(R (R Z7481 u16 16) u80 80),Z2136,Z2136⟩,Z3323⟩,⟨⟨(R u15 Z518 15),Z4973,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u29 Z1474 29),Z6858,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),(R Z7741 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3978,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z968 84),Z5457,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1799,(R (R Z7191 u16 16) u80 80),Z1799,Z1799⟩,(R u49 Z2590 49)⟩,⟨⟨(R u84 Z184 84),Z4378,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1180,Z5732,Z1180,Z1180⟩,⟨Z1961,(R (R (R Z7424 u16 16) u24 24) u80 80),Z1961,Z1961⟩,(R u124 Z2986 124)⟩,⟨⟨Z386,Z4757,Z386,Z386⟩,⟨Z1370,(R Z6763 u64 64),Z1370,Z1370⟩,⟨(R Z2185 u108 108),(R (R Z7571 u24 24) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3395⟩,⟨⟨(R Z563 u79 79),(R (R Z5028 u63 63) u127 127),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1505 29),(R (R Z6886 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7775 u64 64),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4046 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1025 84),Z5521,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1826,(R (R Z7294 u16 16) u80 80),Z1826,Z1826⟩,(R u124 Z2668 124)⟩,⟨⟨Z267,(R (R Z4512 u63 63) u127 127),Z267,Z267⟩,⟨Z1235,(R (R Z5842 u63 63) u127 127),Z1235,Z1235⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z7440 u16 16) u80 80),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R u124 Z3034 124)⟩,⟨⟨Z471,(R (R Z4825 u63 63) u127 127),Z471,Z471⟩,⟨Z1412,(R (R Z6789 u16 16) u80 80),Z1412,Z1412⟩,⟨Z2235,(R (R Z7645 u24 24) u108 108),Z2235,Z2235⟩,Z3458⟩,⟨⟨Z593,Z5106,Z593,Z593⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z6970 u64 64),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7816 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4096,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),(R (R Z5571 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1850,(R Z7346 u108 108),Z1850,Z1850⟩,Z2787⟩,⟨⟨Z295,(R (R Z4588 u63 63) u127 127),Z295,Z295⟩,⟨Z1307,(R Z6166 u64 64),Z1307,Z1307⟩,⟨(R u56 Z2049 56),(R (R Z7458 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z500,(R (R Z4893 u63 63) u127 127),Z500,Z500⟩,⟨(R u84 Z1447 84),(R Z6832 u108 108),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2266 u60 60),(R Z7678 u24 24),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3506⟩,⟨⟨(R Z718 u80 80),Z5143,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1650,(R (R Z7073 u16 16) u80 80),Z1650,Z1650⟩,(R u113 Z2513 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3852,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z920 84),Z5433,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1736,Z7148,Z1736,Z1736⟩,(R u113 Z2554 113)⟩,⟨⟨(R Z166 u20 20),(R (R Z4187 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1140,(R (R Z5679 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1924,(R (R (R Z7411 u16 16) u24 24) u80 80),Z1924,Z1924⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z354,Z4733,Z354,Z354⟩,⟨Z1352,(R Z6543 u108 108),Z1352,Z1352⟩,⟨Z2151,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2151,Z2151⟩,Z3333⟩,⟨⟨Z536,Z4991,Z536,Z536⟩,⟨(R u93 Z1484 93),(R Z6865 u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R Z7748 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4000,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z972 84),Z5464,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1813 u103 103),(R (R Z7196 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2604 113)⟩,⟨⟨Z189,Z4422,Z189,Z189⟩,⟨Z1193,(R (R Z5742 u63 63) u127 127),Z1193,Z1193⟩,⟨Z1969,(R (R (R Z7428 u16 16) u24 24) u80 80),Z1969,Z1969⟩,(R u126 Z2990 126)⟩,⟨⟨Z398,Z4800,Z398,Z398⟩,⟨Z1388,Z6771,Z1388,Z1388⟩,⟨Z2189,Z7592,Z2189,Z2189⟩,Z3413⟩,⟨⟨Z568,(R (R Z5050 u63 63) u127 127),Z568,Z568⟩,⟨(R u93 Z1528 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,(R Z7786 u64 64),Z2435,Z2435⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4052,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1031 84),Z5532,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1830,(R (R Z7299 u16 16) u80 80),Z1830,Z1830⟩,(R u113 Z2713 113)⟩,⟨⟨Z277,Z4528,Z277,Z277⟩,⟨(R u84 Z1244 84),(R Z5982 u24 24),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z7445 u16 16) u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u124 Z3080 124)⟩,⟨⟨Z481,(R (R Z4837 u63 63) u127 127),Z481,Z481⟩,⟨Z1419,(R Z6799 u108 108),Z1419,Z1419⟩,⟨(R Z2239 u108 108),(R Z7654 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3464⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5118,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1580 93),(R (R Z7021 u64 64) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2493 49),(R Z7824 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4118 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1857,Z7362,Z1857,Z1857⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z299,(R (R Z4618 u63 63) u127 127),Z299,Z299⟩,⟨Z1318,(R (R Z6311 u16 16) u80 80),Z1318,Z1318⟩,⟨Z2071,(R (R Z7462 u16 16) u80 80),Z2071,Z2071⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z504,Z4909,Z504,Z504⟩,⟨(R u124 Z1452 124),(R Z6841 u108 108),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2299 45),(R Z7690 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3533⟩,⟨⟨Z722,Z5159,Z722,Z722⟩,⟨(R Z1656 u80 80),(R (R Z7077 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2517 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z5438,Z926,Z926⟩,⟨Z1759,(R (R Z7157 u64 64) u108 108),Z1759,Z1759⟩,(R u113 Z2558 113)⟩,⟨⟨Z174,Z4326,Z174,Z174⟩,⟨Z1145,(R (R Z5701 u63 63) u127 127),Z1145,Z1145⟩,⟨Z1943,(R (R Z7415 u16 16) u80 80),Z1943,Z1943⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4741,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1356,(R (R Z6650 u64 64) u108 108),Z1356,Z1356⟩,⟨Z2159,Z7522,Z2159,Z2159⟩,Z3351⟩,⟨⟨Z547,Z5005,Z547,Z547⟩,⟨(R u93 Z1490 93),Z6869,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),Z7754,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4011,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,Z5476,Z988,Z988⟩,⟨Z1818,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1818,Z1818⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z227 65),Z4444,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1198,(R (R Z5778 u63 63) u127 127),Z1198,Z1198⟩,⟨Z1974,(R (R (R Z7432 u16 16) u24 24) u80 80),Z1974,Z1974⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨(R Z405 u80 80),Z4806,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1403,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1403,Z1403⟩,⟨Z2204,(R Z7611 u64 64),Z2204,Z2204⟩,Z3430⟩,⟨⟨Z575,Z5091,Z575,Z575⟩,⟨(R u93 Z1532 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z7798 u108 108),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4072,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1035 84),(R (R Z5541 u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1834,(R (R Z7305 u16 16) u80 80),Z1834,Z1834⟩,Z2744⟩,⟨⟨Z285,(R (R Z4549 u63 63) u127 127),Z285,Z285⟩,⟨(R u29 Z1260 29),(R Z6026 u64 64),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z2039 39),(R (R Z7450 u16 16) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z3087 124)⟩,⟨⟨Z489,Z4852,Z489,Z489⟩,⟨(R (R Z1439 u20 20) u60 60),Z6813,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2246,(R Z7662 u24 24),Z2246,Z2246⟩,Z3489⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5126 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,(R Z7041 u24 24),Z1606,Z1606⟩,⟨(R u49 Z2502 49),Z7834,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1101,(R (R Z5616 u63 63) u127 127),Z1101,Z1101⟩,⟨(R Z1866 u108 108),Z7375,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u56 Z2841 56)⟩,⟨⟨(R u39 Z310 39),Z4655,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1325,(R (R Z6338 u16 16) u80 80),Z1325,Z1325⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z7468 u16 16) u80 80) u108 108),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z508,(R (R Z4920 u63 63) u127 127),Z508,Z508⟩,⟨(R u84 Z1456 84),(R Z6847 u64 64),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2313 109),(R (R Z7717 u64 64) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3542⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z5173,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7083 u24 24),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2524 49),Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5419,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7130 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2530 49)⟩,⟨⟨Z150,Z4154,Z150,Z150⟩,⟨(R Z1118 u24 24),(R (R Z5642 u63 63) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7398 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨(R Z347 u79 79),Z4676,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1335,(R Z6446 u64 64),Z1335,Z1335⟩,⟨(R u109 Z2116 109),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3317⟩,⟨⟨(R u15 Z513 15),Z4968,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u29 Z1469 29),(R Z6855 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z7738,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3970 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z960 u20 20),Z5449,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1765,(R Z7187 u64 64),Z1765,Z1765⟩,(R u49 Z2579 49)⟩,⟨⟨Z180,(R (R Z4367 u63 63) u127 127),Z180,Z180⟩,⟨Z1167,Z5719,Z1167,Z1167⟩,⟨Z1950,(R (R Z7421 u16 16) u80 80),Z1950,Z1950⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z382,Z4753,Z382,Z382⟩,⟨Z1365,(R (R Z6749 u16 16) u80 80),Z1365,Z1365⟩,⟨Z2182,(R (R Z7551 u64 64) u108 108),Z2182,Z2182⟩,Z3372⟩,⟨⟨(R Z560 u79 79),Z5022,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1501 29),(R Z6882 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),(R Z7769 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1020 84),(R (R Z5502 u63 63) u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1823,(R (R Z7277 u64 64) u108 108),Z1823,Z1823⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z262,Z4496,Z262,Z262⟩,⟨Z1230,Z5802,Z1230,Z1230⟩,⟨(R u39 Z1987 39),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z3028 124)⟩,⟨⟨Z455,Z4819,Z455,Z455⟩,⟨Z1409,(R (R (R Z6786 u16 16) u80 80) u108 108),Z1409,Z1409⟩,⟨Z2229,(R (R Z7636 u24 24) u108 108),Z2229,Z2229⟩,Z3454⟩,⟨⟨(R Z587 u16 16),(R (R Z5101 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1553,(R (R Z6944 u16 16) u80 80),Z1553,Z1553⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7807 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4084,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1040 84),(R (R Z5558 u63 63) u127 127),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1845,(R (R Z7342 u24 24) u64 64),Z1845,Z1845⟩,(R u126 Z2778 126)⟩,⟨⟨Z291,Z4566,Z291,Z291⟩,⟨(R u93 Z1292 93),Z6102,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2045,(R (R Z7455 u16 16) u80 80),Z2045,Z2045⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z497,Z4869,Z497,Z497⟩,⟨(R u84 Z1444 84),(R Z6823 u24 24),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2255,(R (R (R Z7672 u24 24) u64 64) u108 108),Z2255,Z2255⟩,Z3500⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z5137 u63 63) u127 127),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z7070 u16 16) u24 24) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7845 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3843,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z904 u20 20),Z5426,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1723,Z7139,Z1723,Z1723⟩,(R u113 Z2550 113)⟩,⟨⟨Z163,Z4164,Z163,Z163⟩,⟨Z1133,(R (R Z5662 u63 63) u127 127),Z1133,Z1133⟩,⟨(R u109 Z1906 109),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2942 u125 125)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z4706 u63 63) u127 127),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1347,Z6534,Z1347,Z1347⟩,⟨Z2138,(R (R Z7484 u16 16) u80 80),Z2138,Z2138⟩,Z3324⟩,⟨⟨(R u15 Z519 15),(R (R Z4978 u63 63) u127 127),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u29 Z1476 29),(R Z6862 u64 64),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7742,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z969 84),Z5458,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1800,(R (R Z7193 u16 16) u80 80),Z1800,Z1800⟩,(R u49 Z2591 49)⟩,⟨⟨Z185,(R (R Z4418 u63 63) u127 127),Z185,Z185⟩,⟨Z1181,Z5733,Z1181,Z1181⟩,⟨Z1962,(R (R (R Z7425 u16 16) u24 24) u80 80),Z1962,Z1962⟩,(R u124 Z2987 124)⟩,⟨⟨Z389,Z4761,Z389,Z389⟩,⟨Z1380,(R (R Z6764 u16 16) u80 80),Z1380,Z1380⟩,⟨(R Z2186 u108 108),(R Z7576 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3397⟩,⟨⟨(R Z564 u79 79),(R (R Z5041 u63 63) u127 127),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1506 29),(R (R Z6902 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),(R Z7776 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4047 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1026 84),Z5526,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1827,(R (R (R Z7295 u16 16) u24 24) u80 80),Z1827,Z1827⟩,(R u124 (R u84 Z2669 84) 124)⟩,⟨⟨Z268,Z4514,Z268,Z268⟩,⟨(R u84 Z1238 84),(R (R Z5846 u63 63) u127 127),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2030,(R (R Z7442 u16 16) u80 80),Z2030,Z2030⟩,(R u124 Z3035 124)⟩,⟨⟨Z472,Z4827,Z472,Z472⟩,⟨Z1413,(R (R Z6791 u16 16) u80 80),Z1413,Z1413⟩,⟨(R Z2236 u108 108),(R Z7646 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3460⟩,⟨⟨Z594,Z5108,Z594,Z594⟩,⟨(R u29 Z1564 29),(R (R Z6981 u24 24) u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7818 u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4098,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),Z5572,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1851,(R Z7352 u64 64),Z1851,Z1851⟩,(R u56 (R u39 Z2790 39) 56)⟩,⟨⟨Z296,Z4595,Z296,Z296⟩,⟨Z1309,(R Z6290 u64 64),Z1309,Z1309⟩,⟨(R u56 Z2050 56),(R (R Z7459 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z501,(R (R Z4897 u63 63) u127 127),Z501,Z501⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z6838 u64 64),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R Z2267 u60 60),(R (R Z7686 u24 24) u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3527⟩,⟨⟨(R Z719 u80 80),(R (R Z5147 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1653 u80 80),(R (R Z7074 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2514 113),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3855,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z921 84),Z5434,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1749,(R Z7151 u64 64),Z1749,Z1749⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z167 u20 20),(R (R Z4188 u63 63) u127 127),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1142,(R (R Z5692 u63 63) u127 127),Z1142,Z1142⟩,⟨Z1931,(R (R Z7412 u16 16) u80 80),Z1931,Z1931⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z357,Z4737,Z357,Z357⟩,⟨Z1353,(R Z6574 u108 108),Z1353,Z1353⟩,⟨Z2152,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2152,Z2152⟩,Z3335⟩,⟨⟨Z541,Z4997,Z541,Z541⟩,⟨(R u93 Z1485 93),(R Z6866 u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R Z7749 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4002,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,(R (R Z5472 u63 63) u127 127),Z979,Z979⟩,⟨(R Z1814 u103 103),(R (R Z7197 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u1 Z195 1),Z4426,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1195,(R (R Z5746 u63 63) u127 127),Z1195,Z1195⟩,⟨Z1971,(R (R (R Z7429 u16 16) u24 24) u80 80),Z1971,Z1971⟩,(R u126 Z2991 126)⟩,⟨⟨(R Z400 u80 80),Z4801,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1394,(R Z6772 u108 108),Z1394,Z1394⟩,⟨Z2197,(R Z7596 u64 64),Z2197,Z2197⟩,Z3417⟩,⟨⟨Z569,Z5088,Z569,Z569⟩,⟨(R u93 Z1529 93),(R (R Z6933 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z7795 u64 64),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4062,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1032 84),Z5533,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1831,(R (R (R Z7300 u16 16) u80 80) u108 108),Z1831,Z1831⟩,(R u113 Z2714 113)⟩,⟨⟨Z281,Z4531,Z281,Z281⟩,⟨(R Z1251 u120 120),Z5990,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u39 Z2034 39),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z3082 124)⟩,⟨⟨Z483,Z4838,Z483,Z483⟩,⟨Z1425,Z6801,Z1425,Z1425⟩,⟨(R Z2240 u108 108),(R (R Z7659 u24 24) u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3465⟩,⟨⟨(R Z615 u108 108),Z5120,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1581 93),(R Z7026 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),(R (R Z7829 u64 64) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4119 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),Z5602,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,(R Z7363 u108 108),Z1860,Z1860⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z300,(R (R Z4619 u63 63) u127 127),Z300,Z300⟩,⟨Z1321,(R (R Z6315 u16 16) u80 80),Z1321,Z1321⟩,⟨Z2074,(R (R Z7464 u16 16) u80 80),Z2074,Z2074⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z505,Z4910,Z505,Z505⟩,⟨(R u84 Z1453 84),Z6842,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2300 45),(R Z7696 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3534⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z5160,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R Z1657 u80 80),(R (R Z7078 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2519 113),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z929,(R (R Z5442 u63 63) u127 127),Z929,Z929⟩,⟨Z1760,(R Z7169 u64 64),Z1760,Z1760⟩,Z2575⟩,⟨⟨(R u84 Z175 84),Z4334,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1146,Z5708,Z1146,Z1146⟩,⟨Z1945,(R (R (R Z7416 u16 16) u80 80) u108 108),Z1945,Z1945⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4742,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1357,(R Z6670 u64 64),Z1357,Z1357⟩,⟨Z2170,(R Z7524 u108 108),Z2170,Z2170⟩,Z3352⟩,⟨⟨Z548,Z5006,Z548,Z548⟩,⟨(R u93 Z1493 93),(R Z6873 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),(R Z7758 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4012,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1016 84),(R (R Z5480 u63 63) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1819,(R Z7264 u64 64),Z1819,Z1819⟩,(R u113 Z2615 113)⟩,⟨⟨Z244,(R (R Z4466 u63 63) u127 127),Z244,Z244⟩,⟨Z1199,(R (R Z5782 u63 63) u127 127),Z1199,Z1199⟩,⟨Z1975,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z1975,Z1975⟩,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨(R u1 Z408 1),(R (R Z4812 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1405,(R (R Z6782 u16 16) u80 80),Z1405,Z1405⟩,⟨Z2209,(R Z7613 u108 108),Z2209,Z2209⟩,Z3434⟩,⟨⟨Z579,Z5092,Z579,Z579⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7800 u108 108),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4074,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1036 84),Z5544,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1835,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1835,Z1835⟩,(R u56 Z2750 56)⟩,⟨⟨Z287,(R (R Z4550 u63 63) u127 127),Z287,Z287⟩,⟨(R u29 Z1273 29),Z6034,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u56 (R u39 Z2040 39) 56),(R (R Z7451 u16 16) u80 80),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,(R u124 Z3089 124)⟩,⟨⟨Z491,(R (R Z4858 u63 63) u127 127),Z491,Z491⟩,⟨Z1440,(R Z6817 u64 64),Z1440,Z1440⟩,⟨Z2247,(R Z7663 u24 24),Z2247,Z2247⟩,Z3493⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5127,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7053 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2505 49),(R Z7836 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4138,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1102,(R (R Z5624 u63 63) u127 127),Z1102,Z1102⟩,⟨(R Z1868 u108 108),(R Z7376 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u56 Z2843 56)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4656,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1327,(R (R Z6339 u16 16) u80 80),Z1327,Z1327⟩,⟨(R Z2082 u120 120),(R (R (R Z7469 u16 16) u80 80) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨Z509,Z4952,Z509,Z509⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6848,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2314 109),Z7733,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3543⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5177 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7095 u24 24),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2525 49),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5420,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7131,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2531 49)⟩,⟨⟨Z156,Z4156,Z156,Z156⟩,⟨(R Z1119 u24 24),(R (R Z5646 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z1879 45),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4690 u63 63) u127 127),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1341,(R (R Z6466 u24 24) u108 108),Z1341,Z1341⟩,⟨(R u109 Z2121 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3318⟩,⟨⟨Z516,Z4969,Z516,Z516⟩,⟨(R u29 Z1470 29),(R Z6856 u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),Z7739,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3974,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z962,(R (R Z5453 u63 63) u127 127),Z962,Z962⟩,⟨(R u39 Z1770 39),(R (R Z7189 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2588 49)⟩,⟨⟨(R u84 Z181 84),(R (R Z4368 u63 63) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1172 u24 24),Z5720,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1951,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1951,Z1951⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨Z383,Z4754,Z383,Z383⟩,⟨Z1368,(R Z6757 u108 108),Z1368,Z1368⟩,⟨(R Z2183 u108 108),(R Z7556 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3392⟩,⟨⟨(R Z561 u79 79),Z5023,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1502 29),(R Z6883 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7770,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4028,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1021 84),Z5515,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1824,Z7278,Z1824,Z1824⟩,(R u124 Z2662 124)⟩,⟨⟨Z263,(R (R Z4510 u63 63) u127 127),Z263,Z263⟩,⟨(R u84 Z1232 84),(R (R Z5806 u63 63) u127 127),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u39 Z1996 39),(R (R Z7438 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3029 124)⟩,⟨⟨Z459,Z4820,Z459,Z459⟩,⟨Z1410,(R (R Z6787 u16 16) u80 80),Z1410,Z1410⟩,⟨Z2230,(R Z7641 u24 24),Z2230,Z2230⟩,Z3455⟩,⟨⟨(R Z588 u16 16),Z5103,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1554 29),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7811 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4088,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1041 84),Z5566,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1847,Z7344,Z1847,Z1847⟩,(R u126 Z2780 126)⟩,⟨⟨Z293,Z4568,Z293,Z293⟩,⟨(R u93 Z1293 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2046 56),(R (R Z7456 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z498,(R (R Z4875 u63 63) u127 127),Z498,Z498⟩,⟨Z1445,Z6830,Z1445,Z1445⟩,⟨Z2257,(R Z7673 u24 24),Z2257,Z2257⟩,Z3503⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5141,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7071 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2511 113),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3847,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z906 u20 20),(R (R Z5430 u63 63) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1734,(R Z7145 u108 108),Z1734,Z1734⟩,(R u113 Z2551 113)⟩,⟨⟨(R Z164 u20 20),Z4166,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1134,(R (R Z5671 u63 63) u127 127),Z1134,Z1134⟩,⟨(R u109 Z1917 109),(R (R Z7409 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2946⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4707 u63 63) u127 127),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1349,Z6539,Z1349,Z1349⟩,⟨Z2145,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2145,Z2145⟩,Z3325⟩,⟨⟨Z522,Z4984,Z522,Z522⟩,⟨(R u29 Z1477 29),(R Z6863 u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z7743,Z2329,Z2329⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3994,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z970 84),Z5459,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1811,(R (R Z7194 u16 16) u80 80),Z1811,Z1811⟩,(R u113 Z2602 113)⟩,⟨⟨(R u84 Z186 84),(R (R Z4420 u63 63) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1183,(R (R Z5737 u63 63) u127 127),Z1183,Z1183⟩,⟨Z1963,(R (R (R Z7426 u16 16) u24 24) u80 80),Z1963,Z1963⟩,(R u124 Z2988 124)⟩,⟨⟨Z392,(R (R Z4767 u63 63) u127 127),Z392,Z392⟩,⟨Z1381,Z6768,Z1381,Z1381⟩,⟨Z2187,(R (R Z7577 u24 24) u64 64),Z2187,Z2187⟩,Z3399⟩,⟨⟨Z565,Z5042,Z565,Z565⟩,⟨(R u29 Z1508 29),(R Z6910 u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7778 u108 108),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4048 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1027 84),Z5527,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1828,(R (R Z7296 u16 16) u80 80),Z1828,Z1828⟩,(R u124 (R u84 Z2674 84) 124)⟩,⟨⟨Z275,Z4518,Z275,Z275⟩,⟨(R u84 Z1239 84),(R (R Z5856 u63 63) u127 127),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u39 Z2031 39),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R Z3051 u127 127)⟩,⟨⟨Z475,Z4829,Z475,Z475⟩,⟨Z1414,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1414,Z1414⟩,⟨(R Z2237 u108 108),(R (R Z7651 u24 24) u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3462⟩,⟨⟨Z605,Z5110,Z605,Z605⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z7015 u64 64),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2490 49),(R (R Z7822 u64 64) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z7357,Z1854,Z1854⟩,(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨Z297,Z4596,Z297,Z297⟩,⟨Z1315,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1315,Z1315⟩,⟨Z2067,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2067,Z2067⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z502,Z4906,Z502,Z502⟩,⟨(R u124 Z1449 124),Z6839,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2268 u60 60),(R (R Z7687 u24 24) u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3528⟩,⟨⟨(R Z720 u80 80),(R (R Z5156 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1654,(R (R (R Z7075 u16 16) u80 80) u108 108),Z1654,Z1654⟩,(R u113 Z2515 113),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3856,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z923 84),Z5436,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1755,(R Z7152 u108 108),Z1755,Z1755⟩,(R u113 Z2556 113)⟩,⟨⟨Z172,Z4317,Z172,Z172⟩,⟨Z1143,Z5693,Z1143,Z1143⟩,⟨Z1936,(R (R Z7413 u16 16) u80 80),Z1936,Z1936⟩,(R Z2970 u60 60)⟩,⟨⟨Z360,Z4738,Z360,Z360⟩,⟨Z1354,(R Z6575 u108 108),Z1354,Z1354⟩,⟨Z2157,(R (R Z7505 u24 24) u108 108),Z2157,Z2157⟩,Z3337⟩,⟨⟨Z542,(R (R Z5001 u63 63) u127 127),Z542,Z542⟩,⟨(R u93 Z1486 93),(R Z6867 u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),(R Z7750 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4006,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,Z5474,Z980,Z980⟩,⟨Z1815,(R (R Z7198 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2612 113)⟩,⟨⟨(R u65 Z221 65),Z4430,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1196,(R (R Z5760 u63 63) u127 127),Z1196,Z1196⟩,⟨Z1972,(R (R (R Z7430 u16 16) u24 24) u80 80),Z1972,Z1972⟩,Z2999⟩,⟨⟨(R Z401 u80 80),Z4802,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1396,Z6774,Z1396,Z1396⟩,⟨Z2198,(R Z7604 u64 64),Z2198,Z2198⟩,Z3422⟩,⟨⟨Z573,Z5089,Z573,Z573⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z7796 u64 64),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4064,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1033 84),Z5535,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1832,(R (R Z7301 u16 16) u80 80),Z1832,Z1832⟩,(R Z2731 u125 125)⟩,⟨⟨Z282,Z4534,Z282,Z282⟩,⟨Z1254,Z5994,Z1254,Z1254⟩,⟨(R u39 Z2035 39),(R (R Z7447 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 Z3083 124)⟩,⟨⟨Z486,(R (R Z4848 u63 63) u127 127),Z486,Z486⟩,⟨(R (R Z1437 u20 20) u60 60),Z6803,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2243,(R (R Z7660 u24 24) u108 108),Z2243,Z2243⟩,Z3467⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5121,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1590 93),(R Z7035 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),(R (R Z7831 u64 64) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4120 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1091,Z5603,Z1091,Z1091⟩,⟨Z1863,(R Z7369 u64 64),Z1863,Z1863⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z4620 u63 63) u127 127),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1322,(R (R (R Z6323 u16 16) u80 80) u108 108),Z1322,Z1322⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z7466 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z506,Z4912,Z506,Z506⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6843,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2306 45),(R Z7698 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3536⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R Z5164 u63 63) u127 127),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R Z1658 u80 80),(R (R Z7080 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2521 113),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,Z5443,Z934,Z934⟩,⟨Z1761,(R (R Z7173 u16 16) u80 80),Z1761,Z1761⟩,(R u49 Z2576 49)⟩,⟨⟨Z176,Z4336,Z176,Z176⟩,⟨Z1147,Z5710,Z1147,Z1147⟩,⟨Z1946,(R (R Z7417 u16 16) u80 80),Z1946,Z1946⟩,(R u124 Z2975 124)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4744,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1358,(R Z6706 u64 64),Z1358,Z1358⟩,⟨Z2171,(R Z7530 u64 64),Z2171,Z2171⟩,Z3355⟩,⟨⟨Z554,Z5007,Z554,Z554⟩,⟨(R u93 Z1496 93),Z6875,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z7760,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4022,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1017 84),Z5489,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1820,(R Z7271 u64 64),Z1820,Z1820⟩,(R u113 Z2616 113)⟩,⟨⟨Z247,(R (R Z4467 u63 63) u127 127),Z247,Z247⟩,⟨Z1200,Z5796,Z1200,Z1200⟩,⟨Z1976,(R (R Z7434 u16 16) u80 80),Z1976,Z1976⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z429 u13 13),Z4814,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1406,(R (R Z6783 u16 16) u80 80),Z1406,Z1406⟩,⟨(R Z2210 u47 47),(R (R Z7617 u64 64) u108 108),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3437⟩,⟨⟨Z580,Z5093,Z580,Z580⟩,⟨(R u93 Z1534 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2469,(R Z7801 u108 108),Z2469,Z2469⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4078,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1037 84),(R (R Z5550 u63 63) u127 127),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1836,(R Z7320 u24 24),Z1836,Z1836⟩,(R u126 Z2768 126)⟩,⟨⟨Z288,(R (R Z4551 u63 63) u127 127),Z288,Z288⟩,⟨(R u93 Z1281 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2041,Z2041⟩,(R u124 Z3091 124)⟩,⟨⟨Z492,Z4859,Z492,Z492⟩,⟨(R u84 Z1441 84),(R Z6819 u24 24),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2249,(R (R Z7667 u24 24) u108 108),Z2249,Z2249⟩,Z3495⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5131,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z7056 u24 24),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R Z7839 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3737⟩⟩,⟨⟨⟨Z141,Z4142,Z141,Z141⟩,⟨Z1114,Z5633,Z1114,Z1114⟩,⟨(R Z1869 u108 108),(R Z7378 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u56 Z2846 56)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z4670 u63 63) u127 127),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1328,(R (R Z6343 u16 16) u80 80),Z1328,Z1328⟩,⟨(R u45 Z2084 45),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u126 (R u124 Z3303 124) 126)⟩,⟨⟨Z510,Z4954,Z510,Z510⟩,⟨(R u124 Z1458 124),(R Z6849 u108 108),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2315 109),(R Z7734 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3564⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5178,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7107 u24 24),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2526 49),Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5421,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7137,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2532 49)⟩,⟨⟨Z159,Z4162,Z159,Z159⟩,⟨(R Z1121 u24 24),Z5656,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z1880 45),(R (R Z7402 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2916⟩,⟨⟨(R Z349 u103 103),(R (R Z4691 u63 63) u127 127),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1343,(R Z6470 u24 24),Z1343,Z1343⟩,⟨(R u109 Z2122 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3320⟩,⟨⟨(R u15 Z517 15),Z4972,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u29 Z1472 29),Z6857,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),(R Z7740 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3976,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z967 84),Z5455,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1789,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1789,Z1789⟩,(R u49 Z2589 49)⟩,⟨⟨Z182,Z4370,Z182,Z182⟩,⟨Z1175,(R (R Z5724 u63 63) u127 127),Z1175,Z1175⟩,⟨Z1954,(R (R (R Z7423 u16 16) u24 24) u80 80),Z1954,Z1954⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨Z385,Z4755,Z385,Z385⟩,⟨Z1369,Z6759,Z1369,Z1369⟩,⟨(R Z2184 u108 108),(R Z7567 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3393⟩,⟨⟨Z562,Z5024,Z562,Z562⟩,⟨(R u29 Z1503 29),Z6884,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z7774,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4031,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1022 84),(R (R Z5520 u63 63) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1825,(R Z7291 u64 64),Z1825,Z1825⟩,(R u124 (R u84 Z2663 84) 124)⟩,⟨⟨Z264,(R (R Z4511 u63 63) u127 127),Z264,Z264⟩,⟨(R u84 Z1233 84),(R (R Z5810 u63 63) u127 127),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z7439 u16 16) u80 80),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R u124 Z3033 124)⟩,⟨⟨Z463,Z4821,Z463,Z463⟩,⟨Z1411,(R (R Z6788 u16 16) u80 80),Z1411,Z1411⟩,⟨Z2232,(R (R Z7642 u24 24) u64 64),Z2232,Z2232⟩,Z3456⟩,⟨⟨(R Z590 u16 16),Z5104,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1555 29),(R Z6958 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2485 u80 80),(R Z7814 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4094,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1042,Z5567,Z1042,Z1042⟩,⟨Z1848,Z7345,Z1848,Z1848⟩,(R Z2783 u120 120)⟩,⟨⟨Z294,(R (R Z4587 u63 63) u127 127),Z294,Z294⟩,⟨Z1304,Z6155,Z1304,Z1304⟩,⟨(R u56 Z2047 56),(R (R Z7457 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z499,(R (R Z4888 u63 63) u127 127),Z499,Z499⟩,⟨(R u124 Z1446 124),Z6831,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2260,(R Z7674 u24 24),Z2260,Z2260⟩,Z3505⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5142,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1641,(R (R Z7072 u16 16) u80 80),Z1641,Z1641⟩,(R u113 Z2512 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3849,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z907 u20 20),Z5431,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1735,Z7146,Z1735,Z1735⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z165 u20 20),(R (R Z4186 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1137,Z5675,Z1137,Z1137⟩,⟨(R Z1920 u103 103),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨Z353,(R (R Z4708 u63 63) u127 127),Z353,Z353⟩,⟨Z1350,(R Z6542 u108 108),Z1350,Z1350⟩,⟨Z2150,(R (R Z7486 u16 16) u80 80),Z2150,Z2150⟩,Z3328⟩,⟨⟨(R u15 Z531 15),(R (R Z4990 u63 63) u127 127),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z6864 u108 108),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2330 45),(R Z7747 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3591⟩⟩,⟨⟨⟨Z35,Z3996,Z35,Z35⟩,⟨(R u84 Z971 84),(R (R Z5463 u63 63) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1812 u103 103),(R (R (R Z7195 u16 16) u80 80) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u84 Z187 84),Z4421,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1184,Z5738,Z1184,Z1184⟩,⟨Z1966,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),Z1966,Z1966⟩,(R u126 Z2989 126)⟩,⟨⟨Z395,Z4799,Z395,Z395⟩,⟨Z1383,Z6770,Z1383,Z1383⟩,⟨(R Z2188 u108 108),Z7588,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3403⟩,⟨⟨Z567,(R (R Z5046 u63 63) u127 127),Z567,Z567⟩,⟨(R u93 Z1527 93),(R Z6931 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),(R (R Z7781 u64 64) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4050,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1028 84),(R (R Z5531 u63 63) u127 127),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1829,(R (R Z7298 u16 16) u80 80),Z1829,Z1829⟩,(R u113 Z2708 113)⟩,⟨⟨Z276,Z4527,Z276,Z276⟩,⟨Z1241,(R (R Z5970 u16 16) u80 80),Z1241,Z1241⟩,⟨(R u39 Z2032 39),(R (R Z7444 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3079 124)⟩,⟨⟨Z478,Z4831,Z478,Z478⟩,⟨Z1416,Z6795,Z1416,Z1416⟩,⟨(R Z2238 u108 108),(R (R Z7653 u24 24) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3463⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5114 u63 63) u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z7017 u108 108),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2492 49),(R Z7823 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1856,(R Z7361 u64 64),Z1856,Z1856⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨Z298,Z4603,Z298,Z298⟩,⟨Z1316,(R (R Z6307 u16 16) u80 80),Z1316,Z1316⟩,⟨Z2069,(R (R (R Z7461 u16 16) u80 80) u108 108),Z2069,Z2069⟩,(R u126 Z3195 126)⟩,⟨⟨Z503,Z4907,Z503,Z503⟩,⟨Z1451,Z6840,Z1451,Z1451⟩,⟨(R u45 Z2298 45),Z7688,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3531⟩,⟨⟨(R Z721 u80 80),Z5158,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z7076 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2516 113),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3857,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z924 84),Z5437,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1756,(R Z7153 u108 108),Z1756,Z1756⟩,(R u113 Z2557 113)⟩,⟨⟨(R u84 Z173 84),Z4322,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1144,(R (R Z5697 u63 63) u127 127),Z1144,Z1144⟩,⟨Z1937,(R (R Z7414 u16 16) u80 80),Z1937,Z1937⟩,(R Z2971 u62 62)⟩,⟨⟨Z366,Z4739,Z366,Z366⟩,⟨Z1355,(R Z6626 u64 64),Z1355,Z1355⟩,⟨Z2158,(R (R Z7511 u24 24) u64 64),Z2158,Z2158⟩,Z3339⟩,⟨⟨Z546,Z5002,Z546,Z546⟩,⟨(R u93 Z1489 93),(R (R Z6868 u64 64) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),(R (R Z7753 u64 64) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4010,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,Z5475,Z982,Z982⟩,⟨(R Z1817 u103 103),(R (R Z7200 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z226 65),Z4442,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1197,(R (R Z5773 u63 63) u127 127),Z1197,Z1197⟩,⟨Z1973,(R (R (R Z7431 u16 16) u24 24) u80 80),Z1973,Z1973⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨(R Z404 u80 80),Z4803,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1400,(R Z6778 u64 64),Z1400,Z1400⟩,⟨Z2199,(R Z7605 u108 108),Z2199,Z2199⟩,Z3427⟩,⟨⟨Z574,Z5090,Z574,Z574⟩,⟨(R u93 Z1531 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7797 u108 108),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3677⟩⟩,⟨⟨⟨Z88,Z4070,Z88,Z88⟩,⟨(R u84 Z1034 84),Z5536,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1833,(R (R Z7303 u16 16) u80 80),Z1833,Z1833⟩,Z2734⟩,⟨⟨Z284,Z4536,Z284,Z284⟩,⟨(R u29 Z1255 29),(R Z6002 u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z7448 u16 16) u80 80),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u124 Z3085 124)⟩,⟨⟨Z488,Z4849,Z488,Z488⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z6805 u64 64),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2244,(R Z7661 u24 24),Z2244,Z2244⟩,Z3488⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5122,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z7038 u16 16) u80 80),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u49 Z2497 49),(R (R Z7832 u64 64) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4130,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,(R (R Z5607 u63 63) u127 127),Z1095,Z1095⟩,⟨(R Z1865 u108 108),(R Z7370 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4652,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1323,(R (R Z6330 u16 16) u80 80),Z1323,Z1323⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z507,Z4916,Z507,Z507⟩,⟨(R u124 Z1455 124),Z6844,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z7705 u108 108),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,Z3538⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z5172,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨Z1659,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1659,Z1659⟩,(R u49 Z2523 49),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,Z5445,Z936,Z936⟩,⟨Z1762,Z7177,Z1762,Z1762⟩,(R u49 Z2577 49)⟩,⟨⟨(R u84 Z177 84),Z4344,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1148,(R (R Z5716 u63 63) u127 127),Z1148,Z1148⟩,⟨Z1947,(R (R Z7418 u16 16) u80 80),Z1947,Z1947⟩,(R u124 Z2976 124)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4745,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1359,(R (R Z6716 u16 16) u80 80),Z1359,Z1359⟩,⟨Z2179,(R Z7532 u108 108),Z2179,Z2179⟩,Z3357⟩,⟨⟨Z558,(R (R Z5011 u63 63) u127 127),Z558,Z558⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6877 u64 64),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7762 u64 64),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4023,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1018 84),(R (R Z5493 u63 63) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1821,(R Z7273 u108 108),Z1821,Z1821⟩,(R u113 Z2617 113)⟩,⟨⟨Z255,(R (R Z4468 u63 63) u127 127),Z255,Z255⟩,⟨(R u84 Z1228 84),Z5797,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u39 Z1983 39),(R (R Z7435 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨(R u65 Z434 65),Z4815,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R (R Z6784 u16 16) u80 80),Z1407,Z1407⟩,⟨(R Z2211 u47 47),Z7618,(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3451⟩,⟨⟨Z581,Z5095,Z581,Z581⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z6941 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2475,(R (R Z7802 u64 64) u108 108),Z2475,Z2475⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4080,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1038 84),Z5553,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1837,(R Z7332 u24 24),Z1837,Z1837⟩,(R u126 Z2769 126)⟩,⟨⟨Z289,(R (R Z4552 u63 63) u127 127),Z289,Z289⟩,⟨(R u93 Z1286 93),(R Z6055 u24 24),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2043,(R (R Z7453 u16 16) u80 80),Z2043,Z2043⟩,(R u124 Z3093 124)⟩,⟨⟨Z495,Z4861,Z495,Z495⟩,⟨Z1442,(R Z6820 u24 24),Z1442,Z1442⟩,⟨Z2251,(R (R Z7670 u24 24) u108 108),Z2251,Z2251⟩,Z3496⟩,⟨⟨Z671,Z5132,Z671,Z671⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7068 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z7841 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3738⟩⟩,⟨⟨⟨Z146,Z4146,Z146,Z146⟩,⟨(R Z1116 u24 24),(R (R Z5637 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1870 u108 108),(R (R Z7382 u64 64) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u56 Z2852 56)⟩,⟨⟨Z329,(R (R Z4671 u63 63) u127 127),Z329,Z329⟩,⟨Z1329,(R (R (R Z6347 u16 16) u64 64) u80 80),Z1329,Z1329⟩,⟨(R u109 Z2110 109),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u126 Z3306 126)⟩,⟨⟨Z511,Z4961,Z511,Z511⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6850,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2317 109),Z7735,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3566⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5182 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7114 u24 24),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2528 49),Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24015 ok24015)
