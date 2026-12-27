import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s35996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 127554489745446) (lf 57349)) (node (lf 130304812884133) (lf 1135019269370642508) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745161) (lf 7896107282434980642868) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642281) (lf 1130522266074546232) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 4899282953) (lf 3342667) (lf 7969930297422576746566) (lf 4899282953)) (node (lf 99517816152213) (lf 900818886352863272) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854109071898083468) (lf 9371909859828724056118) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 6789077433839769534472) (lf 1957999) (lf 1957999))) (node (node (lf 12080816274) (lf 3408255) (lf 12080816274) (lf 12080816274)) (node (lf 136901614297269) (lf 8264925065921484406828) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108004270019068054) (lf 9150548943038434689100) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13724936103172250681444) (lf 792714907673067532) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 810742502000967812) (lf 12080144436) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926223028284) (lf 98967723868206) (lf 175926223028284) (lf 175926223028284)) (node (lf 942181) (lf 96766419492876) (lf 942181) (lf 942181)) (node (lf 136905775554777) (lf 7674737328758622568468) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 1597579) (lf 3309863) (lf 1062958375522631750) (lf 1597579)) (node (lf 97318524510351) (lf 16912449603) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668906181) (lf 136351522422836) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063176) (lf 1130531063107223622) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3020005387) (lf 3375457) (lf 129756331606096) (lf 3020005387)) (node (lf 9002857885867424645268) (lf 1135007169977434152) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712209) (lf 7896125303430559924288) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 91268592222216) (lf 17114718443) (lf 17114718443))) (node (node (lf 963870385950048390) (lf 112163272884264) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548467) (lf 100067101294636) (lf 1548467) (lf 1548467)) (node (lf 136903762043081) (lf 139652339056726) (lf 136903762043081) (lf 136903762043081)) (node (lf 1135043461982748852) (lf 7674674273965792755724) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 819750800901554310) (lf 12214362166) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663171) (lf 8265042160611307880494) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 16845488142) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1024123) (lf 7674674279463350894614) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 8560172056890246201400) (lf 13221568645)) (node (lf 106114751783085) (lf 1135030259721961507) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772262603) (lf 9372062981116543303732) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 1130538761970434152) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1171595) (lf 3178861) (lf 1171595) (lf 1171595)) (node (lf 135802505339063) (lf 13690830888) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178579145) (lf 9372062987713613070400) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107241) (lf 101164197019656) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 156134677839884) (lf 864785697394393132) (lf 156134677839884) (lf 156134677839884)) (node (lf 499765) (lf 9298059827641410191404) (lf 499765) (lf 499765)) (node (lf 2056413) (lf 9298239994716249522262) (lf 2056413) (lf 2056413)) (node (lf 140204444672231) (lf 8560036925811680657422) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10920940896786378440712) (lf 1080969474624847936) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1630279) (lf 139649654702126) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1130504671606538262) (lf 16443613413) (lf 16443613413)) (node (lf 9335178535360133824700) (lf 792724804888477732) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 108864805060676) (lf 4765048839)) (node (lf 16308936883) (lf 900814488306286632) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871749) (lf 112162400469046) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091621) (lf 8559919828922833928200) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3422724115) (lf 3252619) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558569) (lf 1144031961552699432) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426780905495) (lf 9298122893429356281928) (lf 65426780905495) (lf 65426780905495)) (node (lf 1990771) (lf 9076734907762302648328) (lf 1990771) (lf 1990771))) (node (node (lf 1368227) (lf 878300895061114926) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 8855401020266358947884) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 1130494775062216712) (lf 6510338135) (lf 6510338135)) (node (lf 9150697582724241866934) (lf 828759098391986196) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11068532865973856059428) (lf 1135017070347386952) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 40136939708425) (lf 100067638165556) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 1130533259983028262) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 882802295128490022) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 882806693846089784) (lf 77978150488493595035746308)) (node (lf 8707655931444491223180) (lf 14362001475) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119310502125765) (lf 9298059832039456702516) (lf 119310502125765) (lf 119310502125765)) (node (lf 108807751488355205487820840) (lf 1130537659237564472) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 109960357789828) (lf 3178833) (lf 8560262136579375169606) (lf 109960357789828)) (node (lf 103916265447573) (lf 1008905279020367912) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040730823) (lf 9371954895824997842998) (lf 16040730823) (lf 16040730823)) (node (lf 69826438324271) (lf 7969669054559328321544) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780468) (lf 9371729710346070769708) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332287348809) (lf 9150593979034708475980) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104933028083) (lf 82472767504396) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1368103) (lf 1008905279020490804) (lf 1368103) (lf 1368103)) (node (lf 12953575601) (lf 7527091332868290822190) (lf 12953575601) (lf 12953575601)) (node (lf 1990885) (lf 1130512367516958732) (lf 1990885) (lf 1990885)) (node (lf 136905775325369) (lf 8707800032884510294036) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1089541) (lf 3375405) (lf 1098992670099800144) (lf 1089541)) (node (lf 131403519221927) (lf 17047249022) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311039013001) (lf 8855401024664405458996) (lf 119311039013001) (lf 119311039013001)) (node (lf 1117024664621465800) (lf 1130531063778312272) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5167751181) (lf 3490145) (lf 127557845188696) (lf 5167751181)) (node (lf 65424767508503) (lf 12885426216) (lf 65424767508503) (lf 65424767508503)) (node (lf 7583965261) (lf 9371864829330008408128) (lf 7583965261) (lf 7583965261)) (node (lf 140203773452463) (lf 936845488643768328) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825393673) (lf 117660831105064) (lf 3825393673) (lf 3825393673)) (node (lf 1564843) (lf 7379562415175108132908) (lf 1564843) (lf 1564843)) (node (lf 136354006221000) (lf 139653010145376) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528440377399) (lf 7969930265536739541004) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 8486322024707295297670) (lf 1080963977066709046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 112161863598126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1130504671472320532) (lf 7047258181) (lf 7047258181)) (node (lf 2056435) (lf 107762206408726) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 8560226100085774745656) (lf 11074183301)) (node (lf 105564995961004) (lf 1117024657037197347) (lf 105564995961004) (lf 105564995961004)) (node (lf 1679437) (lf 105565330604086) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 16846258284) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1433743) (lf 3285391) (lf 1433743) (lf 1433743)) (node (lf 135801968418967) (lf 1135019264605519912) (lf 135801968418967) (lf 135801968418967)) (node (lf 7718232147) (lf 8265060189303468556360) (lf 7718232147) (lf 7718232147)) (node (lf 132507192074417) (lf 8560172030501967134728) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1279072875734794252) (lf 11544059948) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1024061) (lf 8265060173910305767468) (lf 1024061) (lf 1024061)) (node (lf 137453719142602) (lf 9372081014206750490710) (lf 137453719142602) (lf 137453719142602)) (node (lf 136905775440055) (lf 101164599672846) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 3154468875) (lf 1144021520621748288) (lf 3154468875) (lf 3154468875)) (node (lf 12027736550504384708614) (lf 9371909855430677545006) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 1130533258909286422) (lf 16443547813) (lf 16443547813)) (node (lf 14093884496544902398014) (lf 1062946280089419812) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 9002947964452679057476) (lf 13355786375)) (node (lf 8929043885775664726162) (lf 1008900880973791272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724033677) (lf 9150503894947532996662) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091565) (lf 792711608869699592) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161191059) (lf 3539321) (lf 14161191059) (lf 14161191059)) (node (lf 8120639543) (lf 1144037459110920232) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 9150666034429723279432) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662547) (lf 8707908112678497615880) (lf 16443662547) (lf 16443662547))) (node (node (lf 29140078370853) (lf 918829992434565166) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581247) (lf 8855446056262632734764) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600517712) (lf 1130512367248523272) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440393833) (lf 1071953478270435348) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 97318390292645) (lf 13690830915) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745223) (lf 9297978767246163886132) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 138001864065092) (lf 15638257863) (lf 15638257863)) (node (lf 3449251) (lf 11812519974) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1062950678941237304) (lf 1335429)) (node (lf 1433647) (lf 15033983072) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 8265060178308352278580) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205353373736) (lf 1130512371275055172) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1006739467) (lf 3342675) (lf 134153707094086) (lf 1006739467)) (node (lf 134702591025301) (lf 864791188308672552) (lf 134702591025301) (lf 134702591025301)) (node (lf 13624729743) (lf 9372062982216054931510) (lf 13624729743) (lf 13624729743)) (node (lf 140203907735787) (lf 6125057697579801018376) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5838921751) (lf 107214463729704) (lf 5838921751) (lf 5838921751)) (node (lf 516157) (lf 98967589650476) (lf 516157) (lf 516157)) (node (lf 5973401673) (lf 9372026965513663807564) (lf 5973401673) (lf 5973401673)) (node (lf 139104933028021) (lf 6789149493632830849036) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 56628540153895) (lf 1135014320561684532) (lf 56628540153895) (lf 56628540153895)) (node (lf 12953526449) (lf 9150404811357684154414) (lf 12953526449) (lf 12953526449)) (node (lf 1990887) (lf 1130533258238197772) (lf 1990887) (lf 1990887)) (node (lf 136904835801273) (lf 127553281785876) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2483134469) (lf 3522861) (lf 14496956504) (lf 2483134469)) (node (lf 131403384971407) (lf 1117010368419266646) (lf 131403384971407) (lf 131403384971407)) (node (lf 7969930299079227113608) (lf 8855446060660679245876) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 1130533263338471512) (lf 15906726091) (lf 15906726091))) (node (node (lf 94567463469188) (lf 3195235) (lf 135254426697816) (lf 94567463469188)) (node (lf 93696104730989123407855654) (lf 918844280247222312) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12396716473473078755400) (lf 136352327729216) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1974385) (lf 1071953477465128968) (lf 1974385) (lf 1974385))) (node (node (lf 5972860937) (lf 131954482479144) (lf 5972860937) (lf 5972860937)) (node (lf 2056363) (lf 8855301941074556616748) (lf 2056363) (lf 2056363)) (node (lf 761939) (lf 138555109113976) (lf 761939) (lf 761939)) (node (lf 69826975260759) (lf 127552744914956) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 31338833174537) (lf 1135014320695902262) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713432342661) (lf 9150503890549486485550) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 1130531059751780372) (lf 7315693605) (lf 7315693605)) (node (lf 14020088513050138345532) (lf 114359276273686) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1105927) (lf 3506491) (lf 127555697705016) (lf 1105927)) (node (lf 131954281685164) (lf 1144046257687216240) (lf 131954281685164) (lf 131954281685164)) (node (lf 59928820162629) (lf 7527172402059630149686) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630630988) (lf 1130538762775740532) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5435924489) (lf 3457393) (lf 5435924489) (lf 5435924489)) (node (lf 9076653869361651925142) (lf 16107044904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16309182611) (lf 9371864833728054919240) (lf 16309182611) (lf 16309182611)) (node (lf 132507057660081) (lf 107761266884616) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1843393) (lf 1008900885470511148) (lf 1843393) (lf 1843393)) (node (lf 12685058221) (lf 9371864818334892130348) (lf 12685058221) (lf 12685058221)) (node (lf 794717) (lf 9372081019704308629600) (lf 794717) (lf 794717)) (node (lf 135805995245751) (lf 118756785979406) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15772000427) (lf 13422362691) (lf 15772000427) (lf 15772000427)) (node (lf 127008023060679) (lf 9298239972726016966702) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 138000521789476) (lf 7449944167) (lf 7449944167)) (node (lf 1148555360443678910) (lf 108862657576996) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 8707836088069808390212) (lf 11208417415)) (node (lf 64325255864357) (lf 918829986595848232) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306960629957) (lf 123157516910646) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 6051198663690790535176) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 945853788350218387) (lf 3391869) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3825639465) (lf 1135043453861691432) (lf 3825639465) (lf 3825639465)) (node (lf 119311441649815) (lf 117661435084876) (lf 119311441649815) (lf 119311441649815)) (node (lf 16309182643) (lf 129751499767816) (lf 16309182643) (lf 16309182643))) (node (node (lf 55528894341157) (lf 1008913530592428078) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325175) (lf 9150666019036560490540) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457315920) (lf 1130533257969762312) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528440295481) (lf 7305739396888977145876) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 130303739125925) (lf 1008918477656555596) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 7896071253637961613364) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 138004279984232) (lf 16040911015) (lf 16040911015)) (node (lf 3383707) (lf 101166210285606) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1044942877501489220) (lf 1335431)) (node (lf 11142328850567594852390) (lf 16644333688) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128106595147913) (lf 9371864822732938641460) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803301) (lf 1130534361507938372) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 909820592747806859) (lf 3391835) (lf 118761215164496) (lf 909820592747806859)) (node (lf 9002857885867424759972) (lf 963870381587218472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114362766901390) (lf 7896107289032050409536) (lf 114362766901390) (lf 114362766901390)) (node (lf 132507192058031) (lf 792724803009429512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12282159239) (lf 109955994943523) (lf 12282159239) (lf 12282159239)) (node (lf 516139) (lf 9150395803058917769260) (lf 516139) (lf 516139)) (node (lf 8120967257) (lf 123159664394326) (lf 8120967257) (lf 8120967257)) (node (lf 9298276040563618513076) (lf 936845488912203788) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88859811120682653817520134) (lf 918834384642424867) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614467) (lf 9150449847353957941294) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1130522263255973902) (lf 1925315) (lf 1925315)) (node (lf 9187586568371679461560) (lf 9076545764274534137878) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 4630814725) (lf 3277107) (lf 16376004724) (lf 4630814725)) (node (lf 8781442908838841073806) (lf 1144031964036055126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262142083443753096) (lf 9150666023434607001652) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 16846094424) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112161729912964) (lf 3342691) (lf 135255768875116) (lf 112161729912964)) (node (lf 101717107957927) (lf 1080973869248479272) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206729) (lf 9298167925027583557696) (lf 15101206729) (lf 15101206729)) (node (lf 62129722695761) (lf 7305739390291907379208) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1261056275651919880) (lf 139651063988264) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362575917) (lf 109962706092076) (lf 4362575917) (lf 4362575917)) (node (lf 680011) (lf 9150593984532266614870) (lf 680011) (lf 680011)) (node (lf 113038991888536552793096246) (lf 6125057700878335901710) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 57728185999397) (lf 12886237248) (lf 57728185999397) (lf 57728185999397)) (node (lf 918844288368394372) (lf 123156980039726) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906709733) (lf 1130538756333289492) (lf 15906709733) (lf 15906709733)) (node (lf 1139548161054703836) (lf 129752439291926) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 135252279214136) (lf 2617368583)) (node (lf 7717953587) (lf 1144050655733727352) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939109294114947140) (lf 8855337975369133785142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873069) (lf 6051162634893771505672) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 149538950201352) (lf 3195253) (lf 149538950201352) (lf 149538950201352)) (node (lf 1515577) (lf 1008923970718318632) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 136352864600136) (lf 65426915254343) (lf 65426915254343)) (node (lf 8892402629997261095088) (lf 108860778528776) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 319523) (lf 1116999921515298860) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 136350985551916) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 1130480481410842632) (lf 15101305037) (lf 15101305037)) (node (lf 135805189939383) (lf 792723704303091732) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1417261) (lf 963880277192015939) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 9372080992216517935150) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 1130511269750145062) (lf 7986864231) (lf 7986864231)) (node (lf 3162371) (lf 129753378816036) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3424585) (lf 127556503011396) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 1116988373152940072) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117504253868195217548) (lf 139650191573046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 7305577260705321746440) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 434197) (lf 3506557) (lf 434197) (lf 434197)) (node (lf 66524816023593) (lf 7379481350381815316524) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804116164759) (lf 138552156323916) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329415221) (lf 792711609138135052) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99517413499013) (lf 864790095440904244) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 9372062976718496792620) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 16845438984) (lf 15101305041) (lf 15101305041)) (node (lf 66527500640313) (lf 101165002326036) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 130304007577765) (lf 1080976073842098252) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 9298023803242437673012) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 138005219508342) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440913) (lf 108862791794726) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 286725) (lf 3424537) (lf 129753513033766) (lf 286725)) (node (lf 130303739076749) (lf 1144026466477916236) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135164195684672269221896) (lf 8265042163909842763828) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129453998121) (lf 1130531062167699512) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 4899282953) (lf 3391821) (lf 8560226107782356140102) (lf 4899282953)) (node (lf 134702322573477) (lf 918833285130780712) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027415751) (lf 8855446061760190873654) (lf 14027415751) (lf 14027415751)) (node (lf 69826572574823) (lf 7231799291609604079624) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 98966046916740) (lf 3441023) (lf 98966046916740) (lf 98966046916740)) (node (lf 136902151184567) (lf 8855220876281263800364) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108004270018969750) (lf 9298122895628379537484) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 13724936103172250681396) (lf 6789068428839538032652) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1026919682631049378) (lf 13087703092) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 175926223028280) (lf 7896017207143898185774) (lf 175926223028280) (lf 175926223028280)) (node (lf 106994141370981130044981282) (lf 138000521592844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775554745) (lf 8560181044298291658772) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1335443) (lf 3326247) (lf 1098987172541661254) (lf 1335443)) (node (lf 131403519221931) (lf 16913031292) (lf 131403519221931) (lf 131403519221931)) (node (lf 119310502109321) (lf 138550545711156) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621465828) (lf 1130537660177088582) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 106501) (lf 3408225) (lf 134154378182736) (lf 106501)) (node (lf 1499191) (lf 1144014369366392872) (lf 1499191) (lf 1499191)) (node (lf 62127843418185) (lf 8855355995265201438784) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773485231) (lf 828759097586679816) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1543675913) (lf 1335336) (lf 1543675913) (lf 1543675913)) (node (lf 1548459) (lf 8264961094718503436332) (lf 1548459) (lf 1548459)) (node (lf 136904298930377) (lf 131956428636256) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023543) (lf 101164465455116) (lf 2023543) (lf 2023543))) (node (node (lf 1035927981531652258) (lf 13087719478) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728707) (lf 8855337970971087274030) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 1130485979774369812) (lf 1876069) (lf 1876069)) (node (lf 1040507) (lf 101165136543766) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000375941) (lf 3506485) (lf 107764488110136) (lf 10000375941)) (node (lf 132503030849709) (lf 1135030262339436640) (lf 132503030849709) (lf 132503030849709)) (node (lf 13758980235) (lf 9372080995515052818484) (lf 13758980235) (lf 13758980235)) (node (lf 59930564993069) (lf 16846225512) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 11745222795) (lf 3244397) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 1008918473160097832) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353741) (lf 9372081002112122585152) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107217) (lf 7305793433487435923464) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 156136825323532) (lf 900827139401121836) (lf 156136825323532) (lf 156136825323532)) (node (lf 8389107765) (lf 9371846803936382615596) (lf 8389107765) (lf 8389107765)) (node (lf 1728715) (lf 9372026971011221946454) (lf 1728715) (lf 1728715)) (node (lf 140204444672215) (lf 936845489046421518) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10920940896786378424328) (lf 1116998268757737507) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12027736550504451858498) (lf 8855401021365870575662) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676933) (lf 1130511268676403222) (lf 15906676933) (lf 15906676933)) (node (lf 69826975227999) (lf 6789149506826970382372) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 7969930296323065118788) (lf 9597689991)) (node (lf 12282388627) (lf 918828887084204072) (lf 12282388627) (lf 12282388627)) (node (lf 112713566560397) (lf 7896125297933001785398) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 76974940848136) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5570224147) (lf 3342711) (lf 5570224147) (lf 5570224147)) (node (lf 4362543159) (lf 1080987063388209192) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151174) (lf 9371909869724328706120) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913395) (lf 114358336749576) (lf 7986913395) (lf 7986913395))) (node (node (lf 1400995) (lf 819750800632234030) (lf 1400995) (lf 1400995)) (node (lf 8523341871) (lf 9150548925446248644652) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 138000521560072) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957162926262) (lf 882802293920530452) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11068532857727317475340) (lf 1144024269602144328) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933703852103) (lf 7896026217641687826484) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 1130537658029604902) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 936845490657034278) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 936849889374634040) (lf 1106053)) (node (lf 8707709976289488486540) (lf 14362894422) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 9371846808334429126708) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 1130538758749208632) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 109960357789828) (lf 3211601) (lf 118760544075846) (lf 109960357789828)) (node (lf 134702859493557) (lf 1116991671687872552) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027382927) (lf 9298239977124063477814) (lf 14027382927) (lf 14027382927)) (node (lf 69826438291503) (lf 8559964864919107715080) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3691175955) (lf 131954482479139) (lf 3691175955) (lf 3691175955)) (node (lf 136351858475188) (lf 7084360466799689891884) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526963769431) (lf 9298167931624653324364) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641320629) (lf 792723703766220812) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 30239724216359) (lf 1080962877555081268) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115557171377) (lf 100067235512366) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876163) (lf 1130517865075179532) (lf 1876163) (lf 1876163)) (node (lf 136905641238745) (lf 114359142055956) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 13960085584) (lf 2483101701)) (node (lf 131403519221903) (lf 1008923977362178134) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035209) (lf 9150548929844295155764) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621449416) (lf 1130533262801600592) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5167751181) (lf 3514795) (lf 129756868477016) (lf 5167751181)) (node (lf 65424633258023) (lf 1080969471201902632) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510223433) (lf 117660629778496) (lf 6510223433) (lf 6510223433)) (node (lf 16040911023) (lf 972874285662797832) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972877321) (lf 123156241842216) (lf 5972877321) (lf 5972877321)) (node (lf 2056383) (lf 7527136367765052981292) (lf 2056383) (lf 2056383)) (node (lf 1117015867454570696) (lf 136355548954736) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 69827109511255) (lf 8707800028486463782924) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 31338833174565) (lf 1080971125167358006) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940559313576148996) (lf 7896125293534955274286) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258149) (lf 1130511268542185492) (lf 7047258149) (lf 7047258149)) (node (lf 2056427) (lf 108861718052886) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 9076734934150581715000) (lf 13221666949)) (node (lf 131953275027628) (lf 1117024659922944112) (lf 131953275027628) (lf 131953275027628)) (node (lf 44535388921925) (lf 8265006136212335362102) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792429645) (lf 1130537662861443182) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1006739465) (lf 3342703) (lf 1006739465) (lf 1006739465)) (node (lf 135801968320663) (lf 1144026463994478632) (lf 135801968320663) (lf 135801968320663)) (node (lf 12470512451469747699730) (lf 8855355999663247949896) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 132507191877809) (lf 8707745983091911983112) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237135) (lf 11543273516) (lf 1237135) (lf 1237135)) (node (lf 12953559221) (lf 8855355984270085161004) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 9150666047623862812768) (lf 1810525) (lf 1810525)) (node (lf 136905775308983) (lf 107761669537806) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7181033515) (lf 918844280247222339) (lf 7181033515) (lf 7181033515)) (node (lf 14430052551) (lf 8855446057362144362542) (lf 14430052551) (lf 14430052551)) (node (lf 15369543845) (lf 1130537656955863062) (lf 15369543845) (lf 15369543845)) (node (lf 14093884496544365527102) (lf 11812503588) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 9076734940747651481668) (lf 10134610055)) (node (lf 1482805) (lf 1080958476085461032) (lf 1482805) (lf 1482805)) (node (lf 130306960662733) (lf 9298077847537477845046) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057627309) (lf 6789041405042750504968) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542185) (lf 1117024657037197352) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415315) (lf 9372026963314640552008) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443662515) (lf 9003056017858387312648) (lf 16443662515) (lf 16443662515))) (node (node (lf 24741763391493) (lf 918841538044854318) (lf 24741763391493) (lf 24741763391493)) (node (lf 17114341567) (lf 9150593961442522431532) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600517712) (lf 1130517864806744072) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440393817) (lf 1098975076034707476) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 97318390292621) (lf 13691805772) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933166964745) (lf 7379562419573154644020) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 138001998282822) (lf 15638257831) (lf 15638257831)) (node (lf 3482023) (lf 7674674288259443916838) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 12349472824) (lf 1597573)) (node (lf 61026049810447) (lf 16107462768) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455614601) (lf 8855355988668131672116) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803303) (lf 1130522266879852612) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9814001136676590682123) (lf 3359063) (lf 135253218738246) (lf 9814001136676590682123)) (node (lf 103915996881045) (lf 900819985864507432) (lf 103915996881045) (lf 103915996881045)) (node (lf 16040681615) (lf 9372080996614564446262) (lf 16040681615) (lf 16040681615)) (node (lf 16175194347) (lf 792723703497785352) (lf 16175194347) (lf 16175194347))) (node (node (lf 12282159251) (lf 100066497314856) (lf 12282159251) (lf 12282159251)) (node (lf 499763) (lf 7896017206044386557996) (lf 499763) (lf 499763)) (node (lf 8120901719) (lf 9298276018015710412876) (lf 8120901719) (lf 8120901719)) (node (lf 136905641205941) (lf 91268860657676) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 30239724199943) (lf 1144013272338382900) (lf 30239724199943) (lf 30239724199943)) (node (lf 869299194305118384) (lf 7379562416274619760686) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 1130537656284774412) (lf 1892547) (lf 1892547)) (node (lf 1121531563521933528) (lf 134150351650836) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 15570698344) (lf 4630618117)) (node (lf 131403384938639) (lf 1135024764781297750) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 9150593965840568942644) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 1130534362850115672) (lf 15906726059) (lf 15906726059))) (node (node (lf 112159649513604) (lf 3228003) (lf 134155988795496) (lf 112159649513604)) (node (lf 93696104730989123407855638) (lf 13422362664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027432137) (lf 138551351017536) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946281) (lf 1098975075229401096) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5973155861) (lf 138549404860456) (lf 5973155861) (lf 5973155861)) (node (lf 1126004373065187498) (lf 9298023798844391161900) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1007709) (lf 139654620758136) (lf 1007709) (lf 1007709)) (node (lf 69826975260727) (lf 129751768203276) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 57728185999399) (lf 1144014371850010678) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907571875973) (lf 9298077843139431333934) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564549) (lf 1130533258775068692) (lf 7852564549) (lf 7852564549)) (node (lf 114852565098911132447113276) (lf 118757322850326) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 129754720993336) (lf 2617319431)) (node (lf 1466419) (lf 1144046259834699888) (lf 1466419) (lf 1466419)) (node (lf 44535388872717) (lf 109963377180726) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 16846323828) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 149534520999944) (lf 3482023) (lf 149534520999944) (lf 149534520999944)) (node (lf 9076626847213796245654) (lf 16643981352) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1089988771729391762) (lf 117661166649416) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132506789224625) (lf 7674737322161552801800) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1835200) (lf 1008913530458210348) (lf 1835200) (lf 1835200)) (node (lf 16980091061) (lf 117659287601196) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 9298276037806919712880) (lf 8389369933) (lf 8389369933)) (node (lf 140204310323415) (lf 127552879132686) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11745452171) (lf 13423370312) (lf 11745452171) (lf 11745452171)) (node (lf 15503909063) (lf 9372026949020989390894) (lf 15503909063) (lf 15503909063)) (node (lf 7986815079) (lf 16845668388) (lf 7986815079) (lf 7986815079)) (node (lf 140204511772862) (lf 114360215797796) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 118760409858116) (lf 13355901063)) (node (lf 64324987297813) (lf 11677319208) (lf 64324987297813) (lf 64324987297813)) (node (lf 121509793800333) (lf 131953610063926) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 792714907404632072) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 1144050653250650152) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804250415255) (lf 123158993305676) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056519836713138) (lf 130851011411976) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88255274378863047984037892) (lf 1135002774548742190) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564847) (lf 9298239971626505338924) (lf 1564847) (lf 1564847)) (node (lf 1585320401323098192) (lf 1130534357481406472) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528306077785) (lf 7674674278363839266836) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 130303739125901) (lf 1008918479804039244) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120437257) (lf 8265006135112823734324) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 138004548419692) (lf 16577781959) (lf 16577781959)) (node (lf 3457291) (lf 7674728331454972461094) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1597575) (lf 3326245) (lf 1062957276011003972) (lf 1597575)) (node (lf 11142328850567594852366) (lf 16643981379) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311039013061) (lf 117659824472116) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789388489) (lf 1130537660042870852) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 3490139) (lf 8707908152260916215888) (lf 1155085)) (node (lf 9002857885867424759956) (lf 1008906378532012072) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130855844003982) (lf 8855337980866691924032) (lf 130855844003982) (lf 130855844003982)) (node (lf 17114734831) (lf 6789149491433807593480) (lf 17114734831) (lf 17114734831))) (node (node (lf 14429642887) (lf 109962102112296) (lf 14429642887) (lf 14429642887)) (node (lf 417835) (lf 9297969755648862617644) (lf 417835) (lf 417835)) (node (lf 8120901705) (lf 131955757547606) (lf 8120901705) (lf 8120901705)) (node (lf 1135043461982863540) (lf 972874285931233292) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 88859811120685952352403462) (lf 918834390481076278) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 7527172397661583638574) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 1130531059349127182) (lf 1925283) (lf 1925283)) (node (lf 1121531562716496056) (lf 91269531746326) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 9463472261) (lf 3326259) (lf 16510222454) (lf 9463472261)) (node (lf 8781505959783715651726) (lf 1144031966183538774) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663051) (lf 9298239976024551850036) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1130533264412213352) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3178857) (lf 135256305746036) (lf 1171471)) (node (lf 101717107957911) (lf 1117002666804314152) (lf 101717107957911) (lf 101717107957911)) (node (lf 16174948553) (lf 9298239982621621616704) (lf 16174948553) (lf 16174948553)) (node (lf 1657386792662171728) (lf 7674674271766769500168) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1261056277933637652) (lf 878297596391964716) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 532541) (lf 8265042159511796252716) (lf 532541) (lf 532541)) (node (lf 12765696389844770111562) (lf 9298167937122211463254) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204444672243) (lf 8560027918612425900046) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 57727112224777) (lf 12885450816) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 131953073193006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 16845537300) (lf 16443580645) (lf 16443580645)) (node (lf 1139548161054703804) (lf 130851950936086) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 7674737355146901635140) (lf 4764852231)) (node (lf 92487031301390908245950482) (lf 1144052854756982908) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344237589254090412032012) (lf 9150485880549023481910) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639757) (lf 6124949611188743929864) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 149538950184968) (lf 3277173) (lf 149538950184968) (lf 149538950184968)) (node (lf 35737953558581) (lf 1080981565829988392) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 138551887888456) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919390896) (lf 7969930263337716285448) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 352291) (lf 1135001675037114412) (lf 352291) (lf 352291)) (node (lf 4362592303) (lf 138550008840236) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 1130481580922486792) (lf 16980386013) (lf 16980386013)) (node (lf 9372063017957968363734) (lf 6789140490831622602772) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 24741897609229) (lf 1080973874818842696) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 7084369478396991160372) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 1130512369261789222) (lf 7449927751) (lf 7449927751)) (node (lf 3187075) (lf 130852890460196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 73735) (lf 3457353) (lf 129755526299716) (lf 73735)) (node (lf 93091568025196665124454420) (lf 1144009971319816232) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8707800064226900869260) (lf 8855401025763917086774) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368015970476) (lf 7674512142180183867400) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3556941829) (lf 3539325) (lf 3556941829) (lf 3556941829)) (node (lf 8120705081) (lf 7527055302971760164908) (lf 8120705081) (lf 8120705081)) (node (lf 135804116066455) (lf 139651667968076) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867109) (lf 6789041407241773760524) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 125906229502117) (lf 900827139937992756) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 9372080991117006307372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101272273) (lf 1130481581190922252) (lf 15101272273) (lf 15101272273)) (node (lf 13872496543862660726840) (lf 7305793440084505690132) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 103915728511117) (lf 1117004868713644108) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333810761) (lf 9371810779537410097204) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 2056368) (lf 1908841) (lf 1908841)) (node (lf 3457297) (lf 8560226090190170095654) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 286727) (lf 3375389) (lf 130853024677926) (lf 286727)) (node (lf 6936768500368374268044) (lf 1144026468625399884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99135754527527676485877768) (lf 8855337974269622157364) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 1130533261190987832) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9195012228) (lf 3457357) (lf 8707800060372300988486) (lf 9195012228)) (node (lf 134702322573461) (lf 12080021544) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040730827) (lf 9150593966940080570422) (lf 16040730827) (lf 16040730827)) (node (lf 62129856897071) (lf 7305586267904576503816) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 98966046916740) (lf 3473791) (lf 98966046916740) (lf 98966046916740)) (node (lf 136902151184565) (lf 9150368781461153497132) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108003719927611542) (lf 9371909871923351961676) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13724918087124272316468) (lf 81373255860236) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1026915284114751620) (lf 963869287243235380) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 175926223011896) (lf 8264952088618760306734) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892581) (lf 1130504670935449612) (lf 1892581) (lf 1892581)) (node (lf 136905775456473) (lf 108861583835156) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1597587) (lf 3375401) (lf 13288996934) (lf 1597587)) (node (lf 105015240155303) (lf 17046986878) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595131529) (lf 139650057355316) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 1130538759688732742) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 368653) (lf 3440993) (lf 135253889826896) (lf 368653)) (node (lf 31339772698647) (lf 900825483422728232) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436448841) (lf 9150503900445091135552) (lf 5436448841) (lf 5436448841)) (node (lf 16040943791) (lf 882802293115224072) (lf 16040943791) (lf 16040943791))) (node (node (lf 3825393685) (lf 548904) (lf 3825393685) (lf 3825393685)) (node (lf 2056381) (lf 9297978762848117375020) (lf 2056381) (lf 2056381)) (node (lf 123159866687688) (lf 136354475212896) (lf 123159866687688) (lf 123159866687688)) (node (lf 69827109511283) (lf 107761535320076) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1035923583015338118) (lf 963870386754863158) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613893) (lf 9298059828740921819182) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1130494775867523092) (lf 7315726437) (lf 7315726437)) (node (lf 2072827) (lf 7674728322658879438870) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 9076689898154307928120) (lf 11074117765)) (node (lf 132504104607919) (lf 1135030264486920288) (lf 132504104607919) (lf 132504104607919)) (node (lf 1925323) (lf 7379562420672666271798) (lf 1925323) (lf 1925323)) (node (lf 68727060930637) (lf 1130534364192292972) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222791) (lf 3162479) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 1080976068271767592) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353737) (lf 112163608428616) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107185) (lf 7674728314962298044424) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 156136825651220) (lf 918828892922937388) (lf 156136825651220) (lf 156136825651220)) (node (lf 499757) (lf 112161729380396) (lf 499757) (lf 499757)) (node (lf 2056403) (lf 9298276023513268551766) (lf 2056403) (lf 2056403)) (node (lf 140204444672183) (lf 11812323342) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1400875) (lf 1116998271643877440) (lf 1400875) (lf 1400875)) (node (lf 12027736542807803314182) (lf 9150548926545760272430) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676901) (lf 1130522263792844822) (lf 15906676901) (lf 15906676901)) (node (lf 14093884496544902529118) (lf 91270471270436) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 8560226106682844512324) (lf 10134560903)) (node (lf 16308953267) (lf 11543085096) (lf 16308953267) (lf 16308953267)) (node (lf 121510062301381) (lf 8265060179407863906358) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057823917) (lf 6051171642093026263048) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 1117015860944044072) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038939215151126) (lf 9298167929425630068808) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896947) (lf 8560262102494514708488) (lf 7986896947) (lf 7986896947))) (node (node (lf 1466531) (lf 878307492130979886) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 9298122878036193493036) (lf 12953575607) (lf 12953575607)) (node (lf 8523604055) (lf 1130504670667014152) (lf 8523604055) (lf 8523604055)) (node (lf 9372058511608756486326) (lf 936845489449074708) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11068532865973856059404) (lf 13690830883) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874311) (lf 8264961099116549947444) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 16845684774) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 1044931881714122790) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 972878686393663544) (lf 1138821)) (node (lf 8707709974640019669132) (lf 15033720928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 112162266251316) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751456828358694338600) (lf 12349038648) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13422895238) (lf 3244369) (lf 127556637229126) (lf 13422895238)) (node (lf 101716973625493) (lf 1135006070465789992) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040730767) (lf 9372026953419035902006) (lf 16040730767) (lf 16040730767)) (node (lf 110621361578709332567834670) (lf 9076473698983914684424) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3691175943) (lf 136350381572163) (lf 3691175943) (lf 3691175943)) (node (lf 136352328261814) (lf 7379508371979579588652) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288983) (lf 9150666036628746534988) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576181) (lf 90169349013516) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 25841275035655) (lf 1080971125033140276) (lf 25841275035655) (lf 25841275035655)) (node (lf 12953559225) (lf 7896026214343152943150) (lf 12953559225) (lf 12953559225)) (node (lf 1876131) (lf 1130522263121756172) (lf 1876131) (lf 1876131)) (node (lf 136905641238713) (lf 118757188632596) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 1062968271127281752) (lf 4630585349)) (node (lf 96218744414351) (lf 1080981571400237142) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906121) (lf 9298122882434240004148) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 16846028880) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835723) (lf 3539297) (lf 130856380121176) (lf 112711552835723)) (node (lf 65424633159703) (lf 1116998268757737512) (lf 65424633159703) (lf 65424633159703)) (node (lf 7583965257) (lf 123158187999296) (lf 7583965257) (lf 7583965257)) (node (lf 17114718383) (lf 1044931879700856840) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155863) (lf 123158389325864) (lf 5973155863) (lf 5973155863)) (node (lf 1466539) (lf 105564659515436) (lf 1466539) (lf 1466539)) (node (lf 136354476007624) (lf 138554572243056) (lf 136354476007624) (lf 136354476007624)) (node (lf 69827109511223) (lf 114358605185036) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 22542605918217) (lf 1116992774085738550) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940561512599404548) (lf 8265060175009817395246) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852630117) (lf 1130512368053829652) (lf 7852630117) (lf 7852630117)) (node (lf 2072701) (lf 8560226081394077073430) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221798021) (lf 3440955) (lf 114361557975096) (lf 13221798021)) (node (lf 1080969475564880044) (lf 1117024662070427760) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 59928820162635) (lf 9150449851752004452406) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792429613) (lf 1130538762373087342) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5435940877) (lf 3375473) (lf 5435940877) (lf 5435940877)) (node (lf 7010591510958326464662) (lf 14362001448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 9150503904843137646664) (lf 16309215443) (lf 16309215443)) (node (lf 132507057856721) (lf 9002893888271801679880) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1564815) (lf 13087637548) (lf 1564815) (lf 1564815)) (node (lf 12953559213) (lf 9150503889449974857772) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 9298240000213807661152) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421719) (lf 7969930266636251168782) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11745468587) (lf 918844288233209928) (lf 11745468587) (lf 11745468587)) (node (lf 15503794375) (lf 9150593962542034059310) (lf 15503794375) (lf 15503794375)) (node (lf 9003074085041038983332) (lf 1130538756467507222) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 115457101795695841518534718) (lf 101166076067876) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 114362363281476) (lf 11208351879)) (node (lf 64324987412517) (lf 819750793317302312) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510062301325) (lf 9371864823832450269238) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590605) (lf 8559928836122088685576) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 1135039055815114792) (lf 4362543157) (lf 4362543157)) (node (lf 119311441748119) (lf 9372062992111659581512) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880275) (lf 9076842994153359736840) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139809902597) (lf 11677491246) (lf 29139809902597) (lf 29139809902597)) (node (lf 12819292335) (lf 9298167914032467279916) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348696) (lf 1130522262853320712) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528440393785) (lf 11812372500) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 130304007577771) (lf 963882481382768716) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259986953) (lf 7527136372163099492404) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 138002669371472) (lf 16577847527) (lf 16577847527)) (node (lf 3514795) (lf 7969822193439333613606) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 891820490170613828) (lf 1138823)) (node (lf 61026049777679) (lf 16107044931) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906183) (lf 9150503893848021368884) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404873) (lf 1130531062973005892) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 3490135) (lf 8560262142076933308496) (lf 9597722763)) (node (lf 134702322458773) (lf 918834384642424872) (lf 134702322458773) (lf 134702322458773)) (node (lf 16040648847) (lf 7527172407557188288576) (lf 16040648847) (lf 16040648847)) (node (lf 132507192090799) (lf 6789140484234552836104) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14429642899) (lf 107214597963816) (lf 14429642899) (lf 14429642899)) (node (lf 499755) (lf 8264952087519248678956) (lf 499755) (lf 499755)) (node (lf 66526963769417) (lf 9372062994310682837068) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104664461493) (lf 828759097855115276) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 56628540203047) (lf 1144021519816441908) (lf 56628540203047) (lf 56628540203047)) (node (lf 565315) (lf 7527136368864564609070) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 16845471756) (lf 1892515) (lf 1892515)) (node (lf 1121531563521933496) (lf 9076536757075279380502) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2483200005) (lf 3408175) (lf 15839133804) (lf 2483200005)) (node (lf 7010555477762724118670) (lf 1135024766928781398) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262138234951729288) (lf 9298167918430513791028) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 1130537661385048152) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 3260771) (lf 135255500439656) (lf 918828891447050372)) (node (lf 93696104703966975552176150) (lf 963880277192015912) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101206733) (lf 139650862661696) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946257) (lf 11812274184) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5973155849) (lf 138551552344104) (lf 5973155849) (lf 5973155849)) (node (lf 1548349) (lf 9371810775139363586092) (lf 1548349) (lf 1548349)) (node (lf 778315) (lf 139654889193596) (lf 778315) (lf 778315)) (node (lf 69826975162455) (lf 134149814779916) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 57727112241161) (lf 918839888039215168) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840311429) (lf 9371864819434403758126) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564517) (lf 1130534358286712852) (lf 7852564517) (lf 7852564517)) (node (lf 139104664527069) (lf 8707908120375079010326) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 130854232637496) (lf 4764803079)) (node (lf 3691421747) (lf 1135043456478969976) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162573) (lf 7896107283534492270646) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 16846340214) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1225023080049508360) (lf 3539313) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9076653869361651826838) (lf 16912449576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 123158724870216) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587536) (lf 7969885227341442498568) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1335331) (lf 1080971124496269356) (lf 1335331) (lf 1335331)) (node (lf 16980091053) (lf 123156845821996) (lf 16980091053) (lf 16980091053)) (node (lf 761933) (lf 9372081028500401651824) (lf 761933) (lf 761933)) (node (lf 140204310323383) (lf 7674521155976508391444) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15772016811) (lf 963880277192015907) (lf 15772016811) (lf 15772016811)) (node (lf 14430036103) (lf 9298276001523035996206) (lf 14430036103) (lf 14430036103)) (node (lf 7047274567) (lf 138000521805862) (lf 7047274567) (lf 7047274567)) (node (lf 140204511707326) (lf 118758262374436) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 8707908145663846449220) (lf 13356032135)) (node (lf 93089501971846011145191444) (lf 963865983540641832) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130305886822541) (lf 136351656640566) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 6789068426640514777096) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 172051) (lf 3441021) (lf 172051) (lf 172051)) (node (lf 8120639541) (lf 1144052852273938472) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 131955086458956) (lf 135804116164807) (lf 135804116164807)) (node (lf 2007157) (lf 134149546344456) (lf 2007157) (lf 2007157))) (node (node (lf 88255274414891845003001860) (lf 1135014320159031342) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 9372026947921477763116) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961617) (lf 1130537656016338952) (lf 123709890961617) (lf 123709890961617)) (node (lf 66528306077753) (lf 8560117993903508357140) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103915728511141) (lf 1080976071694614604) (lf 103915728511141) (lf 103915728511141)) (node (lf 57730333745221) (lf 8855301945472603127860) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 138004682637422) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 107763280150566) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 13154779204) (lf 1204363)) (node (lf 11142328850567594819598) (lf 16644595832) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107132035269) (lf 123157382692916) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 1130538759554515012) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 106507) (lf 3539291) (lf 9076843033735778336848) (lf 106507)) (node (lf 9002839869819446395028) (lf 1080963973643681832) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 130855843971214) (lf 9371846814931498893376) (lf 130855843971214) (lf 130855843971214)) (node (lf 140203907735727) (lf 7674593206973476683784) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429905047) (lf 109964249595944) (lf 14429905047) (lf 14429905047)) (node (lf 11585104751533025017898) (lf 9371756731943835041836) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 123709622509769) (lf 136353804124246) (lf 123709622509769) (lf 123709622509769)) (node (lf 1117027414004498612) (lf 1098975075497836556) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 100617059360903) (lf 918841538581725238) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 109962840309806) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1130533258372415502) (lf 1990851) (lf 1990851)) (node (lf 1121530463204868280) (lf 11812388886) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 10000343173) (lf 3375413) (lf 7305793459875714990136) (lf 10000343173)) (node (lf 8781505959783715618958) (lf 1080987066810892384) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12175328511995280900106) (lf 9372026952319524274228) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727060930667) (lf 1130534363923857512) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154239495) (lf 3211625) (lf 3154239495) (lf 3154239495)) (node (lf 135802102669491) (lf 1135017065582231592) (lf 135802102669491) (lf 135802102669491)) (node (lf 16175079633) (lf 9372026958916594040896) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792662138960) (lf 8560117987306438590472) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1261056277933637640) (lf 810742501865848876) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8389140541) (lf 8855337969871575646252) (lf 8389140541) (lf 8389140541)) (node (lf 1810643) (lf 9371954913417183887446) (lf 1810643) (lf 1810643)) (node (lf 136905775538391) (lf 90169483231246) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 57728185999369) (lf 13087801408) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026930679425286276) (lf 136351119769646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 1130494776001740822) (lf 15638241477) (lf 15638241477)) (node (lf 1139548161054572732) (lf 134150485868566) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 7969885260326791331908) (lf 2617434119)) (node (lf 12282405043) (lf 1144052856904466556) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947084) (lf 9298059833138968330294) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 792710509358055432) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 3309941) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 1117010363385823272) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426915254295) (lf 139651399532616) (lf 65426915254295) (lf 65426915254295)) (node (lf 1085498367650955440) (lf 8560226073697495678984) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 417827) (lf 1144008874291871788) (lf 417827) (lf 417827)) (node (lf 8523358271) (lf 139649520484396) (lf 8523358271) (lf 8523358271)) (node (lf 16980353229) (lf 1130484879457419272) (lf 16980353229) (lf 16980353229)) (node (lf 9372063017957968363702) (lf 792724803814735892) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 59926403915789) (lf 1117002671837872200) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964805) (lf 7379517383576880857140) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 1130522264866586662) (lf 7449927719) (lf 7449927719)) (node (lf 3260675) (lf 134151425392676) (lf 3260675) (lf 3260675)))) (node (node (node (lf 335881) (lf 3162443) (lf 130855037943876) (lf 335881)) (node (lf 101716973740197) (lf 819754091852234792) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898132620) (lf 9150548930943806783542) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 8559955857719852957704) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 98966046916740) (lf 3359103) (lf 98966046916740) (lf 98966046916740)) (node (lf 8120639529) (lf 95669054717996) (lf 8120639529) (lf 8120639529)) (node (lf 1108004270019068102) (lf 8265105227498765598796) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727597867061) (lf 78074720927756) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 125905692565637) (lf 918833290969448500) (lf 125905692565637) (lf 125905692565637)) (node (lf 1441187619047702584) (lf 7379508373079091216430) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709823844560) (lf 1130484879725854732) (lf 123709823844560) (lf 123709823844560)) (node (lf 13872496542763149099064) (lf 7674728321559367811092) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 130304812916909) (lf 1117004870861127756) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933703852041) (lf 7527172400960118521908) (lf 48933703852041) (lf 48933703852041)) (node (lf 66528037642343) (lf 1130511270958104632) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522833) (lf 114360350015526) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 548871) (lf 3391773) (lf 134151559610406) (lf 548871)) (node (lf 8707709976289488486564) (lf 14362632278) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614661) (lf 9150485879449511854132) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487820872) (lf 1130534360702631992) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 109960357789828) (lf 3490125) (lf 114362497499206) (lf 109960357789828)) (node (lf 103916265447589) (lf 963869282075574312) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027415695) (lf 9298167919530025418806) (lf 14027415695) (lf 14027415695)) (node (lf 69826572574767) (lf 7674521149379438624776) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12080816260) (lf 3506559) (lf 12080816260) (lf 12080816260)) (node (lf 105565532897460) (lf 9297942734051098345516) (lf 105565532897460) (lf 105565532897460)) (node (lf 1777753) (lf 8855446073854818779212) (lf 1777753) (lf 1777753)) (node (lf 13724936103172250566708) (lf 7674521151578461880332) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1026919682161262724) (lf 1008905279020367907) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575609) (lf 7379517380278345973806) (lf 12953575609) (lf 12953575609)) (node (lf 1925349) (lf 1130511268005314572) (lf 1925349) (lf 1925349)) (node (lf 136905775456441) (lf 8560226080294565445652) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 7158066364012550996100) (lf 3457321) (lf 972891880533196880) (lf 7158066364012550996100)) (node (lf 97318524477583) (lf 17046683715) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668971721) (lf 8265105214304626065460) (lf 128107668971721) (lf 128107668971721)) (node (lf 1117020816129425608) (lf 16845946950) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 630797) (lf 3473761) (lf 8707908156658962727000) (lf 630797)) (node (lf 65424767508519) (lf 918839882200645672) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510223437) (lf 9298077853035035983936) (lf 6510223437) (lf 6510223437)) (node (lf 17114718439) (lf 891809492369981448) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972877333) (lf 1597480) (lf 5972877333) (lf 5972877333)) (node (lf 1564851) (lf 9371765739143089799212) (lf 1564851) (lf 1564851)) (node (lf 136354476007638) (lf 138553498501216) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528440377431) (lf 108861046964236) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1035927981061849222) (lf 1008913531129298998) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11953940561512800755778) (lf 9371846805035894243374) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852597349) (lf 138000521658388) (lf 7852597349) (lf 7852597349)) (node (lf 2089211) (lf 8560172038198548529174) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 108863999754296) (lf 13221601413)) (node (lf 132504104607917) (lf 1144037463741677664) (lf 132504104607917) (lf 132504104607917)) (node (lf 1663115) (lf 7527136373262611120182) (lf 1663115) (lf 1663115)) (node (lf 68727060930605) (lf 1130537662727225452) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171591) (lf 3211631) (lf 1171591) (lf 1171591)) (node (lf 135802102669463) (lf 1117004865827602472) (lf 135802102669463) (lf 135802102669463)) (node (lf 1080987069898653896) (lf 7896125307828606435400) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192074449) (lf 7969876220142187741192) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 156136825651212) (lf 918841537910636588) (lf 156136825651212) (lf 156136825651212)) (node (lf 8389107757) (lf 7896125292435443646508) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 9372062999808240975958) (lf 2056395) (lf 2056395)) (node (lf 136905775440087) (lf 7674674275065304383502) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3154485291) (lf 1135012670153392192) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 9298122879135705120814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 1130531059885998102) (lf 16443547845) (lf 16443547845)) (node (lf 14093884496544902529086) (lf 828759099465728036) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 8707800059272789360708) (lf 11208302727)) (node (lf 16308920467) (lf 963864884028997672) (lf 16308920467) (lf 16308920467)) (node (lf 130306155323589) (lf 8855355989767643299894) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091597) (lf 6124958618387998687240) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 1135030259721961512) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215052822) (lf 9371954905720602493000) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896691) (lf 118756383326216) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351717) (lf 900827139535339566) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 9371909854331165917228) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 1130511267736879112) (lf 1843297) (lf 1843297)) (node (lf 2039929) (lf 1044931880506163220) (lf 2039929) (lf 2039929))) (node (node (lf 11068532865973856010252) (lf 13691543628) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535120453641) (lf 9150404814656219037748) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 138001058758712) (lf 16577798375) (lf 16577798375)) (node (lf 3416479) (lf 1062946280223637542) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 1044936280431722552) (lf 1204357)) (node (lf 8707709976289488437388) (lf 15033172035) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311039013063) (lf 7896125296833490157620) (lf 119311039013063) (lf 119311039013063)) (node (lf 108807751488355205487591464) (lf 16845832248) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13422895236) (lf 3162451) (lf 129755660517446) (lf 13422895236)) (node (lf 134702591025317) (lf 1144013269854748712) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040681671) (lf 9298276005921082507318) (lf 16040681671) (lf 16040681671)) (node (lf 13503521126143666995246) (lf 82472499068936) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5838659591) (lf 94568939094056) (lf 5838659591) (lf 5838659591)) (node (lf 136352328261812) (lf 7527082324569524437036) (lf 136352328261812) (lf 136352328261812)) (node (lf 66526426882121) (lf 9298239989218691383372) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104933028069) (lf 792724803277864972) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 30239321546759) (lf 1116991674574110772) (lf 30239321546759) (lf 30239321546759)) (node (lf 12953559217) (lf 8264961095818015064110) (lf 12953559217) (lf 12953559217)) (node (lf 1925351) (lf 1130531059214909452) (lf 1925351) (lf 1925351)) (node (lf 136905641107641) (lf 8707908119275567382548) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1409392645) (lf 3506477) (lf 1098997068146311256) (lf 1409392645)) (node (lf 131403384971431) (lf 1117010366271782998) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443769540) (lf 9371909858729212428340) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 1130531064315183192) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835717) (lf 3162467) (lf 134154915053656) (lf 112711552835717)) (node (lf 93694038668630720082395158) (lf 1135012667535654952) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7584096337) (lf 131954281152576) (lf 7584096337) (lf 7584096337)) (node (lf 9372026984762366017710) (lf 1062946278210371592) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3825377289) (lf 131952334995496) (lf 3825377289) (lf 3825377289)) (node (lf 2056371) (lf 8265006130714777223212) (lf 2056371) (lf 2056371)) (node (lf 778333) (lf 139654083887216) (lf 778333) (lf 778333)) (node (lf 66528440148023) (lf 118756651761676) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 57727112241189) (lf 1135007172595253302) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840344261) (lf 8855355985369596788782) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 1130522263658627092) (lf 7315693637) (lf 7315693637)) (node (lf 14020088513050675216444) (lf 8707800033984021921814) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 7231862348606289805445) (lf 3473723) (lf 118759604551736) (lf 7231862348606289805445)) (node (lf 131954281685166) (lf 1135039060579942512) (lf 131954281685166) (lf 131954281685166)) (node (lf 51132727140421) (lf 9298023804341949300790) (lf 51132727140421) (lf 51132727140421)) (node (lf 68726792233005) (lf 16846274670) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5435940873) (lf 3408241) (lf 5435940873) (lf 5435940873)) (node (lf 9076653869361651925158) (lf 15033172008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 9298077857433082495048) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 9076680864566774104072) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12751913102) (lf 963864889196724268) (lf 12751913102) (lf 12751913102)) (node (lf 16980123837) (lf 9298077842039919706156) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 9298276029010826690656) (lf 8389402717) (lf 8389402717)) (node (lf 140204310421687) (lf 114358739402766) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11611234443) (lf 13423108168) (lf 11611234443) (lf 11611234443)) (node (lf 13490512007) (lf 9298167915131978907694) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 16845553686) (lf 1892455) (lf 1892455)) (node (lf 140204511772910) (lf 107763145932836) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 8560262135479863541828) (lf 13355835527)) (node (lf 31339638464533) (lf 900815587817930792) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306155323533) (lf 117659958689846) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 78074452492296) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161436819) (lf 3375485) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 1144046255204073512) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804250415303) (lf 9372081006510169096264) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880243) (lf 127552476479496) (lf 16577880243) (lf 16577880243))) (node (node (lf 29140078338053) (lf 13087653934) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564855) (lf 9371954890327439704108) (lf 1564855) (lf 1564855)) (node (lf 1585320401457348688) (lf 1130531058946473992) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440295513) (lf 7231952420594004721684) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 95119232770189) (lf 963882483530252364) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852101) (lf 105565196386356) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 138003206242392) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 8560118003799113007142) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 936856486444400708) (lf 1204359)) (node (lf 11142112669538808283150) (lf 16107724912) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119310502125705) (lf 9298077846437966217268) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835915977) (lf 1130533261996294212) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476787339) (lf 3359067) (lf 8707836094666878156880) (lf 11476787339)) (node (lf 6936804533563976614036) (lf 12214255656) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 130855844004038) (lf 109964048269376) (lf 130855844004038) (lf 130855844004038)) (node (lf 16175194343) (lf 90169080578056) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782145171) (lf 105564055535656) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 8855247897879028072492) (lf 516147) (lf 516147)) (node (lf 6510288969) (lf 9372081008709192351820) (lf 6510288969) (lf 6510288969)) (node (lf 1135043461982863588) (lf 882802293383659532) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 88859811084653856798556166) (lf 900827140072210486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581699) (lf 105564793733166) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1130494775464869902) (lf 1990891) (lf 1990891)) (node (lf 1121531563521802424) (lf 90170020102166) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 15973351534) (lf 4630683653)) (node (lf 8781505959783715651750) (lf 1144031961552699427) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443769480) (lf 9371954894725486215220) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 1130538760896692312) (lf 16040943787) (lf 16040943787))) (node (node (lf 112161729912970) (lf 3309923) (lf 134156257230956) (lf 112161729912970)) (node (lf 93696104730989123407757334) (lf 1008916274136809512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16174948557) (lf 9298122889031309770816) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913489) (lf 7231952413996934955016) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261038683465875464) (lf 139648916504616) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362575925) (lf 7527172396562072010796) (lf 4362575925) (lf 4362575925)) (node (lf 1007711) (lf 8855446079352376918102) (lf 1007711) (lf 1007711)) (node (lf 69826975031351) (lf 82472901722126) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31338833158153) (lf 918841539252813888) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026932878649893058) (lf 117659421818926) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6778560549) (lf 1130537656821645332) (lf 6778560549) (lf 6778560549)) (node (lf 139104664527037) (lf 127553416003606) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 134152767569976) (lf 1543626759)) (node (lf 3557187603) (lf 1135043458626453624) (lf 3557187603) (lf 3557187603)) (node (lf 59928551661581) (lf 8265042165009354391606) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 5460866824533992112136) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 149538950201356) (lf 3178869) (lf 149538950201356) (lf 149538950201356)) (node (lf 9076653868811560468630) (lf 17046683688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254355) (lf 131954818023496) (lf 65426915254355) (lf 65426915254355)) (node (lf 1085498367919587504) (lf 8560181037701221892104) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 303139) (lf 1116987276527599660) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 131952938975276) (lf 1564735) (lf 1564735)) (node (lf 1024093) (lf 9372081032898448162936) (lf 1024093) (lf 1024093)) (node (lf 140204310192311) (lf 82473304375316) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8633859947400709554314) (lf 963880282359513160) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 9372062977818008420398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 1130504672680280102) (lf 7047274535) (lf 7047274535)) (node (lf 1148555360443678910) (lf 127554355527716) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 9076843027138708570180) (lf 7305658333200028598407)) (node (lf 93091568025198314593337380) (lf 1008901980485435432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132676) (lf 138550679928886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167084) (lf 7231790284410349322248) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3556941843) (lf 3473789) (lf 3556941843) (lf 3556941843)) (node (lf 4362543145) (lf 6715398563727063498796) (lf 4362543145) (lf 4362543145)) (node (lf 118211661586583) (lf 136353133035596) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867123) (lf 135249057988616) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88255274414894044026257412) (lf 1144009973803499566) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2089151) (lf 9298276000423524368428) (lf 2089151) (lf 2089151)) (node (lf 15101305049) (lf 1130538755527983112) (lf 15101305049) (lf 15101305049)) (node (lf 66528305946681) (lf 8781478922788425629716) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 97318390243469) (lf 1080976068271767619) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166948361) (lf 9150449850652492824628) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 138005085290612) (lf 15503777959) (lf 15503777959)) (node (lf 3408145) (lf 7674737338654227218470) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335435) (lf 3211559) (lf 1044943977013116998) (lf 1335435)) (node (lf 97318524510375) (lf 16912769148) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455598217) (lf 131953475846196) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803273) (lf 16845930564) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5167489035) (lf 3318163) (lf 127557308317776) (lf 5167489035)) (node (lf 9002857884217955877012) (lf 1116992771199516712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 130855441318030) (lf 112163071557696) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194287) (lf 8560036922513145774088) (lf 16175194287) (lf 16175194287))) (node (node (lf 118209782145159) (lf 112155286634531) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564861) (lf 7527091331768779194412) (lf 1564861) (lf 1564861)) (node (lf 136904298930391) (lf 138552827412566) (lf 136904298930391) (lf 136904298930391)) (node (lf 1135041812513980596) (lf 11812306956) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 127005875364007) (lf 12215148598) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 7896107279136445759534) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1130537656418992142) (lf 1990819) (lf 1990819)) (node (lf 2056315) (lf 7305739397988488773654) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 7674728341350577111096) (lf 11074084997)) (node (lf 8781505959233624260750) (lf 1080987068958376032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679563) (lf 9298276004821570879540) (lf 1679563) (lf 1679563)) (node (lf 68726792478797) (lf 1130537662458789992) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745222795) (lf 3309929) (lf 11745222795) (lf 11745222795)) (node (lf 105015777091751) (lf 1144024264971190312) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556937) (lf 9298276011418640646208) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792527921232) (lf 9076626821371245559816) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1261056277933621256) (lf 819749701120606252) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4094074925) (lf 9150485875051465343020) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 9150666042126304673878) (lf 1810635) (lf 1810635)) (node (lf 136905775538359) (lf 792724803412082702) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10920724715757726105608) (lf 1008911880586788928) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1026932878448541828) (lf 138550143057966) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241445) (lf 138000521674774) (lf 15638241445) (lf 15638241445)) (node (lf 1139548160517701820) (lf 135249997512726) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4764917767) (lf 3506497) (lf 8560181070686570725444) (lf 4764917767)) (node (lf 12148170899) (lf 864785690750451752) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323595) (lf 9371846809433940754486) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 6789032397843495747592) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1543675923) (lf 3342709) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 1135024762163740712) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003799) (lf 8855401035659521736776) (lf 65426781003799) (lf 65426781003799)) (node (lf 1085497268139327664) (lf 9002947931467330224136) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1351843) (lf 1144021519279570988) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 8265105209906579554348) (lf 4228309039) (lf 4228309039)) (node (lf 138553499295948) (lf 1130485978969063432) (lf 138553499295948) (lf 138553499295948)) (node (lf 9372063017957968232630) (lf 6789149498030877360148) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11068316684945203691532) (lf 1135017068199903304) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259987013) (lf 7527091336166825705524) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 1130531060959739942) (lf 7986798663) (lf 7986798663)) (node (lf 3293443) (lf 828759099599945766) (lf 3293443) (lf 3293443)))) (node (node (node (lf 598025) (lf 3260747) (lf 134153572876356) (lf 598025)) (node (lf 134702591025331) (lf 864790088797028392) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854107422429315212) (lf 9298122883533751631926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007367613317292) (lf 81372987424776) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10000416900) (lf 3383707) (lf 10000416900) (lf 10000416900)) (node (lf 106115288719541) (lf 7895990184446622285868) (lf 106115288719541) (lf 106115288719541)) (node (lf 972895731106496662) (lf 8855401037858544992332) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 68727329300533) (lf 6051198665889813790732) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 125906229436549) (lf 12080930868) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702584) (lf 7527082325669036064814) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 1130494775330652172) (lf 843877) (lf 843877)) (node (lf 136905775554793) (lf 8560172037099036901396) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 130304007577741) (lf 1135019267223158860) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874249) (lf 109963242962996) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 1130512370469748792) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375385) (lf 118758396592166) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p35996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46361c8824e916323b4458858290db19d433c87b72319069e0b081a68fc31f8443652378bd2102c91ac5bd0c4d48ce43991b6a43f16f490f523182b2014c8ddc5e1237548be16281a6a45b0e5401683aaa45713541518120a43f0e7490f522983aa0cca913c02d240948960ac85e1055a066290fc04b243d488e0ac85e3033148862f59158a43f10841de521d90ea48440cb521b8086461290cc3970bbe13641e350d38016006c86941fb83f607ac1995217a23621ca90ac00b2427005c07f5211913e20828e6d1cd10c9483e2cb86ae89db13b42a4520da40e1832905c60d24130f14903d197117548161ca85b30755480e1cf840d2345480637385c70b4147fe1ce90d2a3fb010c8df51ef855a47ba8fdc5df09c20f1a16ac5f300d20f5a169c2d3064e0b528fcc5bb0f16189a8fbc5bb0f1a189a8c4c157231147be0ac91eea3eb00fc8f9c069011547c627883d6a3df175c02e8198a3db1b9c3c18760854310b4046429d85420c8414e51eb879613f288cc075223147a634d87cea2530dd48944621883a16f431051e78076021400a80b4a2af1d148ab51e582be01140c051e385fa0bdc5fb4721887e126238dc0e501f919fe39085890e3519ee33f85870cf54786192831f0fa9477e25f8559090147763d08553015245fc32781e511ee20b6469882c9063218c41851db8baa18328ecc1c70435025604a80b0a3af171c38c51d585820af419951d386da0b328e8c585239f161c35751cd91d621c41e2417382ae00c40ee8172a397025405a47638dce1c723afc75f0b221d8a0d4c5f5035145de1b39176a3930e742ac83be90a70c744318852a38f0acc423c90311ce211a8e2c39d0b960efa8e1c207041e073c05951c18eba1d6c16584fea37f025405948d991da23628dec163039e009a8ddc2a7033146e600c85a0a36f178c1e2c397078946d61cb8061078d205e40b88db9192236a8d9c25d066546c602580fea35f05842f885a0a35b03b427684d2a35717c403381a4a35322bc45d4889a32e22228d3c1cd046946961ce8423234701041de51a18b421ea43768548a33f1084310519d8bca188a478c0f50012204447587d891cb055c88881768fcf23c43f388a30ad91fa63f488e487530e541d4519b872e0f0a8ccc811232f23ac4385195854e2a4a8c9c15702e546460328086a3171ea48c5518f872a16a41f883a8a31b07b4199518b8dd215228c4c26f0b5600d40ba51878b520fd4306518581ca03fa05cc3770fa902de05b800d017145ee8bd856ca3071e9c3ab87d28983187c26086dea3030dac8b3514f86b6453a3e2c7a30e561f128bfc3470c9e1ec28bec56f22f70e048bcc8a91156217a3dfc7a706d61f4c2f6834f0ab61efc317916ea2ef0734120823aa2eb1e9c1b587d4a2e715743df5171888a1eac35087d5065218e28b7c7a50f7a1efc37385c10b41041e12286d6820304040078106811f057c01f85c9051e061a046c08f001602328b6c065011945ae02583b8a2d3133c24584fea2cf1e9c39d87d2a2cb15bc3e59163a1962282401c8e7100545861ba87d0a2bf16f41db515d8b7e18928adc5ab02e545660b0915890370e7c40d51598586069a8abc3710fa14556317820ca27b05842f581a4800f001c000913ca2a70994199515184ba0b3a8a7c33d0701453647588baa297039409048dd873a23728a4c39d02be013401348dd877e12cc1de48c591d623123f0c7e111b9451e24184f70a91451640988bca287172c02683baa283227c436481391da204a89fc6e70ec1206e278840f07ad1f963f2881a844b089410f8332a27b16a4306910b075544ee2ac843f096a11e289cc5c50cf11f5e3d381a90be217d43eb51378bea069a89ac161035144ce064823aa2630ccc3778760a25f165c38c512d8192073411d512ba22615ba894c7a70d5a1f52893c1610bee06a288bc66b222d44961a68392918723844615123a24635343358b6ca247199c3398b68a243156c88fc353223b1e943df511b91da219a88cc5f7034d224e47f8892a22f130423d5115900e228a415c8f31055444e86688a2912b22ac44a511190da227c40c510f869a43e2886c84111ce20223e8c7a70fa1442e43388ed1179442637e83430f5d441e300807d1d5944163178676919b233435d48f59082239c47a5103839a08da315c5850eb918a631485850c5544063f688f891fb026c31d90f891a317b43ae48cd91fa23fc46647eb8fd62342870c34521c143fe86588eea1e30d0487850fd85ae0cb411f50fb82c6059419950f9839a082a87bc81d11d6219287ac7a506aa19cc3e050f38c021af286ac7a121a943c63d085570dfa1eba877c859100f23cc40350eda1b20df2875c33d06722d02874c859107f23cc41f50e787420e8c2a450e5815e05e410650e38c8e0792870c5570c8e1ec286fc25d21bb07341a88332a1b7155c0a250d9a19a21623f8c7f11126139286bc35b06b22e1a86ac5570f5d434e2e383bca1a32044457c8eb10392186484837d0fdf1fbc43047db8fb622bc2c150cf8436241441bc8d3106d20ce47f8832a19b23cc47850cb91fe23f2864c381218f23f447f8856a18b0cec1c080a510be051c3f6c7ed1019430e05281472183035c85fc80711e61fda1c2c0a5014e2d321c1c38506220e0a2b9c551067605122b8c5730a5e15c285ec445092d) (ReplayFast.packedGroup 6 0x212977c451231d4bb6364919ca5d707fc8f352e98422092a973c5bb0bce1dfc31152e58ab215f2971c43f08ed4b861b88332a5bf019404252dd8ab61ee296dc5c30ce94b66871857ca5af169435c8606a5ab431c3e552d385760482438c05d10e14a1e1e286b7250d4b4637684d2a59f16a43bc8198a59b169c3ba860ca43b00cc90e52cb863e0b5a964c0410b7a0eea963c69f09394b1612e8298a587179c3c38626a58301048f952bf806e481295ec25f01e14aee0338088a4b7179c3bf925aa573485c1e351cd887e11e2446c5d52399184603391c08c1f2234434457f8c2215fc30752b79176181a95ac5c325314ace034915aa5631d84957c36f029d4ab62218098a1fb0db487e52a9a21649f294ed27d0b5200dc945c8bd223649e293ec5a90c1549be2f783d6a4af46dc239c47324454876229918ea4031e74373879aa38b47148db51fb8a8612628eec5bd0779471643b8823032d4706114919f8be206928bfc5f707ad456e2f483d6a21318dc35750e38a7e1262436c5c110d903b687380eca1c317d48e050c380e24aa247fc345218523ce021929c91d7175c94548e78bda49f2470c5db2439234e1a391dc919301348e247d782c21f5a45cc34721c522de1ce92ac916b018c04248b387d249ba2f0c2a70bc122ae1ce920091530e5c8fd489f80c2495a44ec15722b5226e3d0917e8f7f1efc8ba47c58aca1f1244cc5bd233d1ece3d087b282ef055c0bb417582ae05d21d3c395074d0eb61ca83ac833705640cd43c7872e0f1a0cbc159032d1f1e3d187c68f9b1e8c3e647c98f461f2244bc7a121c1218e3d091088f5f1e843d743c9872e0f223d8c7a10f611f2e3d187ca87570fd41d5480f90c6203a3fec8630ff921f6455887c910f22ac45448559156221a12dc85504b51f8e42a87e28fbf227c3ef4875913e21d2049c8d301252216469888490f7234c43d482791a6209a3fdc8d30ff521e647388789083239c420485191e621423f9c8f30fe5220e479888290ff23fc43f484591fe21123eec8c90fb92236470888c909f23ac427484b91d6212a3ecc8eb0fb1160e45c8582912322dc2c1488f916a160a440c8b30b0514ee44e853a90ff225c29d487d913614ea428c8990a75132e44884ca909f223c265443d910210f2426c87f0879212e43e843c863b214418e483b909a0c7241cc84f06391fce425831c84b720ec12d47dd9072096a049c7f3012500263ee80088fb31f6400447df8fbe00223f1c7e30011490e02d9242a47b0194929522380c2488a16ac39f05a946ae1f5923c8b6305848d541738b6205ca8d6c3a3235947a63d391e8a36f01848db51738f4a45ca8c4c1b9231145ae1ce916aa2bf0e748af515980e2456240dc073103545762f5915c8de71ea437941d782c6075a3e7c7a70f9d1f4e3d387d28fab1e9c3ea41a582c206920d1c1610345061e0af81868307057c0c1418582be06120d0c16103410ee61ce83b8877f0e741df46398f5618e23dec7a50f791eee3d287ba8f731e943dc43d7873e0f5a134c16504d1134e1d184d28303057c0c047c18f4a1f0286ac34921a90eee1ce83ba876f0e741db513780e244da39cc5f30e7148860389220a42301b4908518386e2460a05cc7a70171449e03a9126a2870e748a150f58aba43d2956c46907754aae1968329059d4aa60b0811d03414a9e013859303490f0e2ea8397241a0f0a8d1c39d23454a361fa928ca5130b1c8f641998bae05649448198841f019c0b08227034908261048323041d4a9629f849aa547105c04652a18d66181a94fc041081a022a1d5c03707554a7607e801d0161493e3178674a29b019c042481d8baa20748a691daa1bf0db486f480d901a0c744558850a457019c917482390aa208a438c1b3249d20760ac8397103a21c40cc922b078d4a6e26a812085730ae41995299887e11f294bc063010d4a56020842323214a4e31790bca52304840078084a51f17b431785a0a51b00dc8c3910b07554a2e0d9877123764a268d4860ca26f05841659136a50f481c305513f8f0244fa942c5430a094a0e0b082c50bea068a940c43f092d48be0b0922e87570e542d483aaa4ff43bc1bd526b872e49aa076d18b0a9203b4269527da41e1d6a93dc159042a065a93cc395075549de3c7852885130a24080527582b20662927c1590bae493a939c229035148760ac9243042a48720d4c07102c20b2c0d452718baa0f12937c5a70ee6476a88cc161223149b60618026a4d7136c1e3511985864462904c5d5241148be2fa922ea2c31ab48b051f180e647c239cc39f00e613ec1eb45e18362014c2f0876d0e7145962b19164a4d31b243125267887e1522932c5b30e09498e347882310aa232a930c041010d212647f88490639497e1c88250a4bb0d4414f525b8dce1d6a92cc5b90c5e1b0433c5257854a488a92ac1612231238e01e80868e7346ec371873911c6208a919c74b05a50ef61ce83bc91db00f4042486790ce23b40309232a4a700ec04252518076021a91ac4252469493e1528198a49b150c27e524b84221a3a924c43f093546ee0ac91baa48f18b432952458b7a188a8f8c5e9073e10548f85211844e44f2239d21110e9118e23984630a9113d627a8548a487176c1e25241808602ca91fc73b0b4148f602a9218a4771bac199523988161892471c85511c5)) (q (ReplayFast.packedGroup 6 0xc5c15a468d8c5a1a32073c0e726dd525e2d492270ee64bd2a4ac41324a1524e02583bea543169495052038b7a480a967c1b3259d5246032914aa91f0d8c10d548d8ba61da4306548b84e605d2943c061250d522688d944aa90f09cc542548589661c82a3fc5b728fd21be2db803910dd520e0318498a38b01848e2547f807251fa470c06111c121be902827310dd520601c85b7232546e600d91b8a8ff0ea48889192a38b178c8e2547d8cea02bc33b547b81f20502981c5c3008e4c0aa25c5a90751101e203944aa25744ac3d84203808a080aa3cc411093551de02493e4a8eb01349f2547383fe11bc05b54718eae0b5aa37c7e124c9080e2e28203030948d62f39234a8db1b3c2dc8678a6931b3c2dc9348a7cb07e49f254578b8e515aa35d0d1232551a602a8865232e4d3a9a0c6d32681519e05d8498a8cb177435b83f1035e4aa2531c0a514c5518e2f983d6a8c316940da860aa8bf155c1a487b0a67701d499d545d8bda0b5aa21c74309f9107e2e18041083e510a082c03d0209516e1cf8496a8b31c24379545788360eda897d12f0ced51563c68622a8a7004c2d054478b86511aa28c055078d513e31791aea89b0e741cf8434a897170ca2154498ba61dbc306544788ce0edaa22c1790409510e23383baa88310941de543f814a243aa1ec58f0cf920864108875079150ee21087910c4d50e607c8c0ca86f23941d45263a4c6065aa1ac39f093d4c8e2fb8075264550ce05581468caf195c33185a0a8630e8c1cf84fea58f12ec1e580c9258d18d63d586350a9150be2a8939ca85b045408d802690a3158c3d1855110a150ae2968502a853074c11d5427873a0e8423b54258cc219542d054238e1a1c542d054218ac64e548b1856ca83f01f406d541d8b22161438e541b8cce11faa0cc55128114e561b09394a82f1544a0491150ad950562a89409282744542b754118ae2035ca07c7fd1159079e2a1850083c7079c18a81e2a81b02ec24f5285a50a127aa05c4b7249150261a280a5028d501e8328edd07c2420a806d009201a0fdc7515405a6c21262a01c33927a908f63a187d2847308f41948238a8031a749ff50398cfe40e29ffc3750fa94ff61be93fba18e1f229fcc5f503454fde0e388d2a7eb133c07853f3869e44729f8c06d03414fbe92a849ca7db1ce48bf82cea7d7180481953e9908209da9f3c44701314f962e28184a75703cc9d5520f8b22483a9f1c5530f614f869b08528a7bf3f2c81a93dd8b8a060a9edc45d0a6a15a29ecc31b04ed4f5e34387c6829320bc3f68148a72b158c9ca53d5838e079244dc55311354f4e38887bca7a31a043e551d3833a474a9e7c7df11214f3633286590b414ece2b293b2a73f0d743e448cf912a1392466c8cd0d7614d49cf88cea773156c1aa8371223a1f4c3ea865d27714efe1aa93bea7970bac1be53c98d0e1f2a9e3c25d05354f162e183bca78743643d853c18a8611f242ac3550ab61ef222cc85508b123d61a188f50f5d4efe2ad93a2a77b17c40d153bb916221ca9dcc5ed22dd4ede86587caa76b1fbc47453b38e561f229d8c205275f17140c346bf8c021afa9d6c3d30b414eae37a829aa753062c15853a781e60a729d2c68711994e8e334911ca7430a4433f48cd919a1f2a9cfc88308b920e612a818b107220dc10c539d81f2051247ac8f504f14e6e194820692071fa448153998e6e1f229cbc11105654e5639687c8a72709544244907920e116a9c8d387026d241e442880a912b2254483538f8e461f2242ac85511f14e362e48182a71723dc9c4c88508b94e1e4038800a70b08140e88674a70701240c053818b7e060a9bfc1830302161400581a4a6fb16fc01f8184a567106495952398b7a48e29bdc03926a2444490253798bc6065a9b8c4a926e14dde3638624a33f01b48cf5375909220f413c537384d605d29b8c86707514d5e0249356a6df1bac13453238b96013499142958092172414a8186a6db10241de536b8b8e0efa2c3c58703ae0cca9b4c3710fa54d9e072828d02054d962e5804d07794d8e88583a8a6c313a42a44481842a1202943c5d1250d4d7e2bd8524883b16f420e88b6a6bb012c8ff48b7808e22da9adc4910a914d663c8857b0a594d5e2df9355851a061a9a8c27126a14d4e2db83a8a6a316d40ba534f87c20f129a6c6d3083a18929a5c4410c714d262f48624a68f09741685345808e47729a1c6d304a14d063c884270c514cfe2f48791267b1054313533b8bee0692295c4d50af614aa99cc3a92216182a99bc05d054a49d299ac3df00be482a999c5c9030d4c4698888bca66300fc045532f8b0a0612996c35121f14cae2df818490df21bc3f28174a65300fc96f50ffa1fe1f2a993c03f04114c962db9193222249e2991c1a7034a061c86f8184a643172c0c3531f8652082a98ec42901194c6e3698624a633172c0c2531783ee061298ac39104914c4e01f8180a623204c0ba530f807e0212240c5d7036a065a23dc47b0a7e1202986c66b0db1467e119919ea5534aa490e530b86de0b42935c05f24d544fe2fa913ea6131c242d0513f859644fa983c36507254c162b6885111454c0e23a83bea603097414b52ff8bea069297ec1d50b414bee2a1849aa5f310fc22380b2a41717542d4920aa5ef163c33a52f5a216181a979c5e50b721b0431152f180d2) (q (ReplayFast.packedGroup 6 0x583603e8aceac1715949e456099906315c2ff8c84ac0f2b3cb02c07d1d6943761b990dcac07090c0e6913386e644cab00c74b2bff047416855fd82ce06faafdd4ad1aa157e628d8d24abef018c0a755d386e21d5cae955f586e2568aaf3d3bd2bcd57ce2a984550f614ade3ed92b6a5074a0c9de912703424fc4942c071250957c600581a0ab4f569c7f855ef8c3e148425d83cb086e10bc020808500ca031caf6d1fb09fd57ae9fc9127034201c428155e980fa01fc55b55e7a24e4fc424e55e59d421b24af1ce97035e3bbaaf0c07d1d81571e12e958721be1ea4ae354db86b2536aaefd0db21aa551e0799546abbb044439b82b4abb700f414b55d9802603faaced59d190d575e196829eabab0cf43d755d38d361f42ae8c28f040d44ce34f9132ab9f19a4a5755cd9e3e032c7a255cba4fe0502ae4c35302f24f9414187baa7af1cb49eb55c784ba437c1b687ab29d957162f68764ab870d44a758296ab83032c76055bfaa2e3fc2adec61f086d56ee3358208ab7310fc23f94ff26c933f62548cfcab6f0a5c1998167038a077aadad54509fd56ce39187d0ab6317cc24f55af879610c2ad6c637012d55b6ab694988d53439c8b7437586ea1aa411b85f50f9d56ae93f9498ab53026c10655a79772062c63855a586ee1f5e9de87d70f9d568e34d87d4ab43199c8b9559f86765262acecae703162f3aacdd4991a115666a788c82ab2f0f2c24e5595893a495411f558d8d3e5632ac9c53d0a8611faac8c1670539563e42c8380ab1b0324a05536f82ca5532881c243039a0dd434e936f2a8217d4881558b95c64f8c56155538d5a554aac4c7ab03a20ccaac3c35102f61c4c14c42ab8556086236cc6810db156161a88333052e05e48de558382f61c4c14e5581a9ea2c02abfd4f5164555a60639568aafb0714103557b8aae1ec2abcc253109149b62ab83492aea0512062c0c524d955de7fe8fb1054a4132abad10121a9500ea019573905a202aab8c071034955be38b829caadb43bc1c0556b8c5e081aab4c0c1004d1f5e0d487d700da4a2a34cc5210d31559e038814eaacb026ca555563838a0ccaab0c67129e5557e6a594f116d54bf6196832325f955761968323053150d61d09434aab70984379546fa8de4afaaacc299053601240c25557947a28fc2d0555581760362aa9c3750f9e55460e680c9298e44dc11f54b9a1b252e2aa7c4450c71553612f8026aa971c4c3ca554986a2437487d82610b41528e1a38557294653d2aa3c6f5053d54363aa950caa8b150c24b5543808a0a7aaa0c2372a7608ea97ed0fb25fa0cca995c045265554fe0228094aa7b234c679553b80da069aa9cd0ef070554de30f86dcaa6b0984199553383163212a98d49919e554be2c485850ec154b6130829eaa570ccc87d81d10b41516e1d0945aaa535264561552780fa2b92a92c0850865548e45d91972485548600e8120aa3f1bb42d0551d817604240a7551b80c64a2aa8cc18b1fd1545e03381a0aa2b033478f4097812e075aa89c27d0665544638288db111d543e35485a0aa1b1d3c2d0550b89664132a72c64f29c954263a294b0aa0f02a406b550583a24d2aa81c4b308f554064039498a9ff12cc94c48d3867a226c46988fb063253f63f78380a9f70dbc19954f990b252fa98bc045262d53de2a18476a7c719149f154f58aae5022a79c3af0b9953c644b855722025022a77c2f7070553b62d094e7033e0b3aa75c32d041953a6104820d039a093aa73c73f0e921682a72c0a903c9538e03c80daa9c31a4c34b85a0a617097498554df89761b72a6ec4a109351a661e585028d2b1a5434c85a0a9b70b8c1bd53a586c64e929b8c4ad26e153661ed9208a2cb1e8c8b242b787be0adaa4bc401292d4a1e1f29286a8c3175ca3052a987e24aa2967c3f5259d482e1ef920aa7930d8c9e452b5887e4ad2950c5d1254152362d3948ca91716d4a4554558bd651529a7c055269d506e2ae941aa87716f4a1d539d86824e7297cc04325f14d362de934c8903014c240532580724c92a6bc03724f14b4e07592d2909f0e6c42744cb8736132a12dc15d04b51f760ae87dc887b0e6421e484b8732212a426c399109953561a29432a7330d849cc54af86a652baa55c3492955529e2ac94a6a92b01a4a4a535380724d4a9bcc06126f148e62f49238a9a70fdc913513f89e644fa9b6c04b26d922a602f88a881cf0a1407354938b8e524a98cc04d26314b2621292c8a2ff01d48bf528f86d645d494787d2a7b34f640ef54338aaa50caa68c55506fe43bca1954cf8aa20d0428c856d222a50ba9d5c3490aae201c8668145275643529ccc5652731533621f84b50935532e2ac84c30af9532619c837aa9331554a4c54c786e603240a754c58ac615b295ad2b508f1530e2b094c18aa215b2a5fc2fb070536366c68548a97b047495754bb8ab212d42be42aba1961f1c1558848a9730b841c154b7897a126c29f857ca96b15b4a59d1630f9152c61bb87d2a95f1c443dd54ad8d3602e2a55c557028d52a635387410f9d529e21f84b508f952960a394a3901e23ec3d854a1897a15f2a4fc67322e5527635085a0a93712dc94c5499814e051a9b7c3750d3a1f4291fc741247d4a2e1bb814e88e300fc9f2431788c211c42a442b78baa00b42d482b723b6144c95c9278856f00b494542b5856e) (ReplayFast.packedGroup 6 0x453603e8ead1d2606bc74c47f58bd2127c05d84970942035c3fa88331a520d8ca4782170d0e4532aecc825043a0d4433495a10f760a3c10491c300765812ae8c387104957261df88c9008e0812ad8c3512ba21eea412c351104a3fbe1b38fed84820e4a632c35102f258ca412c825159d239e1748a9a904b0874412968506a20dac1c987a5296243ec473825d2b125a44a868013004a03fa473c36b06a20e4c12388e72d0a576c3d290fb2b4a593403e8c6504c25724b47951b2426494c04295c300264a3a632c35106665a440f492132d1d239e3d2835106d643ecb4283930e2252bcb40916703f2097c94795d90539209656783692c46091c10e87a506a2209412e9681066607a40f6829927e61c3429f825d06a25624473933b2c7e5a2c0a5849e91cf0974167962f0296047447395b10eb5209610e87a518ca2ee4412964d2bc12096b269517011a484cb48825318e20d7c0c58f5f104a3fbc69186011a49209603c85fb085a07047f68825024e2114157569186a20ccc0f48296a42723b401e9212ac9b0b9cb264c65843a5a141a8949f0f4a43ec38894af2d021ef432e81f904c2097c29f854b053a03cc07f8013001600f402585a118ca5782b47ce951d7a06bc74d4c65ad1e1e543ce87470be60484292814f086602ec250807d05ce036463287f7100e050ab47c6170bca17a4b46c4c7092d5a2e2f886aead131f543e986a12a195a1e3539422ad0b0d4438a866f0f755a0e2f58622ad030d4438894af03f20a62b3fc015034159f633486d68287029c0a15479a8f2127ab3dc3492931537e30f94deacf30d2486d5677879a127210ed617195a0da410e567580fa3a32b39c66b096e1b6ab38c4cd0e7a1c2caad566fa79a553c2d04e8d8e6e0444746421dac2e08746565629a5be35e2b03c0c9047d087610e96072c520bfcb3685f12c3959b68ac953b029d59ae03e82e71d7559a61ef8ed2ac5308741209628ac5f09741665607843a090477cc1cd2c5d087677c821d02a60bfcb1e421dac2e0874656551b80ca546aaefc3492bbd087610e9607159e01f4afb8eb4accf048c6dd56659d6a3db40918f9cac0f3be410e82ff2c0e2b3c63881d904d601f440c8bb8a283049c7ce48198316598c7e088ed011a02147ae83d9005201047f085b702ee20648a094d6a94b0d242ab94a4acc7062c74c5661824e39fa3d9c8fb0f65581e0bc80852c0d597e0f88332acbb07bcae6d5cd1d693be677c81529e8755a40a74ef9843a58a2734ce691df203447a1565b8a7e127a522c351148959666b18de7037a37c2ab3c06d2acd595e7348e5d019a3aa2b2ac43f093d594e2a3849e9e7f3a6479f80cb1e1d59466f38dd50362358ab26c2fd190958ee1e58496abc701f4aeed5e31d41087610e9617072232b2423c8472bb945360c58c82948b05ec2dd829892e3383c72181bd1af10876b1d825d12e2054c522821d229a0d44b1f8119227a5932b1fc25d2c7d593e07f8296ac9b01f47608eef1af206e419981e91d2d590e2fa806d0349087653b824715c606241a8821d15d252c405c913715b3467c945421d84ba0d8c34393ab120220d49e4821d0aca02eca5e8ad8ac7758f44b855c1ab823c8ab18c18b1fe1576e311919d2b67179c3e8558b8bce1d72a94c6812b655276a5590bf01a5291ea54949d0fa925c60a98247148a562c12e82cf059a042408c8113023a576c4b88a472c6254a4af0563186a2097416787a70e9e0ccc0f482990e2e348c2dd8d250c02569e8289585ab0a5902a94c3512a520ccc0f482992c82496cac2c1b303623bbaa94cd7903623792523c35104ba56240ec892d125629dc56c8ae50a2654a49d58449120220045158ae90f4e5434199958502f646f4079804b0272149c839807f28fe3f52515c363276525c612e82cd2bb60b3c39183512b1258c4ac395a7148e539c5158970948f43ec03e8d789457291c51583630aca58eaad3c92d1256539aac5d643171e29dc17395a6a7230d249c890daaa530d24a9491012b15592e1408332ac9312b406c5647908a2012b22c4b31585590e567963918e1576e1a880652bb60212b20cff11d4206dc7e2563f85a217d40d2806d029d45361a8914d2bb705e4aed563d83424fc4ab3563b8f924eac480563983160b9c7f8563783160b9c74d5635a09e3ecc0948ee6ac6309743a282ceac37019409054458bda483c3ae4a45ac2e32e4522838728890dd61ba91592a764a2aa22d61b039a585c65c8a4507222b9c03e94452c6158ce01d8204a88b0d4475a8067288a0212b18d61b039a585c65c8a45072258be0648234ac37585c65c8a4505fe0e44573807d2c3558b616787230f9958ae03891c0ac530d441c955f780ca57da948c06525212916b0b8a451971589e03381a6a88b494ca224a4586d22b9c5228a4306a20e4c1208247179e353403e962504ba5624b138d510d0e58a46a7958729ce0b441678119022647047798e4f11da5612b14c60105fa414482a85e50d5d589e1a8825d2b12291452187a729625424199950d1a9e07a4aae85bb0c020bf4828562595ce567464382e72b7f56fc760562386a258861b48392ac3f0054059561d819245dab0dd59d2c21586639186810f8d585e1bc8152ac2b4b7c45a814ea9fb53f447d5613810235e25d6cbad03163192b08ceb52a2e3fa2b07c08d2c09)))) (q (q (ReplayFast.packedGroup 6 0x5af608c8113004d5aee19696b38192531cb59807104695ae614c8049230954d63d495349a9f55d46438d4f0e5a3542b5bd5751a995ad6534957515cd5aceb59823aa8530254058801503a650a4b59c2350be2069ab58c35327a55abe05280a716915ab6929803b002a02c2b53c07d14d1595e03e8a9a9cd3595c73480cb019e3c62b52c0bb2d015a8ea8d8086aa330234259902b1e8a1c8406683cf24a63c7a9cbc807281106560ca821d02a60da417f8391272e5a94a8c96a72d462a6ab53c18b159d5a9653b96a3814a01f478f8eb52bee494aa8cc19505fe0da4b1e8fe88c571b9c3158716a72f0da45808b2314d258f4a8c48958e5e4e5a271c89509c55a862678548ad2b431cb48c33907015806401813aa75b126c24e8445275927ce1b7960093e327c44f98026abf70a5c2e4829aab630dbc1675591888a19f2a7dc43f096e126c34995b0a1b70974a7d50cf85321714aac4bb980fa2b9a466c0e901fd06560ca81529173007407f4195843a22e45dc819506a6433c3dd87bd0c76152c2ae90db16d22d244668b6f2ac70daca98c24b0725233605388cca79f558cb5148b9832a0d4c86787bb2b4218ec45c965f21b70d1405281c72a623836ab981e49173433c0ca83530f7a14fc3dd95a1043a2c04052953110161fec1b483930d8a1b4424d80bb2d290aae1b18833055520a61ae8380832b054c867821d06962ee486d819516da3a6c6a78345038e5a8c414825304ba321c1af82e91c1a21220cacbb92b220d2c867965f014a071c45c825d2d45064e0ca8193279d56465dc834b219e0874b508b6d1d360d140e396a304a620a4b488b6d038e0d7c42487a32bf520a61a2880510520504ac881dead470d1414c829b02ce03ccb5256a197720d2c86783492cbe02940e394f5101620b40ef816705320c9c12e96a0aba30bf403e813ea1b72ee41a590cf043a5744b51825d05320a6c0b380f321b62db474d83452d4d436e1b2834921b6201440590cb105a5424aff96ab814a5aa60e381deabff2da45b783630d0e582c3e395ff16bd5a8e5dc95d10696433cb2f8d271173071c05283450f4253d4402880b105a077c45c8167190655e614c835f2af157465dc834b219e08741b496a304ba0a6414d955902ce03cc30c879d0a0e57441a280a52d4f071cb52d6090281574610e8b6d14d20d2486d807d1012200c09c81092ba2053ab51c34b17720da48678d272d431e841a496a1014a071ca7a8805101620b40ef81670532094c42495a319115a8610e8a69164601f4173818b2b7d56460799590abff1c8caff569fa53211dcb4ec04701295a6e3b284f3029d5a5e30f879ca19f433c0a95687a1b24352adbc2490db5433e86796870f4a0d2c1b590fb14224e1aa6ec2fd1e45433eb4387150e1a1c441a5821d177253745aa81c72b6e5a5ca048d231a5214bc3438363219e4f22b4bc1c7100a20cc69196971a515a662289352ad2f0d8c343821aab6f0294ad0953110161fecb0680d2a9bb0da41a5821d01762d540e394dd014a0d140e387a51a4a5a5ca048d23028234a429785330d0e03cc1b187cb120220ac3f982532b6d5a5e40290cb1a4634a43fa960b18e252f468c54dd814a0d143d2836921f65684a98880b0ff620b40f2863b223a14fc0528a11159e5384a6e941ead2b034cb49c07d14ed5a4612e8c86ad1f0bf409e5687acbe1bd4aba8d26ad0304740a7566d8be61d72b2fc21d16a958fe1e9849699130d7c1b18c88aa630d14a985387a70e45d2abad57529e9587e1b58392ac1355cc0ef5599ab322c8a3d9c80f0f655766052949caba30974b17964305a156f61b595a2ab6712ecade4e9f8b8216ec36a4e9b814a2db2748ce9b1d2206e474f55b1896e126c34b85a10cae171c23b5581979e2c04ac0948f814a51be405882d03c54d8e22b93629cd703447355453901602940e3882d03bd50368db9046a7af1794ad9539b91061fec22e80d70876503246ac8d50d79233625483630d0e23329c3c6a12d0d441e85f80da9fcb4e1c09f4ef9a4a600ecb0f4eb1a4aa127a642c6e328dd269e1968283040d1aa63d294b1017217b435441bf80fa06fa10ec21d02a520961b3839290334e6c1c9421d904a0874120836705fe587477c85f12cd9087610e8ace8feb0d7c9eb421d904a0e44aec95d1104a0bfc182821d0f4a0d44a4f968521f61fd4ad295db296202e42f688190cba523c35487b5134e004c007800b251e09843a6829f0242484c025928b1fca32124d3d4b1017217b418295db05fe56941df9615190a3ac44d3928f04c21d3414f914b25163f962468495086601f4b3196091d59269e4d38fc180fa598a758c017237203fca964c85979a441c5e54819ad0a0d443dd95b11d621c340e894528feb087441295d12d0a576417f83050fea4ef48ce8c85043a1e940ec826b177258fc0c5948f1f823f94b1181bb2c2a002c40c4c8599064fac642563f86a21eec758828f00160824b19d2532c451fd641295d105fe58f43fa4eb186a2527c3dd828f23851fd641295d1043a576417f87a503b209ac3fa948f177201f47589615001620646384eb1acc63ac464486871905588e75a8fe9035a3f2aa47c35104fa597a3fac21d0f4a0d44ae8882521f65a14a4f95d905fe1eec9f995b117721c34147853f038a074410491c3013600ec00985a10fea) (ReplayFast.packedGroup 6 0x62c03e95be8433039c644905681cf1bd407396b511ea039c37a819504ee2f945918c872afe0d0c0b480a5101620243d9882d1082191c9ec8c8304322096122882484ef0654073938d11ea1bd47a38219147a30d45b68cb904aa05a419f835906f643a413b4a3d832a086437a8a3d068609547a68b2f2972435251ec195147a50045c74f478dea0d9c1c98245171e0b747a3937516d93d1e37a8367072609147a38b8ea6eb05a47e64f4d82d23d34a7a4b8f832a30d46188b15014a191c3d948f581ce2e3c47a8152971f06545448a6914ee2b9c54d8255038e0d1ca7a835f0f42203247ac0e72c420e2464486f5032a4dd4b1e93e9068623d45918b8f2afe05a4a2953e996da3a6cace81691e2247947e148f58dea0654b1888f4a6eb065461a957516293d369f4880899130654625c2e705e22f925f9c5bb0e31039e0738152947b30dc5f9835d17e620e619e8835ad0e0dea10cc21917ca0bac625421985ba0b845f940e79fde1bd40ca83690726091c07381c504322a2453b8ae715360d0c12a82df06be1e8407c93748433065441c87d701721a0410c8c35190e567451e4219832a50a40ca88f506be062c10c8835219a435247acf47170920e60ca88f5186a2f3c6438d511a9a0d0464487a3107123d60ca8f4d285258f4b1c40e7ac7a1bd40ca80e715122b9c54d825505be155c07c88f481cf0654a2a8c35190e567416e80f91bae3d7c0738332a8ab1bd40ca8f4d2c7250a65f290d50aae23e43f6939ca667003c00b80849e9b2e145c78f4785e203e412a855711e920e63438838947b0b747f847b38aae0d243d994aa90db082c1038707808a4cca381c01f002202ca351c0a5165d160638385810e050a467908ebb01963d1a11cc6a32a1d08be2d58174845b127c1e584c684430ce40f2421d84a2404a0eac631093d06560a9821d044207541c88353032a1ef42ae955e832b21b410e95f904420c140ea8d2307220a3c38a81951a4a28f4300822d1e9a588a116ca3d0c0202340208f1f20665abc215855d239906560ca8367044207541a987a504fe0ccc10e82ff016e45cc237823924aa08b4117849c847308841c881d5043a0a44b56835310da06541b387a50e2a1c3400990fb2d7e08e492cc14b2cc921b610e822105fe07541c8819506ce0d4ca14886d0f7a1574a9e486d843a0654110839106ce0bfca1495f9060a075469187151a4a28f4300886d1e9b51548194a3dad9e29a2436c19506ce57e41108391060a07541a987a521f60a3c38687150192585411c919d2d7e45344964221832a44a443681d5043a0654afc836706a61e9412e8333245243ec92c822504460884b1782cf2d02044ca398a3d0b2216142f984d32cb61e949f98549087e19e2794cf4d1e52032c76d5473a30a57ea92cc353104928f61a980132846239e14d8049053121b6afc819506ce07541a9821d10da0cb413088e70f7a1eec29f855d016e5abcb6980c9147a18bc92c86ab2a9619e2473c19506ce07541a9871111ce21b438a8261065a1e9487d821d2da21ed4a39809b2d5e1124064950b2a865652a39c1d50e225b4c0ea819506ce0d4c1c9886d04c21c4438a96d1065a1e9487d821d28e60324b26486d83aa0d4c10e886d219e1eeab69c8e71e4521b60ca836703aa0d4c1c987110f4a0ccc1108223245257e4b6887b510da531c21f849f0a9213dc07656d191ce07541a9821d22e65b0e05b96af1e455ade01080130161565621f84792b2a0e74b5f565f80764aeab26d64d2b2a004cb5f564d812a02c4aca80212d7d57e60ca81d506a60914ad0821d2abf02dca9ed6af1e3d4f3e1ec93529d6357e466a4a3fa1de5322473c8e72c9a2b9251eceb1047d254e11f92552ca907560ea8d2692a30b0c4a841d583aa054a4a8c227029d07560ca953d04ba075410e834b05fe09148e989512abe597ca7881952a7a0db412e8ae32d6e0bf405286f51c1e4f3a4a8c195043a2544a78819504ba0db49148a3f147a57a4a7680a505364f3c4768d7892a309741b6922912a6254453496a729da556414c829b0b7e23b44b88eef1d820894b5dc1b31d4154f6a9e8d26ac8b12cc1e580c90e411ab606494c7087e1ab48b09599893659542598738aa7b566410e81d504a20654ac6965f2a7a32b29d3c6f5274d56660ea83912b32321c57382e7177208740ca80c92a1556660ea8195048a0874acc96a729e257a2accc1d5072206541229598ac1b1feca0f5599832a08740648d232b320874a8582e729e229a2a85cec11e925ab40468f232d5e0334a8555e980fa2b8aa8cc5bf0b760a721c6c3cb2bd90756b0696c3071a08740ca836d1d6a0324a6381d52c2a546491e803f008219ec78f8fcb203a40d40ee845716914fbe06493eeaa8757a403e9644871b0e340a941d5ab1a44cc06494c70d3e075411c922122b21b5c2c2867ca7df1a7c11c4d4fa7de08e21c6d6c3070e0654b5d819522525b0c1c68305070e065410e8b551a9e550cb67c0a51e3d550ea1480432a85353e10e8b550dea353c315903aa3a704648e9569b8b8219daaa5d54b2d361e72b66c8610f954f9e0e993e6ad97058c0b0823691cf593447356c98b3e163438b55fb852e57ec0c256c78b8a19dab61d6c302a55b1639b87ccad870654b60c34b104953b612e87130e1653b2914c7ab24515afe35286ab0b41)) (q (ReplayFast.packedGroup 6 0x29c5d64989869a2b8c181898895c70bc45674989a93e2b3c03e80f9032a040473a8ef91e06029c67947b386d22b8c07c95e905e204dc351d51d01a5039eb0b80e722490bce3d988ec81cf039c0ca8acf0d4626240ca82f32d4e2cbe07c88f587223ad447a8f6c85e726245b48b2f069e2b3c5b58601032a0bccb6190510aba45cc3368623283a1ef2597cb6b055e2db24c4cacf032a05a44c4834f05ba3f2c1c88c891f9926265678169032a086405283911311039e0ca8acf01ce1a8e1288b2f0d462e3a073c0e716a923c60808f0481cf348c567819502d2039c1a782dd1f96497ca8542dda71a4f743dd40e7959e05a40ca80e706060e444788acf16da3a6c643816904aa0b741a08cb8aa172b3c0ca950aad9b0d3c69cc3651a715b1610a8fe885770aeca63418986e60622b5ac11d298d01de08d83d500ed5ace19b8380ad5f13342a456ab8e7a5a9626684fcad3f1cf43a393ccad0f133c078832f0a9146862f991a0ad03129406d422d845a126ab2dc2df04f1593629084c6ac7b00f421941e190561fcc13681e0ac730d54a4f563185da54e49ce562d86aa1c243de562586aa0cca342c5c50ce917f634285fd0d79580632e866f2a191aa61bb87a721f61aa488e55ff85be0aca354c65d0d514e4e31d820890870d7c9c9483d868220f442188490fda14cc9ce528fa9621bbc947510da21a4e72afdc34101f209de13b939ca1d30d2487455f9808603f2378c6f1099e09a2aecc66910da1eeaad6cd392d65566e13282ceab2b0d74b6655818826021a268c4d10de555fe2ce802504d155b600e800f0165557e16f827484f71bd413d554b8aca5b12aa1c33b2ad954f636f848d0dad543e176927f2739523e246814e9a970da418583929a730c0c1c94d099a963424acd80a70952201440590cb0ff6582c06b96a51a71515601d80b2a867161435740fb822203eaa14c35d05de0dfaa0dc6670f714f7e42b90cb27654f66955923ea7ab0e741d096b728354aae2ae92aaa6131b9c3ae52ab8cda1c3c3dc51c78aba45cc3de865b0cda4c22897c5e90b41403e29793c89fdb1574333949a9fcb1574333843f2d3d35369ea9573286520ee420883a990720340a04c37ac0220225f2c22b049908c611895ac855f523c9f44189908a21240e294c70192042411a8189055d03ee1b08737238e4e6207bc0f701f61f8a5dcc5c1225d28f60e2913284332b3c073c1950432039c61b8245147a30d45dc8b6d1d3635341a082f101f205a40a0880b0ff6209c416941f03861ae40f14a3d843230dc12280e719060bc40ca8be5147930de073819527b208640738c3705e2404a61bcc83104a0c8c89940e78432039c1b2834d1fd930c61038c27808a2f2e2df8186843f087c9554b8f82d2262678f91e51f9523c632393de8e9f06ec80742f3962a0bcc5b5421981ce0d94a2a82190e9e065461a80f905e22ee47608f79007a58523a7c0e7032a155c4789509230652c4644874f13122e3c5e5952701f23b04a8d8c36971f57a46a58d3701f24e742898fe4931332246188c33184e01f430085131d824144150904e91e32e3c0ca942911e201f407c89890212053ca5cc0c7186f3b044768f78931301f44c3c0f9272123c612581d9130e26246188c3700fa1a1c76090550c223fc4b0a818d005200ec01f803d00823c8c7e68f79208602742db88f102ed50a61789125832a30725c7c195170a0bc45c74bcb8dfa180482b8bf320a108660ca8219186a2ee417894288433515407391250432320c1b28393066a0c849f488051016432c416945317965424aff4bcb96d60bcc8094219960208643238bcaa8f716fc1045455832a515412394b9186a2f3c5b68e9b068220bea29882f0fda51eaa5cd455048e039c1b295a30692039c0ca94b927d2202c416950f28a60bc451e550f832a2c04a85c2f117cb05a40528be4a9730d243d08195170a2c5461b94f5038e01f41b18805101657648658849105a02ec12994e52d02053c6088c270232502c2b291c10d0258b2a2ac195224a51549eccc3505e24f62a47c80f11f643c2a2ad12501ce0d941c9832101ce404c0ca8c8905e227cc1a48195170a2c5405294f5038e01f440595d90ff620b405d941f03ca5394250863b1822053c260872127db04649f6545382d25aaa892c0e706ca4492644c2f105fa30ca073c1531912039c1a6838f14d2029454d819515120b7c07c8f1511e63d82a14cea301f223d47b053e98aae4e72644c15301ce0e3c6449012a7c70d641bf48fd8692155c40390cd11f94f6661a8b6d1d3605a478a91e51f8d4c8631d86bea1d359ec88093e29e9b0734b5948fda95623f43d840e7959e039c0a94b23839a0dccb5940e781ce06541b3839304822c8c61a8c8716da3a6c16e816917c932e607c827702812f9679191e51f992c8e0738367072609044128b2317ca320c12a8195147a05a465c4a3dad4e28f265cc343197253d2641c1951e992f968748b23832a2f946418b232afe191c0b4948ea1d3065416e8f4d962a53c46184219832a08645c24f47809a4c82073c0e71772589265cc0f904ef2024420827484332c040b4958081cf039c63841a3aa3623b2073c0e7032a322410c82770dfa2e3c0c58ff12b7e4fe40d185eb0f2a549a5c7d693147b03e47608f7911eb23b401e87b3802e03f213bc195170a) (q (ReplayFast.packedGroup 6 0x5c4e1a795a0ae231584285856c80db01b489e52afac864abab71c363296959f6123967caaa315540a1548b86e6554215bc055056d50be19d96e298970d5462553e7806a522a268c341285d030e06193e684cf099c268481d80c22072895c54f22555c3e28b8c96a4ff0cec93f53b78ac64edc2b6570d89e25bfab85c51715655c2676383f11dc95b8e1a296e2a54f0584953527fa4fe051a7f1cea9035a3f8ab83d10111355c1640394ab01360d44105832d27555c0eb3d8b7aae03151c24d56ff80e60f5ab7ec5f70b412d0e28b8b42a033146428b8ceca02b06ec0d68ffa9d4f3a9c80c83ed07f2405280fceb707be3ae280cd01907c2407aa91d52325415bee9509207269d5be6389817b0b9959be2d081d12cdd3a9e7568ea507be3a9ab7bc58507ad5bd61a987c0a96752cc2b753b7a76e2282957d137255e4fe2b79c327063e0a62b78d3bd034a0dbc08c814eaddf493424f56ed8ac60d748be56eb8ae245e41c156e988660e741d785a0adcf0d748b252ff80da4bfab72c547092d5b8e1a48b32adc301fc09e56df87f2418ab6ed36503ee11eab61d6592d855b6e1d1859d0b261d7427e56d995e6145455f56d7808e0ef2b6ac33b028d5b4e2a68ba8ad8737ac6b18df12d8637a2b68c33d10515b3e2e2867cad87015490552ffa7e24bfc9a356a78bd254caaa2d5450a09547e255951ea287450c1db916b0b8e0a72b49c4a70956595e28c8cccac3716ec2df8298a2f7158c1ae917aac2f0d74a7e560d8a1a347a4d3c351134d57a62a689eaa9a30d14a6854b58ac652d2aedcacb158e508454a55d78aba11daa93c3450692549a1ddc3bb00221682a1ec5852879298e0538a62aa570d44a9555a7a10242541f68edaab0b170c1db5513864e0c7c14f52e1807e4a5a143c2872a253f0e3d3825d25c13a46ad395851f8606bc0dd8e909f873a540da8fc2ab83146428b8abaab7f174430555ad87ae1644269557f8b7e16ec8e18209040e010caeb557b8a32145c66c554d8ace054aaa5d0fb2a9a0cca86cd0d9070554ce29f8496a9fb0cf4a7e95d4aa4f145c5a0552186b22e425cdc4ab094e2e6aa8fc4a715614ea61af93a8aa37153c2a68cf8aa2f150c24f550b8102598aa5cc8870ae1527e286946f8a3234729f5c5190ef54f6628b807f0956100a9c9c0152a414e36a6a90ef2d2121861ae886127654a3e2ce858b0e39473e055864928de5352892d4a9224a196c8b85125a38e4f6418f87d29a9b02ac3248d4c9eb70e447ad4ad995b2053a882d31927ba479423d503982d23f2a7bbd19d0bca473a7b4c349100e4334a55957b01364e4a7b2c55527393d7e2dc91049ea70dac3e94f3f8b921c6277ccd270dfa3072684c43f096611da644cf511ea61de47a44b698b921c7a56cc0eb06651f5e0658f2c8ec7149c818437586ee542411e812085930fb492b42bb858e0c22075c2c901d508d6ae08f4883eb00ec8df40e782a60dd407382bb03ea0dac1a680b929620e4c5678195046a34246a59183058e149c945948f018e12543b1843700fa3ac47554763811a1d8c0424375846a07d415d836b01ce0d341c981952962352c163928b018e0dd498787d711eb16fcaed47d783ea2b3c3eb952727d657a23ebc1f51d690dd615d94b106d6039c1a681f5046a2b3c0ca8d4b07260b14b1182bb06d6039c1a681f5046a06541c9807911ea449211ac1f505760dac073834d07262b3c0ca8303047a08d415d94b106d60d343d391290fae0dd40a780eb066607bc9488f3f1df23ad21bac0c7261e581211ac1f501ce0d3415d836b072652c43c387890f4e43ec11e8303159e065456c81cd040e08141ba8333046a55fc65c928f001e19c48df4ad9857602e41b587d7229a546c999808d2c360214945876380823d820fac153072207d210cd0e72a3e15220facb6901ce0aec56c81f503f2054c0ca836b04321eec2e487630fa52b665b482bb296202e456c815305762b3c0ca82191a1204046448f5f01f230727afcf5f1eea06bc7ad4f61892a12342174ad9a4e62b625b4cb6902a53d362449174989719bc38787ba96d30e4415d9509159e039c12095a5032a0864b1c8c4b0202449407c8b691cea3d7c77cd65703165a4a74dc27104de3daa684c36b069e576c2dd85b90f7503ae0758cb98dde09a2597c8612731240e481877a95c7583440542bb9a520aec8924989836a3fa215dc2bb02a51ece053910729310aee0738cb90f6658e43d2834d032a262457181cd06ce09041c9833305760c2a571cacf032a0da4684830b15c618041c89033165e5a4c3438e9b206d34261b48195159e322468490510c02549c5e68ae32a6656fa684cd092d261a1c82a8e9ba5e646742dd87ba9a133b040468ef91e4610ac82680cd1e9203e4a5c4ae3979a0d04684498993122b8a683c3672b5923d61c8836911ea3ad4b0a803f1f9609cc81c4cb984322b3c0ca807d165d1ece0738cb92c72341c1a094991012200c40587fb014e1eca65cd5e9032a03e447a8218975b06bc76e4b8f86c2552a571c34d293e5b345678195020203e46258f61070e3d345718e732cae5a4c343818b1ed24ef47ae4ae3811a545c7ae8bad09523d9421596151ece00fc0d78f5893130d34120949f159e065408080f915c626241c88b691cea595cb49868703163ddc9de8f5e96d3545c77c8f5f1e06) (ReplayFast.packedGroup 6 0x191cb9b403185c205ac74285bd0b7e18742d187870efe179c10e864705b641fc7e78fd1035640747fa92112cbe184489b96271e963c9483e8fa90e96015c01892b302ee418440884db0bb6465c1e442db82d63a1410e86470c8a0b840c885bd0b7e18742d187870efe179c3c283ef07ba5c9416d874b2c4e3fe48038fc50e72525424584891e1a3cf47cb805d1fb600cc15282150bba0eb487b819a85b70f742d192b31d365c8c848421d832216f42dc85bf0f0e179c83d8fd907ba019c0d3908f0e964aca0b5c1910f0e5ccc0b580811d8105aeb99816b043a064440c85bf0f0e1e14b8f82e70a2232dc3a58c4e82d705ac0c885bd0b7e168c3c3877f0f0a1d9cb9982da85d700e40bb42dba0065c7c1fb8e971d823bd401c82eb0b02205c0bb416b903218642df81d905b609440c88e850b7a16e42df861d0b461e1c3bf87850ece05ac816901b20223f241ee81ab1d5e40847f39735256505ae0b581690c9207743e384a30e8a40741f790308e8b40a43a290168f8f40340db8ea51d661d161d687e10b01128e3a283ad094621ac81788db0b011d168048f17035600ec95d8fe089470f741d6886b11b6160481194951e390b6e1288fca843b064474288190b7218642df8787295e312c95582db043a1d1460684a30c9242849a190348e8b0bac9ba421d96220bac10e42db965a2fbc64f8169239d064640c861d192e1874559877f0f0e18742df85b90b7a064416d82eb05c318743c3808d2bc10b6e2d1876717fe52bc3e38abd05c21d1416d47c7a0ae410c7e680390b021f8493c4745a95e1c8c3a5874504ba338467795870aca0bdc1ae90eb27f90b6e62e94af17b9064674288190b7a16e42df861d0b461e1c3bf878511ca325c4ea819115024b141708bdc832327543bf87870c3a16fc2dc85bd10323a1464b833d0b461c8c16d82eb0322410c82b90531f9a0d741ca86f90c8a18f40ab93cb26a6215c43290cb0fb61a0c3e342db95260b6c82190531f9a1914323947e8323275474285e70efe1e1c30e85bf0b7216f440c8c970b460bac809904320ae414c7e683950df2191431e815726a621948cb87db154a3fc40c889d909aa3152552d53b24aa4fe47a490470452490c82a49d9835a178c76092b3208d275630e874519ba1c8c3bf87870b4618742df85b90b7a3a143c2881911ca325c3a58745154a0cf41ae8c01156a27544ec82eb2796410c82b90531f9a215c37c86450c7a432c9a987c710ca1a0c3ed4c018c3a206464b872323e52a9660591f3180123962d193fb11ca3114552826b05ce4b12472caa50e96097464c958705322ca447286472156423c7ec84db226e3ee29fdc26b0b464b1417182f70e462a4c3a58745156a47cc55f52c5a086414c7e686450c8e00e4a1b4c5598aa1d2c3a28ce298ab31543a18c5ea3e70d742b293fb2da13a16742861910322b4417b8caea16f019c4714e859d0a187430c8cd69d0b3a143bf87870b7e0a7430e85bd0f0a413c821972f007a0f741fb904723e63b0281cc8072cf13a1630c8c1f0c3a18647428cd69fa3410c1388fce9d3716f42df8fd51f9e3f441fb92b31d2d3a1630c8ad10c32206465787850f0e18642de88190c3a16fc74282eb209e0f741fb8e9b0efe1e1c82b4e9b9d823f34823827300d2238c7bc4e85995e0bac82148e5863e0c8439c917f059920663c2877f0f0e18742df85b9216e239481c80812e5618743bf87870b7e16e485b88e5011a40e40408e971d824b143c294bb0c3a179c3bf87870b7e16e42de90b711ca023481c80812e3a06ac742874b2c8244dca9d95eb24aa069c27f8015002e002ca8b80b301fe08a472e951910323abc74d81dd16353a160d580812c8244dc8bf8e85025a3a0a742c3dd025a3a12b79c1ab1d394b1630c80e70f0a1dfc3c3861d0b7e16e485b88e52072020404685171dcd40e6b8e92c510325bcc5a0903918114b161c7971d00fa023476082f105ce30249628c5c91cb239485b85bd0c3218743c387852e665cea801d0031da15cf6b9e8e9703563b02b9ed6411da245fc1ee8ed8ae77335c040972f1dcd5ce625584a719955cce30e808cade70d2cb7983929f9306dc7e45007807244440bb81ab04e2401a7fccfd11ff206ac82354b38ac652cab91c03904e25cda801cfcf036e410a472d723216e16f42df861d0b461e1c801808d2e66191c322807d1da23a5c7608039074e0bc447257259fa641b4b9280392e6f23941d657259fa6428c138904ca00742dc2dc85bf0c3a1e1cb924fd9a0a63f640d59002ae4b5c947ec81b720a55cd63a59254ae4742dc2df861d0f0e1e14046971fa09e3f540db8ee6a16f16f42dc86190b7e18743c3877f0f0a5c7c85b94bb2e4520661a68818ae670234b97d72f2e6304d41fb9042ae5f3b4476083dd2e5b04b476c87391d1d5c8e3c2877f0f0e18742df86190b7216f4b8f90b70b465c8cb8580e6ae471124b919072ae570234773572987c25c9e094908b0e723ecab91cfd5215e413c01c9351222344441d650b7ae462ae4558864520f6414c7ec937b216d5c8e560972315a2191483d5723ae460fdcb92864515a15c960468ef0ae47023403f8ee6ae43205c2c0571f8efe16e4b8e8ad49fa33f441ee8fceae3b0d3c3dd571b8a3215c207dc25501f55c6619e864727865a42b8bc7112de95c5635d87eb114d))))) (q (q (q (ReplayFast.packedGroup 6 0x46d66bc842b25c20f042df90092ca5466e3b584d91a3940262f2937685c340a42a385411e920b6c23f419b85c2066c1ec9008a053151c2a08479040611da7a5c6cd0c4910462a3854128ea104423e419b83360f647e74f3d8ece1ea43d38e131c7a40a470e4e3d8ece1dc43b48dfd202e386a465c62d0d66194a40dce171e9237a2347c2a7153d066e0af87a90f560e7c0cd85a10bde173c2a085472342444440d83f107ea0fe42d4839507b247d46b68d6b1ac235dc6b9848b1ab6085402c8d6302b23d2c7a48d710c5a1a3c46388cb1162208c37181971aea06cc79f8d648337206c1f883f507f20f6407b91f51ad503de2e485c50b520e54195832f091603dc028807300ea01a46af8d611ada35c46ba8d5b0bae12246b9862d042a05fc6bb907d059a3c720bfc1590dc60ab42c18823033503de2c2848b0b9217142d48395074a151c2a083d7091238f401f8049008a05fc6b68d711aea356c6b98d5d1ab211fcb8684ef0ba218b422b80911abe35dc60689e500ae1b8c07b85829c7b022c6bc481b9b36206c6b783d923e9366e0af85bf2005206e1fb83f3074a0f647148e2f1036338479e8dc720fa390492a8ddf055a0cc41958489091638f411f8d9b042a020c5364f3da0fa0cac19782d7298e4cea670c4f126bd206e03c83d906620cac1978e031e7a3384039881b09e2390493785f727da122c71e8ddf047e366c0d882a7042a29b278ec7a90f4e17cc78e512f8916367a79ecf3d1c0544ae01692eea2231eac3d4839f2df943de26c919aa1d713cc87540038c7e000c45842b7856e015409781291b5e368c89f8db90ee2482a875c7a90f4e17d41658764a1231ea43d385f50eb541fe0249366a0fb1ea43d38789205140be3d487a72cd940b61ef92bea02f1ea43d29016a05317cc277875aa047386c3b98e12a04316a41fc922c9c4b388c3b48e249e7f1ea43d2828f0f1e3cfa80dc7a90f4a2da61478b68a02f0a3c79f4ce187b21ce467050118f521e9c3ad875d09aa0a8c803500d8e563952804d3651d66389a803c4730945400e3d587a9073e44ba7fcc04503ee472a7fac3ed00aa48227a4c6d11e913f9e3d585470a823874708839f23413f863c087169fb704bc6d94fd188ae0ea27e7d3651c3d3f260948dc89e931eac3d28f489e971eac3d286b10d6635c47a4c1f92d8d3cf60948dc69e3b13bc3b24f178b4a1acc3044eb39c3e0f846bc4eaf9b8204ac7004ea59c1e1dc472a4e9b8ee21dbc7004e858bde37d2670ce211c2a0f846b74cb78b52169c70d4c99869e1ef262ac067266115d62ba9360988b0c144124c018b520f7c8ed4bdd8bae1832552c28d23c90c561c0831504352766343916493ab0d1c323912a91cb0d3447e41918c5206442f3862490d70d4c2ad93d290330b949f14177806a16d40bb47c788524942383c28f0e0d16062c088191db11b863c282810dc21f1c0258041102f205c77381331cfd205e09a812f1f191f86b2081b103563a5a3e3c3d90f0a1f8404687c6843b0874843906107de422a3f0c2e102d6179c1ec86250da60a043c28581102e206439c901d07ee1f8240cd06107ee422a40bc16b0bce18943698eb48f8f1f1c7688ee707de3b8a3e3c7c707fa0fdc83647c7a0e60fcc84c46e18f0a05ac14082e10dc20f643e397271dcd1f860948fb28f8f0f640b5878505020b8437081352e5a0a023a2c12d1d1d1b861ec83bd0b03160477383e120e516061ee83eb1da1087610e907307b6426210ec3c107c60872170c3d901190a06140878702d60b84760804128810b863c28787209e0b8414087870bce052c7a49013269a033c826441183ee4c62140c7870502404a1e4c1311ef10a063c38785209e1604760828105c304ac7d142db83ee4caa140c787079241348218785209e1dfc82b85811d82534c432919705b605ac2f3876705c210c430f839f226e3fc41409055092a033c7a4428180a6410c827905729a621ac46d8865115e16cc34085dd0e8a3f340af841104d61c1437085a102623de4a3b804905260a04aa7818506525622208d04d20864e0461381f91e4611ec82984530d6a33d2170c73905c2411a1e4c16b0bce1b4c312878720861e14827877f20ae160476094d310ca465c16d8411208e0f242518ff1025644dc7d143c99d82534c432919707911d160d69325032e0764974458185b61dfc3c38785209e410c82b816b0bce404c2c0904d08564c6a2c0c5b30b021354959904709b63e8c89b8ff10e8a21cc88d83a7240a535c22880391ef2414ca3b8fcc8e8b4acca0645818b6616048238745074e21948cb84a31fe244dc0338fa311da049c7bc474588921144229905325d63c8a2c0c4190119128e2f191b48793136c7d182e1a26e46dc7f842db8f0e410c3c2904f02d6179c1ec83ef209a4c6c809421da0da0f74843416bae6600c62de8785006241cc3c280311dce1e143c3861d032200c4b94904e806300c40c88e850b7a16e42df85a30f0e1dfc3b3816b2e62087477a8e971d8200e4138972126a108763c385bd03225cc4768416b82d63bc41fb907a82d75cc432386451d2e3b44a408039222100c60c885bd0b7e18743c385e70f0a0b8401890032e3e0fdc1ee973d1d2e1d2c0d596411db201d40d340318f0a1dfc2dc85bd02d600c483982e11d0a16fc2d18fd5215e42ac01c82710c8a) (ReplayFast.packedGroup 6 0x1c0445485d51b1a1d6c3ae84d509e60b144758dd91b4a36f495f805f257136362fa8de51c72066c0c887890e0222a4475ce391e7e01840cd927111b321cc88d8cde915338546d892bf10ca465c45485f5236e377a454c7a90f4e1d6c3ae84d5058a128c6ef47018f1206440cd87a90f4e1f1c14693830b4616142e2830b0eb60b1426a931d0e0238546b78e3b1bbe00b425188731be2446c0fb83a908ae363a380cd791bca06d480842f3a336182a002c03f051a0bca001c1910782001435888eb00061c04717922708691c0600188eb000a1ac42ef819103363cfc2148e1f0e0235bc6ba85a90ed2181c45e88bb2236465c81688a91aba41fc6af4701800a387c0c88e4300aa177c0cd85a924122362001c8eb000a1ac42ef8191033638e479f80031c2a38f465b86071176465c4548dc319d21c046b348d98d62066c6cf86068e03514426a935e800748c42d486b11b1a33a479f85df072e066c00187c71d3635d46ae876925ea4afa001c5a9033616142e29159000635d47238de3245a442ca3040038b521b8c3b48607117a446c46c902124f20e9c38080031ae148c60c88d8d19d2066c6b78e9b80fa2aca6c6c7230a8a0f04282935e98ab38c498b8d8c91d7001435885df03220f040cd8e1f246238bc7008e9b0b5223ac3038ddd1176465c4548dc525564adc0de8c551ad94ade7178e9b0e461e6c55d52aba65210d2918c2e11c3e001495585a90d62177c0cd8e0f0ee223ac0de86071176465c45492311af14aae35885df033649f445d919711524aac6e08ce9269e3592955c19b0bbe1ac493e88bb232e22a42d488eb24624d3c6bc523199d21ddc6de48eb80c223aa913c03f1c2616a42ef819b011e38d43b48607117a22ec88d9197205a22a46d793671b8946d60fb847ea35f1eac3d382292d153f6e6b88f491ac533a601f84292321001600281911c8638e47278e1f1b3e37ec6748e4903361eac3d38fdb0b0a1abc10882291bca47140da931d1af13f6e2d4819b1fb64c5c6ca84572896219488d9197117a22a48ed8dcf235e46d4b158de4a36b06d4b1451af8f561ea4009803f235e466e6bc81b51bc93f6e0148033030a3abe0fb8d949b3f1c8c4858f3f1d4933a67a48dfa800b0b8400286b3056f367c6fd4005832200142c282e11c72066c15b8fdb1e7e3abc6748aeb085225c27edc5df0322066c4858cb719d22bac3038429117a3f6c4b842b7832200142c282e10bbe1c8c0cd8767056e32dc3ca8607117a3f6e88d87c719bf394c70f902d1b751f1e0249354856f1d9c1e08191000a16141708e390e461a042fc85df03361eac3d282951e7e387c6dd8e0f0b5200dc30388bd1176446c8cb83a9115211246e7867500e2392422b8d950f8e25c415b8d78990b38140de8d708eef00fc21492ba85c30644721400583221eac3d4815f0eee00142d091b9190a390c79f85df072e066c3d38eaf19be16941704eaf8e463a9266fcf3f052a06441e08cdf2d86466c7a48fdb1c09337e0098cde990b057c3d487ab0b42004c0c391b90bbe06441e0839703361e9c4858e43196e0b847578c8519be466e6b88f492d8532163d3819b072e177c0c8890b196e0b84135828d0322242c0cd8c849d5f1e9c0cd83970bbe06444858cb705c209ac757828d190b39247a48da71bd232146fb42e18d660b84526852113b53abe1e08191121601e4b618d9f9e92392266fc429011500160c885c5000a39243598e42800b06442e4890b0b8a168c2ef819b000a38ec30388bb232e22a49218dc902963672002c1910eee1724485819b000a34ac2908cd69217390c346c7691ca500162e485a30eee06440cd8e430c5a177c1cb87a70c0e22ec8cb88c51152490c00287db0dc6372c6cf806b12161cc4675868d15de10a41088d75034a29260da8de29217337ca2884291ae900162ef86071176465c00292708eef177c391819107820e5c0cd85451c5e384c27e85a90eee17142e48e311c6a1acc31686e30ed2181c45e88bb1162465c0ac8a49115237743cc91591b891dde2d4819b0f561ea43d3815f0b420b847188f491bdd0b86359862d1216294c516872b0e624ada0c8c191084e16fc17087771d5e45742a283c10e4613f46f7919b1bed3abe1e085450e4613f42df87ab0f52057c30b85a11bde1364505477785c2064421391b50b7e1eac3d4815f0eee185c2d080791bf21e1c75791372ca2249a757ceaf126304d46f747778322109c2df915d05c21eac3d487a702be37e42f3875d0eb61684a1882c71bde37dc50e877720250b860c884270b7e3d2436982e10c46179c8ae89310a8a0f0427e8e471c62466c85c49318322109c2df915d236a3d24369919d0c46179c49885cf2d060e5c31692271c36384c6ec8e1d0b5a05648d586e32775489e71c85bf0da6188c2e791f51ca548160d89230a3eb51a4a69515d8f521e9438b4931833638647198e451c9a00b42d791ab10e6446c90294d71c960a546da42e185c21b4c7a48191236a16fc3d587a902be185c2d0915d00fa24c26c6c4571b19473e70f92271ca545763d28a231c9219144f54191a36a066c3d287a7032237ec7a486d305c2457403e8abf157a2ae455886870c8a47146f04df5957e2ae43438a6e832316fc8048df50b7e40248da83c10336151436982e10322131c726857b09fa38cc26c807d1569)) (q (ReplayFast.packedGroup 6 0x227c52480491ff235fc0da87771ab101266cb8d7b036a01246ad4a498782151ca33489f8782151c6c7804503ee472c24c42f38d6221c470f80030782066c2a3889f05c20bcc71d8ddf12e316bc475c867000d0bce2a383c1000621c41708e1f019a487488d88bd1c3e16a42ea819b1b421ddc179489f800640a43cc8dfa911b1ddc6b146858f561e9434248718782000cb72481b80061f1e1e0854709311e663d587a50b8a07e433e4777807e22d223fc05b24e10b868cf8498800b387c0019029072e066c3d587a90f4a1e9c0af8005006e0b842d7847f0b7e17d42288ab11592248448f8acb0752168443285cf0c2e17942f38615158e2b1435a863d1c9a1c943ed45f5800638b223fc2e1000a000c814819b0f4a11fc2ea8ad51582191494e447f9c52114456042e1800638b40019029033611fc2fa8ab3124e1ddc1708e3a8eef1eac3d487a502be080c2e28d8f0b42185433a45f588a62b0223fc005000640a42ea819b158212a494e400580060014716404983ee479a003c0331fa100166dd800708a2114c024800485c316fc23f8d90809301242df82e1040611fe98b8df285c336449f28d82800b114c2288295000a0b84046847f1b0a364c6c78d590eea0154a6c8c0088ff080c7028d710252486c6e442e18092000c1e08433266603fa0c8d2531b21001600183c1033600145594007800640a45604005800a10ca001c19b000611fc17085d5000e0a5438087670322461c94688bb232e49ac6d185f51b7244dc8db8da48beb175487b4191800e000c14a8dab0322049c6e14191800e000c14a8dab265204c46b3400785c2175423f80030a0e06441e0819b196e001c811860d1176465c9358dc30a0e066c9558ab2800f000c28382e10baa11fc0c883c10336001c5598435007e00142fa88b30ee622ec946919724d64b7c6d145f58baa36dc1d58865232e1dda003c2e10006141c23f81910782066c55984352652175428383c10a8a13fc56684db1b821de4003920a88ff064472185f50006141c1e087a90f4e151423f87670ee61dbc3808d751ca206d48708de28e0317248ae447f8baa17d4001819b08fe359c0da8dd91bd223ac7a48e191c2e4a8445d9197235649ac70e91371b8511fe38085d50322000c28383c10bea10d43d487a508fe2da40c880030bea141c1e084350baa1c0423f87990c7617147a487c71fb604c46d347999bf6000c2ea85f50f32391c8fa8d708f33000c28381910bea0f0421a85d50f32206c5248d749037066c2a385410f4a336c40d86470c8a2ce48da8cc49037525c6bc4799800623ac6bc85d503361e64b7d8e4a8f331754a4b86b10d6646bc727447facb235947a481b5190a375c23f8e09292e1ac435991af1c0d11fe0cd85470a82172498b847f0f323612380c1910006141c1e085f5086a066c2a3854105b206f40d987792cb2359c6b08fdb1e921c042e4931708fe35643ccc45719891c0616c8507078210d40968cd91abe44dc3cc45f5800606440cd803f0bea172414a915d011e06143b38701103616a44388da9036636946d38f490c2207dc6d98db51afa4a8401993629037066c0c88003007e17d42e4915d011e1c042ea87671bfa206c0d98dd91bd2184470c92a11176465c9358dc3226e43dc70e48718bea023c707813300051c0670192df025a371a2fac003032217d438088712652371a438c12d1c051c060028db12652049c6e345f5800600fc0cd85d5196e17d470d87010eef49ac96f8dca8e03066c4398875223622fca6b8db7000a38240d987791bc637dc7a486111c8e4a8472545f58bea1c043bb887103361754001926b10e6446c0028cde90e3000c0cd85d524d621d445f85450782141c08484ff0ee61ea419587a7065e0b343b285ed10e206cc7038de725423d247024871825a375a3bbc5f5007e1ddc96f8dbd036637023bbc03f0006066c43893291b7a01840028da3111a0eaa380c777000606443804871a5be370a380c773261e0f04283854509fa01946e684d90e011dde1e080030a0e151427e87730322136c380c7931a3917d6033930e8007066c0018701113e0b843bb8e131c0238dc3ba8871037a06cc6b68ddd1bde17d47a48611041e38c471995231b3121c670087751c6e169c2ea92cd117a22ec88d88af232e40b471e8daf1ada21c46ee9137266a3712438c06110e206642518dc505461354a48477785c2227c380819b0eee10a44b88d791c1e175496688bb232e38f470f49718eee10a4380819112e11dde17087010322383c67481b312e21ddc6f24ce985c2227c3808e0f0eea387c2bd85a70baa1bd4001819b0f4a1e9c197860d157a2afc55b88bd1176153cb7194b52236465c537836119be38f454980491af2474c04348eb8d9646ba44fc00303221ea43d2889f1c5e38fc72085c91fc1227e44f85a91c3d227e38088eb117622bc8cb8e391c16382470d8d9f1c7a35d46748dcb113e363271ec5d5269d382e00185c90f521e9438b87811ca931562a385410a8a3d2462a48eb9c7217540cd87a90f4a394c2e488eb0c1a1d9c38b48eb8b921c0400187a90f4a23ac7f08e0a91d706f40d988eb052a1ddc6bb8d5d227e04946af4d9f837a06cc6ba8d8d8eee378a380ce391e7e394c00187011ca923ae98e8d6091531ea43d385f5058a1d72380ce390f1206440cd87a90f4e) (q (ReplayFast.packedGroup 6 0x27aa438d431073e0474b6d48678a321434518481b89fa206c28c8a1c90371d0c51447db8692201c86695f329551f1e2508799873a0e7c21887778036004c042470788a61144a524701a202517a346c69b092d1a1637a80f324d919463d390e68c0f0e841ce942708f218ec04d94a48beb0e742d2ce1f21cd15fe1cf839d07fa0fac82d448183564dea15fc42b0da618a215cc2bf057111fe2c2858f0cf1104645c9240881f16ac30543ab868e191c2a787b0874f090447242f387b6219cb4c42b78c5e50cc33a4295807249e2026c55b193100169918003800a013400188c9082237b20cdc74709f9064626d8dce809b000c02685cb11b903de1a490ed28bd00162508003000a37ea003c4a71a19001620888c88007001c25080f703224cec03a83a701ee366c6f8815f01ee064488885c90b4649540028d9b000601e400384a12052066c35c8de908a244ac88d88bd1bee0a54b2c82c51bf2174c3b48606852b2ac42bf948d08721dd46fc907d1bcd064607b8d9b1c86387c0cd8003000a001c35c912b223622f4a308de4800b064400380051c2e114c6c88003094240a40678d9d1ff237ca0c8c005000e128481482030f3206442298d828323001c250902905e5001600384a12052103c07b8d9b000e128481482b7000600b403c80f71b36001c2508191087240a40cd87a70b52463c432911b115e22f40028acb052a1a1423f86b12b7d0a562d4800501ee000c0cd82951bc2175c0298bdd24ea0a8c3968f1d21710a562d4800501ee000c0cd815f22221724723948d217241f48758fc91c09001607b8003000e1284814819b000a06f40da87991c0a378480d907d00ea470472390b91c8a174c3b486b70c0d064607b8d9b0006001c25090290336151c55880050f3238ec0da8de1267601d48e082270935001607b8d9b0006057c6f88df3036a17148888dd48007000c0028d9b032100160018005032335a401f8085000e12842a39482800b001c2509029052a0eac0028d710f32358a002c069000a11fc0c8800508fe39140038495019a367223fc39f000e128481487ab0f52057c2e287991d0a1682002c007094240a4002840f9c2e0bce3cc8de8800b066c2e880070d6e16a417980050c0e22f488d921d00d21284814819104061e646c14005873e001c25090290f52057c3b38701081e1dcc3b78e471ca21a1400285f32799103e1cf87ab0a8e15040af8e311c6a17143b491a11c6d0bce034803f05e50eae14a8007094240a415bce3b0f3237c214ac295056d0e9e8e082272e010bce20b808a856f0adc31d839f000e1284814819b0f561ea40af8d6f1ae6359c2d286b90bde11442d085c91aea0bcc1d592d7117a446c1d343ab9ade175c2e98d611aee01d48e0922f2cb21b7c56242f38ed21dcc3ba8d771ada41f46b242b7800e066c31686b5052a35bc6b385a50ba211446b182b71ab24aa490e886510d2446c46188bd0ca24b5c0668d5b05e63584113933a85e7359c1ca815903661f6c6b286f7203635d215bc0070d0212848148ff92e010a5601f92f0800f03dc0038d9b1c85001e00380f78006389a003c0071c5a01262448e4e800f38b415b85a50bf6066c31685d101ee11fc02480071bd2358c6f39659072a12040948dbf12621e9c20784f1157e246439c8ab511621cc46fc40079c5a012423f80f70ba20adc35985a503361e946bc8481223617d414a840f05e606f455e8fcf005a001ca25864f1d5e298214ac2b70b4a000c0cd815f052a06f430588bb115e0eac70d85c922223f9c9028dd88757066c016944b026a38d42e48c54852b37f47008e0907560a546d445f59c5a0adc23f804901ee35e4240819b0be90bce15b85a5033637f4016800728960bcc6c244818ba21acc31685a5033622f4463860b28c206f43468dd6809311fc07b85d1056e1acc31685a50336012445e88bb223622bc4628dfb20361a342408d671aea001c95f8d590e0e3572346d24b2675120680d911b056e16940cd868d090237646f18007257e35fc6d2870783ee2a92346d01b033644bc2fad11b0dea473a024c2b70b4a066c3038767202e0e7c15b819b0f56151c2a0815f0bea1a343b98e55234241f44548ddd28c2012479e468d9aea3944a3088a91bc517d63b390170d1911fe07b85d1056e1acc2d28003033638446f58d6908fe17d488d88bd28c2181c6ed87671152405c71245f58336001c6c481f70e0e4794711828d257e36b223fc02d0ba21acc2d2819b1bfe06f493e88bd2236001ca258d8905e711240fb80b681ef000c713803f00d25602024cd6d081e03da002c7ab0f4a5b3a001c5f500060f043d585470f4e21c400285e500921abc170c0c9093101263648dfa800b387c024845108a6001471d82031b1d001617988711c3e01242288453000a000c81483c10336151c3cc82e11c7636446f081f7262e3fe40d991e50b923674702828d11b211fa024c8711c3e000c81480490eee37c43428e3b0b5e066c8d78ddf0f8e3fe44758d8e8eef012400190290782066c3bb8ccb086600fc45a881a8eef21c402482f3235e000c8148685000a0f042a386b91bc206d46b8877709310bce001889f10e10126438800320520bcc02482030f32363c524888d1af5227e1e08547093222368cf8dd5000a06d4446404985e621c4002800320520f042a386df05c2) (ReplayFast.packedGroup 6 0x5492446c7770af61ddc493888d07b2131c4968a110942141c34085711142432c4d185630f960d5c1b0948f0a4a04744d8c08113612236493888d098e1f1c496c55d21cd22363bb8681096612842838a110ae2228c40388a1219628a42b187cb06222232493c68114221e9449387c7096635323bbca0b0eee1604040892d09662782496ca0b0aba24b2505c777094215fc50886812bd2282c6cc856f1142228c8658807111a0c443e58a289b3315fc50885631451353604095e90942268c5008a5d8ac645942b783112a02228a505ca5d141627aa52ec57f142224d450e4a0b8afe284428c8a0a946b0d146a64a0b8026008405989f9814e3cba4edc0a71e35268e0408a5c90cf000c19883250482081a3bbc39f07460e8424c814b09fe268c2bf8a11073a219c3bb843113b642622cec0810b39268e2bf8a110b32164c49a86af05c30e7c1d082e08e0309043804991895e27e249ad4ad004a006c1bb86512a9a54248ba823d06ea24d42ae948f0042004c0598a17095e282c4c881111345264678380a713d524d6a5683770ca2152caa6950922ea08f4012801b06ea053c0098081136228d42ce8085126a15842868d7b13220c14246966a9b2f229c3fd80d89aeb0d2c6ba4d939d22361448e49f9894e27e24bac08112e9276e25784ab13b5363e25797389b0b0e7c1ce8d85280e0f7c6c6c3ed1d8936263c294b09b0b0e7c1ce905b0116420a6b0c3d91ac1360e9478d709aff58e49ea4a5786f255324eec08114ad25ee4ee897b0a3235ea6bec377047935ee2b58d77a22a13426bac305072535ce173816904aa57ea6b8c3550cd21eea6b6c3552745359630f944c9ac314b42c04d5f87223a4a6aec723268d356e33493f2907720ec13a4d59a76a1df264cc35d193133a63c5878f1d79337e17f9306988b0d2c6224ccb8e220d4c14d4cb7a03e0fb41fc903c99330cdc9ef9428990b43bc0a24c55a0da115c7964c4584ba0bfc14d4c01867a536a5b4c25d05fe2a961b282cc949301f47314a318c3e1b7a516d1150ae1288e1b193b693e30204511494386ba52d2493c3d9073e389c1ce801b0026021c75948eb894e15ba472c1090246053c05d80d491b3458c2b447db8d3e45941b189648aff1f6c475857e8fb71f6c2bf88e50b02004c1d083a30042236436986cd098627342a487a5064a0cc400189e1040e250c05a864f0152364246cc57d0fb716043ed457f873e006c009839d0afe12e446c457f8b0252ec493857913e21e942bf49f1939a276c2cc858b07420e8c4f086750c8a39242a449278b02276ca5d89cd095216642c58013004215f42ad89e10cea02cc49349ef8ab624b63d290e6924f19140538f2a9243090488748e5873e0e7443484b9085d21a62c089d28fb7156c3e3c08113c11e6638f879c8e030d9c8d345f58ab615f22c0c01307b2006c04385808b4b52e447c4581873a0e7c2c0457f87420e8c2bf459d895e293a28ac559284d02062ce8081043b14541cf83a107460874383857707b6389c2a4421d843a14541cf8e3907ba389a10ec39f07420e741d1821d0aff15e42a44515873e0e742fa84a1043a0e742bb85a48a1343449a8408b87f259a2040c59d07b2006c009808b010216742848ee3073e14541ed8ed88a2b0e747684509810216741cf839d0a2a1424451857f0ae20fcc1f390608aff0fdc2bf45098b3a0e7440390cd0a1252aca2f809b0c7611ec04189208a2b1674041892c8a130e743ed879920d902060408a10875b1c04b3c4089ae0e5352040c9270942239428488a3100e52ac866945f2cf20e7486a94f50b5a00bc224859d07b2164c2c5839f0036004c04080891da23b641d683df10d23bbc461862520121ac49238ef28a1316742ab85710ade141c28a85090ac6287450587c7145123963d68013073a0084059855f13d659ec05388e51b0e439a472c4a10b3a155c1cf8807101e228c47d857128be14541ee88e508ae3c9a498c8c52cf5239647289fc8fe7006c009808682b7056c0ae87f292330324a1a490784864cb2303c34b188911662ab845928bd16762ce860714211c1e2bd85771c5a439a303c0130042274c30380b30e0e27ac48380a7098a3cb2483d0e9142d23ae1cf801b00260e7426288d9810a10c2438c34b1037097417f93aa8f8f0e7c1d194428d1b0954aff459d8e0e155c2ce85710ade15842b18507073e0e8c40d8a0a8b3b16744f589d3073a228c40390cd2956517c04d863b2a0516762ce868d11461e6640390cd2956115ca2f468d8e0e274c2ab85710ade141c2b085630f3221c43e3839f074212ec346487190e228ea3e3d0e90a3229323ccc5630ac20e7c1d1879909761f1c27e874321d2294a3e3d0e91459167638387c713a612ec2fa84b30b3a23644f548e5873e0e8c2b8856f0a0e15842b189ef2886281246cc5572cf6029c4058807110a228c22d88c78a6a15ba2cec0250036004c010859d13e1231605389068f8f1c1c3e3488da93227aa2fac7c70af217d23e3c39d20d9181e25f86068e0f274c3e3870714211f1e25387c70aae223445188c4911b12841ce8807219a2232462c50709420e7c2b68563145227ac940869b117312bc50b489f86ba0dfa383c0130042128430380b3073a27ac05387071e49181e2ac86068b3b16642c9858b0b3a43a4aab488da956517c04d863b08f6)))) (q (q (ReplayFast.packedGroup 6 0x4e2b3801302a503ee2708e5481030cec44f402586e21f52009c21d22ea004c07d82e111722842009ca29002615fc1cf80812c72277401282410f8d020607d857f010258e4527439f873e03ec50b439f8b260e7c343896e873f164c1708a112bd245941b18a5d12d500961708a11095e15444d1858112e9004e1708a110eee004c10e839f0742127c06480250aa2268c4ba85192dc500963d290e70a96146451496e312dd00861b2883680270b845088593002603ec10e87230f9e0da43b385190fe6006c2cc87a521ce15744b789910ae2228486586cb11b228a200dc2ff22a1004e012801b0026008495347f385c228443f984af2e362284865888d12c2265446cc5632791223628c89968fe70b8450880fb14a626343edc563299d164e2bf821d2c39162e257858186c62762147cf452d8a40da07dc57f069a091cb10801b002602142c9857f069a0a3c1238d390f8e44d4a56858b060a061cb1182d90036004c0428939122a244407d89290fb61fcc2c0891c8fb714846b247c78afe0d3469c821d0b260d9c0e69540851f0b8414787db1ac21f1a434c56311d51f6e10e839f074212ec24b477191b24e522ccc9dd0aa2268c28c942113610a3e2bf8247002619a4b89971d1b060d348e1828f2c4115fe1708a1113e21dc4b8995e90afe128410e839f0036004c1d08599010a1f6c4348905093e02ec47f4869abd215ac451880713d625323edc5071aca21a22ccc2e1142227c43b897132bd215fc25087db111a15bc451880728121662446c2e1142215fc25089f10ee25c4caf487db0ad6228c403940912991f6e50885631ac21f6a3b8c2e1142215442bf84a1111a228c4039409043a45d44af8771043a2462482c2e1142208742b1917512bd22361708a110afe128410e856f0ae2141c8ba8d9890d3141c434483785fe4d1a3f9c7f3123916063c885808fcf57740d681bb20011f6ea568a2c8fa34e5c45147b18c3e1e6a3bbc21d22e91dc62b1856f1142228c8658807283225549e4893a8e0f0dac3e846cb94a629349ca89aa8b3314644ac457f873e08741d084968a2b1f9c3d8439d866224b218ac3e507fe3b0a170c21d062a516a13fcfe31fa5087613f8a11043a156417084c30a2a19ac1ce83a12d6e11e21d1c3911d2108761d1821d0102280218ac57b0afd08761d1821d04fe28442bf82e10b32162c00980210aee02cc365867d21ce029c1ce83151b2211446c346cb848e1b2a10ec21d0e0e155c1d18a008e0f155410ec21d13791b2e87383250662000c1024457885a14a210ec21d08ae0e8c4d144578d360b821d1c27f13de284210ec45704fe1b2c10e89fd0b3a02041d1421d84fe28442bf8523043a2732365c4a5014e16744e98a110afe148c50e459d86ba0bec93f445784fe2844383857e874709fc50882e1014e280405293bf128d0c562bf857b0afe362c493427f84fe1dc418a854d0eee26da18ac59d04ff259c18a83a30ee21a04af4916504fe0d8c4ba427f86d21dc4af483150746158c36582e1073e006c009839d069e09fc36286c1010a22342198d851a72337c4bd427f869e1e94365877105c2004cb8e827f048e470cb1086df051e1e346c1427f8d960b842cc802103ae0ccc22b96210dbe09fc3c6928e88af0c5436582e10b16006c00986c908ae02148e08391030a364a2cec3150746158c2ce856e8eef0c541d187710d0257a4b7343158746158c365877105c21a041cf83a1094e1a7c4b583630f96241448488370fde126405d8777062a26da3bbc6810746158c253877105c21a7c4b583630f96240440387db0d960e7c009839d004257a4059808128321ddc9db8947069e141c1238669041235c42188369011e0e4a3edc4a7095627323bbc4a71401115e170839f0036004c1ce86c92a490e8e17094ad0ee2281425386cb20560b84a5683a313921dc450286cb00260084123895f016a129c0548f2c87470b84a568771140a129c365902b07460b84a568771140a15342b788ad0fde228c40386cb004a006c009839d00421b141c190a113060b6462a824303ee24e495380850fc10e8e17094ad0ee22814365839f07420e741d185611476126405d84a720da40ac0a586c509fe4284283845728211b2e17094ad073e0e7436386cb0fb612ec3bb89e293072814a6a895e8b3b0b8434088a1219616723edc9830ee20b84af484a10d025b9c3ed498393061dc417086c32bd21b2c36384a1295a1a0466f8d4d0ac645942b7831106c2228ca80899c9a9b337c1a585930036004c1b4839313465c7449c8085034e0a3caf14cdf8696337a516c4bb13c5282e1b091649307260c17084a1097621a42838997945a13424b3c69f05c125962b18d7a911b006c2c99135073e004c1ce80851b0a10cc48e89971f82259a3f9c39f073a19423bbc7f31d4d1dc61708d7f13e1194603f8ed114163b622cec7cb06ba0d8c34f896485c30b843b8859d0aba19422cec88d142216743bb4771911a28444c887768ed31dc43b490b50eda41423b4c7690eea41623b8d05721761dc485949eba9aa27aa505c3df1ddd249e2bb90e68eef1ddc383892702a524d61ad8380924f0b841b58777142224d43e9852d0a4e13cca4785930b160e7c00d8013073a249a446c2e10eee15dc32842e18b32164c357888d05c12786b8a8570925b000c10349278c46) (ReplayFast.packedGroup 6 0x9c470f82a51c7208bc72a87ab0f3e1e943d382a91b2a2af455f83bb1562113c228844b1c9207fca1e867d0cf64d24530970d0b821b14721889b1b9e394c72788f90dc652343e1887d1176038c26f884e877709c40468d79055236540018dd31c3e16dc01c822f1caa1eac2a385410f4a112423b935303fe4d2488d8e43117a174c99c948d0d625a6c72942a981a238b2138ce1f04e2390c1fc82a684e3387c1528e3900a209c46bc83f326b238b2138c5e9054a38e40018dd3064a0cbc03488e323f209c2152c2a51c3e2acc1fb82a7811a35e2152c22f054a17dc2f48e43054e0aa42008d79059701048c842a9845e0a942fb85e905520a9e72a8e430ede3794283832b065e15146e7850105ae13741568c7d024e18ac3c942a58a0e08bc72a80031ba615141528e430b560a9ca2488bb115e0b2c6e7850123de45fc6f242cb845e0a9415382a9855235e40018dd31caa390c2d59449117a204c015817504d604c46dd804b0e350aa60399260854f08bc72a82a51c861dbc2e9850700a2151420083fb1af238b40348489083e122c1eb8e4f1c9236842808f17223222ec6f288af042a01640cb42a58026141c3d587a90b7a16841dd94bb1236145c495422f845e2acc39c8dcf00a241f471c888d024e36ea117c05105b208bc72182811152379483e8e390be6000c6e982a7054a06b491b8d791bf6387c15f88ea854f1eac3d48069237235e42de83f71c3d0a96009805105b208bc721828120fa38e42f987ab0f520a946bc83f707fa387c71685bd0c4212dc1dd42a580a208bc72185f30006374c192832f23ee238c138ce531b760a7ca43422f8e72373c028907d1c72000c6e9822f1af248ac6f281af0bae017413883fb07ea38b470f8489083e122c7278e491b4218b4359821524c509c639c8dcf00a208bc6bc922b1bca01740018dd3035e01a42d5827117ba066445e82a3102640bc3c18e5327ce2442138c0510e72373c83e8e390f4a1d9c3b98e53024e4e846dd422f8e72373c028907d025638e2028ce0f011a35e41178271054a390c02882a71c4e1ce449642a78006374c2d581b700560fb48ed8135117a38e440982ca80a3000c6e982a51c8616ac117827100a2383c0468d79036e39542e982a70552389c1f691db025204bc45d8dcf1b76465c072929b28a10a9e1528e55054e1e547218e0f0006374c0468d79036e379490288b9103e0fe44098e1f231218ae9ae8dba85530a9472a82a70f3608bc2fb91272e1a531a153c2a51c8608bc138808d1af2383c0018dd3054e389c92a82711c1e000c6e98d79036e1a3c6f242a78b5606dc01583ed23b6316c16f9310854b383c0468d79054a04d471c42a5845e0a9472a878512310a9611780511c1e000c6e9808d1af206dc01582a50f16394c9a88811115e48146f285eb034d0a960098e0f124e08bc138808d00061eac3d48325065e247414c8c0717ce263c15382a91bca373c2f5970d0b42389c2de8eb284e3383c3b38271123239543b6891d1ca509c63b38e0f0f4a1e9c72187751d4a18ac729422f845e09c471385f7011a35e47078129026a373cb868e3884e3004c11781610f561ea41528e430bd609c42d042a59c1e02346bc82a512590b2e48a8174854b000c6e985ab011a35e41f6822f1c1e06dc01582cb1d4a476c09788bd1b76204c0ba826b020108be1518e0f0006374c0468d79036e00ac19587a7065e379416782cd0e72389c911881f10264d4409a8e531c722454279817524b616ac72140519c1e000c6e9808d1af206dc015832b0f4e0cbc02882a3054a1e046f282cd023e01cc7139223103e204c9a881351ca638e492d8915045e390a3c0c32b2acd09c670780031ba602346bc81b7064a0cbc2dd85bd2c36394c759827115010a96195832f059e01c416840519c1e02346bc805100e224b2028c01300a2006470787ab0a8e15046f289291caa1e0471380731e3a40bc8d08dcf1c7205ac3ce85c7054a390c9678e1e8f0337942f189291caa383c0018dd3011a35e40db802b0f521e9c09a8e390f02394c9a88811115e4de499b8dcf00d613cc6d08765042a17b472747818f4a1e9c3c0862a925337940288e0f0006374c0468d79036e00ac15391bb103e204c9a88e53127201cc713892924ad24e6707808d1af224b60948dce9253434c759491d8f521e9448e49278006374c3d487a504d609c4729878b17e524762dd871692331ea43d3958a922b000c6e987a504d609c472987810cfd24464718dba9213004c0b087ab0f520fa41ee8e431c3e17ac2de85a0883b000c6e983e307d20f747168e431c3e107420f8d9502e63922370c5ed0f521e9c468876509aa0f1c1f486e11c8524162c2875a91730cac1978723059e4652446c0031ba622e470781b703562232475c3ef1c5922e600980031ba61eac3d485451bf602346bc81bb035a390c6f2921102c248842f58da11b9e16842de8e1f113e4d043698e390f8e0fdc72a850109ba334a44fc0cf1c5922366bc90b71bc920de0018dd32682023472181bb1af12066257917c8fe70cb419182968f8f18a42f380310c49078e0b481e28eef1ddc17a82ed15591dde53f82fb15151b2e07c8a848b332b3c2868acc8b271b343dd457f8dce566a1d0c33b10310b86395939e8027004c1708a10873f12bcb75421d85f61544a6291790101)) (q (ReplayFast.packedGroup 6 0xb640018dd3035a46ac6f28e55050222a20c8c0310092390c02880031ba602346bc81ad1bca37ec9089341113e36820b9c0310092390c02880031ba605cca1d85eb1bca06b41534173802600d471380491c8600c402885bd258639544468dbb0006374c3d587a90a8a38e427e84d902e6275c2d085eb1bca06b46bc80412322049c6e741739c72012472185bd006a389c1f591a31af100c60248e43006a389c0288545006205cc3c3879101c613f471c822f07d60f746bc82cb1c3d05ce01880491c8600d471380510f4e15140b98199032238e41f583e31af238b496492350c522bccb6c84c309fa143c69e41918092390c02880351c4e00c40cc85bd0f4e15149618e550322373c28284e115c1066670f83db07ba38b41548e3882e700c40248e43006a389c028854502e6179c48c805f058e13fca1d819882e700c40248e43006a389c028854502e613f4282819103330a847594191a52a35e41f382a91c5905ce72a8191006200d4713819902e608be6e78e5506560cbc4848de505ae0ab454c4199832200c40248e43006a389c02892211bca2b743969223103e204c2948e3907d610746bc41918092390c01a8e2709aa017c72a84d902e714a471c405f8f521e9c2f3875a8063012472180351c4e01443d3803109aa038c02f8de521222afc8068aba81c71e1c3c88e5509b238e202fc0130092390c02f8e4f0bca00c426a80351c4e000c6e987ab0f521e9c48d8abf0b42168c2de8e1f01c6207c91182a30e6e1d9472a405f8092390c01a8e270d0237ec0b991c48063012472180351c4e014455a80311c9e176c02f8877104603946f28061032e37ec0b9c2110a8e1e9c6fa86d3092d03962a292210a0a13fc3c488a880bf128c1e38de500be48846e7403180262ad40248e43006a389c02880031ba61eac3d485450bca246c8fb85a11ca6168c2de8e1f10de36ec07188730946379491090b70a0a00c445440e3a2360a52024c0351c4e000c6e985ab045e38e41f480e31caa13643b780490785038e02880031ba6038c0d781bb1bca48ac6bc40e381c6393c01a8e27045e38e41f480510f4e03944548de5202216140b9875f05460b1c0c8900682e700d471380e31c9e08bc71c83e90006374c2ea854509aa13fc251916d02e600ac6bc40e587d217540018dd30b561d9c3c1860d1ca622f445d8813232e4f9c93592431b76373c6d080e5058e01ac40e81211bca135491594511af1038e01a8e27045e38e41f485d500a2000c6e987a90f4e15140cc8de50be2038c87082c524561e0c3b28d791ca613540dd9451240e22ca0ccc3e90006374c2d581af00c2066472a9449240e48620ccc0610006374c0d783e90baa16ac2f690110ece2f740cc88bb0546465c370422f854e014407187891152379402480351c4e17540018dd30b5600ac1f690110b0a17b472792871c5a05cc295945082e7000c6e987ab0f4a21cc43a8813117e227420781d90d621acc33b8e4881c7012401a8e270a8a39540468d7907da038c6e7850509c22ad2071c0351c4e02346bc83ed0006374c0158e55009217542d585fb072e055c3d287a701c637947fa91db0ece242c11782a302e6488c8038e49103e208c39587271026160c6778641113908be01a8e2707da000c6e9802b0baa16ac3d3822f054a1cbc13894512332464a152d0070e56317a138c1d90bf6242c3b383ed0006374c01585d50b560e5c0ab87a50e5e1ca4a28887310ea204c45888bf02ea1904207826b1c921ac45dc422f8f4a1e9c677872d18b905ce3d487a50b821c5a071c0031ba616ac01a8e2700a21e9c16183ed0baa2afc54987370e5a4834a2840498006374c0dd82a6806b01440018dd30a8e151411780350092390c0d781bb1bf637946bc861122fe44642fb820f0a0220dc24d4049806a22346dd822f1caa01440018dd3064a1e9419785e923ee394c14f82730092387c611897f17fe400c2dc8e4901c638e4150961281c71b8c2da876b24ca308446f86190fca307c32382ea8093004c6dd80031ba6394c139832f064a0a7c3d587a90b7a25fc2d0403580a20a9471c80e3006a390c2f4943a806b038c13880351c5a0ffc9608d78806b01441528e3901c6000c6e985ab009236ec01a8813117a2054461822f1caa122472783bb08d205cc6ca43bb8ba6000c6e985ab0bf61eac3d294571216182478b86b125b639220b9c0031ba616ac22484671c92077446540498006374c2d580e3054a38e42a3854126da170c8b58e4908920eec6ca847d03ba05cc40a88c3119601221ddc0e322d609c42348e2d07fe35e4034925084e3000c6e985ab01c60a9471c822f1caa01442a3854104e20eec6e7841f006a36ec9b685c322d611f490a92511af204040159372883f204440988af117a47bca468de51ca605842e39110806b000c6e980350f521e940ba93e704d6394c3c791d687770a9471c80e3045e395402880031ba65c34278858524ee4db47298dbb291a45149f34271811a35e41dd8dcf2cce038c8b5848b08d209c21ddc0e3054a38e4b868585091622dc138cda101963652071c2a51c7208bc72a80511c3e09c40468d7901c60aa472183bb19c2373a1ddc5d30006374c2db80390af6048c6dd852d0ece183445e911b10260ea4a4081750152076413588f31b290aa69a08dfa81c737ec716808d1af2) (q (ReplayFast.packedGroup 6 0xbdc49b42cd82ca057c14c8685052d08560aa892b0b2a05842cf816511661c8c3b28301122a0c7c1a882cd042a296c3e6c9cf12b90856495891506a2057c4008a330aca256c0af892b10020d7448a8351063e05840088163003e02940588f112992052c42b8efb21961f343408215047e25ca400c35d0676155c40048b382aa24ac01180190eb604840b0801102be22cc1a8894f135e28cc52d89330e6e04447ca8f99035a0214746494f92562894486c35d121922ce0aa892b004600643ad81211166004400c8085129e257c4d796751265257e1ae833b0aae0dfc42b90cb2732431449f494f94b626cc4ae8359147e53d2486c33b02ca057c2ab88352a8e2222459c15512561d6c51989a5129e155c1ac90c4900320d49d388888eb70584180895e82ab0cec2ca81550b3e1d6c4e6880106ba22cc4868a55145e15944c28875010203dc41a88570b5a432c3e5939f0c5a1cd43989510930b05844c248b38b3e16543ad81611166261616c895f92be0b4a459c80106ba26144598a32930b20041ae833b02ca057c2ab8993106a222437a86fd01e6261414f83510f86253a4c9c35d116520062cf85950eb6296c51c8a5910020bec52c48018aae058c0af89cf12ba200440390cd2956517c431809b0c7627244c94801867605840b2880110b20dfc1ab82d70212144c09e807d126d273e2ab87c2939b0cec0b2815f139a296c4d98a59139e0d641d0883510b21bd437e8807132659e4079829f06a253d44ae49cd867605940af835d13a6020442b88592196201c86689cd276628cc07b88352cf252ac878863b0dea03cc04d8985053e529c1a889ed0156253a4e9c9d3135b0b8c4d649d385ca26bc4d2872b23e5273e4d982e514b127365179399135927261a8820c937b1464a1049b79dce3ecc0918f8c93630dbc0b08165023a51c24d5c55d2835268e2a7856c85571e8c0e38687055526564a49539132926762ad94a0932b53d450f49918f4e0ddc87d498d814a1e7a147c681051d260e3e586b50add25ee0b0815f1e1e39740d68f0a92eb287c4b5c96b12fd25be7e38ea3035a3f7a4b5c6fd1431259e1b4834f21f525862cd858d02c6057c38186750419257e0b0801900460594ad8812092b3451cb774955ada2253642c876d900e43343b6492b82a224aa4a3c4c52a6d24f60b08165154924ee39b868c925724ac50f897f137221d45128019004654241ba8557273a201c42c83432a1e30041ad94c712c524e60b0816506de04743a582d6925b03e44bf492b9256008c00881030a4600644bf89cf010e01fc49480f91cae029405389492c72279a495c023002203f4495897e897f12fc2be492ba97624ac05389e6925724a42ad883701f2004400c80871cae01fc4e749298022007c05896390e05246648a891912fd249e70790fa923303e40118011122a03f448c8f78923b0dcc4b9491b8682543a48cc91505be25fa48ac011004605940af964e917322e41c1491181f224f2485c4c308f5242617d80a512ad01ae035807321c523be4778e871f4204bc7aa48ef91de39ec0948f7291df04940918eba874f0e9c45148eb81b2503c2b740b384765b2c0624015802a002c05948e38796521246fc555014e49fa465c4ab0ae122fe286856c8ea708bc3e9474d8ea61d340cc48bb8a1a530a45cd1790ad922de1ae82fb11674ecc863808091630294706941891530cf49e18380913f0f2c27f489d86ba5aca446c43f2b31222619d8c85010121f6079903890eb0d7419b85572a1d21be2ad8837897215f2411c3530f791f561e584988403156c3e9822f0fa9014e35386a1033100ae01581ad00a651ac93a41f183e20804199481f8bce1bbc0cc481d8fa643ec20e4815a3f647aa409c3e50962222493847c3aa7250223dfc3552c5a312c88e865d033108be2f6911d0c5e08ba3cfc0f905da54e40a047818c5e17bc0cc40d381a642fc0a347758a46187c3c9476f900a23bc3b6476b8aae49fc3b580f68edb52aca2f876b813618eca53432f865e1e941928003052e1c7a39cc5b91e951ca63b08fc30eb5004e009952a8e4f004cb37471b80264dba370c0132a951a5600991248d1f004cb00467d80265af233bc0132d3d195e00991c68c57004ca76462180265afa11cc0130471183600994fa8bab004c9d645ab802653822d0c013148d14ae0098f428a2b004c9c3450f80265a2223bc0132ad1031600980c488d3004caa4444f80264bf2225c0132b8d107e009950c883b004c91f440f8026513a1e3c01327990eee009869485d7004ca7342cb802650b2161c01328490aa60098656854f004ca1142a580264ee214ac013237909c600987be845f004c8b7419980261682013c013004d05d62eb80530b5606dc015817524ea0ba416f931117b905d62eb85ab036e00ac40f88af102622ec0ba82f50c1906460ff91ca830f00fc0c341738bc601849b894d9081d03ee2a785630a2903960a5850481c701041dc405f86ba5a549cf405180964772024c585034900d60018dd51ba206b46b140318006374c02880351c4e01247218031111a36ec0b98e1f0b6e064471c83dd29ae21948cb80e51bca0184251921909aa038c02f8e5481cb014401a8e270092390c01881911c7222346dd80031ba605cc70f85b707ba535c4329197033235e491080e52456373c07d8cd28333) (ReplayFast.packedGroup 6 0x3fa3e6c9151255007e1378011003e271c4ad8389071e43ec05880a51b290b360b08011003e0b341c88389071e249c87d80b11bca24fc6ca81ab287d0b364cf89b881fb02146bc40238022007c058802302a60e441c4838f059a43ec07e8d950f9a36ea4cfc3790491249e1c4838f124d266e25789d4932b153c454499386e622ca4c7d49928322d3a4c5c2411645195e1a786568f8315743e049858dba18bc36f49038e564ecc289890292ff05e438d497da59a45149a8497b82be009c0e98295265e06924bac2e924ad25ae13193f4830f061c9be85bf02be4acc2f484190c4a189cb38872692d31cfc13282d092cf090c87c4121801e002c090495f8bca16fc934425184a213424aec2091e8e11ea4abc67d298d18ae180862a865f1ea419741f1800607c2170c56305c1022e1f8808a9273467c49c481f82ca207a4a7c6c11ebd113e01e92de84e70d347f7401b86ca006a0bbc27302ed0e76194844e830f16fc0c34325864a0e724a4c1612221251632f9504927f000c6e941e1867e07820c9c159032518ae1b6862a927317c4b7847278b561c9a496c1f92db922561748894868f0d1ca72444b8602112a143c003050d01de06380768d530d54354450f86e2143a227c331089d24a63a687d292270d3c1b5875292230994379490d895612bc55c47538ea645d211ec36b047924260b181650f4e0dac19948b38f4a589243ec0a7294920562aa927e8e87150c24784fc84df1d0c13781528eb70f2c40a43578c924e22137c151137209bc3ad892906ae4efc1bc8163116650fc43e8f22916709bc0b080110032057c4598ff11f9a06b40428ec091671d6c1bc816310fb1e941878801061920d6042962284df1d6c4a28357277e1d6c49487a502c609bc400c35321b51fd61ae835b12ed0d5e1bc875b06ae1fd41a9830e8feb0d5c1bc875b0f4a058c0b2833306de0c321abc3790eb6156c3d2816302ca1fd44c8833306de25141ab90128feb24a4008802306aa0d4c07e826f125a3de2137c023002203f40af890905f63c34782826f131d1f3605289108f3f0cec3cf475b90d624aa3a1c7a512cd0d5e18f835706e60dbc88e824d0ce60cec1c0885710b2432c403959f12d227d44fd899b0fea280a37fc0ff12f11be60b0834d0712379487d43a382c2057c1d142ef8dfe1be42c142c186a20c0448a4251900e228c45d40ff92fe03fc02f8a0d12ea286417785510676287c878883511f20d741ac8887144a267cb8889b1140d03fe07f897f0aa224b42b9891b100e0d64451899f117624e450340ff941a017e008802300be094407f82c1125a147c4ba858d0b3e1c5c7c942c1943e017c128851f11660b642c6859f0e2e008c00880ff0d0a155c3e1894884a3017c12882c1143e1d0c3ad816102ca057c4868801059a21f418f82cf0eae1f3243ec15f10fa24fc04489131336532c4d4487d86760d649f1887d10692436486894585f626b2486c16102ca057c166831f2c5e0b3c3ab895f128922ce2c680110046167c0af80ff2add1d6e50f82c10eb51d0e50f82c10eb6287c12881548583287c4958251122a0d4418f805f02be08f416088b312b90b0602f82511256245418f83511256057c11e88b3129e532ca788a5084a3094402f8a1f12560b64008802301fe0b04145890d1afa2892128c2510eb6287a128c2510e461d0ca588a248e870b640408859100e287c16c890d29ea0d444a4425184a2017c50f874312560b6419d8011004603fc16086f5051620d472a835721f50b06495816502be0a7c18f823d12560c041604743943e1d6c50f874306ba09444ab495f86b20d7408e89b292af0b642c680110046167c07f87170d0a52c43e6474385b20cec1bf883510b21bd4403967901e61d6c342876b12ad094602f825112560c043a18783143e0b0600880230582532c07f868512af279c0448948929f280c044895c8583155c16c816302be0b0452889b312260d644ae88a924fe0d4431d95a885830b64486808106a221648668a13112e2522128c251143e1d6c160899105b20d44509891312910b062ab82d90b2a167c3ae82c1129e0d74486835114265c644a4494f8b2a1634311801102c6006400f8a59126e29444e7860112ba390c1a886e084a3253c2c680110046167c128871901fa24b44ba8f9284a3532c16c833b0022008cb6480ff0d0a0e0c42b8859219628949cf852f100e09440a3494f85b2017c1bc801100461d5c18496c901fe1a144ca49458aae0cec1c0887d29f9094605280a7128905561a882cc80bf017c50f81551322253c4ab82af295a09441a8898b055e43a41c1894d12f9094602f8a1f02aa253ca5683790706216440394ab04a216542c68161002200640af8623010a4534a1f495780be287c0aa894f1322155c4e7895706a258c44c7494f93220bb417d898f06a2255ca5694f11495244e86c88968eb725ac496926c8d0b05940af925c842b0a7c3c7829682ab017ca56805f06ee167c1bc892b0f4e16342ca8165002602e4a848a1f00220064011801f01620dd49458be5042a02141ac8155122602944bd42158022155c00c8085218a05560b0815f2c46243a02fc1551256085416c891506a21a144a78a3312b6159417189af0eb61c8c02f494f8d0a0554495821505b2057c459c5572c2e5b4443ec6f510b221f414e4685842a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12cc24b492fa19620d2495c2a9029d20d61e587cb0f921a0439188349253146450d49278a1a289c11e8a08924714345044919ad5610bc1d7841e922f27a434289ba82cb05940a94899a96213cc27d908a90d3059450747f58f1e1ef20b2c15102ca26ea271c3950732029c2aa845a87430e541cc893082cb0e840b289d087430e8417d8165122e2454434857709c61fd44b6835b0ed5138e50a843f07421d9c0b285ff00624f842714869874252ec28d88688feb059448e8a2089c70e541cb86d9211a41842f288988743138c4f489190742286c28f8923144252b45048a270aca1fd2491c165123b10fc26185590cce3fb4aeb87b9008e47fa48cc3a109c6532c4f443a18742245e27189e890d3138c0b289cb00fe0e541cb886887432854a5d816513a212b428384b50ab201fc1d0809b22764ad48d28ee2922b10fc2ac94c70192533438186ab2dfe13dc489c0310a9121e62aa891a90d33b9c83992c12115138e0b284e313a1218e03f8eda8ff30d6c48d44e3894a218a22cc3b9076e002cb7b44038b8e1ee21d0c07f072a0e5c06d840310f21fe20b2c4b9074205942fa8a208743059443485070a46147450d845906ba0e84504445990d20cec5108a270ab60ddc10086a906a6252c4c6898087430e6c1cb85650e56138c9d941659226147429188690aae05945138a1b08b21e9c17d82af0f8626044a5894d074105960b28a089227244c43489150ab20d742ab96d11152216431d94ff100e559248ac86906ba550c4f44913a5ca1166513891308b227a2489c3772b462852487c25d13e524260b381c28743453c1d0896d21be26820b2c5570f420e6c1cc856502c911661ca839909521162462c523297522ae223842f086e0104154486982a226ea431c3950732567c2aa88c490bf0bec0404835a49a58ea25fc559097d1fd62ab87a107360e6429d887f101e1dbcacf89e88fcf1914a2f44598c8a11620b2c1650a751f861a591b28f9b52f495841ef83de0a1a3dfc571281e507a3c0d0511dde06c4800477d8e4e44547b247538aa621a2346d39d2c8e1a3235fc33701f2572a341c65b02c116d6037915a884b3be46924411808210948ee417f8086104202bc60100fa0bf435f86bd027a03640e181c10efa1dec316868300ae16d40bf474d8cd62482393c54d10d11a161b5834f0aba1a12381c4b50e411bfe18281008df3217c443885721960d742b1854f13062652011c64500451b6625a92808d2b12bca0a468f83563f5232bc0f917fd075631781d48c63170431881608023004432b468580221d4a33ec011122519de00889288c5700444ab462180221e02029c01100a51836008874c845f004411745d580221efa100c011040116ae00890028b430044393459f80225ba210cc0110431166e00886948b2b0044347458d802219f2295c0110ced1456008862a8a1f00443104239802208e223bc0110c19112e00885d4883f00442d5441d80221682205c0110a550f1e00885148777004428743a3802211da062c01101890e3e008844a85d7004420f42cd80221072165c011078d0b0e00883ba8583004417542a980220b2a153c01105850a9600882a884e30044153426f80220a92108c01111550666008827082c300440cc40278022009a0afc1f10309017602e9224803f48ec3de40198c761b62008c923003e0584008801902be20d20b2c7ef2da1058e2ab963082ab02aca0194d481ff1f847f88fcd035a3b0207ec1ab2001017e8288ff1035e3f32011c5531151007e07f801f0d3e05840b183732c0d007e07f821104de017c011801f1266055452d80fd123a059207ec1610022006407e4165938e43ec19a816102c6158c1ae838110ae032486593d1047d007e01180ff04820de400f402381fe017c2b381650482008a07ec93f01fa37920b2d54d00bd055689480fe80bf09bc073815501fe0b041c782cd02ca0dcc0af859b0b2a16342cf846900be24ac38c86ff138e271437e8fdc859b09bc0aa82cc82cb039c0aa82c1071e03fc07385950b1a0584008801902ca057c04287e70c464374495438f84de05840088019127e379416680fd835a03f2166c05f122d0b06137815500be25044e094f1138d055607f826f0b2a1634008801907220e3c12080850f9a188c1d18933121e53c449740ff81fe102c0aa815101cd0556166840b071e0e441bc80ff0582055437c87030a9e1a144bb8937031626ca342c91912c6162c4d442c18d0a0b34137815113220d4449582c08e070554166826f138e25cc4d786f9031624ca342c153071e24220aac155071e2644342415582aa054a342c59b0b2a03fc35782cd04de05840b2839107120e3c49e82cf12c2052c446440b81fe093a0aac0ff231a0552160c05f138e102c4e2415585820b34137815100be271c4e2815508170abc4bc42c1859a0b0449540ffa95a289416680ff048e09bc4e3840b0692155c0b1815f136a1c0ca4c80a7100e203ca5288a311f618ec434820d137e0d44495897910c62712205c2470cd6245c13789c702c2004400c815f2a9a26fca538085013601f4a4e80bb2bca533207fc26f059a1fd407f805f1486158c19d95430aa20e048be89ff10ae216425084ab0cd6432c40389df0f965b5421f86810136125c88b840b0da903feb688859219a201c13782cd2cf2435407986f50d0a) (ReplayFast.packedGroup 6 0x3d4ca8495a523020da4ade810b083a04341a68bb702d6168c2578c6f02ba2b34173818b122d05763b3962120563fa481987891e9a062c81890250a2e0f0a086d4f116a5042e7a987232a122f0c63d810b02ba30a4402825505be21149d48ada82175424ad291811ea60da4182841d02d6042cac1817b15b6068c748410b86d2092c6ba4019850e042c00c816504da043451b8bc91a86351c257971b02da228445188a72196201c86688270fd659e486a945f0bfa03cc37a86fb0dee18f46228583037e1f940bb410d925205942b1854f04da19041a6816d0ade228c45388a50ff6209c3f588030fd2043428c94210392160402b8a748393206c63d410d9a7e16045e240199a42158c0e484a1094e12ac10980190a9e043440388a3293e15b200ccbb70692091c2a7836305de3404663851928425b8c00c8c630e461854010957100350bbea4f866b06c60d242b1854f0ada4edc00c88a30d02201ca55809b08f648dc94042b18a32505a109c56316a6527ca0b41c98ac6153c2b788a3100e04342a785630ade228c86688070392084c5e2967921aa1464a1080f30dea31145c6421383b2153c2b1856f1146433440388a121961ac43d0836322ca1f24344967b295659e486a945f013a03d42d686e30ca62304425884f10fd07262b1941516a5042e109810b0391072e25784a719fd0726494816d8a9e05b46178d7712b505b62b1856f1146201c0ae8581039105762688c28821705741a6821306d2091c1c98d3905b2042c2b1816d0942129c25581cb175613045cf41cb86c6072c30f86df0dba18ec34090ff28bd072eb078ab4839313445c1416d8a9e158c2b788a3100e04362688c1a821705942a787a1146e2f246178ae119020d2426880f900fa0d7c0c58255100a202c40493912bf62124422882710820434085816d0392072c15881c104f21f8c2e982ee8c831a8c2578b6084db25842b194f11a85057610987670f4225b42b1834916a653d4aba94a3014a201440585ad0c8220b45db816521960d8c0e388490f961f240ef815d0dca1a2c136951092db2f245b38c2f069253d405281c7101620b40ef816915c1084e1b48213095e25b44b18d1a92db084c257896d1a862d842b1896092db084c255830512da2f2457f8b9f0ac655d430f94170dea141c3ce496d9a42158c1b18b5329ea55d4a0b88050dea141c865938f0f2d084e182834b0a9e0da4109896312b6228445188a72196201c86693ab104e52acb3c945f04ba026c079863b2b86059c4b681bf179229d45c6807d14160b9c35981c2837f236457081bf190125b65e18c7b15b606fe173818b037d256e2a7856f0ac63482109c3050696084a351cb6715fe16045b042138692153c3d086a30ac650542b78aff14ce228c453888706c601f49d587fb22ca0364129821306391a8e5b38ae129ea02945714287850e44a414386a32b7a35042578d452e36229c3f580b90d021af43008ade8d472f1ca848c7f1ea61c8c3518c2d09a20b7c12a8805108a4ea456f46a381725424ad28c7f178e56f46a084af06d20c1456f807d03160b9cb1b8feb2522523a143c3691a921a8c6a08937178e35042578d490ac6256c1a681cd048215442b788a3114e201c3f584d1185a5b041438305040e35149908ade926f12bc1b1855113b11a8e351896d1a92158c2a88937185a504c268496d894e563468149378aa209143038d450a32508449b8c7e8d4735245e383630ac61e8c4b68c2d0efa533c2688d031a8a201435190cb048e1f2c340967292db2f1c2a883630ac61e8c1b4834b12da351428c9421282e31fc5b282ff048e0e4a4b6c3690d46258e1238d748d472f1c5b281c728320d1405288051016202442487fb105a200c12981df02ce1a8c616816915bd1a8e1b4834b060a0a5c56f80f300fa5834351813892c3266c68d495b9a821a545b2495784ba4eaa260c66b098124a62578d1a924f312c49148dd8aba43d421f86730a921ba4ac992990b8e2374492c00f09a5248e3e9873b0839245e1c88ff090d30d7486493c890a30dcc89640198a9e03ec00c93b68df30cecb76457384e61c0403892d28a7735c433496850e1a107c2d086150da9138e30f915a874352a42ea439ba3d21a6c39d94a90596168430c86d487330f5c00b84d2872f1be4b68437f848e34e20b2c37f02c90e560bd94f286ff14ec2718a2107420dfc2718a21295a21a42a8839b07321e849828561072a0e5c50489e9142a1ab4257896d132e15c44c088a3114e201c866887b2cf243549ec80f30dea274462288e3079612cc49293f11342062c7fb43a190d2154425383a089c70dfc29d837910d215cc2b888a31106138c48b45738d0a21a42538869295a12bc4fb437f86fe289a29dc37f10d2249c494437f90d2158c2a8839b07321e8c982892910d215441cd83990f46158c982853b101e4e741bf857306c2248c4c089a1023a1d2c010457390d215441cd83990f46158c982851713a20e6c1cc88690ac615443d19305124621a42a8839b0732214445187a30ac64c142b784a10a0e240441a437f937621a42b1855107360e6442887a3260a14ec407885906760d741bf81330ae5252e35086768a7721a42a8839b07321e8c2b1853a92831e5430c891102c124fe1329458927b1d1c39e8160926f0bfcb60493386b6550a498c3cb087e)) (q (ReplayFast.packedGroup 6 0x832461c4cd0de5230633489669123146469947f98a421d8a383d3bd27f21c1a3e6c29506651d8e25d8834834702540d182470c821bbe0b281a3012a35c43848c4b2b9e091c334834f06d20e4c436878d03a259f434b8160834702540d182410f9a19062b387628347068c0b296391181068e04a83690f9a05941a787a5296202e42f681a3039a190413941a39a36059404a94b10dde1654b8e82a30ace1f340aa85272c7252c497380b90ace068c04a81650ae2426485488a3098e122440383c7255e0f6484587f91ffe180480346ef8ace1f340b281550a4e0254a5880b90bda1a041b4963903460d3c3d287610dce1bbcb8e83330c7607b40f989e113b633fa3e6c7cd012a05942b396390346154446196cd04822242461c165012a1f34b1c898b1183159c0d185511123346c6908581176d1f360b28c4b0f9a02523fcc4d118550ae62b885191a8d08de15c8243058608da3efc0170016040a3e6c36b124516de0918f78868f01f45334213902e413a0e5c1251f65068e10981cb1a6d0556a4f8d18812b05940a9855b012a4efc0aa86670f72130ca4d84772d3a4b8a0aac16502a602549df80b7068e12f42ad857d195605543e6895b0bfa14a42db81a319e116de064869f093a105c1878f211df6033c72f41a3834653442db47cd82a602541a38165195605542ad84bd0afa0d4c3de911d0a521c5438682a7083e59dc064889119e105560b2855b097a15f49df886b0a460554315d2dd0e1e1c243c5841f0da9055667885fd016e059431d86612b0a2d4c08081550186060c046804f0c5623044bb94d082ab3cb42528155173d16de5a38b1315fe16762aa87f8868f52b404a4173807216dc0b94095812a346a10ec8c328110256655816502a61f7c04a87cd1a420d742ce88dd068e1a0410e885710b2432c40387cb0a5e50245a948dd99561f340b281530fbe02542ce8d211a3a52fc42c880716a60ce4a0488c3176d167621f855b0f4a43d446e809b01da531c6908d1d297e215c8658bb7201e16723e6c16502a61f7c25a855b10d609b4b1c8915049a04048158f6d095a195a04ac43f0ab61e942a484b50b3652c405c85f50d521bb43538053235a134c3b087cd256a003c04a497785c60bb45f147df99e225dc65587df11ee44a46a3959f100e53e24bbc16502a632ac3ef912919e221ac47b8c2f0aaa58c23efccf1195605940a9855b0fbe1aa4448c1a32a851f7e126889088ef10fc8c58476859b312c166421dad220e0c17d8b6282e3146410e416f82de05c43ef42398e7608e24b9c07f1d5525b603e82f1027919be337865d02c11d8ea4f8762910316b44404753acf644543a949618682051a1cac9230fa605ac338871307290e6e25b839a83470d740d148819102491a448c0b70bfa3c7a3efc7df112125562a7856f2226226a494c4ab282924960de96ba8bfb029c0528b46842712bc67e416582ca347a0dfc6491e6505b60468e9082cb00640b6821302ca17f43568929124a06fa494c95516cd05b62fe821302ca44a40b688071251256e17d82ed1855084e00c85fd02ca084c894876d125321640dfc3832da206fa47ccf6910b123061ae835919011ca638288db111d0d1e06494cc84871ea48a9421382ca073410982432265084e0b285fd2aa61ca41ae954319e105962fe801902ca0d1c4608aff11f2084c492c859100e53d247cc557218a1f0c1ac82fb171a54245e248c38a5e21a2329c6531103230c44048c7924a0ef21a3c01902ca17f446385572c621db442c821307060d1c17d8bc4918f17f40b28019118325348a74347887e12d42ac87a7118a15f41bb95090a9252c46c487891246569439d8671256a134c97180af01de4d94b5195871d222a1a0b2c5fd00322304463816d1016201c4168859295a05948a78baa82cb23e41a396d116cd015e0b28056832705940c9400982ca00223f1c1650fc51f660b287d891030594440489182ca22422c1c1650b05223e0b2888e8fbf05943ef48f991a62bfa463d4ad118e23e46784917839e163247cd59f100e21644998bc510be2f22463ccf1118e2f2447bc35d2a85231eacf880710b2202c3fd80a70aae0cf41ad891b05de0decb688c2f19c60b6417185230c3e1f943cd920119021c4c3a485a0918317f44608cff12662f0a460d0e919e117f62fe8caa8983091c260488780fe5922427d4a7278a44ea425c07d01a91f96291969686ff0d341bf47299a8643a468246fb81f2306a372c2472c3d1a8e018935a8c83475489845fd82a20062262c4c514610d1e0e38346883b1c2c389841e85df01fcb4042878af641ca136c523106d084e8a796d11791072613180c4837f0bdc57041a386b62f220aec64f015223dc47c8885110e231c22e41078d0202e200cc1531a3200648948019050e041c494815d04820d3447e88a312b505761368b52820f0064143854f020e5634b01815d0a3205b440388a30ae215b425385631a0905b6a7a967b168d05765b180891a01042e2b182b0820f09149f791332b1a580ca63869f064601c469c8825034e4884a1e810680330a1c00c810b02ba34741578c1a82bb042cade892902ba1a043e787231a3a14642b888a3114a201c86687e92cf24354a2f80f30dea311468d86b327d60bf41748a9882bb347428c8571114e1fac68d90f315990436a9a87288217) (q (ReplayFast.packedGroup 6 0x40cc0d78fca876b55341b48567098e023403b8631091a122c0a589452d5626848b48503139a05842e687830f0e0ed2318c14f022a173405795cc8b6f5534075863107960c141a68d3906d216da318d54d069a03ac69c95eb011a40ac30bc4af095624345d18fc118b116de2db8787036516de217843700825852154c7470f060aa207ec42f01fa10da27cc4f91d7606b47f544f9836e5bca1e4c389136106c60d88ffd01a23c4a0d9c61d0c2e28848f540fd80824daa02fc05f01fa06cc0dc8fc484271e044928ec1036a3fc20eacfd303aa06e40d58ffa83ab41240d78fea81d75534123834d06d2289c10980eb03a90aa633787ba81d70f2cb5580eb0c2e1754337853d0f761dfc51440eb98961e6c3ce874b0e8e24f43889589144203ac44f41d5842655341b4834d07965aac0ea89a5055211140e89615085600ec01f91552c750aa610983cb2d5607544d287ab055212cc47195af02960ec444f853d13590aa610981d507965aac4d28445055224e49089478855355341a6823d048e084c0ea861d07965aac4d284450f56159c2af85492d4215441b482a90e960a0450d84f9029e102c05d81791392290c09481351f650aa6aa6834d048e084c0ea861d07965aac1b48a270ace1e5c38f8a2d102e3b041e4904e83ab084c1e5954d144e07541b49615008210bc25080790f3a1bd42a8823d055202ec06c87f7219a23ac2b18a4e855355341238a27042607541b4834d2c2a00fc01d879b0e8e08f41e58041085e12cc154803d0f3a4abcb5583d90ece13542b3849f088a18c44ad96f90b460a147ec85b70e351a3e7ff868f209d1c6e6968cf50ea634ba2dbc57f01fa06cc359900481fb03f47eb457fa0aa1acc82842858d963e441e18f8483ab1e6c957874b0f3a0f2c2a88247047a159c21a84370966524c0ea88c90176052c7488a43102e0a0e2db8fa2842755341b4834d144e091c2b3808d042658e42638c4b05061f1c3128a3702962682141cc4b0f4a1e6c3ce92010e961d1c49e87110cde0744ac48a2115b2553c075849509fd084e513954d06d2084c487857e842755340468369144e091c2b395eb00ee0a0c0a580c11342084c3e386250b761e5a109d2010f3a023401882130e26004c4bf832d0e3603fcb8589d9139a2832109c79d02021e642e480ff2e16084a141c08d06d2091c0a781d50f8e1e5c51b8a290b76131c80484f72ca907561b4814f2bd601dc123823d0f361d1c27d84f903aa15042a38635093d07561b4814f0f3613e427d874724021e741a68a510e26004c142893d050611140ea85490932570c236855e94a348043ce879b06d2053c08a81010f3232e43e6817d0b8e07ec027498bad6a262a527d0d51a69290e50c8a4701b21fec453856f0ac62b2c8748af48ceb282c53643b38766470c2e186748767011c1d98a42949b161497b47cd869a0da40a7811504d21f32431ca4b0a2e218a525cab1157e1d4c55e4a47958a2bbc3a98aec92e75c2c4b94a43a70a0822147c363051d28feb2e95e29477148430f84bb07961b7436f96ab0d2e0b2a0d0d12727e24ef40d093f925090a3e14791648f3348043cc497392e62aca51cc4a70956547c5cd8fc118a119d60ea86748c6b18d43574a298f2e1e6c2dd8a28946f1e5c3cd875b0b7618942f28591089528ce826814b02523ec2517c0ff086a5c2c4ec42858e260a14ac4893c945b59c43cb879b0e260a1451495890a8605844d283d30bca5a32514c79b09fa47ac1e986248aff1d2c3cb879b0b761c7c2c8857f2ae225a2513c3912a99277690786af139a2772512c5450de20cca510c4cd0de2287eac48160943b12bc2538bae943724f465c9588943312bc2538ac4942f095407c965a942b10041fa8ec48b3f186c2cf4a13997a43a46614a118e225ae46654a0f885e010421b4a0d86a24392504c53d29ed281e8f4869b09de27c2502c5a1083e0f4c4f84a038e2618643ce4a01815e17324ffd53502c127f61e595b493f7146468a49f782f61c4c30e9560932707344c949f58b2216143a3871f0f2527c621f84b7092d27be8158f45019e3ad24f6c0a7194927ae02291be9233148448c49e9ac0635b46258d710a7a1c242d0841f0e8e184c1e985f92186141248cc4b70796187c48c893092bb02bc4ae49e7823617324f1c48f26c1277e8268f8b025e3b8a4bbc0cb1e5d17361d1897680a710fc24b92b500a50ed61da817d0b9925de4bb80ad004d27760e8820a93b706c480349d98ace131c6c7909893af12bc2538cf4800f12bc003411f823e045c01349d5a33e273a4e9c2e91521243e180890e93a314f428049cf84ba0b5a4e6c6710cbe05824bbc977004d272e7978f5101963b9a4e4d5e301fe1e443c38502924b24943c049c7aa2a40aa4e2c0d11e3d270638890f4937f40c48a08f6c9377365c2b849b9811a013a4dac179074526ceac380129363000cb2549afa80e022c6c6905a91bb55ec81842a98d5e0adc46e409982360aa414a8098935b0e8c267935b09fd26a625584a719a125e690789790d5d269630b861d02c126861e987470a05267e28b8cdc932b023477149918cca14ac28084cd05961c7c3098792931b413c7d1812b1d81260e2b8940f01b52606113923292f309a4ac447d79dc61f5c7a74977852a4ab24b3cd8f2055256e35781612d56593424e48dd83a2) (ReplayFast.packedGroup 6 0x52f41c888d11d222864a5e8099223a152c0f5c6250baa185a04cc71b0e2e1da200dd54d0712553412381d5241e006c1a681eb000652f40a78099066604540bc826883d70124aa6824703aa4744976920f00361a041a6820d0c76103caa68247009252f41c8805f143215442ea862513c22bbca108a9c83ab006caa6834d0f4e0dac8c187d30e0e1a843068ad902f65a140ea954d002a494c1238049029e0e4427984fb01fe1c6c28c8ee7209e3ffc845807f12e90756350954d06d61f4c306834d0092006c3d3918315b205ec383820d25e617042e1954d048e0e4414e814f242613cc27d8a2e8287159c2638d8f03a9006e0f481eb039e0744194832d2a9a091c3408049069a0a1410886a723a21abc97685ed003624ac1c8829701e600f42a88e91143218942ea8a19046a15c4451880702860ba48b2836314d91a9e0e883290cee1f4c0f481cf065a5534123834d1256053c1c884f309f60a5c522804b089e28ba142c1a123065a2a108c1ed03a255341238049069a08448e8920f0d5e4bb41e985ed0d1a07a40f5954d048e0124a5e839105091a36a0e87ba850b1c6414284f90ed21c6a142c56709fa0a148fd41d58c52075227cc0ff0542017a108d54d06520d34024918306161f4c35381e903da07ac0e781d1048e159c495814f021213cc27d84f90cfa1eec87192e70422131c1ec84f300be17547ff90ab20e622644b88f2e89f31f4c39191830ace546c34684f9050b131c185873d0856017c38d8519050a413a39ec30b046a03fc142871a8d1b12bc2538a1d18ce304c1af868c89f3460c1858fd309f2023402083d90cfe12067fe90a3209a120483644f988da3ca427c95c080ef09040e6834d00ed06760ce8700857b0af450f471b95d62bc48748ac68dd71e9c2a446758a0e01f44dd414382862b2a312caf315d6160453c461795ae508454b45e195e6282c54f4099829e045449584470131175628c8ad28b6f16e4a3d43d187a2179c28140f1865a03c414a45a1a97a2a545508753154514ae476930f053913b621b84310b7a4672243d23d264e4b7a236c3cb086e56bc9eb924488cb12ac25389a9199a1f6c5fe4405a676590ca1543c995da59ec56242a9a97a57c4495428585d20bd453e4007895e129c0038c672842344213fc5710ade146428b856319d907c6266871681d7133407541b391c614b20bac3cb21c5045e08b896a81d71d4448840d9894e12acb4989a918a250846664049aa9a0d3402481cd0482341a03bc92113d6081a024c0eb0a420124b1c954d0ace0d3406c9621048e131c62580770f1618943de85e52d4d01de06c8049189601dca5787110cba24f43ca407781d6148402496392a9a159c1a680d92c42091c6c7807681b303ac290954d009258e4182878f1ae2363c2b38077898e02340cd4049aa9a03ac1a680490f22588403b9211297a068203bd54d01d601242b3834d0f225884290808d00ee08f428385fb048e1284263817501b21e1407f843f03f207dc9b2895f2b26039424f417595a215c445387fb10f61fac35e86811bea01fc443840501760f04b2a40d989e2122c1c4814e80ef03ac290954d069a01243c89621011a091c3c2878b09aa01dc0ba808d048e0d3407f80d903d20f220bac90d209a3b8c7fe90a50bc2428a03bc0eb0a4255341a680490f2258840468247020201dc06cc0ff13be24b46c74077921a066a024c0eb0a4255341a68049048e588404683050202581413f40498092243c2b380eb0a4205d4263954d036602340d081f10092141c10985711146229c40387fb00ee02ec06c807f156501de018843f06d201dc0a784f1022a13b42e6846d08ca05e4027865101e659e455e4175aa9a03ac29081b3069a588404681a103e20684290808d213e41347718ffd071228cc3eb814f03ee13c47e9908707da05d2024c1b3050a1d2c3ca94bd023a27cc37580c72466012438f428581d614840d9808d03420404109827f95661b2c03f8e7e83e3084c48641b3944e03ac290954d011a0c0c11e92830c2e1544b028ad115ae1604539419b82023b8c7c5807f0cad03aeaa680eb069a588413f89e92a9a0d3415480eb1a7257ac1829639047a159c1b4819b0942131c1e591eb0d3206cc926853d0de2052c11693f30d0207c42a8863115ae0a3c33a419b83361754142814b13a10aa639e82a8850b053c952811512f1066e4d083d3029647ec0cd427faa9a0d340759621050a03ac51d827e890b30c4105427f890a1e1caa6834d01d634e4182878d050a184c30c85a111861334280814b065a5aac3d495eb0ace09fc25b855f228d09fe0468e69184e081c3358973147209fa242d54d011a03ac1428305069a34e42b38369090e12dc2af848502962644a9e448586d20c144fa814f12e6121436b852b05961ea44ac4485869a34e4af58369060a1b0c24283250a9228fc512448793ea1b7436f866b0cca14ac165855f14421d0c3d48548850b55341a680eb050a58821dac0fd0f390a162db80eb2a9a0d3469c95eb076a12cc1e583d906d20c143b384d50ace04042af871b090e052c06380c10d325a1c0138787143605f42d182848e37553418280eb069a34e4af585b7076a0f2cb5584b307b20da411e876709aa159c0a78115023609a4ac489a513ea1abc4ad822d0b46151c3e6817d050b040414286319fd2)))) (q (q (ReplayFast.packedGroup 6 0xa143918759008a0b2c13f86d71146229c45285fb0b6e201c3fd87e927d6026c425840e8287185421684190596050cb5241d197ae598c6484065aa362bd403294aa805700f400f802b09760124043c5670a5a2372022c7510eb20af201ed54d069a007c1b483930092159c01e80bb0296011403c80870942122c263842b0852227c281853d0a8a48ac4d6803f0c6217544dd4087803e55340039175011a0f2cb1d89fd0a86154428385050e4640ac25784a7143a5b8c6884045807a052caa6834d003e0da41c9800722ea012402281d1010e07a60bc827d051a4fd41d141d18296074466f808683a3128405d93f12c4615442ea80652821021e0809664808b007c8159605143100f6aa68369003e001c0248567045a52f4223892b0056131c01e803f085610a4af58386807b001c2b3822d003e55340158369088e24aca5e91750092573402281a12c46154425081ea8057021c4f7401faa9a007c015808d00c6001c024930f0079050e3ae93092a5900f61e591750722052c01e8143085a0afcada414386d2091c02f8142807b0f2c957803d0852140a015d54d009200ac00f80070182031c1b48247242245d41a683910296074407f814283a318a41e5800303f207a42df954f0666188c40f897f07a2074428241439432050a0e8c4eb05a61bc2015c01f029655341c883690176001c8ba8247009200ac250848b0286084c95786750a05050e2a880bb0baa50444dd806502864bfc5b4414382021b2c7ab81291ef1019605395da805700ac109803da55e4cecaa2402b94323ec477181292099007eaa6800722ea091c0248567045a150c00f86290796127421384fd0bce188c2c494bd0eb9007e00f954d048e001c2b3822d0a8645d4024808d07961274250842909fe13f403281a9261e15441ec839100be18942ea8c891ffe422c47090ac803f553412380070ace08b422385470a7e01241b4814f055224ac1c88115023600ac2509147098e007c27984352292011c74885d51395007e1b48391088e0aa48ba8247069a17e42a8801f007a07dc0ff8e910c4a168452382e90afe414a00fc5470a7e44740f6801f0cdd00f61c88247042618942d082e9046900aeaa68391048e001c2b3822d088e0da4154814f0a7e45d4024849d079613c46c787d703ee07fc0a193f310c5006e31785e50d821aba003c1ef0036124c24a848d009255341a6919f005602340319253010a4c3c01e804104860824102836925e60cb40a5842f0a0e074400382d70ea21d6416586ae800f0d340e885510ace352c14f80070d2e19a4165855f231507468c182111a96170414f402b83de006c249848d009255341a6856700560adc0e882c92c4107462498495091a074434b830b0dbe19a41d9430b86ca467c30d841f02961d440eac26505ad07461b2919f069a3ddc8e881d5065a07440a5945d0d5d0b26aa680490036123424981ef00560adc18582c90a7600acaa680490036123424981ef056e0b2434b856707664bcc30d83250ca2107a1d9c6770dbd0b2600d81ef092a123402484ed0a0e1544003c00720550ade1a6856706d6460cad187d3042211b41c9830b2d0a0b22015c01b03de1234024954d069a159c353802b07260d9427c402b8036123424a81ef233e01242b382b70d2e0ecc1518285059600aa142c751050900ae0ec953d0c4e168c2df802b2c46547a015cfd31dc63ff484385e300550ece024801b091a07bc353856709f10ade00d848d092a07bc35380492a9a159c90783b30d8e1e9415b83248d8f0d340a5942b0eb247540e886ae8d4f55341b595a312cd19de16587a90ca313342af85488c1b30fc4b28d568bc33e2c836909f214640b484344f9829612541d9852d099a13fa240cf8b1f62048c77141ef803655348cf8247091a012451381ef25da18a42de85bf0b760f644eb84811fa50b26275855f0dd507be513801b2a9a467c1238495091a02ec0f78079011a018c042930f00820b24217440f89a22a2a164c50709f228644dd41ef944e006caa6919f048e125424681ef086623247488a19029655dc16441ef8ace006c24684952a9a467c0f78247241e289c0248d8f07660a8c164cee3213e3ff4843821305910ece24a88d1050b052ca1541ef944e006caa6919f048e12542468211050a10cc2e58e91143207ba142d54d048e363c0f7ca331dc5061e28c8cf68037006c024954d069a5884a5e830b03de1794979957f233a1b1c0c341ef83de0a1404684bb0852122400d954d069a5884024830b076600fc0bd92df0422511428143b38092006c14281ef011a10a42d88387a06218c42ea41ef850a122400d954d069a5884024840f297a068418583872b7a1a4c34b84bb0d8607bc10391c3065a010c023829f04e21944af18a4a870f103c00d954d069a5884024830b076607be1c381ee876701242b3801b2a9a0d34b10830b03420a14263848909421a041d985512bc6175430b85e087670d341b587d30d4219dcb42814f076613cc21a440f80365732142c01b050a021e0438098850b006c4f7424383a255aa108c36b1295021e00a94550076111c3ea8086830f061c4f7808d24a610b4032838c830f16dc73482090c4e121c0c3842d2bd908361b2824283ab57242194099938e3d1200dd54d048e01241a681d5003607dc0ff801524a647048e892ed241e) (ReplayFast.packedGroup 6 0x2c0c8748b0681cb027c01e954d01ca057411e83c727ee28d46aa43c7847a001c5ba90e916f5057601e809f02ba4fdc1e38519146a354a1e3c54d051f1f442b8415d800e05745ad427d8a322d620aec15d21d214645b8415d8ae209f445140e5800e15342b18581282a1d4c5b9409f800e00f42a6954d051e027c11e83c717b203940ae8b08813f0a3c003803d2a9a0f1cade809f0b4a03921e3c03d000e0a3c2b194150ea62c1a147c007007a5534147823d078e103caf78b4327ee145c677440f807a0a3c1e380070ac60d8c39388a11146432c40387f92a4e52621e3d54d051e08f4003803d0a9a15c44518807078e15c445188070a9a502400384058ea62d6a147c0072a9a56f4202828f112215342b183630e4e228445190cb100e1d8ca0485170a322cfa147d54d2b7a00f41474405aa9a56f401e8507051f15c44518807000e153414783c7a8125c0a147c571114e1fec45188070a9a5b8c391828f281207ca147c11d297a008405d950704fa1df458d427d900e59ea0f9c54d0ea62c94a108b76833714645de40e597b2226c584409f8a322f5a01ec4a72a9a10d40cd8507013e07cc4cf842906c61534a59872301ca001cb85808d0079039638883050f2d00f61b4834f05ba03941c882850f3601b401e40e586d234e407296228337129c202954d013e07cc1e38435000e15c44518807069e02dc13e80a71e5a0a3c36894af03350a3e00380a71a72103c0d08ad703163c4a13ec1f32a9a0f1c21a85711146201c202854d011a5b8c3918007051e09f40cd4285872203fa0cdc34f06d20b74080808d016e066c36886d32e3a1c3c1db804f022e0684af186cb2aa1045e08e8117081509f61a78711050a0c1413e428f869e34e4b1081a10dfe49641474405800e15c445188070a9a1012227c70902c110d60f9957b03e6159c00380a7016e14b479744298a2e2e72213c51719ad103ea6a8b26878f027c0038211094e158c2a6856f1146201c1e38581080b502457e43c7a82a2d5a108c54d094e029c5ae9409282a202c29a888508ba192469741f3894e07cc25d8007016e029c79641f3800e029c05b800704963c7a0f4c68103d103760f98bbc813f553411e809f2b7a55ec015409faa9a460c11e95a52b7a001c05b80dd094e001c1b587d322ea027ca4784f313f1037628c8bbd16b228d4695409f879608441ec867d06d61f4c8c19175069e1e9426a8ffd02ea3cb4843815900c2128c06380c1046221cc43b833322360f1c0808cb91f160374017809f0fc50f1e1b5834f0f4a0f1c0f886e10b72170cb1e85e087a3145cb2b43b385da1afa0afc5c502bd0e360dc897c83a3483c0e84211842245d21c3c341142d0a4e14989b086cb001c377433186ca1f8215ec36105790c961aa88c08347001c0d1430b8e7e24fa179c40d25810b260319252857f0904b6042bd822224ea059c37301650ade1a288b0803f565c00f85ed0eb50aa61ad835d176909fe29083cb0c3e56cc13f828d941e22d2142d671295e5ac433082a70a7e107cb1f427f8796148430f849911560e3213ec5930f29090e5bc80891a2908d614f863b29d508164aa889b0c9e14d49c541f780fe26ea040c2e3010107ce69585811a6507c61a987150f7507be28c85630ee107ae28b82ef0a9a1fdc3fd8883114e4f6a0f4c8a32736229a0eacb750c8a2dea0e8d1d10c41050e123834d060a5882072d3f100790366afb852a80cb06ec7e5402b8ace00aa024c041077d00f6a5e967f055100ae6c784c70a5a426200fc3cb2b2e05d48fd8634800f55344c5801f000e0124aa6802b069a023401e8063116a052c21f893109660f2c929930f076211e4104853d0ce2141410885ed222e277201ec34d06d258e4a5e814f1a96046c96f923d089e121c632930f013219c422f846b065a0cc42a481f1053d00ae00f8007009255342b3803d0cd60c941a68369072600ac25b96730d2e54f40a5849512720194185861b1a9628140f484cd0412118c8158fe9204a40d480e82f31f950196296862709fe16f4504403d803e001c02480870966581456884af205500ae0a795cd022a046c500401f803e001c49888e3079612ccaa68247005622d405783b1239a11ec29e865f0ce2084435785ed01c900ae00f80071262238c1e584b307b25534123804909aa13b42838391233e02ec1b4814b005612bc568821301fe23d47bb402ba10e26ec7fe904d2aee276a00fd54d011a091c0248629000e159c296801f144e052c20282132b8258d200fc5670a5a0da41238629297a053c0d08391022a046c10985cd2b8202bc4e540078056052c01e954d069a007c00391750092019406c8cdf03a2018c929930f11da082425d81430db90746015954d003e0124003803d0296019406c8369069a12ec36e86db20561854165953503e6271475a40d9869a0da41c98d4b09761b7436d806d0b72185402281d505950196015814b007a553400f80070092159c0328d5b0cd214f436d848b0a5a13fa032c01f2a9a02342b380490056052c202834d06d20e4c16c800722ea546c0f58cdf03d20364815827f0916228c452942b100e1fa4391806529660d841b18a6d170e2e4430293ea80cb406403295e300fa17ec9f581d083d75534a8d801f0ace0124015814b017600f41a6836907260b6400391751a961194815848b2856)) (q (ReplayFast.packedGroup 6 0x22844498377039e54247a989230e4605ac05395512cf63d9447284e50a72117422d863b074a5be4189ca8d051e2fa20e7c0dd2b7a15340d1850d094e15842b588a3219a201c450884506ee029ca4c955106220c4c07981cf08f2260c03e8367112a1c6a23cc34d08f1073e2a681a30a1a129c2b0856b1146201c7b2967b039e30fc243c347151911e60bc82ff2601118e03e968e87a30d443d394af1896197440e436795421f9c54e41cf89a230ea0bdd0cd100e577a0bcc7a706a2436c0e7837104ba56240bd817905d616343e789d525150d1e17e88a50fd2229c3f5860121e654a49f542d184ba0dbc45981cf06a25624168432f8fba223a15cc91726150846286917a82730c6c13a4119a1b60c0431991392ab9037606e954c82270dbc180825d2b0e0d44ac482c1268e044c08c810922a201f409c80f3278e0a5c197817912f6436a06ec0dd04210a3e088828e8423035c1a380b704220ae405384a70a9a3cb41b48367060a35d479186d1295e05942b0850d0ad6260c451812f100e55421b3c4a70a9a11e440388a3117615c428b84bb19c50ae625382b929aa2d7215cc807114622ec15c43478a9a068c28684a70ac215ac45387fb15ae01f405380da84771cdc46740dd894e0d1c06e80b70a1a158c05394151e5a3cbc98e8e6300fa299206ec4a704760da406b80dd039a22cc104c0c90ae6531a06ec3470412158c286854d0ad22284865939901ba31cc2c08b8a81bb0d1c104823b0ac614342a685691146201c45090cb293255443be831101e64ecc06e8c1f0b022e0206ec2ff04ba332c06e423b894e158c1a3850d0a9a15a445090cb114608ec12088070ac6526418887cb0d02214211dc2090a9a1d4c6968581177d082625383470a1a035c2b3823b011e091c1a696211ae2158c286854d0ad22284865939904121e3c81842098a1a159c3af852721621cac63a408f848e0d34b108d710cd20dfc66f85272bb204040e78f8d0d9601f47739455011e082211dc34706d20d9c1e84077839a4ecc3e283110d0203ec11d863b00ed0f462b1850d0a9a15a445090cb27320f444b187530efa2fa21e8c8a121964e64451880729321d4c18893b3191d0d9e1a382470ac614342a6856911462284865837f100e52643a983112766337c306434781ae129c39381a31146229c05b85fd100e1feca718e6329aa0d1a168c3010e22561c47382c10b1a4d1a167c7350e51090e3cd82d1059e184cab841ef86ba0d6463640d7807a5532061d39d17d900f60f7823d000e090c06b803d1a222d4425785512812029440587fb283e2b2a01ec1ef007a090c06b8563000e0d9c05b80c3282a0f42147c07d05ce04f2061c4a11b1e032406183cb0a42565c49596ab141e1a944d241ef807a035c12181ef08c612bc894828e88c744a468841ef807a090c06b855108c612bc2b180072d6a07ba231c563000e10ee68682b11695090e21d84a1007a0914b5a8242887710ec01e80d7280233ec3038551000e158c2b788a3100e101221dc03d280210ec147c00701ae2d444fd8551051d10ee01e8245000e035c2b1855103de15442b788a3100e337c202d415081d0f1e9ce8c0c86af4e7460a41efa82a2d340f78b1e84870324249422da97a0474b6683031301081627d84f10f25035e01e912901ad07ce17482b481af295c253850501ae001c231821081af07cc282856702a6001c5ae803d0a9a159c39388a3100e220c053949901ae1174188843b22ca1a0410240d78c761c9c45387fb1146201c2a68567014e526418891650d02035c05d822d0a7e4fca102c0c9045907ce282854d03e602a4102941529aa14d42b1880b06ae35520f9c0070a0a07cc1218cb30ea62cd2121c007080a0f1a0f9c505000e19ec2a6803d016e07cc05482051e661924b5a8c8b1aaa07bc6a941f3800e00f4b5a850303e6158c40384870485127e06483d3093d1416003803d0ace02dc0538153048a3c7a281c54d0ade228c40394d503e75c0c0f985192cf62dda121c2431aad09fe19c938d063209fa27ec5c30b8e5c7227cc7632af513b63bb82f123c5128e28c8c2089271a7c6a7448d900e121e451971a88f34e74a6a8b1c88db0bfc15f446b83765842232c64f1aa909fea6a80ab1c1907a64069408812f08c485e8096807b07a4b69803d000e07a457d954d04fe28742328bb5047a2ec43e8971a88cb00f40f4827f143a001c57d84638ac6505213fc03d03d2553413f95bd176909fe2b18463007a001c0f48afb282a128413f8b9a88c7158c01e800703d22bec1588bb083d315440f4445f895e16941d541e983d200f4aa6845f047a33ec2c58cf488bf00f40c3803d03d2001c5a293971146275c2b84435a8122d2a0f4d54d2b7a001c01e81e919f6158c5a28007016e0294a0b94150a2e128413f8ab1011a2922207d39d161d0f460038b4483d3001c05b95bd03d22d4468a80a51e3e0e44a6e8aca83d30d8c0f48563000e2d3428c9421299e5b8c58f8b0f0e4600820f4c563282e5054a04850707a212840aec92f1009008608e802081cb0e44791409fa73a2dfa01ec4a7007a1534aa6809f01ca0574054820517a2192420781eb17aa2e9411e8bd90e4e229c3f583cb03d21aea207cbd10a9a159c28c971b2822228c4f080bb11061a0422e843b045908162a6820482bb039404f8007007a) (q (ReplayFast.packedGroup 6 0x4334403850d0ac209ac63589990f42505ca55967928be435458f809b013a028c07a863b0b5a24845c48a9500fa05c447580bb017a4a2c00487e3021256f446d846318ce1c1431e84c9087a4c120b8c4af295a319a04fc0a901ae1544080809f02d6228c40383c6813f068c37d85fd016e3c1203bc0570152035c03b81712a121544678856102f2027c67b4179993e1e9c1a990db22ea0bfca5886370eaa0bac13881f10b8a55720b8c0572a1202a406b8567030e149c08094391f190466ade8056818709740bc835102f501de03b954c813f146417d88b880ef546c05480d702ca05ac45180770696097417f93ab19f101de02b95092a36035c054816502d6228c403837106ae4e7460b8077182612bc1a38a8280ef201c03b94f5161d01dea5891750d220bac11882471ed20b1c0be8a83251622d4b02405780ae02a467d405780ae01dc05480d7013e0252047c50d0ac60d8439b81eb0a6252d203bc11902e2143402b8077011e02a41b780c306a609741808c9f0aa228446ae8942818702a42a8856302d6228c45688070fde030c44e835d18260cec40c417180ae02a42a8816b1142432c67b82e1193d046602b80770ac6023c05480d719fe32842a8835d067605c448d88691a02303c5d594c706a609741808a1080af035c054805719e2027e2a8816b1142432c9cc8c6080af0f0c03b808f069e1e942b180a90422015c181855102d6228445190cb100e236404f82d10e220464a57409f8aa2027c13984af0809015e2a880a9042214342b1816b1142229c45290cb0ff6209c3f588030fd2236411d8057282e2d1202bc0a908da2ec4257805714e108ee0b588a12196236445188070a1a158c04f83570f8a1a040649177282e103a108c5511176228c403939d182608441688434842322ec45090cb0ac610ec686846d14562eba03bd51b01ae02a4047816502d6228486593991146143403b8cf90422311c1cb8c6684234334403821111b20eac1cb80c3172a2cac12e90df06a2000c0bd421199460cec8bd407781ae02a4047816502d62284865939911464334403807718d6319ca55889728be236404d8b1f0c7624845c440778152023c06b816502d6228c40388a1219601dc687939d064a236460b846d176501de1b480a902d6228c86688a12196084446c83ab00ee08ec1a583668477433405482110756201c207834d013e090447e407782d6228c438816b1146201c45090cb0a1a158c1ab840f299e2dfc12080768423201c21a939d069a206c60941eba732044411d408f8aa2023a0ebd5cf03ad023e06b80a9011e33c40b588ad0fde07ac1c182f7159507ae19d8210811f154404783c30152035c2b3816b1146201c15c83c72b9e07ac64f42b9878605ac45190cd100e2284865808f01520ae422d8ca9194e4e6486a8c470dea06a422e432f8f460d8cb7188530e621cd4197445b86d2258c1a5816b1146201c45090cb064a0d9ca55845b273233ea22dc0a5163d0c96a048b4e85730f0c0b588a3100e2284865808f0152030c9ce8c19182e4e645ef837f08b5023e05483c305720c9464f816b1142432c0548cfb01ae159c293850d06a602a49cc808f0e5628ac858875f05fe20945d4408f8a1a158405480d70ace31a4047941716990c9615c816b1142228c8658807219a0c946548ca5194e28aca55945f172a026c31d890708bb53d4595432582d622943f488031146433440388a1108a432c28683251a2a345cb3c90d501e61bd46228c6d02221cbc174813d056a1dec0da95da864b43344039399064a4ecc5158311028a051c079809b08ba31ac5d9846d131d117607d90d50c761bd46228b89120e53d458f43258696344c40d8c68857311740b588a3100e0d5c15c816b1142432c9d983111456228c403850d0ac24e740a3941716fe026c1928b0e88bb05ac45088a32196201c8668357273a306460b8a2b06922fb49ce8147182e2dfc04d945f0c76248422dd4f5081d0f0e06b80a919e10e3607c82f5186d0d9e180895685734e7460c429381f230da118c34d0dc907ae1b4834f0e220c14a578d75219e1b3c368825f04c21e543ce80d9054e14942f98433119246c414e41d786a61c44a57830104ba433a0d4c35106de0c0412e93c711ce0a64ac4958705260b0415c416b8ac222fa06ec69d22ae440a054d54d06ce06a406e8377094e035c2b395091ea602dc05c868103ae52b489489232b4a1c3c27e816b2e3a18ec2e281eb0a1a08c40548f2d1e263cd47928f311e1a3cbc26385d700721e241ec838d1e4508c625389e116ad07ae06e837706ce248c06b81a903ae1c3cb8e85c50c763d4c0b585a32a1244a4ad280b9016e1d9c25385fd1e5a3c4c79881eb1e1a12240d783c31e4d075e253854d02ca1584286856b1146201c0eb823086cf06a41b3850d01ae159c05b852713f108c6b3d8b5a83af129ca0a410d821a08c40eb939325150d9e06b85670bfa02dca4f81cf8a4e3cba0d4d54d01ba0ddc25381cf124e00ae8ba94b10bda0d340d1850d06ee035c2b3852721320d9c015948f1e9a0f64845845b2aa606a222dcfff236e21cc88d845b0ec254bc09086e7077e46148579073257e3e3222dcfff05460eec2ca82c724ae1eec2e4868e86cf0d343728d71011e47b20e7c0dd0a9a068c28684a70ac215ac4528803114e1fec4518883100e) (ReplayFast.packedGroup 6 0x97c1a386f7152e0444397819303e5097e63a828f15a504ee639828f15a10436088872f09c9021e1bb830523023d4c1ca8741124602343e389cd2b0e560cb7c825f236100f6010954d295a0cbc1a580b929621a841ab82ff24be043401e94b10e4604ec257902b0966021a09dcad118e6062c09d435780425534a56834b2ac50cbe1a58377060a54c2086c5ed06ee043215bc9d3155906c628583aa82b70d8c2a894b5276e1cc439a868901c1044e39585512dc503ee03f84ab01b50086010805681c3158c2a8856d1146201ca0b967b0ac615442b688a3219a4edc3d1834901f61ebc0ad88808043295c010811301c206c4197835306ae068c5b39173038e18ec15b4357822606c4a6188a3100e50641e38b5c865f05941298d348363159c28680190aba0cba070c55106c603841ab855d065e4edcb71868706e21cac0d889c11a550dc60d18b6086af0d8c2b1855102ca14349db96e30ada1a1c3958737114632bc1a58d2d1a560d9c63940e18ac603842ae9417065f5ac4a4f4113800e0cbc0898b5d0aba0d5c2ae8007087e0e5ca0c863b100e228c2b8836b094212bc67592992bae5a74471435791220e5c31d9716865f001c0898b5d022634d4a788d2e8227001c2a881130363162c5ab41138ac6505c2b194150942141c1b185630aa2162ca0c815d084d00861d08a57004206c40b281131a6a096e286825386921544a6188a3219a1ebc37a88072cf203cc4528803196a2b5c622828f18f1044e1b187a30d6211242a8816502260d2428694c3276e5b8c07d88a30d121a2c3988402822705941b184b70aa21434a6193b72dc62294391872b0e6e200c340940b13e2031c1298d3109c64c341238aaf0226313a129cb3316ee2c94182814b261506c61d081650ac21434a0b40e182ca028428683630f46071c1a2855129864edcb7180fb1142228c45686890e6e1934424880702b60cbc0708144814305942b0960d282d008652b800703621d9c050827d16ba1544b7194210e462c840108b2c8143295c0d883a1096e11240508d35000e12dc65a839f06d20d2c052880711460dac66e88e312620f2c05d80970d261a5ca4e953500f2167c20f40a1838e0d143b384d50aa21e8c2b1836304a64edcb7194210ada1a2439288a1114621244038147028a028407a87dd04b621342659304836306c4699800716ba24644cf890f07420f4429b8357038e0d14a0c80a52aea201440588070dea20b445181df06d6059c64e8c5f06960c14abc435786e202941ab43d1933e505a0d8c007096e0d8c0d88b590ac6505c129c5630a0e55ec0ae94188363001c1d084b70892243c48c825307a22c841a483630ac61e8c358855103624edcb71856d01f61a2434587331146100e866815b0f5e16b432941b1ace2243c00385072e1e0c14501808d2bce5c2c20f844b031603fc7508ff12a7e06c21e8cb4100fe12ac4ca425392320d8c2b187a3000e0e8425b81c707a2505c1a285510a0e5c3c1a5830503d255d450182530dea55621e8c90f07a20c14af3840312523172201d417011a59c400385072e16280c0c580ff014a107c225953f1e250f46b879416879314345db43c78aba19cc88f43c3963253d461f43ab8e5652d21d0c3532b410e7ea7a8b5c872f071c15b438d8aba5ac21b8c91919dd0dae28b88ca86af01fc2558982867309541af883a864b0cfc2aa80ab063657ea175cfcb27024c4c9bf82e9a066262475a42e1836a3ce2168c5572e310b3675d8ebd07e23ada149c2b505250ae619092ca856b0ad450a8170856b0fbc1fd83fd1d910ace76e95a707d23b4a149d7091db509e60918f8884eb17b40b0404585ae16ec022413b9fd24fe481d402b81f204ec01580bc83c358643ad41dd85fa1804481402b80561ffa0edc35906720dec42c80f904aa20fc4038145028209d413c853303ba076c0f0428188064b8a139c65b0cda0baa138c2e306ba2cba11dcc4b06aa52a449383a1064e08ec8b8844f0f7508ee29e865d0cde1ed416686f284630d4c10042118c320b0a0f8c5b5093507ae30c86650dbd065e38682a6815702acb0494d483130624402418784ba0a7a0bec0a51dfd05ee24184f482f3269c4364171a0ca42541fb8edc817b0a4c9ce40a9871a4e7203bc0092a9900ae29887f0801302a42a88009078614340b588a510060a3c56040098152035c004805706d6027c03b8c630ac21434a0b8171163e0f44015400980ee015c05480d70ace00642868009017a05e465382e3073e52b46874179815201dc2b380d70032002405e854f02d622b43f78c01193d02f6286856118d6311c4d188ad0fde53bc54a40098ace035c00c850d013e01dc02b80a92a3605ac4528803001202f41478ac8817b159c06b80190152015c03b809f001204442b0850d2a3605ac4508893017a3d4c39184e50992139c1b58d7501720c143b388a51006228c8668845069609aca2f90d5275616b4382825311ae22bc0bc82e7158105e6391813d1f460a0415a82b300f2015493982130bc60d7c0cb40bd8152015c03b809f0ace035c00c8009017a05e417482e7158d05e6286951b02d622944018111027a228c86690d528be16b4403967901ea52ac01787e911422114147809d00f60f24563891f0fc618f439786f727d6160c2eb82b4817b52b402b4009aa3605ac45288031146))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1b980c300e20284196895280e309ac003837301b201c42fd856702a60d2c1c98033071a1a041118229129e54d428795190b7e18742de921b050a11ecb8584a10ae2228c45388070fd61af457694f514d5030e038826b000e00cc061837312a61c2c389839d0bd25952061c0330e161c4c135850f000d01c61358007019209ac00394c70ace054c1a5803304d6001c1b980710f3a1e542799137024251cc19682612b8a08fa038c0c300e249540d385f12ca9030e019870b0e2609ac0038373018646140c287f30a1e08fa061c70b0e260dcc090843f0a1e254c24f839c8143239ca39409780960a7a019c077006609acac68006806709ac00380c900ee09ac0038033298d00f612e834b044a2da2019c03d0066135413580070ace149ca4f80971c72437c2b3815324be0cc4111888d043d025e01984d5293e159c293803d04d6001c9c981211ea2054c94882411dce02c44bb403d806613543204033aa9a00cc01e826b000e00ccac680d680b7488436e40338ace068c01980d7016e17f40aa81ce806755341a5826b000e025c0b2855d0f7a4fcc38a870d0192059432d81610b9e159c29381551ea200cc287924880671124233846f20e63cbc01980cb1dce0234215841307b242a4845944b00b64ae204bc26b000e0324aa6826b000e0dcc0a7811b297a028489480c3012e0e4481840c391c655ea04bc097209e030c85488e30c51030e0de81b91dce4c3c7ea40a18ace06ca04bc551012d027e1468436812f185c56940878b1216143b2406b8f4e499a01ec00902c900869a5816080331b6c36e86130549003625b92e280135c4c08c4007801a2e04010803d001a006402b8009071a0d2c035800706ca143405088a3114a200c5df8367012d01ae5df8bbb29e22bf200cc077001a00f40108009010e0cbc004c00900ae002404f80c30032030c0508bbd0346228c40388a121960d2c2a8806b04ba0bfc9d58bc127660c440a28147177e03cc04d855d0ce656e4980406b80d62f02061c5190a1a2f12050c571095e22ec5e1409f8336001c00cc09f0ac62f4c58484af2832203c5eb88ad2e35002600485670d0a028400c850d01de042c2a7816b1146229440180c3012d042e3428bbe81df159c00c850d0ac2027a050c00703360284070c4af177502862b888a3100e506457e409797160a3c539403da95a003452b80211702015cb898bbf0a9e159cb8980a1003200f40b588a3012e19ac123970505fe01ac12d40978a9e05ac45190cd100e14342b0967921aa03cc37a8c45282e025a050c03d000e066c5e08563013f505c57e409796122c144de8af6807b159cb89803d0032050c1e48551012e028458340978ac215b4451834b04a60d9c035c08f171500f60a1891908522bf4a0b80a50ac629ec5d384ab0f7d00860068a57172d00360358021001a068c1bb80772c7222ec01e8097013e30ec61f84af090d027e1bb81a31176228c4039679183e308425783470d95025e0d196391176229440188a3100e1434a8483130a1a59e4365828f17c101ae03b802100d60034aa68685007a2c4404b84a3013d025e61d8097187d027e22f8c1e80d7008452b800d007a159c04f806b0ac2143407080ef0d0a019a077c54f02d6228c40394f516210386a0b8b0a80d701ac3428d7d17e101ae00c823d16162fd4a788bf8807b52b4006c02114ae003401e81a301c230941b1893700d630e2070c1a3184a0d8c07086b100ae1434b89811302b630fa070cbf700d715440d8403d801a008401e806b188230f458e8097895e1234a0c406b8ac624dc61c82b1162d00f6006802114ae00f402b971317f62fdc0858b0a807b309425183630ac61ac4033854f0ada288c451868b0d12201c01e83c280cf505c58d403da96a1c94070400d8042003401e80672c72015a033c3650a1a01ac257806680d730f40ad8c3a80cf154460f8581184900f652b802117de003401e834f00ae00442ae87bd030616443d28369087e019c2a4818109660f34a428097066603bc1d184d30a42283a033c021001a295c5f78369007a0d3c3d280110aba10fc2c887bd0a92060c01084ab0a2e15c4452880300d602ec0a7806702120b64b704067829e019c8d6879a83071e34125962080d7145c25581f680cf053c44685ed22122b6201ec03d0042295c5f7800d04962a14033830300d500f6010800d00ae159c01e87870f22092c81885170a1a060400c86990296238a0c0c5511816162c602412f850604bc0948f56807b092c5429381007901ae1759033035e11aa033d03305d606e4809403d9f96404c0d581b71fd23ad4033913c801b295c0108bef001a0d341b482470726015c260866b096e59cc0f5895d0dbe4b0c20f83bd0f1a121413392e3052a01ac205400d94ae00845f7803d06060da41c88057150a017c00686312c46187c046403d8042015c02f803d1509017e99d893913e100360b3818103060bac006800f0b120e2c134805e82773a3c76081251cfd017e0018587030500f601e9313011a187c02f403d81fe4e041094021aa9a00f4010813b295a01dc04381a3295a0ddc45d86851a6234b4257834715a904ee2a780212a9a52b401e8077010e068c286856106ee15b44518807219a030ca55967921aa517c051809d01ea16b42b0854f0a1a15b445288031142211409d84af0c7a) (ReplayFast.packedGroup 6 0x3a7215bc2b3007a0fec1f18ed6807b0ffc1fe803c85670accad3840107d6420a14bc297056d061e1a8818681170b644d7808b06290c4e1ea83cf0a510c16277840928c50bfe17b82fd05ce3132175d3612b590b7616e82f705ce311a16ecaa705c62a5214bc2fb05ee0b8c54f4215852e085418642d9935e0b641f983db1dad0b6676483e720bd02f69e283b923fe1f02015c02b0a5e02f2081c4cf02050a4e2ad882281ef0cf41ae856505ee03dcaca8839052647ca167c2fb10c109f63008d5929dd046608c824500ad05261a2814903c9046609d811904f904ee1238056823307dc008813b067e05a405280f905e205044058809105a210408c42bf81b642fc0a042b589521eca158d0bf05dd0a769b084d2822715649714097812e0a743248112853b1194688429984aa03e4aaf42958b7a170c36f40f1899e4fd40788321040d083e2fb820e852718b437185ad059d000e0018424851f000c409428d80065672142c00322450a0e0018a4084fb000c580427b80062f3a134c0031a15098e0018c5684bf000c643425b80063352129c00319e509460018c708497000c69242418006349a11ec00316bd08e60018d3a846f000c58a422d80063042114c003183908960018c328447000c61a421f80062db2109c003169108360018b6a8413000c54441f7800629da0f9c00314d107ae0018a9a83c7000c57341d980062ba20eac003159d07460018ac2839f000c55b41c980062b920d9c003096106c60018bcc834f000c69141a3800633920cfc0031aa106760018b6e8337000c6734195800633220b8c003180505760018ba082ab000c59d41479be206ec6b140bf817e1632069c555014e034a0a2c5b9249d046e3d487ab02c103b630e83771245039e8b0823927fd038618f931e81af01a41eb40c589224d82056c0031a5102860018b54811f0a4c0aa808f02e20fcc837408f87fe5b7a03bc0031959019e751900b01a23c5202bc00301cd009e39f89108023000c0ca400986f2069a003c6470c8a2caa001c003000e06cc0048011000e01dc2b180270f5a153c60f8057023612bc06b8b10804f01dc2b18011004e307c34a8b110a1a068a02bcbef0142307a013c0772a9a06cc02b85630022001c06494c7004e068c04796b511c600c405684f724ce157403340ad8366015c21f85510022595424c86810942282c5f0408fa82e2c4a013c1b300ae158c008800709aa023c013806709aa02b2013c0c904121c044c9802717d102b61a7855d0f4a10fca6380ed0f7901de00881b31849004603b80e1002202b406280770a1a05942a88563000e134440388a30ade12bcb22842681af0e9c2b740c5802202b403b850d02ca001c0d99645133d0046aa680c5069e02b428681a3002204040a280d70aba1ef437a84d101f2202442083871642066c54b41458a1a068c2b3859901f2066c5a94011800e0d3c28385672d9a0c0c11682410b320b7403b80110b22163c3a4819f0f360a144d2808c818b02b4286807728de001c2b396450289009e0e6834d041a067c4e68867004d02b60ae814700ee001c0d9825102ca134440388a30ae212acb228cdc804f0db40e6834d12420ccc05780ad04c603140ce8026828f051c0aec5630aa207520a3c077000e06cc128954d2e26134440388a30ae210fc0f184af0022051c6a140fb86e616340cf90fd03920b5a070d58d000d0026ac68056800f057400380e10362553400481650aa207442b184d1299e201c451856d177a57bc21440e181f6158c00385511aee0574070856e82bb55340ae80090366015c25b80fb06c6158c3d1800703b2141c2868517034605942688341100a432c0e788351672060c0e3884318a507662a880fb0ac6001c0eacd770ad9057607d800703aa15442b194c10a1a141c1b583630b1615bc66b8d1b0942057426841d59aee001a07dc00703aa1eb40d981b1034605945ae84d1055e53c4052880b1a6634bc3fd95ef01f633720ead54d0366015c0ea97131a6907560d98057000e09ac07c810103aa228c0ec81b30ae23e2c259899e83c706cc448857103b312bc69741d5900e13420e8c1b31781073e28384f8834f0e6c89481a6837b0d6ca9041b3aa9a44a40d9868500ed06ceade8007036606c40d18165047a1344157880f11f634ac257889704fa265a0d9c0072b7a06c40b2823d09a2201c4518d2d095e5c6c69841b184a2001a0d3c4b70d3647a4a5495b70e760a920cdc34f04d6076416e816905e23d6c7ac419382d2078c0ef863b063609ecb8e410b821611da0c2c7a31085060e08e830300be48ca0c0d0c112c105e63d187a11aad05ae07c8bee821b144c086415b865a05e2055c3450155017eac6805e82ab141c15a41478d56127a08bc36f022d0516abd8eb082870d3c412413b800e2e1209cc36d046d046e611899b183d046609c81de8227191c68b410b896e3f92077d2fb03a247ea06ccb2b0c8a2cca050c4af0aa21be204bc1d516a1000e001807680e3232404b400384d6001cac68002807b0f9c84440338a7a4f02001c26b000e44a41358007006601c41b98567060209741c7815306960e4c914851501420a64001803c81971e2c14e4071806601c4182954c80cb40cc0328eb4818704bc09d407184d6001c2b38071057e054a038c26b000e03241358007298e159c0a9834b04d6)) (q (ReplayFast.packedGroup 6 0x75c0a886610caa0b043cd85230a3e56143ca879b27ba069a0e4c0b71e0639d47ba8f6f03630fe409b41a7811a02dc08081a1034e1b2c7818e7500fe04da0d3c0b700fa05b46748e5f22fe32dc09b41a183420bdc1788bee83432a141768aa882a702ac3348667034102ae05593bf036102ae02280ab2e26008436a84c302a502ae055911d0ab6069a055c04501561b541a784bd02a502ae05586d30392054c2ad92dd0f1615f20e4c6190c2607240b080ab008a4fccb8e824507120c0c29f878b0efe090c196863883931c24185853d0f7102aeb6680ab02a500863098619008a26acad0870906460082055c045097a1b6a022c7ad0d62011400180ab03630dfc0a940ab808a02ac0d3c7ad0d62000c0d0c1d7033e040405b81811e09067e07c8228808b156ca5080450d821e2c96e40458a464efc435855b034226ac96e87bd02021b1418f819f008a195c09b80b71e01067e24a85ef2e1a053a022c523034226ac96e9585033e01120d2c4bd0005067e0cf81a18e121c3c20f419f8d860676b8e92dd02a50666acf8cc481cf17d4073823b096a0664a848c5306be21ac171819d03b6246c2aa8b36833b2c34a688bfc833306640ce823b16510676a848c53033221ac5f5825506be156c0e3883d070e1bd496e87bd063e47848b387d30d861d0464d8321146a3252073c19901ce44a45c940e790d6156ca8491290d522df40738af88327253459b40e781f20cdc05281410766202c18c90d7032620b40f280e70c7602f638792dc815f4b8c05780bc8337195cb3c8c0883270d641ae8c5e831302dc7344085810a0234034842e81c34ec40704185843e09a40f181690649060e1a488f906f9000e00181528303029c05282128007069c0c0825f295a069c008822304aa0d0407c819f06620d84001827b03060c743f681412aa2026c05282690e9a087a0c1c1a70022088c001827b023228f2001c19f06c20cc416f8255068203e40d38183043e091c1a68185038a06240a08805108a0af400182388313087c04d80a704160a14134418586820954198819f06c2060c10f831d06721fb40b381412aa2026cadd8268830702940e38c82830300440d3818104a2356c2a58d710dea08a48868386830309440d39713030208dc1098f65100a2114ade8003033a0af411e418180b6069cb8980a5016e03e4478403d85660adc01e831b1da905d62c4890482df05bc17882f5039105be10482fd0449056e2ac92668287000c04a413b8bba49ea09bc0a7198904ce07c8c1e825b3bc43598ef2822f331466b90e919b5035608086571ed9024e04980d5025a04cc7ab40d583963e32049d04f1ef2049c7d1407b876e171c1024045811a022a001c0110452004402280d500060bc4049811d0e961a64022834902a6015c0c181cf00f6074206ac0f9022d000e0088101008a1eb407c81370006035209bc09301f20044080811d02a60c0c3a5869904b601fc0468e74822f1eb4001926c81ab19fc7c940938126094c022815306d2016c12882df01aa03e41d690e9011218ec0d3805b008a09449f4880910820e1c37e825505be0d0c2ab80f904ee059c40281530f4256f407892c72bde06c4106833f108503c60cd815506c20d1a06ac0a727d2202c3fd84a500fe0354a8e89868127015c08b8011020212dc0a98369048e19ac4ae80930816005c0788bcb0dbd045e02d80450aae02841288d7303a9031e9ee89b880f7526405382b0808b0114129815300f604ec03d815313160044b1c822301f2015c25b866b00be25740808117051a3d72049c11513cd01ee022807b014a024a03dc04500f6024e10f82130156015a03dc07b00ae00440558093044502aeb898152812756341a280f90282202c41681532e2609ec0e381df02d2078a03dc345008a0044134822d01f205044058809105a21040a9819303a1011602b804500b7004411440458aaa011403d805b04be087c6b981e280b7112405b83412932202c3fd88050aaa029ca56805b05de060405d809302a602ac25d81752b2e3c6436293f2815705740cd815504c6071c0c240938682054c12292c71b02066c13183610311016e2508093298e054c0a182450d3e016c9f7409386825264404880301f2054c1b480930176033c0a78109026e0b7c17881ea812752b41a7809280f701142aa80a701f20d04b5a94bd02a6574c05d807b069e0604049c4a50942526440288330aaa029c069807d03ee07640f981cf06c6071c10d814907961a0431d9533223901ee1a09499100a20cc4058555014e03e4141827b0662067c10f8363038e05248ec80d311fe07a405582170c86177403d844d04b2095c049816e808b03e400880c702a60dfc12380450202000c33f8f6a808b054c123834d06fe00443348d712c421a3402240c782a6580c1a09499101221040088247018e097c13d8387000657bc0d1808d03c60684a8540c78682526440488411ae21bd41c38250808b091cb018369297a0474063953d02b60694022434790920cfe1a682472af90cc63d187a1033d0cbe0538c9e864319b434142cb8596092218ac24f204d062616f825503124e7211ac35129fa22a437a823485c33edc77781231f2106ee3388314835b06ec7368f41035a3cea0ddc1bb1cce06bc73241bb83760b8218dc2b707ca3b9218ac3af23bd0b667e99015175a) (q (ReplayFast.packedGroup 6 0x54408c8391002205240c28011000605bc07241498452029c2a981d103e603e40e3864f0291074611482f11e4506160f1822305e206120c0c151047e091c0e882130302090e1a2882f00b508fe0a88118847708ec14d42318f3a1e6c11886dc847b0f5c012423b919a556a11cc9470a461f94262862f04621ec20f2c60105fa1cac0ee851306321dec0f2883111d108de2f796fe842f11cc10b42318dce09d2116c205196108961a482b481c30ca418f80e0843b0f64305421b87b249e210cc3d90751085e1ec83c483670f640d9400987ee0022106c6030011082e1fc800884130fd40044207894a0022102c51b001107de256800883d70fcc00441e987e200220f3c3fd0011077e288800883b70fb400441d987d600220ebc3e90011074e1f38008839f0f9400441cb87c600220e4c3e1001106c61ef8008834f0f7400441a587b600220d1c401001106861ff800883370fec00441998c0a00220cac5ff001100061f2800082ab0be413e413b87ca055202cc05902750516360814483270a4c00841738462004205fc0bf2de905c6435801082bb0b8c0ed4155835e05ca009c11b0025054e08d82188273046c234413785ee0bb41718a7c823f0fbc00441178972438c41b407f80fe0022083c0a5014e2bea075c0eb0ea2462c0f38443023d03162bb80c481e3009424a86dc81cf03141eb4081852202047358efa81bb138474040d580c22082047c08f08720022063c51319e102fe2ad8010817b170c8d2400183660a3c44580012911022e331808b054902ce75c8f9f02463dc2045c11b2d5d020e17f82968103033c0668e5e80cf020c004403d886e00f400440258866022c004c0250012325a012c1510022015c0b8834101f200943d093e9055e0eb4402880b1012336431d882d1082019c0408c5301660464a2981ce81670c0c0b8901305e2073a040c05702e200943d093e9100a0abc66c80f9075a18ec404884100ce155c6b981ce80cf0d040aa824706fe0d3462982550532059c078820701ba0714421815c804b05c407c81a32e2606540e7808d014e01f47318e7f2ada57e2004c06719ba009466d808106b60cec1c0885904b61db400480250d62045a012c25b0ab61aa412d8009017a00943588379049a02cc66c808106b60cec1c0885b0fd2141c1bb94b1017208c439182fb0ef6404c300830905760a8c162928b1fd2125492b9024816721ac06a402581020d6c00480bd0d620de419d8381004a0934b1c80b2804b02fc66c837904b602f4004808106b60cec1c0885d0fd6009462982e50bea128480980c70c76041c35d40c78ab61ee488e828b061100962fa84a10ab61ac48c19369004a09bc3aa80950d02093435e86bb206218ec3bc87b920264a247ce84db0912409205fc0e704b5020605e80090d620de4127960f14dd002666b8009010204dc05f825a8013335c09b825b0012031a09bc13718a602f409c8153126657d45d14153817a019c4998ba6827304dc629806719a257d467a413780ce0cec1ac800919b20b941bd8859100e567c66894ad19e9002605e80812a12314c86b833b00120b8cad58cc4801302040048cd6817b44a4040ccdd00cf04dc033835d04b6155c862808115f2453c49981928103019c09b835d0aae431405e8b3d2b1a550c59b406780ce336c09c8c5301022164403819910b21db412d413984b6068409c835104ba054c66c885f10b2201c86694ab2cf2517c86a809b01e618ec37a829f03324d94485415382a604e619e813900ce0d741c08859100e066a0d0c0bd19ad054e1a8833d06ba0d9cac7413990ea04de0338cda82174efc4d5855b0215019e1ae825b0272019c66c813705f62054662413984b602f448e8cd6815f19cc1aa80af253102f605e80fb10b2201c09c825b122a0cec59c821d173904e607d885904b658e43b68cda81f70cec41440bd81f604e41ae8023017a066209cc35d2a86333a07dc25b00ce336405994be818f14a4a6540bf940e532a05ec80710b202f4b688cce817b0654033885f199902ce42c88070331019e1ae806710f23312033c86b17fd013e29e857c80430edcac280bc80071eb4358804f0006156c01080b300ce0132059c7ad0d62013c001886b060e0082033c78f2941011605380a51689008601087ad0d62013c0d2402180421eb4358804f00064efc43580b30a4602340a880bf008a068408081c90cae01fc16640458f5a1ac40278003277e008405b80b30a4621ac0228151011a1b3c0d08066808b1eb4358804f0c56000a010c0450cce008436a40bf8f5a1ac402780030a4601141db95851d3e4b72059c7ad0d62013c4ce800281570bc41738bda809f054c2ad80ab0cc2195416086690cce075c022836f020202dc027861f0d9a184ca36915f0afa0a9c063878b0f22099cacd89690f7a55c419180b2809f02ac333815303ae04040a88669008a4f7402782490dba251ca23808d017e195c3658ea72676453205fc0b71ece3c047b181b11ce5013e0d381530156199c33480b703ae040433086550582011402786dd128e511c06380bf0af61e4a05fc04f0156198432a82c1008a1e9438487b7054e04e40e980fa809f02ac0eb866927ba054c33380b702020dbc2ad86610caa0b0402286d10afa148c3fa808d2b0a013c4a8832306de0ae405f823e834f054c05586670cd2) (ReplayFast.packedGroup 6 0x2a4008416f82de08c4854820b20e5072612a907303923b9a16fcfa9034a3ec216bc0790902068417042d19efe068473b42c588fe5c34ac28024836306c47c342139d0e3a0c0f48e8a81cf3bac1098ecc80df01bc07341b19f0206c47be41afaa660a92089c1af0225094e94b82a68453094c1148253058a3b1c0d28ed4858b094c0e981eb20b905ee136817a835f0b140cd81ae858b0b140e5811f20bd0b161629064859b082484641a78362069c85441d783ae41e2162c1a7210506be08981d70412416a0d6c2d9035a03340678e611cb206bc72d41138226418c82e81cf20dd044e089908103624252089c1a503d24222008c11300210b0e8908010820b04140084239847200420ccc19900210b0696c80108183030400842bf90de0042029c0530021031606280108217042c00842bd897e004208bc1170021013e027801082b7056c0084021804200420ddc1bb00210aee3f280108573231400842b7909e004215ac76d00210ace48a801085631b6400842a78e060042152d4a100210a7e3ba8010853720dc00842998ed6004214bc76f00210a562fa8010809b013400842938aea0042148d4cd00210a3ea5b8010851b532c008428ba9760042143d4a700210a1642a801085074efc008426f84de0042140d1c9002109f628f801084f7147400842798a4600420a8c151002109de25e801084eb12d400842738afa0042136c579002109a62bb801084c7156c00842418ab200420afc241002100fe31882e9007e4ebc12e815e84bf079c853425b80221b64a6685b50a3e18a212cc25904b63b840f48eec84b7082c0f5909c84b341dc76781a120d508f6008929700760bcc89d41938022064c2ac86c1001a4d14a53422b802212d4390822b0db106060c08010845f00442918030845b12e40084135ac6a263409a8744844b26dc11296611d1d0896098812b1ead0806008857b0f0a148c11e41cd84da00420d5d13b0021036e7e5896f035606dc74c40ad8316211c5c740a9887e022a050c4bb146101de03f81f701b5017e03b855b00be1aa465a405f80ee017c25c93bf195e0d542ad9639223a09b40568c9f0c7632c465584a90e5615949d290a5172e08bca45405f8142017c65740a180fe01dc35881f7014202a42ac84b5122a02bc65981410136213c89d8041049e3aa20a0d107295502a664f8225196605c4197816b17de0d0415f40a18d6232c4018822d0402327c0a081cd298e04242aa80a921d22fbc659835321b60c3404680a1155105065cb819503ee01fc197814101b632d43fe868711a9080611686b1006207dc03f80770ab212d421f8915015e32cc18a876d0a521fdcaaa940480bf01dc9df8cb300fe017c64f832f040e441cb3d405f80ee12f42ac866b25c6529c0468aa900be4d9402391dd2bc505061bb807700fe036c3fb8807295632cc0b9820102d60cd40a0424b821204440a7836f189109060b78231050e082c85442318346002483c416f82de3b9a114c1e70396047c7614059843e016210bc57b0021067e4c2823082e70ddc0b9414382d23b9c8af825480c3018410b40ad8a3a20da02bc56506ba43249cf401180ae00440cf8101015a016c7b640ad802208a403b80ad295a0904001824b028502b6a5688750159092e0568c990495086e22a8cf480e301c41df413785820b5a055c137015500de01b88bd2236086a12bc1f7040e33d201cce6f00723a820d9d1472dfd01660d9906c80733b047798ef51da23a5c02c80390a11095612a81d90012418212aced9034e3b420e4c1c92115075613c81d484a7094c8318ec503b2416a129c2530012072484042539da6069c76d4251847e3b0482681d30342411c91b9050848f41b4771820b213d091673e81cf1cf1090e122824303d607a475e4245a07e3aec105904884873adc0d09040847f3b0482181eb209908367d681eb1f4d019e033820d1db9032e3c880ca84472fbc1788aa8843f087c0d281d31da1087e76c81eb20c1084e0f4820b1dbd08461089071034641d2108c20b0012429a0f9d04b1d7e074c82241e396b20b44698412d825a038ca1c807f040e3b8a0ead097210a5c347d7412d81c6457c03f8eef033e15ec03f80e32b0a457c0cf8579294204cc096848902d1074685481a12131071e0e39073213207ac77341c7838e41b40f38ed0838f047c0048ee2827b01fc09e419982d206640ec81db215106ce77181c9210d030625a855926d209cc14083ba80a71e9c2ac843f0a9202e4a5884eb092a17b437687610ab212d41dd80c100a614a41d792d11a12003c4e680b083333b64843908d0af6068c84541978332070a0c9c5232995061620b84151d21060628e94ba82fb170c02440f19d021e4474440198032084407840ab81562a4416f8a7e81e303c436e8295058505be77782091da105a67738eef03ae3b620a4c1970325046635c828e81ab178c06a4105809e13fa07cd18f01cb183c0d940a185fa18a40cc80671d790216042808e80b705440ea80e500b605a412380a081cb052402d834304d60464072824702de44147e9818503025ab4999810501f20bc40cf8f5a81f307cc07c817c830b034403e81f32d5255cca7a418180b6091c6af8e9505e209ac0f980f9014a39c44798e5882df12dc0724149848e0394b89821f03c60464052824281cb091c0c080b7014e)))) (q (q (ReplayFast.packedGroup 6 0x17cc1e58764810f1a7c06492a480e3054425d95ef002a0a2c30f830701961a5c20e829f0eca021c13080d7022e0f3c038808f24264a449879513029d01c6024807106a202ca06bc0150516187c7b08495009256ca065c4bb039a187c00a94df0daa4a940d7824903da07f4332814d079a19644ff40b384920622055c2b510b101b6036908b059a4182036c1a703ae41ca02ec1752bea54ba02cd093214a074c77b401b82920b0a00cc2630525005e14a8015842e00543c787890f2209e413e876700361ac402c801922fe023412c8017015601b410680b30342082c7f981b500b902ce0658ee2815716a42d380e7034241a202ec5d30c1246a402e401780b200543c8801720f101b613c8217002a1e440394017802a1e4413c808d002e00543c88067842e427a02cc217002a09e43c8808d05f2076a019c03303a6068471040339ade073c6b4402185d6056a00dc217002a1e3c3c8827900361e941318171033a01b401980210b864694055813300b2019c36540aba78a002c00785c3234a06c410a82eb062d01660b8827905c100ce00a878f003601b40ce828502e2085c3c8827904fa00cc02c80ab05c20692055c0d7007211fa02cc05905c20b9202cc07903d60b841684033802a006c3c7806d033a0a1410b879104f209f4019807900b20094106823703f20b12019c21704f2265200dc0330032006c00a821704fa09e405593c501661e44123401b84f209f4019801901564f1405980150f22036c0f5801a81b7036c13c827d0066006405980150f223bba06dc27904fa00cc00c80ab278a02cc00a8791019707a400d40b381ae00e452640ab84f209f4007800b2b5a0f5c9378a4d0522090413c86a280b3048c7c3820b1ef900ce10b80150f2209e413e8031003202cc02c909f1dc6082c019906c80b300c400b801b00670bb422c401783d6005a00dced1034241e200cc01504f2085c3c8808d03b5005610b8015003209e413e803304220164055859b0566006a055c033002a006410885b904fa09e402c85e5023618bc0c981ab0f0a1e2c4a7947d139a099c0ad83a31b120acc0774059887e07c41584033802a006413c827d006600941218073041a0494078812905de056c90a80e92b5900e6034926f047a0a42019c015006601a403182a6806709e49288019002a09048e6401584d2085c00a80cb04f209f402c917f00720b4c04680cb0066054413e80950222006413c824318920bdc54b4039819600cc02c801904f209f416a85f30402090c90a8129024a0bba00bc1e91ddd0056065803304f209f402c917f00321e2c3c292b30b6a17a48ad801503e24bec222801702c2556c3ef80c2802f16fc11f80ff025200e200ac05904f209f48ad8017019608bc24781210a92134c00a8d89298e483a00ac31f064e016413c827d22b6002c8bf80cb0f0a0b4c959878b02a21b2411d801501562f2c07080db03b1048613c827d00b2032c2da814e81e3090c10981291ad5032e13c8059042e47c403940338242085c13c827d00b245fc3c282d32566032c0a88507025a23bc0f5803301e104b613e812104f2016490a915a8243085c065827901bb3ec40f48fb6819700647d440b384f20232036c1710201016613c808d042e006402c4033840e0b7200cc27905f2085c00c80e322be450c8b5812d0429006610b82f904f200640ed804104a5006613c91dd008e362400c82b304b6006c14340198c2609f413c91dd008e10443c2878b04d2085c00c8121029600cc3678e68806711f40198441128100660a8827d012a487c13c9365019610443c2821705f202cc055836f05a6053c4b4806d24220062059c24503e6037405942f984fa09e422c82f900164f1417fc03105d90be613e827908b209041eb926f0b22161414888c70d450bbe47782e59cee07a473e42df85be3eaa170c1f70265016613c80588477239c11d429384f609ca122c8ef03a602ca10ac245042a3e0c0e98f86842b091417281a11f0106c6230958480e701cc94a81db09e208dc0fc8458834b06940d84073a2da0094278823700e607e60a5829080e70094278823722fe01ccb7f82930426095c29480030dba1b5402d943d03da07e40fe82e11d224b4c199836f2296085418342e1840e2b02149c07f1329084e1098d6f03d2359a109c1a103d63852106c213041a082c0d08fa484bf016c36e41db83b60b8412f81d31ddd076e84f908703b63b8a12fc1cf05c1076603f8a631cbd07560ea8ef1042e423c0ec90aa83ab3bc40ea825f0012085c855425f9de207540f590a08423090413a92e283ab075410882ef052609d41438011008e0be48ee825e85f309d4008843f04824d84176429383aa0a4c177ce3b1c2e16f42d5429384220754177907b08b2120c149916b22be429c0988f8e85df41ec22c821103aa0f4c177970d22d6457c7c781231f690bbe8af825f84be426a108c1d51d963ba42de83b70b7a5b5c14341d59de2068410882f903aa0bbc22c41d58342068c1e084e903aa085c715815a83ab45ac1db8585042e075217cc1a321550bc6274815a85df085c71582ed850e056c02383bd0b1216141cc4211834217ec108821720cd06960d281cf03d23dea0d2cf83034a3dfa122c2451cf509b6a74925e836717a413681b285cb076c0e78e7a85c342340d08ed884ab0c3c4e7830c8463) (ReplayFast.packedGroup 6 0xb60008fa9008e0a2a000c02d005e090400083a50942047c0f582df1f663a3c2f48015007208c4314402d805e09042248001074a12846e7803b1d1e00b403184151f5601d47dd85e5002210fc0ad85b9252605840a986e91f7e3ef42ef85b3269e485c10c4075805e112400085db269e03444398f9d1e12446c16d93cf1f2d018e145802e807700bc000842d051500be00084a100ea00942168419007600bc14d8cf504c654cc22881451f7100ee03a8001004a039c031842d0942013c20c84ff1f66000c9298f0908a6031c67b4025811a01d2000cfb700763e740128f37019a3c2400086b91f7207fc05b4025807601d425080dd004a105c7db83a51ec23eec35b81f51e12114c072921c804b00ec25080dd074a0094217403b874a06ac25080dd1f6e000435886b90d6e3ee47ce8fbb03fe0a2c01d872102a22f9201dc495082e3cdc0678e8e8003128406e8fb7007611240008e8f005a03e2000c03b051600ec2248fb70942037420b80011f5500ee01280750076128406e83a525e210ba03ace8f01a23c240678f3723fa00941124037804a128413992c90b7a022c1404025804a00dc74781a103d63edc030d15f1f5100de04680258942011c7d48025085a105c7db8fab006e000422884531f723c2401d8f9d03fe064405a8447093100de7d586b90d6e3ee47ce8fbb08e218447cb813b1f3500960238fa91d1e009420a8fb7006e1adc0438fba806f3a3c0688f0900ca3d5c2d480cf00fa3cdc24a8fbb0ba200dc10e40259d1e011c2508fab004a3e7403080cf1e6d018600a92111f36178c068807d1e1201840a891fd05460c34097402f8d623e7412b80751f7200bc0238415085a3ea47d58e8f0b5e00b49b880cf1f36484479b402f805e3ea496485bd077e022e0258224805f1ac47ce825700ea3ee435a8fbb074a16bc04584190c223eac08b92131f3607d47ab9371005e3c22045c4a11d1e03a4043c0cf092a3cda03ac257094201d4139853f04c6051433d849703fe106478480d11d1d01d62dc82570942105421692931d1e19e40ff805581a23c22023c4231d1e10247d5805508363ec42108fb7008e11240688f09260604647dc404788463a3c20d8fb1019e3cdc74780d11e12011c8df40658086373c06b817e80a3085c7d9404d811a3ecc747800903463ea47db803580a20892019c095009a0592010c0d5244500761a48cba80270054294400d84ee097a002c28b002a001413a801d0562003401092f3002602f42e193651d220b64019815b0142107c287918d010d00861458015001a14a400e82a7000a09d421f82412532084402382c9268a4d9416c80332d420e8a006c01d054e0a2c002827504820034010929904220b2421082e880430a2c00e800d0562005400292f30026108c1744013854e09d412091cd05920092006c01d056209d4120822b001a004c07085cb28ea4c5c94c40138456004c0a8824e80270ac4153800504821b14364949b05923a42006c28b002a09041c8830d061e0924127825d0cd61a5ca4d800d06de07ec1d787a9002500761458015000a09d421f8241062600740108211239a03840ff8035030a497cac69314806b090421f8275000a0a2c00a8313003a008410891cd03fe0384294934902da0f4c045925e8043005491b8409060a14a4039936526c205b4195839104a9007614580150626001421f8241003a019494f8409006a0082032c28b002a0c4c0028275048247340709632803b0a2c0029333006a056c04f841505d1001613a824104e603fc03a801d253e17dc07e8123000a046c99d843f04821024092936101b5007607f824104ea01d407e85f702464734058843f003a25249b0917f082e001408d80648163494c047401d842219c42c4827504824734094801d001e02c2094c2750482473407f85f701fa048c002811b00ea10fc9298125053a056a092c1471f95048e145933f287616e410840fd81fe17dc12080fd024616f491c81210549048e07e80ff0bee08442dc828b0243005499e40fd800a046c07f807504ea090407e929f24a64732002c0ff000a038207ec0fd1f9606dc0dc8eac823703fc99d807504ea4704113924881fb03f47e540ff854e467c15840fd8e9e3a8a078c205027903be00a827281d310c411440e7885a106408b40e18422080c0d540dba2fe0a9c11982b081af23340ad4057865e029c67b8c610676542402b8cfa80830bcc0209297054e038a065c0a5014e2d3a050c015099a14a204fc015099e14a2043d365229901e613489e280e30e1417d832e804f1f5c06680cf1cc5000ea568071014212ec00a804f06de000c15d829f004e1d24163809e8007005425d8071014209cc2a0836f0c3e01e4001830104ba1c2c3cd819f0e9226cc0438248800701e430f8015097601c4050828d01fa1bd4139854b00060dbc38f859704ca021c99d81370212035c03e80cb1551035e25d807101420054139854b00060a3406b40798c3e005425d807101420a3407e86f504e6152c001836f0e263a7c2e38495011e021c0a780790212035e0658cb317de088c4c340cb819633ec5e0859d1849032eb0b835d1236308a050c05b0606028415d85c10471027e30f80150976053c139809f0c3e12ec24a808729be0b2c36a40b3802a0a2a038c61f002a12ec0e6828b010e01c43cd9201076a)) (q (ReplayFast.packedGroup 6 0x44a4001801703de33d468b94f116a258c41c78c18803708b4167809504f600ba009c33b07010046116802e801f08b4796400d98ee31848748c728007000cac680032c06000c0648003001e004413b800d00e6531a006c27700061a7c008849d2546003c36a849b001a0f34a638013003656442e28025223202dc13b81ad14c60082012c00f00061a7c13b8011093a4a8c0068015016e02040388021804e3bf2009c0b7002a09dc18784ed0101003e00880030d3e09dc1508013093a105400740138192000a008c0030d3e0324147400382a200845398013295a0084008800315ae2aa442f90c70059000e010800304ee004c14a8a79155a2bc4499914f01562b1a010c011004a0bf403e803129de216442e8807219a209c0148021055e52acb3c94f521aa027405180f301ea1bd43b981c1038605640b3817710221f640c7818d17162bf40c38b80804300c4a778859100e567c13b8013052a0082014c025006252b400994ef10b6200c231810910b2201cacf80050052025445b8cfa8063004c0188901100e0014019967b193d00ce13b8295196500c601294ad002632d45cb802d84ee0d8c9d980950052052c017402580fa000ca56827700260a540bc802d004a2e644e18cbf1982155c1a48363000a32944f6949901a621f40a088051012203c05d863f0c961134865880311f6435401780950aca1f2c3e4887f0bb21cc426b84df12da1ca2017c1e12b2d0096a778859100e567c012402d80fa000c13b8013052a0094053820702822f544998cbe8007000c008402984ee0f2c082401380262aa40148013295a0bf403e8b97196a0d8c017802d1966001464f832f293205044028207219609ec9d98094805b01f413b8283005a09240a58eb52d5a0262017c349068a32cc1418b2c8053004c00a8cb0802700540098ad3002600545de8933004b001467b40138676141c17d838310b2216c40388032932004c2318109005200b41ad8024805b01f400a8277050609240048eb5202609ec22b830d0dba1b7c1b785b1007d00a617d8383067621644039499002600145d440258a0e0bec1c1885b10065744079807d06762164403949910ba209ca5680210aae52ac04d800519f650e402288b7046a02540b3827b032d00860028cf8802729cc560835b0532042c56a4011811a09dc0128009002a004c08e830d01060942007d1f10021002e00a80210016003c01e80410225003e00a80210016003c020806c801f0054010800b09420662005c029011a003c00540298052002c13a8458801f008400a815e801700540168241004202340478029005e11d42308913056e003c00595ac805f00a4016808d0042005417f808e805b0054010808d011e1164014c021002a0a2c046816f00f60022010c021011a0054145807f006200240d981428043023400a8024803b0cec00e40018012000450788b50002045c0044001800201a44768092800300840048069000200a409388ed24a63c144df8391012a044428984dd057a015a014c009083242a42069073082642640108069000223b4042930f24a63e340148fd51e5e037c0ab921d10ca26fc1c88095021e1f640488f51092a083c85694651ffd00861e58009811a002410b8011801200c400885fb03b6008477181e91da200b413480150a5256144f186d504ad00b62fd802c804300542fd803104160684836802f05e214a2008c00100fe3b8c77780110bd2008401940118012004c03f8eef0012005431480110d9e3ad2008c07f1dde00447718009006a3b640188079001201fc777801100723b8c00a8629006a3b6436d805b006e00ec24d92f901860c3c8fc830d030e02da01dc031018900e677180351db200c473180cd018a39ba01bc5bf0c4d00d61e08033a2be087a008c07f1dde002477180310022087c2de80348023002400a807f1dde18a40188033002100862f585e90bce00147508ed900b20ab42708020806709042f4803300de4922008c5e90482004421f86c1015207c201ac0150562056c31480a1083d00ce00a862904821b049a29298805f45ac16b402d802a14a40ed803105e100260048025838e0094016802f213e079c777402f8346066c771402d838e00940e88ee6804b09cc120915e801300240b7827700620004112935d009600940ef8205025600cc77781691dea4d940bd84070b4e3a5c77b87930a0207540ce81570ba61b8c6958d31020618f41358728801300241e08035039100260008025001204ac76c4009801209dc24585e9044a04d49ab8043051257340a8873904d90026004802580fe3b9a004c2770c52002411281350f0e2334280400984ee077c31480330f1a04d2000c0011f6209d40008fb1045a00047d8805100123edc10481a31f52038c747400980023ec4004842b009a000410b8fb0801300047d8821700023ec41168e8f1f660024030400180023ea40168037004a00e400180011f52011c250804f005e13fc01e8fab1f6600b415f804902ca017426c8fbe807300047d48025008e12840178a0f007a3edc01682c102fa46fc7848fb90d72086a017c02500023ea42068e8f008e08940328054804b0094016c0011f5200b401785bd00723eac0e581d31f6646947474039805e17a40008fa90b7a00b49018e8f03ce04847d9402f805a00047d48fb70342073c74792c11f55) (q (ReplayFast.packedGroup 6 0x17c001400b8676327a003c0010006002400380950a2600140188173008a02dc797810100263c142549438801300040028009040a005c00580290013000c116801880070004002801d05f60e0c42d87e9003e1c8c001877b0c022b540008005003a0bec1c1885b0fd2007c39180030ef61804055801a80070004004801d05f60e0c42c88072b3e217441390cd001e144c04a8757002a33e40018557055e52acb3c95d506b2303404d80f3003604c43b989090469005628382bd0029007ea5880088037000400e82fb07062164403959f15810026000801d05f60e0c42d88030012000400e82fb0706216419d801b0302025416782b51a69006e000801d05f60e0c42c88072b3e215c865833b001e33e42ab82af295659e404d80f319f6303445b835d012a08d400d805b13690076659800521d2009c64f401580020014102801f002d003e0078005196653c4596400f800250bc17d838310b2216c40388032932005467c800f012a0b3c0038d34802b000400282fb07062164403949929e20ad45a2400580b2000417d8015003a00b41c18859100e52640028048802b016401080230002002c036805105f6098c0188061116e217c1ae888900a6215c42d88df076614bc86588030092026c9cf801521ea19cc0dd872d04f6540c38e8057076203aa011c02100020bec131817300c222dc1ae805311be01240c08275015d0086000805905f600d43e185550092001401640158002081400a401f801600a200bc00103ee065403390a880130024078400f80020604007803c802b01fc09f4013842e3cb2008cf2d042e3cba007c10901e1002e3b38000800f52c4145803900664a2c37691ac800300fc000801f001644a4064801502a208b400b8021001e001c01280952d6a004401b8cf880230d7400990c70021001e0248ca71656001ca51400f845a005c02e80b7014e00bc007802300820224027404180ba010c7994023966606fc023400f845a005c011800f0099008e1ae88d3004600d2017c0a700ba02dc0358f32804308b400b912902a200840178cc31a2e1554038963100dd00be11680172252155c01b838f005e58c465a4037a25200dc0248ca900e631b201bc04121d201a2017cc1921d20142010c22d002e032400a8151005e008402a8ca729de00941ae803680ab005c47b8cb2804305441a4802121d259ec403885910520162010c557045a00bc64f822d01920054a778025004200de42b809521960042017c017006e2b0487488f7005d00de55788f71591007e000803f22520dcc064815104ea001415982a70522005c0c083cd0d021a9404a801f004e00dc02a807b066e0cf4611405595ea058c547403793ee04e2013c0051551007e0a88001007e007c596805902a209d400b94f11965007e0a880c905221a041598181012a44a419d807b00c22d748948275002e0014a788af4800300fc00f82b9007e007c0a88001009602dc01380f31e3e08b400b832f0196041c19d893520722162013c22d016e054402580150132052c4df401f801600fa000c03f001600fc00a8151045a007c05c80b301da03bc0008495079e4a2c1ba956d004e0262000d0e30296000200fc22d007e005401b83cb003e052c0824037807e054402a8095196a01641168037002e32ca01bd0e900c62e54343960b1202201c86693e921aa2fb437a81a9154e00dc6234063852e432cb058b9680ab054404a803f06760154031835d0aca20a4434954310b2019415a8ba880cb08b400b8bbe80c708b400b8d350676155c874963100c630641548bb506a20e0442c885d06ce209c63682dd004e2b2c0c1807d031657f2031c005056a21648a78a7a80ab08b400b805500ca018c8a7893310b20ad40244055867608b400b835d1052550c42c8049056a0152007c4a9016e029c07d885d0ff6003c03b403f810e02140a88083007e020413a824100ea0cec5de893510ae216486582b51a6209bc0578d33030201e2043c085010600fc040807506762ef45ac835b218a078c29780c110d234ca042c083007e020403a833b037a0e0442b8859056a34c463a8bbd010a2d64155815d1a6605cc610408584ea090403a8151006202bc699818104e20252041c15101020acc0c0809501920a4434086ad00ea0cec03d8d328103020404191291a65020e03a8cf712662ef2040c07506ba33dcaa1807480f70d74414856525a901e6b05809480eb0544658405b822a133c95e404d8092013413f938d06ba0d64035950900b501be1c78c4280d301bc034407386b2008c67d40719a2e324c037c35905c6237a006c0a50f3d000e001800c803b000c00e406d800604ca035c003012d007e001801e80d3000c646406580063552031c00317a501860018d2e80bb000c33d405b8006322a02cc003195d015e0018c7280ab000c69640538006346a028c003183d013e0018b30809b000c5b9404b80060932024c00319e9011e0018cba8087192406c40418006284a01fc0031a5500260848008807b0604004403b8f4a200201cc01500a5007e116801e806f0b9c056403580062d5a019c24100d500c613186a8805f000c555402d80062b42014c0030c51009e001824e8003000401e4025804a08b40ef807f045a5caa012c003004a095c0ef9098804b08b400b8cf922521d9c4f28cfb10ea03dc560402186ba) (ReplayFast.packedGroup 3 0xa8800100120254003800b001e0bec167838310b2201ca4c8cfb0002001400782fb0706216441588571126002404a800b059e001c289800300262d74052800d0f8630942978531021a31e401d81c5044218ec00880be80270004167851321ea004637a815515ad003e00780010016001c00480950006001465a8b2d014a0044161863b03ca2aa2008c001001202540038cb50e56144c0808bef02d63db417a802b00960324125400b8006002cb1c8001068a0cec1888007001202540028b3503ba297a005c0010012025428980050016029c2548013016e0042009c33b001f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35996 : (runProg 6 (evenMask 217) (s35996,get4 s35996 0) p35996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h24 h42 h64 h72 h76 h78 h79 h80 h84 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s35996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,(R (R Z7622 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1139,Z4616,Z1139,Z1139⟩,⟨Z1838,Z5611,Z1838,Z1838⟩,⟨Z2646,Z6508,Z2646,Z2646⟩⟩,⟨⟨(R u8 Z160 8),Z3670,Z7769,(R u8 Z160 8)⟩,⟨Z1341,(R Z5342 u84 84),Z1341,Z1341⟩,⟨Z1976,Z5697,Z1976,Z1976⟩,⟨Z2787,Z6768,Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3882,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1443,Z5426,Z1443,Z1443⟩,⟨(R Z2238 u111 111),Z5804,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z2967 u42 42),(R Z6905 u24 24),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4443 u42 42) u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5514 u42 42) u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2492 49),(R Z6055 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3081,Z7257,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R Z7655 u24 24),(R u65 Z30 65)⟩,⟨Z1177,(R (R Z4667 u42 42) u106 106),Z1177,Z1177⟩,⟨Z1858,(R (R Z5635 u42 42) u106 106),Z1858,Z1858⟩,⟨Z2675,Z6580,Z2675,Z2675⟩⟩,⟨⟨(R u14 Z255 14),Z3758,(R (R Z7811 u64 64) u128 128),(R u14 Z255 14)⟩,⟨Z1359,(R Z5361 u84 84),Z1359,Z1359⟩,⟨Z2030,Z5719,Z2030,Z2030⟩,⟨(R u103 Z2827 103),(R (R Z6817 u64 64) u128 128),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4280 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z5447 u42 42) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2276,(R (R Z5842 u42 42) u106 106),Z2276,Z2276⟩,⟨(R Z2998 u106 106),Z6984,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4487 u42 42) u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5546,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7345,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,Z7691,(R u65 Z65 65)⟩,⟨Z1229,Z4701,Z1229,Z1229⟩,⟨(R u109 Z1905 109),Z5651,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2743,Z6668,Z2743,Z2743⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3810,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1393,(R (R (R Z5383 u42 42) u84 84) u106 106),Z1393,Z1393⟩,⟨Z2068,Z5751,Z2068,Z2068⟩,⟨Z2867,(R (R Z6838 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4326,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5471,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2316 109),Z5858,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3030,Z7101,Z3030,Z3030⟩⟩,⟨⟨(R Z1014 u24 24),Z4538,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1765,(R (R Z5571 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z6252,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3209,(R Z7489 u24 24),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R (R Z7740 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),(R Z5317 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1956,(R (R Z5673 u42 42) u106 106),Z1956,Z1956⟩,⟨Z2771,Z6725,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z414 1),Z3854,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1418,(R Z5407 u84 84),Z1418,Z1418⟩,⟨Z2209,Z5777,Z2209,Z2209⟩,⟨Z2893,Z6861,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4372,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),Z5495,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),Z5980,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3049,(R Z7227 u24 24),Z3049,Z3049⟩⟩,⟨⟨(R Z1117 u24 24),Z4584,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1822,(R (R Z5591 u42 42) u106 106),Z1822,Z1822⟩,⟨(R u49 Z2590 49),Z6432,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3326,(R Z7568 u24 24),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,(R Z7633 u24 24),(R u1 Z18 1)⟩,⟨Z1144,(R (R Z4651 u42 42) u106 106),Z1144,Z1144⟩,⟨Z1846,Z5615,Z1846,Z1846⟩,⟨Z2650,Z6524,Z2650,Z2650⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3689,Z7776,(R (R Z190 u72 72) u84 84)⟩,⟨Z1345,(R Z5347 u84 84),Z1345,Z1345⟩,⟨(R u103 Z2009 103),Z5701,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2802,Z6772,Z2802,Z2802⟩⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,⟨(R Z1462 u76 76),Z5430,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2247,Z5808,Z2247,Z2247⟩,⟨Z2973,(R (R Z6931 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z936,Z4451,Z936,Z936⟩,⟨(R u80 Z1640 80),Z5523,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2508 113),Z6068,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3088,Z7267,Z3088,Z3088⟩⟩⟩,⟨⟨⟨Z35,Z3527,(R Z7664 u24 24),Z35⟩,⟨Z1181,(R (R Z4672 u42 42) u106 106),Z1181,Z1181⟩,⟨Z1862,Z5639,Z1862,Z1862⟩,⟨(R Z2679 u84 84),Z6608,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u8 Z263 8),Z3762,(R (R Z7822 u64 64) u128 128),(R u8 Z263 8)⟩,⟨Z1370,(R (R (R Z5366 u42 42) u84 84) u106 106),Z1370,Z1370⟩,⟨(R u8 Z2046 8),Z5724,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2831,(R Z6821 u24 24),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z573 12),(R Z4292 u84 84),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1490 93),Z5454,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z5846 u42 42) u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3003,Z7009,Z3003,Z3003⟩⟩,⟨⟨Z988,Z4498,Z988,Z988⟩,⟨Z1735,(R (R Z5552 u42 42) u106 106),Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z6192,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7361 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,Z7706,(R u65 Z69 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4709,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1924,(R (R Z5656 u42 42) u106 106),Z1924,Z1924⟩,⟨Z2750,(R (R Z6688 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3823,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1402,(R Z5388 u84 84),Z1402,Z1402⟩,⟨(R u45 Z2095 45),Z5756,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2873,Z6842,Z2873,Z2873⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4342 u42 42) u106 106),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5476,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z5862,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3034,(R (R Z7127 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R u29 Z1056 29),Z4552,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1791 u39 39),Z5576,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2557 113),Z6276,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3234 u64 64),(R Z7507 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,Z7745,(R u65 Z118 65)⟩,⟨Z1304,(R Z5322 u84 84),Z1304,Z1304⟩,⟨Z1963,Z5677,Z1963,Z1963⟩,⟨Z2775,(R Z6736 u24 24),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z441 65),Z3864,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1423 12),(R Z5411 u84 84),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2217,Z5783,Z2217,Z2217⟩,⟨(R u113 Z2927 113),Z6869,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z894,Z4386,Z894,Z894⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5499,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R Z2456 u64 64),Z5996,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3054,(R Z7234 u24 24),Z3054,Z3054⟩⟩,⟨⟨Z1122,(R (R Z4595 u42 42) u106 106),Z1122,Z1122⟩,⟨Z1826,Z5596,Z1826,Z1826⟩,⟨(R u113 Z2604 113),(R Z6456 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3333,(R (R (R Z7577 u24 24) u64 64) u128 128),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R Z7638 u24 24),(R u65 Z22 65)⟩,⟨Z1148,(R (R Z4656 u42 42) u106 106),Z1148,Z1148⟩,⟨Z1850,Z5620,Z1850,Z1850⟩,⟨Z2654,Z6536,Z2654,Z2654⟩⟩,⟨⟨(R u1 Z195 1),Z3706,(R (R Z7795 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1349,(R Z5352 u84 84),Z1349,Z1349⟩,⟨(R u103 Z2016 103),Z5706,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2815,Z6793,Z2815,Z2815⟩⟩,⟨⟨(R u12 Z522 12),(R Z4264 u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),(R (R Z5436 u42 42) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2251 12),Z5813,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2985,Z6960,Z2985,Z2985⟩⟩,⟨⟨Z945,Z4464,Z945,Z945⟩,⟨(R u80 Z1649 80),Z5529,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2512 113),Z6084,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3098,(R (R Z7282 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3534,(R (R (R Z7672 u24 24) u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1190,Z4684,Z1190,Z1190⟩,⟨Z1866,Z5643,Z1866,Z1866⟩,⟨(R u113 Z2713 113),Z6636,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3767,(R (R Z7832 u64 64) u128 128),(R (R Z294 u72 72) u78 78)⟩,⟨Z1382,(R Z5373 u84 84),Z1382,Z1382⟩,⟨(R Z2051 u39 39),(R (R Z5735 u42 42) u106 106),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2840,(R Z6825 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z580 12),(R Z4300 u84 84),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1497 93),Z5460,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2298 45),(R (R Z5850 u42 42) u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3011,(R (R Z7026 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z997,Z4508,Z997,Z997⟩,⟨Z1751,Z5556,Z1751,Z1751⟩,⟨(R u49 Z2529 49),Z6212,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3182 u64 64),(R (R Z7376 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3595,(R (R Z7722 u64 64) u128 128),Z88⟩,⟨(R (R Z1253 u72 72) u84 84),Z4718,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1936,Z5663,Z1936,Z1936⟩,⟨Z2755,Z6704,Z2755,Z2755⟩⟩,⟨⟨(R u8 Z366 8),Z3829,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1409,(R (R (R Z5399 u42 42) u84 84) u106 106),Z1409,Z1409⟩,⟨(R u109 Z2128 109),Z5760,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2882,(R (R Z6847 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4350,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u93 Z1531 93),Z5480,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5868,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3041,(R (R Z7157 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4563 u42 42) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1799,Z5582,Z1799,Z1799⟩,⟨(R u49 Z2576 49),(R Z6356 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3259 u128 128),(R (R Z7538 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,Z7749,(R u65 Z128 65)⟩,⟨Z1322,(R Z5331 u84 84),Z1322,Z1322⟩,⟨Z1967,(R (R Z5688 u42 42) u106 106),Z1967,Z1967⟩,⟨Z2779,Z6750,Z2779,Z2779⟩⟩,⟨⟨(R Z455 u77 77),Z3874,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u12 Z1427 12),(R Z5415 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2224,(R (R Z5796 u42 42) u106 106),Z2224,Z2224⟩,⟨(R u113 Z2939 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z901,Z4404,Z901,Z901⟩,⟨(R u93 Z1592 93),Z5503,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6012,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3061,Z7239,Z3061,Z3061⟩⟩,⟨⟨Z1128,Z4602,Z1128,Z1128⟩,⟨Z1830,Z5602,Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R Z6472 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3341,(R (R Z7587 u64 64) u128 128),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R Z7646 u24 24),(R u65 Z26 65)⟩,⟨(R Z1170 u24 24),(R (R Z4662 u42 42) u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1854,Z5624,Z1854,Z1854⟩,⟨Z2665,Z6556,Z2665,Z2665⟩⟩,⟨⟨(R Z244 u77 77),Z3735,(R (R Z7802 u64 64) u128 128),(R Z244 u77 77)⟩,⟨Z1355,(R Z5357 u84 84),Z1355,Z1355⟩,⟨(R (R u103 Z2025 103) u111 111),Z5711,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2820,(R Z6806 u24 24),Z2820,Z2820⟩⟩,⟨⟨(R u79 Z555 79),(R Z4273 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1474 29),Z5440,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2261 12),(R (R Z5838 u42 42) u106 106),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2994,(R Z6974 u24 24),Z2994,Z2994⟩⟩,⟨⟨Z960,Z4477,Z960,Z960⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5539,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),Z6144,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3102,Z7330,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3559,(R (R (R Z7686 u24 24) u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1197,Z4690,Z1197,Z1197⟩,⟨Z1870,Z5647,Z1870,Z1870⟩,⟨Z2731,(R (R Z6652 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3774,(R (R Z7848 u64 64) u128 128),(R (R Z299 u72 72) u78 78)⟩,⟨Z1388,(R Z5378 u84 84),Z1388,Z1388⟩,⟨(R u103 Z2061 103),Z5745,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2852,Z6830,Z2852,Z2852⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4312 u84 84),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5466 u42 42) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2306 45),Z5854,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3023,Z7082,Z3023,Z3023⟩⟩,⟨⟨Z1004,(R (R Z4526 u42 42) u106 106),Z1004,Z1004⟩,⟨(R Z1760 u106 106),(R (R Z5567 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2549 113),Z6228,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3205 u128 128),(R (R Z7391 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R (R Z7732 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u29 Z1261 29),Z4726,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1945,Z5668,Z1945,Z1945⟩,⟨Z2764,Z6717,Z2764,Z2764⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3843,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1413,(R Z5403 u84 84),Z1413,Z1413⟩,⟨Z2197,(R (R Z5771 u42 42) u106 106),Z2197,Z2197⟩,⟨Z2889,(R (R Z6855 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4360,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),(R (R Z5491 u42 42) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z5956,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3045,(R Z7203 u24 24),Z3045,Z3045⟩⟩,⟨⟨Z1095,Z4567,Z1095,Z1095⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨(R u49 Z2586 49),Z6412,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3317,(R (R Z7560 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3654,(R (R Z7758 u64 64) u128 128),Z141⟩,⟨Z1330,(R Z5337 u84 84),Z1330,Z1330⟩,⟨Z1972,(R (R Z5692 u42 42) u106 106),Z1972,Z1972⟩,⟨Z2783,Z6755,Z2783,Z2783⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3878,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1431,Z5421,Z1431,Z1431⟩,⟨Z2231,(R (R Z5800 u42 42) u106 106),Z2231,Z2231⟩,⟨Z2953,(R Z6889 u24 24),Z2953,Z2953⟩⟩,⟨⟨Z926,Z4426,Z926,Z926⟩,⟨Z1606,Z5507,Z1606,Z1606⟩,⟨(R u80 Z2476 80),(R (R Z6028 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3072,(R (R Z7247 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z1134,Z4608,Z1134,Z1134⟩,⟨Z1834,Z5606,Z1834,Z1834⟩,⟨Z2626,(R Z6488 u24 24),Z2626,Z2626⟩,⟨Z3394,(R (R Z7604 u64 64) u128 128),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3434,(R (R Z7626 u64 64) u128 128),(R u1 Z6 1)⟩,⟨Z1140,Z4618,Z1140,Z1140⟩,⟨Z1840,Z5612,Z1840,Z1840⟩,⟨Z2647,Z6512,Z2647,Z2647⟩⟩,⟨⟨(R u12 Z161 12),Z3672,Z7770,(R u12 Z161 12)⟩,⟨Z1342,(R Z5343 u84 84),Z1342,Z1342⟩,⟨(R u103 Z2004 103),Z5698,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2792,Z6769,Z2792,Z2792⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3883,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1446,Z5427,Z1446,Z1446⟩,⟨(R Z2240 u111 111),Z5805,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z2969 u42 42),Z6906,(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4444 u42 42) u106 106),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5515,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6056 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3082,Z7259,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R Z7657 u24 24),(R u65 Z31 65)⟩,⟨Z1178,(R (R Z4668 u42 42) u106 106),Z1178,Z1178⟩,⟨Z1859,(R (R Z5636 u42 42) u106 106),Z1859,Z1859⟩,⟨(R Z2676 u84 84),Z6592,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z3759,(R (R Z7816 u64 64) u128 128),(R u14 (R u8 Z258 8) 14)⟩,⟨Z1360,(R Z5362 u84 84),Z1360,Z1360⟩,⟨Z2042,Z5721,Z2042,Z2042⟩,⟨Z2828,(R Z6818 u24 24),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4286 u42 42) u84 84) u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1486 93),Z5449,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2285,(R (R Z5843 u42 42) u106 106),Z2285,Z2285⟩,⟨Z2999,(R (R Z6991 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4488 u42 42) u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5547,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z6172,Z2522,Z2522⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7352 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3569,(R (R Z7696 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1231,Z4702,Z1231,Z1231⟩,⟨(R u109 Z1906 109),Z5652,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2744,(R (R Z6672 u64 64) u128 128),Z2744,Z2744⟩⟩,⟨⟨(R u103 Z342 103),Z3813,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1394,(R Z5385 u84 84),Z1394,Z1394⟩,⟨Z2070,Z5752,Z2070,Z2070⟩,⟨Z2869,Z6839,Z2869,Z2869⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4332,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1507 29),Z5472,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2322 109),Z5859,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3031,(R Z7110 u24 24),Z3031,Z3031⟩⟩,⟨⟨(R Z1015 u24 24),Z4541,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1786 u39 39),Z5573,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2554 113),Z6256,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3228,Z7490,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,Z7741,(R u65 Z115 65)⟩,⟨(R u93 Z1292 93),(R Z5318 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1957,Z5674,Z1957,Z1957⟩,⟨Z2772,(R (R Z6730 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z421 1),Z3857,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u12 Z1419 12),(R Z5408 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2210,Z5778,Z2210,Z2210⟩,⟨(R u49 Z2895 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4374,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),Z5496,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),(R Z5984 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3050,(R Z7228 u24 24),Z3050,Z3050⟩⟩,⟨⟨(R Z1118 u24 24),Z4588,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1823,Z5592,Z1823,Z1823⟩,⟨(R u49 Z2591 49),Z6440,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3327,(R Z7570 u24 24),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R Z7635 u24 24),(R u65 Z19 65)⟩,⟨Z1145,(R (R Z4652 u42 42) u106 106),Z1145,Z1145⟩,⟨Z1847,Z5616,Z1847,Z1847⟩,⟨Z2651,Z6528,Z2651,Z2651⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3690,(R (R Z7781 u64 64) u128 128),(R (R Z191 u76 76) u84 84)⟩,⟨Z1346,(R Z5349 u84 84),Z1346,Z1346⟩,⟨(R u103 Z2010 103),Z5703,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2805,Z6773,Z2805,Z2805⟩⟩,⟨⟨(R u12 Z515 12),Z3958,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5432,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2248,Z5809,Z2248,Z2248⟩,⟨Z2976,(R Z6947 u24 24),Z2976,Z2976⟩⟩,⟨⟨Z941,Z4454,Z941,Z941⟩,⟨Z1643,(R (R Z5525 u42 42) u106 106),Z1643,Z1643⟩,⟨(R u113 Z2509 113),Z6072,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3092,(R (R Z7271 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,(R (R (R Z7666 u24 24) u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1184,Z4676,Z1184,Z1184⟩,⟨Z1863,Z5640,Z1863,Z1863⟩,⟨(R Z2680 u84 84),Z6612,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u14 Z267 14),Z3763,(R (R Z7826 u64 64) u128 128),(R u14 Z267 14)⟩,⟨Z1375,(R Z5369 u84 84),Z1375,Z1375⟩,⟨(R u8 Z2048 8),(R (R Z5732 u42 42) u106 106),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u103 Z2832 103),(R Z6822 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4294 u84 84),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1492 93),Z5455,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2293 u76 76),(R (R Z5847 u42 42) u106 106),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3005,Z7011,Z3005,Z3005⟩⟩,⟨⟨Z991,Z4500,Z991,Z991⟩,⟨(R Z1736 u42 42),Z5553,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2526 49),Z6196,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7369 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,Z7710,(R u65 Z70 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4710,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1925,Z5658,Z1925,Z1925⟩,⟨Z2751,Z6692,Z2751,Z2751⟩⟩,⟨⟨(R u8 Z354 8),Z3825,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1406,(R Z5389 u84 84),Z1406,Z1406⟩,⟨(R Z2107 u42 42),Z5757,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2876,Z6843,Z2876,Z2876⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z4343 u42 42) u106 106),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1527 93),Z5477,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,Z5863,Z2329,Z2329⟩,⟨Z3035,(R (R Z7136 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R u29 Z1057 29),Z4555,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1796 103),Z5577,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2558 113),Z6284,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3235 u64 64),(R (R (R Z7511 u24 24) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,Z7746,(R u65 Z125 65)⟩,⟨Z1307,(R Z5323 u84 84),Z1307,Z1307⟩,⟨Z1964,Z5678,Z1964,Z1964⟩,⟨Z2776,Z6737,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1424,(R Z5412 u84 84),Z1424,Z1424⟩,⟨Z2218,Z5785,Z2218,Z2218⟩,⟨(R u113 Z2928 113),Z6871,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z895,Z4388,Z895,Z895⟩,⟨(R u93 Z1583 93),Z5500,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2457 u16 16),Z6000,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3055,(R Z7235 u24 24),Z3055,Z3055⟩⟩,⟨⟨Z1124,(R (R Z4596 u42 42) u106 106),Z1124,Z1124⟩,⟨Z1827,Z5598,Z1827,Z1827⟩,⟨(R u113 Z2605 113),(R Z6460 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3335,Z7580,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R (R (R Z7642 u24 24) u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1164,(R (R Z4658 u42 42) u106 106),Z1164,Z1164⟩,⟨Z1851,Z5621,Z1851,Z1851⟩,⟨Z2659,Z6544,Z2659,Z2659⟩⟩,⟨⟨(R Z218 u13 13),Z3716,(R (R Z7796 u64 64) u128 128),(R Z218 u13 13)⟩,⟨Z1350,(R Z5353 u84 84),Z1350,Z1350⟩,⟨(R u103 Z2019 103),Z5707,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2816 103),(R Z6794 u24 24),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4266 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1469 29),Z5437,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2252 12),Z5814,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2987,(R (R Z6970 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z953,Z4466,Z953,Z953⟩,⟨(R Z1654 u128 128),Z5532,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2513 113),Z6092,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3099 u128 128),(R (R Z7291 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R (R (R Z7677 u24 24) u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1193,Z4686,Z1193,Z1193⟩,⟨Z1867,Z5644,Z1867,Z1867⟩,⟨(R u113 Z2714 113),Z6640,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3769,(R (R Z7841 u64 64) u128 128),(R (R Z295 u72 72) u78 78)⟩,⟨Z1383,(R (R (R Z5375 u42 42) u84 84) u106 106),Z1383,Z1383⟩,⟨(R u103 Z2057 103),(R (R Z5736 u42 42) u106 106),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2841,(R Z6826 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z581 12),(R Z4306 u84 84),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5462,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2300 45),(R (R Z5851 u42 42) u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3012,(R (R Z7030 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨Z998,Z4510,Z998,Z998⟩,⟨Z1754,Z5557,Z1754,Z1754⟩,⟨(R u49 Z2530 49),Z6216,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3183,(R (R Z7382 u64 64) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R (R Z7726 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1254,Z4720,Z1254,Z1254⟩,⟨Z1937,(R (R Z5665 u42 42) u106 106),Z1937,Z1937⟩,⟨Z2757,(R (R Z6708 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3830,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1410,(R (R (R Z5400 u42 42) u84 84) u106 106),Z1410,Z1410⟩,⟨(R Z2133 u106 106),(R (R Z5768 u42 42) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2885,Z6848,Z2885,Z2885⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4352,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5488 u42 42) u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),Z5869,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3042,(R (R Z7162 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4564 u42 42) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1808 103),Z5583,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2577 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7545 u64 64) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R (R Z7753 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1327,(R (R (R Z5333 u42 42) u84 84) u106 106),Z1327,Z1327⟩,⟨Z1968,(R (R Z5689 u42 42) u106 106),Z1968,Z1968⟩,⟨Z2780,(R Z6752 u24 24),Z2780,Z2780⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨Z1428,(R Z5416 u84 84),Z1428,Z1428⟩,⟨Z2225,(R (R Z5797 u42 42) u106 106),Z2225,Z2225⟩,⟨Z2942,(R (R Z6880 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z906,Z4414,Z906,Z906⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5504,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6016,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3066,Z7240,Z3066,Z3066⟩⟩,⟨⟨Z1131,Z4604,Z1131,Z1131⟩,⟨Z1831,Z5603,Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R Z6476 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3366,Z7589,Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3496,(R Z7647 u24 24),(R u65 Z27 65)⟩,⟨(R Z1172 u24 24),(R (R Z4663 u42 42) u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1855,(R (R Z5632 u42 42) u106 106),Z1855,Z1855⟩,⟨Z2666,Z6560,Z2666,Z2666⟩⟩,⟨⟨Z247,Z3739,Z7803,Z247⟩,⟨Z1356,(R Z5358 u84 84),Z1356,Z1356⟩,⟨(R (R u103 Z2027 103) u111 111),Z5713,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u103 Z2821 103),Z6807,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4274 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1477 29),Z5441,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2262 12),(R (R Z5839 u42 42) u106 106),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z2995 u106 106),(R Z6975 u24 24),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z962,Z4478,Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5542,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),Z6148,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3103 u128 128),(R (R Z7331 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3561,(R (R (R Z7687 u24 24) u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1198,Z4692,Z1198,Z1198⟩,⟨Z1871,Z5648,Z1871,Z1871⟩,⟨Z2734,Z6656,Z2734,Z2734⟩⟩,⟨⟨Z300,Z3793,(R (R Z7852 u64 64) u128 128),Z300⟩,⟨Z1389,(R Z5379 u84 84),Z1389,Z1389⟩,⟨(R u103 Z2062 103),Z5748,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6831,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4316,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5468,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5855,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3026,Z7089,Z3026,Z3026⟩⟩,⟨⟨Z1005,(R (R Z4527 u42 42) u106 106),Z1005,Z1005⟩,⟨Z1761,(R (R Z5568 u42 42) u106 106),Z1761,Z1761⟩,⟨(R u113 Z2550 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3206 u128 128),(R (R Z7394 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,Z7733,(R u1 Z101 1)⟩,⟨Z1278,Z4730,Z1278,Z1278⟩,⟨Z1946,Z5669,Z1946,Z1946⟩,⟨Z2768,Z6718,Z2768,Z2768⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3847,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1414,(R Z5404 u84 84),Z1414,Z1414⟩,⟨Z2198,(R (R Z5772 u42 42) u106 106),Z2198,Z2198⟩,⟨(R Z2890 u128 128),Z6856,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4362,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5492 u42 42) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),Z5960,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3046,Z7204,Z3046,Z3046⟩⟩,⟨⟨Z1101,Z4576,Z1101,Z1101⟩,⟨Z1819,Z5587,Z1819,Z1819⟩,⟨(R u49 Z2587 49),Z6416,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3318,(R (R Z7563 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3656,(R (R Z7762 u64 64) u128 128),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1332,(R Z5339 u84 84),Z1332,Z1332⟩,⟨Z1973,Z5694,Z1973,Z1973⟩,⟨Z2784,Z6756,Z2784,Z2784⟩⟩,⟨⟨(R u14 Z476 14),Z3879,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u12 Z1432 12),Z5422,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2235,(R (R Z5801 u42 42) u106 106),Z2235,Z2235⟩,⟨Z2957,Z6890,Z2957,Z2957⟩⟩,⟨⟨Z927,Z4432,Z927,Z927⟩,⟨(R (R Z1627 u16 16) u24 24),Z5508,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u80 Z2479 80),Z6032,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3077 u64 64),Z7248,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1135,Z4610,Z1135,Z1135⟩,⟨Z1835,Z5607,Z1835,Z1835⟩,⟨Z2628,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2628,Z2628⟩,⟨Z3395,Z7606,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3451,(R (R Z7629 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z1142,Z4620,Z1142,Z1142⟩,⟨Z1843,Z5613,Z1843,Z1843⟩,⟨Z2648,Z6516,Z2648,Z2648⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3675,Z7771,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1343,(R (R (R Z5345 u42 42) u84 84) u106 106),Z1343,Z1343⟩,⟨(R u103 Z2006 103),Z5699,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2794,Z6770,Z2794,Z2794⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3884,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1452,Z5428,Z1452,Z1452⟩,⟨(R Z2241 u111 111),Z5806,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z2970 u42 42),(R (R Z6916 u64 64) u128 128),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R Z932 u84 84),Z4446,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5516,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z6060,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3086,(R (R Z7264 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3508,(R (R (R Z7659 u24 24) u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1179,(R (R Z4670 u42 42) u106 106),Z1179,Z1179⟩,⟨Z1860,(R (R Z5637 u42 42) u106 106),Z1860,Z1860⟩,⟨(R Z2677 u84 84),Z6596,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z3760,(R (R Z7817 u64 64) u128 128),(R u14 (R u8 Z261 8) 14)⟩,⟨Z1368,(R Z5363 u84 84),Z1368,Z1368⟩,⟨(R u8 Z2043 8),Z5722,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u103 Z2829 103),(R Z6819 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z568 12),(R (R (R Z4287 u42 42) u84 84) u106 106),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1488 93),Z5452,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z5844 u42 42) u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3000,(R (R Z7000 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨(R Z985 u84 84),Z4490,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1712,Z5549,Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z6184,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7354,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,Z7703,(R u65 Z67 65)⟩,⟨Z1236,Z4704,Z1236,Z1236⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5653,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2748,Z6676,Z2748,Z2748⟩⟩,⟨⟨(R u79 Z343 79),Z3818,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1395,(R Z5386 u84 84),Z1395,Z1395⟩,⟨Z2073,(R (R Z5754 u42 42) u106 106),Z2073,Z2073⟩,⟨Z2870,Z6840,Z2870,Z2870⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4334,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5474 u42 42) u106 106),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2323 109),Z5860,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3032,(R (R (R Z7117 u24 24) u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨Z1042,Z4542,Z1042,Z1042⟩,⟨(R Z1788 u39 39),Z5574,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2555 113),Z6268,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3232 u64 64),(R (R Z7500 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,Z7742,(R u65 Z116 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5320 u42 42) u84 84) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1961,Z5675,Z1961,Z1961⟩,⟨Z2773,Z6734,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z434 65),Z3860,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1420,(R Z5409 u84 84),Z1420,Z1420⟩,⟨Z2212,Z5781,Z2212,Z2212⟩,⟨(R u49 Z2908 49),Z6863,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4380,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z5497,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2394 45),Z5988,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3051,(R Z7230 u24 24),Z3051,Z3051⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4593 u42 42) u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1824,Z5593,Z1824,Z1824⟩,⟨(R u113 Z2602 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3328,(R Z7572 u24 24),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R Z7636 u24 24),(R u65 Z20 65)⟩,⟨Z1146,(R (R Z4654 u42 42) u106 106),Z1146,Z1146⟩,⟨Z1848,(R (R Z5618 u42 42) u106 106),Z1848,Z1848⟩,⟨Z2652,(R (R Z6531 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3691,(R (R Z7786 u64 64) u128 128),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1347,(R Z5350 u84 84),Z1347,Z1347⟩,⟨(R u103 Z2013 103),Z5704,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2809,Z6777,Z2809,Z2809⟩⟩,⟨⟨(R u12 Z520 12),Z3963,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5433,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u12 Z2249 12),Z5811,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2979,(R (R Z6958 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z942,Z4456,Z942,Z942⟩,⟨(R u80 Z1644 80),Z5526,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2510 113),Z6076,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3093,(R (R Z7277 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,(R Z7668 u24 24),(R u1 Z39 1)⟩,⟨Z1186,Z4680,Z1186,Z1186⟩,⟨Z1864,Z5641,Z1864,Z1864⟩,⟨(R u49 Z2682 49),(R (R Z6628 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z283,Z3764,(R (R Z7829 u64 64) u128 128),Z283⟩,⟨Z1380,(R Z5370 u84 84),Z1380,Z1380⟩,⟨(R u8 Z2049 8),(R (R Z5733 u42 42) u106 106),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u103 Z2833 103),(R Z6823 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4296 u84 84),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1493 93),(R (R Z5457 u42 42) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5848 u42 42) u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3006,(R (R Z7015 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z992,Z4502,Z992,Z992⟩,⟨(R Z1737 u42 42),Z5554,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2527 49),Z6200,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3158,Z7371,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,(R (R Z7711 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R Z1251 u72 72),Z4712,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1927,Z5660,Z1927,Z1927⟩,⟨Z2752,Z6696,Z2752,Z2752⟩⟩,⟨⟨(R u8 Z357 8),Z3826,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1407,(R (R (R Z5397 u42 42) u84 84) u106 106),Z1407,Z1407⟩,⟨(R u109 Z2121 109),Z5758,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2878,Z6845,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z4344 u42 42) u106 106),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1528 93),Z5478,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z5864,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3037,Z7145,Z3037,Z3037⟩⟩,⟨⟨(R u93 Z1070 93),Z4556,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1797 103),Z5578,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2574,Z6288,Z2574,Z2574⟩,⟨Z3237,(R (R Z7521 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R (R Z7747 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1316,(R Z5328 u84 84),Z1316,Z1316⟩,⟨Z1965,Z5679,Z1965,Z1965⟩,⟨Z2777,Z6742,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1425 12),(R Z5413 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2219,Z5787,Z2219,Z2219⟩,⟨(R u113 Z2933 113),Z6872,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z897,(R (R Z4395 u42 42) u106 106),Z897,Z897⟩,⟨(R u93 Z1590 93),Z5501,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6004,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3056,(R (R (R Z7237 u24 24) u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨Z1125,Z4598,Z1125,Z1125⟩,⟨Z1828,Z5599,Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R Z6464 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3337,Z7581,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R Z7643 u24 24),(R u65 Z24 65)⟩,⟨Z1167,(R (R Z4659 u42 42) u106 106),Z1167,Z1167⟩,⟨Z1852,Z5622,Z1852,Z1852⟩,⟨Z2660,Z6548,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z221 65),Z3722,Z7797,(R u65 Z221 65)⟩,⟨Z1353,(R Z5354 u84 84),Z1353,Z1353⟩,⟨(R u103 Z2022 103),Z5708,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2817,Z6795,Z2817,Z2817⟩⟩,⟨⟨(R u79 Z551 79),(R Z4268 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1470 29),Z5438,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2259,Z5815,Z2259,Z2259⟩,⟨Z2990,(R Z6971 u24 24),Z2990,Z2990⟩⟩,⟨⟨Z954,Z4468,Z954,Z954⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5533,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3100 u128 128),Z7318,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3538,(R (R (R Z7681 u24 24) u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1195,Z4688,Z1195,Z1195⟩,⟨Z1868,Z5645,Z1868,Z1868⟩,⟨(R u113 Z2719 113),Z6644,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3771,(R (R Z7842 u64 64) u128 128),(R Z296 u72 72)⟩,⟨Z1384,(R Z5376 u84 84),Z1384,Z1384⟩,⟨(R u103 Z2058 103),(R (R Z5737 u42 42) u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2843,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u12 Z585 12),(R Z4308 u84 84),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1500,Z5463,Z1500,Z1500⟩,⟨(R u45 Z2303 45),(R (R Z5852 u42 42) u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3016,(R (R Z7035 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨Z999,Z4518,Z999,Z999⟩,⟨Z1757,Z5558,Z1757,Z1757⟩,⟨(R u49 Z2531 49),Z6220,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3201,Z7383,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R (R Z7729 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),Z4722,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1940,Z5666,Z1940,Z1940⟩,⟨Z2762,(R (R Z6712 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3832,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1411,(R (R (R Z5401 u42 42) u84 84) u106 106),Z1411,Z1411⟩,⟨Z2189,(R (R Z5769 u42 42) u106 106),Z2189,Z2189⟩,⟨(R Z2887 u128 128),Z6849,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z830,Z4356,Z830,Z830⟩,⟨(R u93 Z1535 93),(R (R Z5489 u42 42) u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5871,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3043,Z7180,Z3043,Z3043⟩⟩,⟨⟨(R u93 Z1083 93),Z4565,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1809 103),Z5584,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2578 49),(R Z6404 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7551 u64 64) u128 128),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,Z7754,(R u65 Z130 65)⟩,⟨Z1328,(R Z5334 u84 84),Z1328,Z1328⟩,⟨Z1969,(R (R Z5690 u42 42) u106 106),Z1969,Z1969⟩,⟨Z2781,Z6753,Z2781,Z2781⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3876,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u12 Z1429 12),(R Z5417 u84 84),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2229,(R (R Z5798 u42 42) u106 106),Z2229,Z2229⟩,⟨Z2946,(R (R Z6882 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z907,Z4416,Z907,Z907⟩,⟨(R u93 Z1594 93),Z5505,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2472,Z6020,Z2472,Z2472⟩,⟨Z3067,Z7242,Z3067,Z3067⟩⟩,⟨⟨Z1132,Z4606,Z1132,Z1132⟩,⟨Z1832,Z5604,Z1832,Z1832⟩,⟨(R u113 Z2616 113),(R Z6480 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3392,(R (R Z7596 u64 64) u128 128),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,(R (R (R Z7651 u24 24) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z1173 u24 24),(R (R Z4664 u42 42) u106 106),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1856,(R (R Z5633 u42 42) u106 106),Z1856,Z1856⟩,⟨Z2668,Z6564,Z2668,Z2668⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z3741,Z7806,(R u14 (R u8 Z249 8) 14)⟩,⟨Z1357,(R Z5359 u84 84),Z1357,Z1357⟩,⟨(R (R u103 Z2028 103) u111 111),Z5716,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2822,Z6810,Z2822,Z2822⟩⟩,⟨⟨(R u79 Z557 79),(R Z4276 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5442,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2273,(R (R Z5840 u42 42) u106 106),Z2273,Z2273⟩,⟨(R Z2996 u106 106),(R Z6979 u24 24),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z979,Z4480,Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5544 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),Z6152,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3104 u128 128),(R (R (R Z7342 u24 24) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,Z7688,(R u65 Z63 65)⟩,⟨Z1199,Z4694,Z1199,Z1199⟩,⟨(R Z1894 u39 39),Z5649,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2736,Z6660,Z2736,Z2736⟩⟩,⟨⟨(R u8 Z306 8),Z3794,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1390,(R Z5380 u84 84),Z1390,Z1390⟩,⟨(R u103 Z2064 103),Z5749,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6833,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4318,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1504 29),Z5469,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2314 109),Z5856,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3028,(R (R Z7094 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨Z1009,(R (R Z4528 u42 42) u106 106),Z1009,Z1009⟩,⟨(R Z1762 u106 106),(R (R Z5569 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2551 113),Z6244,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3207 u128 128),(R (R Z7396 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,Z7734,(R u1 Z102 1)⟩,⟨(R u93 Z1281 93),Z4732,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1948,Z5670,Z1948,Z1948⟩,⟨Z2769,(R Z6719 u24 24),Z2769,Z2769⟩⟩,⟨⟨Z406,Z3848,Z406,Z406⟩,⟨Z1415,(R Z5405 u84 84),Z1415,Z1415⟩,⟨Z2199,(R (R Z5773 u42 42) u106 106),Z2199,Z2199⟩,⟨(R Z2891 u128 128),Z6857,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4366,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),(R (R Z5493 u42 42) u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2363 109),Z5964,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3047,(R Z7215 u24 24),Z3047,Z3047⟩⟩,⟨⟨Z1114,Z4580,Z1114,Z1114⟩,⟨Z1820,Z5588,Z1820,Z1820⟩,⟨(R u49 Z2588 49),Z6424,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3323,(R (R Z7565 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3661,(R (R Z7765 u64 64) u128 128),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1335,(R Z5340 u84 84),Z1335,Z1335⟩,⟨Z1974,Z5695,Z1974,Z1974⟩,⟨Z2785,Z6758,Z2785,Z2785⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3880,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u12 Z1433 12),(R (R Z5424 u42 42) u106 106),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R Z2236 u111 111),Z5802,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2959,(R (R Z6900 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z928,Z4434,Z928,Z928⟩,⟨(R (R Z1628 u24 24) u64 64),Z5511,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2482 u111 111) u128 128),Z6036,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨(R Z3078 u64 64),Z7249,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1136,Z4612,Z1136,Z1136⟩,⟨Z1836,Z5608,Z1836,Z1836⟩,⟨Z2633,Z6496,Z2633,Z2633⟩,⟨Z3399,(R (R Z7611 u64 64) u128 128),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3452,(R (R Z7631 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1143,(R (R Z4650 u42 42) u106 106),Z1143,Z1143⟩,⟨Z1845,Z5614,Z1845,Z1845⟩,⟨Z2649,Z6520,Z2649,Z2649⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3677,(R (R Z7775 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1344,(R Z5346 u84 84),Z1344,Z1344⟩,⟨(R u103 Z2007 103),Z5700,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2796,Z6771,Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3885,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5429,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2242,Z5807,Z2242,Z2242⟩,⟨(R Z2972 u42 42),Z6924,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R Z933 u84 84),Z4449,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u80 Z1638 80),Z5522,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2507 113),Z6064,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3087,Z7266,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3512,(R Z7660 u24 24),(R u65 Z34 65)⟩,⟨Z1180,(R (R Z4671 u42 42) u106 106),Z1180,Z1180⟩,⟨Z1861,Z5638,Z1861,Z1861⟩,⟨(R Z2678 u84 84),(R (R Z6600 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z3761,Z7818,(R u14 (R u8 Z262 8) 14)⟩,⟨Z1369,(R Z5364 u84 84),Z1369,Z1369⟩,⟨(R u8 Z2045 8),Z5723,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u103 Z2830 103),(R Z6820 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z569 12),(R (R (R Z4288 u42 42) u84 84) u106 106),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1489 93),Z5453,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z5845 u42 42) u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3002,(R (R Z7008 u64 64) u128 128),Z3002,Z3002⟩⟩,⟨⟨(R Z986 u84 84),Z4496,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1733 u42 42),Z5550,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2524 49),(R Z6188 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7356,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R (R Z7704 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1242,Z4708,Z1242,Z1242⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5654,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2749,Z6680,Z2749,Z2749⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3820,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1396,(R Z5387 u84 84),Z1396,Z1396⟩,⟨(R Z2082 u72 72),Z5755,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2872,Z6841,Z2872,Z2872⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4336,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1509 29),Z5475,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),Z5861,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3033,Z7120,Z3033,Z3033⟩⟩,⟨⟨(R u29 Z1044 29),Z4546,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,Z5575,Z1789,Z1789⟩,⟨(R u113 Z2556 113),Z6272,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3233 u64 64),(R Z7501 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,Z7743,(R u65 Z117 65)⟩,⟨(R u93 Z1299 93),(R Z5321 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1962,Z5676,Z1962,Z1962⟩,⟨Z2774,Z6735,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1421 12),(R Z5410 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2214,Z5782,Z2214,Z2214⟩,⟨(R u113 Z2921 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z883,Z4384,Z883,Z883⟩,⟨(R u93 Z1581 93),Z5498,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z5992,Z2435,Z2435⟩,⟨Z3052,(R Z7232 u24 24),Z3052,Z3052⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z4594 u42 42) u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1825,Z5595,Z1825,Z1825⟩,⟨(R u113 Z2603 113),(R Z6452 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3331,(R Z7573 u24 24),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R Z7637 u24 24),(R u65 Z21 65)⟩,⟨Z1147,(R (R Z4655 u42 42) u106 106),Z1147,Z1147⟩,⟨Z1849,Z5619,Z1849,Z1849⟩,⟨Z2653,(R (R Z6532 u64 64) u128 128),Z2653,Z2653⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3697,(R (R Z7790 u64 64) u128 128),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1348,(R Z5351 u84 84),Z1348,Z1348⟩,⟨(R u103 Z2015 103),Z5705,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2810 u39 39),(R (R Z6778 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4254 u84 84),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5434,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2250,Z5812,Z2250,Z2250⟩,⟨Z2983,(R Z6959 u24 24),Z2983,Z2983⟩⟩,⟨⟨Z944,Z4458,Z944,Z944⟩,⟨(R u80 Z1646 80),Z5527,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2511 113),Z6080,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3094,Z7278,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3533,(R Z7670 u24 24),(R u1 Z40 1)⟩,⟨Z1187,Z4682,Z1187,Z1187⟩,⟨Z1865,Z5642,Z1865,Z1865⟩,⟨(R u113 Z2708 113),Z6632,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z292,Z3765,(R (R Z7831 u64 64) u128 128),Z292⟩,⟨Z1381,(R Z5371 u84 84),Z1381,Z1381⟩,⟨(R u8 Z2050 8),(R (R Z5734 u42 42) u106 106),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2835,(R Z6824 u24 24),Z2835,Z2835⟩⟩,⟨⟨(R u12 Z579 12),(R Z4298 u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1495 93),Z5459,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2297 45),(R (R Z5849 u42 42) u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3009,(R (R Z7021 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨Z993,Z4506,Z993,Z993⟩,⟨Z1750,Z5555,Z1750,Z1750⟩,⟨(R u49 Z2528 49),Z6208,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3181 u64 64),Z7372,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3594,(R (R Z7717 u64 64) u128 128),Z87⟩,⟨(R (R Z1252 u72 72) u84 84),Z4716,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1935,Z5661,Z1935,Z1935⟩,⟨Z2754,(R (R Z6700 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z360 8),Z3827,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1408,(R (R (R Z5398 u42 42) u84 84) u106 106),Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z5759,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2879,Z6846,Z2879,Z2879⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4346,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1530 93),Z5479,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),Z5866,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3038,(R (R Z7151 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4562 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1798 103),Z5579,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2575,(R (R Z6292 u64 64) u128 128),Z2575,Z2575⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7530 u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,Z7748,(R u65 Z127 65)⟩,⟨Z1321,(R Z5330 u84 84),Z1321,Z1321⟩,⟨Z1966,(R (R Z5687 u42 42) u106 106),Z1966,Z1966⟩,⟨Z2778,(R (R Z6747 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z452 65),Z3873,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1426,(R Z5414 u84 84),Z1426,Z1426⟩,⟨Z2223,Z5788,Z2223,Z2223⟩,⟨(R u113 Z2934 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z900,(R (R Z4396 u42 42) u106 106),Z900,Z900⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5502,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6008,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3060,Z7238,Z3060,Z3060⟩⟩,⟨⟨Z1127,Z4600,Z1127,Z1127⟩,⟨Z1829,(R (R Z5601 u42 42) u106 106),Z1829,Z1829⟩,⟨(R u113 Z2613 113),(R Z6468 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3339,Z7582,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,(R Z7644 u24 24),(R u65 Z25 65)⟩,⟨(R Z1169 u24 24),(R (R Z4660 u42 42) u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1853,Z5623,Z1853,Z1853⟩,⟨Z2662,Z6552,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z232 65),Z3733,Z7798,(R u65 Z232 65)⟩,⟨Z1354,(R (R (R Z5356 u42 42) u84 84) u106 106),Z1354,Z1354⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z5710 u42 42) u106 106),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u103 Z2819 103),(R (R Z6805 u64 64) u128 128),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z554,(R Z4270 u84 84),Z554,Z554⟩,⟨(R u29 Z1473 29),Z5439,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2260 12),Z5816,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2993 u106 106),(R Z6972 u24 24),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z959,Z4476,Z959,Z959⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5535 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z6120,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3101 u128 128),(R (R Z7319 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R (R (R Z7684 u24 24) u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1196,Z4689,Z1196,Z1196⟩,⟨Z1869,Z5646,Z1869,Z1869⟩,⟨(R u113 Z2720 113),Z6648,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3773,(R (R Z7847 u64 64) u128 128),(R (R Z297 u72 72) u78 78)⟩,⟨Z1385,(R Z5377 u84 84),Z1385,Z1385⟩,⟨(R u103 Z2059 103),Z5741,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2846,Z6829,Z2846,Z2846⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4310 u84 84),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1501 29),Z5464,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2304 45),Z5853,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3018,(R (R Z7067 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z1003,Z4520,Z1003,Z1003⟩,⟨(R Z1759 u106 106),(R (R Z5566 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2532 49),Z6224,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3202,(R (R Z7387 u64 64) u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R (R Z7731 u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R u29 Z1260 29),Z4724,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1943,Z5667,Z1943,Z1943⟩,⟨Z2763,Z6714,Z2763,Z2763⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3842,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1412,(R (R (R Z5402 u42 42) u84 84) u106 106),Z1412,Z1412⟩,⟨Z2192,(R (R Z5770 u42 42) u106 106),Z2192,Z2192⟩,⟨(R Z2888 u128 128),Z6850,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4358,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,(R (R Z5490 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5872,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3044,(R (R Z7187 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z1091,Z4566,Z1091,Z1091⟩,⟨Z1815,Z5585,Z1815,Z1815⟩,⟨(R u49 Z2579 49),Z6408,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3263 u111 111),(R (R Z7556 u64 64) u128 128),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨Z139,Z3651,Z7757,Z139⟩,⟨Z1329,(R Z5335 u84 84),Z1329,Z1329⟩,⟨Z1971,(R (R Z5691 u42 42) u106 106),Z1971,Z1971⟩,⟨Z2782,Z6754,Z2782,Z2782⟩⟩,⟨⟨(R u14 Z465 14),Z3877,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u12 Z1430 12),Z5419,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2230,(R (R Z5799 u42 42) u106 106),Z2230,Z2230⟩,⟨Z2947,(R (R Z6883 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z908,Z4418,Z908,Z908⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5506,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u80 Z2474 80),Z6024,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3068,Z7244,Z3068,Z3068⟩⟩,⟨⟨Z1133,Z4607,Z1133,Z1133⟩,⟨Z1833,Z5605,Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R Z6484 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3393,Z7597,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3500,(R Z7654 u24 24),(R u65 Z29 65)⟩,⟨Z1175,(R (R Z4666 u42 42) u106 106),Z1175,Z1175⟩,⟨Z1857,(R (R Z5634 u42 42) u106 106),Z1857,Z1857⟩,⟨Z2671,(R (R Z6568 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u8 Z251 8),Z3756,(R (R Z7807 u64 64) u128 128),(R u8 Z251 8)⟩,⟨Z1358,(R Z5360 u84 84),Z1358,Z1358⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z5718 u42 42) u106 106),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u103 Z2823 103),Z6812,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z558,(R Z4277 u84 84),Z558,Z558⟩,⟨(R u93 Z1484 93),Z5445,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2274,(R (R Z5841 u42 42) u106 106),Z2274,Z2274⟩,⟨(R Z2997 u106 106),(R (R (R Z6981 u24 24) u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z980,(R (R Z4486 u42 42) u106 106),Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5545,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),Z6160,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3105,Z7344,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,Z7689,(R u65 Z64 65)⟩,⟨Z1200,Z4696,Z1200,Z1200⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5650,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2742,Z6664,Z2742,Z2742⟩⟩,⟨⟨(R u79 Z340 79),Z3799,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1391,(R Z5381 u84 84),Z1391,Z1391⟩,⟨Z2067,Z5750,Z2067,Z2067⟩,⟨(R (R Z2866 u24 24) u64 64),Z6837,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4322,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1505 29),Z5470,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z5857,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3029,(R Z7095 u24 24),Z3029,Z3029⟩⟩,⟨⟨(R Z1010 u24 24),Z4534,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1763 u106 106),(R (R Z5570 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2552 113),(R Z6248 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3208 u128 128),(R (R Z7397 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,Z7735,(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),(R Z5316 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1953,Z5671,Z1953,Z1953⟩,⟨Z2770,Z6720,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z408 1),Z3849,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u12 Z1416 12),(R Z5406 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2205,Z5775,Z2205,Z2205⟩,⟨(R Z2892 u128 128),Z6860,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4368,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5494,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2381 u78 78) u106 106),Z5968,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3048,Z7216,Z3048,Z3048⟩⟩,⟨⟨(R Z1116 u24 24),Z4582,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1821,Z5589,Z1821,Z1821⟩,⟨(R u49 Z2589 49),Z6428,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3325,(R Z7567 u24 24),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3666,(R (R Z7767 u64 64) u128 128),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1337,(R Z5341 u84 84),Z1337,Z1337⟩,⟨Z1975,Z5696,Z1975,Z1975⟩,⟨Z2786,(R (R Z6763 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3881,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1440,Z5425,Z1440,Z1440⟩,⟨(R Z2237 u111 111),Z5803,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2964,Z6903,Z2964,Z2964⟩⟩,⟨⟨Z929,(R (R Z4442 u42 42) u106 106),Z929,Z929⟩,⟨(R (R Z1629 u16 16) u64 64),Z5512,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z6052,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3080,Z7251,Z3080,Z3080⟩⟩,⟨⟨Z1137,Z4614,Z1137,Z1137⟩,⟨Z1837,(R (R Z5610 u42 42) u106 106),Z1837,Z1837⟩,⟨Z2645,Z6500,Z2645,Z2645⟩,⟨Z3432,(R (R Z7617 u64 64) u128 128),Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35996 ok35996)
