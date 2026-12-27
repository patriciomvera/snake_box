import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s27343 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 13422362691) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 891803996086911014) (lf 127005875364007) (lf 127005875364007)) (node (lf 17248559289) (lf 8707908145663846449220) (lf 17248559289) (lf 17248559289)) (lf 15638257831)) (node (node (lf 900812293645844612) (lf 105564391079976) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11142112669538808283150) (lf 8707800026287440527368) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1044949476249731208) (lf 16443662517)) (node (node (lf 99516339626117) (lf 7084306412609045069848) (lf 99516339626117) (lf 99516339626117)) (node (lf 30239992635415) (lf 10066591766) (lf 30239992635415) (lf 30239992635415)) (lf 64327135158341) (lf 3375385)) (node (node (lf 1302683) (lf 7896026205547059920926) (lf 1302683) (lf 1302683)) (node (lf 516157) (lf 1071957877390245924) (lf 516157) (lf 516157)) (lf 15101304989) (lf 3490135))) (node (node (node (lf 2483101701) (lf 918841536836894748) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 130855843618896) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 134154378182736) (lf 117111747322053) (lf 117111747322053)) (lf 128108541542568)) (node (node (lf 112710479093899) (lf 100067235512366) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 101164465455116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 114912724082829) (lf 135805928128694)) (node (node (lf 87421443301523) (lf 7822338305145354944536) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968418967) (lf 15973138454) (lf 135801968418967) (lf 135801968418967)) (lf 1098999269653364884) (lf 3162407)) (node (node (lf 10551816850933027127318) (lf 7896107278036934131756) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1466523) (lf 101166210285606) (lf 1466523) (lf 1466523)) (lf 1585320401323032608) (lf 3178861))) (node (node (node (lf 1105927) (lf 109961363914776) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 82472499068936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 118210990497927) (lf 2097390) (lf 118210990497927) (lf 118210990497927)) (lf 13429720636300764741676)) (node (node (lf 96217938911371) (lf 112162400469046) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282388627) (lf 108861181181966) (lf 12282388627) (lf 12282388627)) (lf 5436432455) (lf 17248919741)) (node (node (lf 6715326495144419672198) (lf 6715398554930970476572) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558569) (lf 1044936275599491104) (lf 35737953558569) (lf 35737953558569)) (lf 1108007568553951430) (lf 3473717)) (node (node (lf 53330676293661) (lf 7896071254737473241142) (lf 53330676293661) (lf 53330676293661)) (node (lf 12684992669) (lf 8560172056890246201400) (lf 12684992669) (lf 12684992669)) (lf 1990887) (lf 3408255))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 91268592222216) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 57729259970569) (lf 24696946768)) (node (node (lf 29139004497941) (lf 117661971955796) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573461) (lf 101165002326036) (lf 134702322573461) (lf 134702322573461)) (lf 6510223433) (lf 3195139)) (node (node (lf 31338296188937) (lf 7379454321087469649950) (lf 31338296188937) (lf 31338296188937)) (node (lf 106115288719541) (lf 16509747232) (lf 106115288719541) (lf 106115288719541)) (lf 1827019) (lf 3211591)) (node (node (lf 99517145063557) (lf 1044920335768289302) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575583) (lf 1153049060304551992) (lf 12953575583) (lf 12953575583)) (lf 15906709733) (lf 11544059948)))) (node (node (node (node (lf 1335429) (lf 13691805772) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 130853025046566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 614467) (lf 8707800060372300988486) (lf 614467) (lf 614467)) (lf 16577781959)) (node (node (lf 9597722763) (lf 117659019165736) (lf 9597722763) (lf 9597722763)) (node (lf 1360121175480778766) (lf 129751499767816) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 15772262603) (lf 16443416757)) (node (node (lf 6641530511650192507012) (lf 6715398552731947221016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855638) (lf 6789149499130388987926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 64327135043605) (lf 3440925)) (node (node (lf 18143888187405) (lf 6420241649148895789096) (lf 18143888187405) (lf 18143888187405)) (node (lf 516139) (lf 107763145932836) (lf 516139) (lf 516139)) (lf 1810637) (lf 3490139))) (node (node (node (lf 4630683653) (lf 819750793317302307) (lf 4630683653) (lf 4630683653)) (node (lf 12416524455) (lf 1949723) (lf 12416524455) (lf 12416524455)) (node (lf 117111478853765) (lf 9003056057440805912656) (lf 117111478853765) (lf 117111478853765)) (lf 16040960235)) (node (node (lf 112711552835717) (lf 116559910174766) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953428137) (lf 114358605185036) (lf 12953428137) (lf 12953428137)) (lf 130306155323589) (lf 7986913385)) (node (node (lf 100615985504407) (lf 6715326497336932417564) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968320663) (lf 1153056754604359702) (lf 135801968320663) (lf 135801968320663)) (lf 1761367) (lf 3375405)) (node (node (lf 999886538786652302) (lf 8264961095818015064110) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575917) (lf 9076626837863919976486) (lf 4362575917) (lf 4362575917)) (lf 123709958095056) (lf 3457393))) (node (node (node (lf 1543626759) (lf 123155503644696) (lf 1543626759) (lf 1543626759)) (node (lf 11745468587) (lf 828737101985218568) (lf 11745468587) (lf 11745468587)) (node (lf 1035937878814244998) (lf 140753462165608) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15906676941)) (node (node (lf 95668115988618) (lf 109964048269376) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339638579237) (lf 17181032462) (lf 31339638579237) (lf 31339638579237)) (lf 183623811153934) (lf 140753864720572)) (node (node (lf 7896026205551489900678) (lf 7895990175650529263644) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655849) (lf 13153894432) (lf 3825655849) (lf 3825655849)) (lf 1108007568553853078) (lf 3522871)) (node (node (lf 1351843) (lf 747682759421771784) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 1153030368606601272) (lf 4362592311) (lf 4362592311)) (lf 1925315) (lf 3539327))) (node (node (node (lf 9740061028098481635332) (lf 98966650126366) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906218155) (lf 7674674271766769500168) (lf 15906218155) (lf 15906218155)) (lf 110514274869385) (lf 16577896691)) (node (node (lf 86321931657363) (lf 6715317487938654404632) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025301) (lf 1153022669609173012) (lf 134702591025301) (lf 134702591025301)) (lf 15034097864) (lf 3350935)) (node (node (lf 101715094462613) (lf 6641602572536254922782) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 130857722282016) (lf 106115288719513) (lf 106115288719513)) (lf 1663131) (lf 3457357)) (node (node (lf 8412490009117514285188) (lf 91269867290656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 864796144030826654) (lf 108864805060676) (lf 864796144030826654) (lf 864796144030826654)) (lf 16443613413) (lf 11677491246)))) (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 130854233006136) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 134153707094086) (lf 1663171) (lf 1663171)) (lf 1908841)) (node (node (lf 13624270987) (lf 100067101294636) (lf 13624270987) (lf 13624270987)) (node (lf 16040452267) (lf 17180983304) (lf 16040452267) (lf 16040452267)) (lf 1679437) (lf 974935)) (node (node (lf 7822230220957683957892) (lf 6715425574329711493144) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091751) (lf 9076626829067826954262) (lf 105015777091751) (lf 105015777091751)) (lf 134704470319301) (lf 3408159)) (node (node (lf 85837127663780156267462668) (lf 7084360464600666636328) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564861) (lf 127554355527716) (lf 1564861) (lf 1564861)) (lf 15101321375) (lf 3440993))) (node (node (node (lf 11074084997) (lf 85772107743256) (lf 11074084997) (lf 11074084997)) (node (lf 12416524453) (lf 130857454231656) (lf 12416524453) (lf 12416524453)) (node (lf 7822338331541218279556) (lf 15973810280) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040943787)) (node (node (lf 918828891447050372) (lf 105565196386356) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12886311080) (lf 8707908114877520871436) (lf 12886311080) (lf 12886311080)) (lf 121509793800333) (lf 206716105818216)) (node (node (lf 118209782161559) (lf 7822131141761518780444) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 1044925280483049504) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1540295949585891350) (lf 3506477)) (node (node (lf 18144022470681) (lf 8265042160611307880494) (lf 18144022470681) (lf 18144022470681)) (node (lf 4094009373) (lf 1153035864956862502) (lf 4094009373) (lf 4094009373)) (lf 140752589652176) (lf 3424633))) (node (node (node (lf 9597689991) (lf 95667980976156) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 130851010773000) (lf 15772016811) (lf 15772016811)) (lf 44535120453701) (lf 1067481769849749676)) (node (node (lf 10134659219) (lf 123158187999296) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 828743699054985236) (lf 64325255864341) (lf 64325255864341)) (lf 6510223437) (lf 25636552766)) (node (node (lf 13745439023113) (lf 7822239228152575868956) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543157) (lf 13959299104) (lf 4362543157) (lf 4362543157)) (lf 761883) (lf 3408193)) (node (node (lf 1351717) (lf 738675560569667598) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 1153035866164822072) (lf 4228309039) (lf 4228309039)) (lf 8929278100447367282850) (lf 13087473688))) (node (node (node (lf 110511187370119) (lf 112160789856286) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611185293) (lf 1071957875511197704) (lf 11611185293) (lf 11611185293)) (lf 128107132035269) (lf 16577880243)) (node (node (lf 117108525670547) (lf 6346391613663047041048) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 114359142055956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 5704933395) (lf 3547567)) (node (node (lf 84122707067016) (lf 8264916051025648255006) (lf 84122707067016) (lf 84122707067016)) (node (lf 101716973658265) (lf 7231871364596804927524) (lf 101716973658265) (lf 101716973658265)) (lf 6510321741) (lf 3490127)) (node (node (lf 30239724216359) (lf 15973179424) (lf 30239724216359) (lf 30239724216359)) (node (lf 11806208975238779568160) (lf 1071971073677459524) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16443547813) (lf 13087703092)))) (node (node (node (node (lf 1597587) (lf 15033172035) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 1044943975603830854) (lf 57728185999399) (lf 57728185999399)) (node (lf 55531042086981) (lf 140753461887046) (lf 55531042086981) (lf 55531042086981)) (lf 860201)) (node (node (lf 24740957888523) (lf 116559775957036) (lf 24740957888523) (lf 24740957888523)) (node (lf 12819226767) (lf 1108016359344619528) (lf 12819226767) (lf 12819226767)) (lf 100344237589254090412032012) (lf 135805995245751)) (node (node (lf 47830836387863) (lf 7822239225953552613400) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669479) (lf 114359276273686) (lf 135802102669479) (lf 135802102669479)) (lf 121510330671253) (lf 3178789)) (node (node (lf 990895282651873420) (lf 8265042157312772997160) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564851) (lf 8707908128071660404772) (lf 1564851) (lf 1564851)) (lf 53332555735073) (lf 3539297))) (node (node (node (lf 13221601413) (lf 95667712540696) (lf 13221601413) (lf 13221601413)) (node (lf 12416524425) (lf 6789068426640514777096) (lf 12416524425) (lf 12416524425)) (node (lf 1630279) (lf 15973843052) (lf 1630279) (lf 1630279)) (lf 7315742797)) (node (node (lf 2080497675) (lf 117659824472116) (lf 2080497675) (lf 2080497675)) (node (lf 7717953587) (lf 130851413426190) (lf 7717953587) (lf 7717953587)) (lf 8707800064226900869260) (lf 206715971502136)) (node (node (lf 100615985488007) (lf 6420241642551826022428) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 11140382752) (lf 35737953558581) (lf 35737953558581)) (lf 135804116164759) (lf 3522863)) (node (node (lf 53328528793625) (lf 7527136372163099492404) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581245) (lf 8707908129171172032550) (lf 1581245) (lf 1581245)) (lf 1990885) (lf 3219847))) (node (node (node (lf 10134610055) (lf 109961632350236) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 90169080578056) (lf 59926403915789) (lf 59926403915789)) (lf 44535120453641) (lf 16040902830)) (node (node (lf 14161207443) (lf 123158724870216) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 140747420729364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 794705) (lf 17248821441)) (node (node (lf 31337759301641) (lf 7896161312436369653788) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953443865) (lf 140751447654432) (lf 35737953443865) (lf 35737953443865)) (lf 1810643) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 130852286742542) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516143) (lf 134152767569976) (lf 516143) (lf 516143)) (lf 7315693605) (lf 10603487262))) (node (node (node (lf 110512261111941) (lf 94569274638376) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304812884133) (lf 1153029265873731592) (lf 130304812884133) (lf 130304812884133)) (lf 1044949476249747652) (lf 7852679221)) (node (node (lf 117108525703317) (lf 7526983234382605828120) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 17181081620) (lf 1499191) (lf 1499191)) (lf 16309215443) (lf 3293449)) (node (node (lf 101165338624136) (lf 8264925058224903012382) (lf 101165338624136) (lf 101165338624136)) (node (lf 864792845495992472) (lf 8707610890496253411364) (lf 864792845495992472) (lf 864792845495992472)) (lf 6241755165) (lf 3424597)) (node (node (lf 100617059377319) (lf 11007123492) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575609) (lf 15973515332) (lf 12953575609) (lf 12953575609)) (lf 7986798631) (lf 12886237248))))) (node (node (node (node (node (lf 1106053) (lf 13423370312) (lf 1106053) (lf 1106053)) (node (lf 127005338427527) (lf 936839992360697894) (lf 127005338427527) (lf 127005338427527)) (node (lf 1153027620231151800) (lf 1153049061109858372) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16577847527)) (node (node (lf 900812294652502150) (lf 109962437656616) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1360121175480811558) (lf 1071971069650927624) (lf 1360121175480811558) (lf 1360121175480811558)) (lf 1663051) (lf 134706483601589)) (node (node (lf 117108525670533) (lf 6641602569237720039448) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633258023) (lf 130851950297110) (lf 65424633258023) (lf 65424633258023)) (lf 46734814781461) (lf 3424537)) (node (node (lf 1269907) (lf 7527136360068471586846) (lf 1269907) (lf 1269907)) (node (lf 499763) (lf 9002839860469435924516) (lf 499763) (lf 499763)) (lf 14832804045) (lf 3391835))) (node (node (node (lf 1409392645) (lf 878301994170105896) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 15570108443) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907840344261) (lf 135253889826896) (lf 125907840344261) (lf 125907840344261)) (lf 1049465172316979368)) (node (node (lf 112711552835723) (lf 105564793733166) (lf 112711552835723) (lf 112711552835723)) (node (lf 11745468585) (lf 107761535320076) (lf 11745468585) (lf 11745468585)) (lf 130305886871749) (lf 1112522164304265398)) (node (node (lf 100615582834835) (lf 7896125281440327368728) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 135249997512726) (lf 105015642742935) (lf 105015642742935)) (lf 1098995421161226388) (lf 3211559)) (node (node (lf 10551816850933027127310) (lf 7084369475098456277038) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1400987) (lf 8560118003799113007142) (lf 1400987) (lf 1400987)) (lf 193520556703776) (lf 3285391))) (node (node (node (lf 1006706695) (lf 112160387203096) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 1071939183813246984) (lf 1400875) (lf 1400875)) (node (lf 127007083520135) (lf 135256305746036) (lf 127007083520135) (lf 127007083520135)) (lf 15906726093)) (node (node (lf 96217938911367) (lf 116560447045686) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308953267) (lf 114358739402766) (lf 16308953267) (lf 16308953267)) (lf 5436399631) (lf 16443613373)) (node (node (lf 7895918115861830975622) (lf 7084333436405832597532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558553) (lf 1062950674377408544) (lf 35737953558553) (lf 35737953558553)) (lf 999917328870719638) (lf 3522869)) (node (node (lf 53330676293657) (lf 7896107283534492270646) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548461) (lf 1153029269094957112) (lf 1548461) (lf 1548461)) (lf 1892547) (lf 3441023))) (node (node (node (lf 13356032135) (lf 92369580261406) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865973856010252) (lf 8560036922513145774088) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 57729796874249) (lf 24696914000)) (node (node (lf 46731190542357) (lf 123159530176596) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447589) (lf 8707691946493453205524) (lf 103916265447589) (lf 103916265447589)) (lf 123709085556937) (lf 3219847)) (node (node (lf 10330428900450345598996) (lf 7527028273677414498334) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 101717107974313) (lf 2097184) (lf 101717107974313) (lf 101717107974313)) (lf 1826971) (lf 3293511)) (node (node (lf 99517413499013) (lf 130852286808086) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 1071986466035171384) (lf 12819292335) (lf 12819292335)) (lf 16443580645) (lf 11543273516)))) (node (node (node (node (lf 1597573) (lf 14228414548) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 12349300792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 680003) (lf 127556637229126) (lf 680003) (lf 680003)) (lf 16577781927)) (node (node (lf 11476770955) (lf 123156577386536) (lf 11476770955) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 15973023752) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 13758980235) (lf 134705544077493)) (node (node (lf 7822122132367603810436) (lf 7084333434206809341976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957927) (lf 101165136543766) (lf 101717107957927) (lf 101717107957927)) (lf 12544200348022960848916) (lf 3473693)) (node (node (lf 85837127537679366701088780) (lf 6715389554328785485864) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516123) (lf 108862657576996) (lf 516123) (lf 516123)) (lf 14832738461) (lf 3318163))) (node (node (node (lf 4630814725) (lf 878301994975412276) (lf 4630814725) (lf 4630814725)) (node (lf 11342766217) (lf 1949851) (lf 11342766217) (lf 11342766217)) (node (lf 125908377247941) (lf 1153049061915164752) (lf 125908377247941) (lf 125908377247941)) (lf 15906726091)) (node (node (lf 112711552966797) (lf 117659421818926) (lf 112711552966797) (lf 112711552966797)) (node (lf 11678351528) (lf 127552744914956) (lf 11678351528) (lf 11678351528)) (lf 114912724033677) (lf 7986913337)) (node (node (lf 118208171548823) (lf 7084261378811794538524) (lf 118208171548823) (lf 118208171548823)) (node (lf 7010591510958326464662) (lf 747687700647411744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 65426781003847) (lf 3391789)) (node (node (lf 999903581552459926) (lf 7379562416274619760686) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575901) (lf 108862791794726) (lf 4362575901) (lf 4362575901)) (lf 140752589668572) (lf 3482023))) (node (node (node (lf 4764852231) (lf 86871887822876) (lf 4764852231) (lf 4764852231)) (node (lf 11611234443) (lf 9127067656) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 1153055660864077932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906676909)) (node (node (lf 95668115988614) (lf 112163071557696) (lf 95668115988614) (lf 95668115988614)) (node (lf 64324987412517) (lf 140753461428238) (lf 64324987412517) (lf 64324987412517)) (lf 183623811121166) (lf 140753327849660)) (node (node (lf 7896026205551422750854) (lf 7379508363183486566428) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655833) (lf 140750642249760) (lf 3825655833) (lf 3825655833)) (lf 9076798001593970114710) (lf 3391803)) (node (node (lf 1368227) (lf 828747552714588168) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 114361557975096) (lf 4362592303) (lf 4362592303)) (lf 1925283) (lf 10200834072))) (node (node (node (lf 9740205143286557491204) (lf 100066161770526) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130303739125925) (lf 101164197019656) (lf 130303739125925) (lf 130303739125925)) (lf 128107132035271) (lf 16443662547)) (node (node (lf 99516071190675) (lf 7379400274593406222360) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460757) (lf 107762072190996) (lf 134702859460757) (lf 134702859460757)) (lf 1728595) (lf 3416479)) (node (node (lf 101715094462601) (lf 6715389548831227346974) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107875993) (lf 17181818912) (lf 101717107875993) (lf 101717107875993)) (lf 999920077649821850) (lf 3490125)) (node (node (lf 8412526037914533249156) (lf 101165472088096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 114362363281476) (lf 1581121) (lf 1581121)) (lf 15906676933) (lf 13087653934)))) (node (node (node (node (lf 1597575) (lf 14362001475) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 13153894427) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 135253218738246) (lf 1728707) (lf 1728707)) (lf 860263)) (node (node (lf 13624500363) (lf 105564659515436) (lf 13624500363) (lf 13624500363)) (node (lf 12819226791) (lf 8707908112678497615880) (lf 12819226791) (lf 12819226791)) (lf 44535388921925) (lf 974903)) (node (node (lf 7822230220957885309060) (lf 7084360455804573614104) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015777091735) (lf 107762206408726) (lf 105015777091735) (lf 105015777091735)) (lf 117112149942421) (lf 3440927)) (node (node (lf 846763051944411276) (lf 7084369471799921393704) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548467) (lf 15973253156) (lf 1548467) (lf 1548467)) (lf 14967038111) (lf 3473761))) (node (node (node (lf 13221568645) (lf 86871619387416) (lf 13221568645) (lf 13221568645)) (node (lf 11342749833) (lf 135255903092763) (lf 11342749833) (lf 11342749833)) (node (lf 8412634141899923931268) (lf 134155988795496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15772246187)) (node (node (lf 918828892453707914) (lf 109963242962996) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1466419) (lf 1108016359613054988) (lf 1466419) (lf 1466419)) (lf 130305886822541) (lf 1693418338862825528)) (node (node (lf 100615985488019) (lf 6715371533333206204444) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 140748494503968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12618104419007622332438) (lf 3359023)) (node (node (lf 35736342749213) (lf 7822338317239982850094) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953559221) (lf 127554489745446) (lf 12953559221) (lf 12953559221)) (lf 106994141370981130044981282) (lf 3449251))) (node (node (node (lf 10134560903) (lf 98966515908636) (lf 10134560903) (lf 10134560903)) (node (lf 15771984011) (lf 6125057697579801018376) (lf 15771984011) (lf 15771984011)) (lf 57729259987013) (lf 16040935654)) (node (node (lf 12013707411) (lf 112163608428616) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 9932374036) (lf 64324987297813) (lf 64324987297813)) (lf 663629) (lf 25636552766)) (node (node (lf 31337759301653) (lf 7822284264148849655836) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339638497305) (lf 1044949469739221024) (lf 31339638497305) (lf 31339638497305)) (lf 680011) (lf 3440961)) (node (node (lf 29140078370853) (lf 747682759824424974) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309023) (lf 127555697705016) (lf 4228309023) (lf 4228309023)) (lf 1876069) (lf 10940022812))) (node (node (node (lf 110512261111943) (lf 116558836432926) (lf 110512261111943) (lf 110512261111943)) (node (lf 15906218149) (lf 9076626821371245559816) (lf 15906218149) (lf 15906218149)) (lf 114912455598217) (lf 16309182643)) (node (node (lf 117110136283283) (lf 6420178589958019465240) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 127553281785876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14430150867) (lf 3383707)) (node (node (lf 101165338640532) (lf 7084333437505344225310) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288604825) (lf 7305658340891777351716) (lf 106115288604825) (lf 106115288604825)) (lf 6510321693) (lf 3539279)) (node (node (lf 56628540203047) (lf 17181138976) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047702560) (lf 1153035866970128452) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 15369543845) (lf 12215148598)))) (node (node (node (node (lf 7158066364012550996100) (lf 15033983072) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 130855172530246) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412128261) (lf 1153056757825585222) (lf 46734412128261) (lf 46734412128261)) (lf 7047028777)) (node (node (lf 42334217805837) (lf 117659287601196) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 81373255860236) (lf 16040583343) (lf 16040583343)) (lf 100344827939109294114947084) (lf 135805189939383)) (node (node (lf 47832447000599) (lf 7896026202248525037592) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 1071971070590451734) (lf 135802102669463) (lf 135802102669463)) (lf 134704470204565) (lf 3195173)) (node (node (lf 8117414155484147122316) (lf 6715398563727063498796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564843) (lf 1153049058962374692) (lf 1564843) (lf 1564843)) (lf 193520556802128) (lf 3162467))) (node (node (node (lf 11074183301) (lf 98966247473176) (lf 11074183301) (lf 11074183301)) (node (lf 15637881001) (lf 81372987424776) (lf 15637881001) (lf 15637881001)) (node (lf 5839069255) (lf 135255768875116) (lf 5839069255) (lf 5839069255)) (lf 7315742765)) (node (node (lf 3154239499) (lf 123157382692916) (lf 3154239499) (lf 3154239499)) (node (lf 12282405043) (lf 90169483231246) (lf 12282405043) (lf 12282405043)) (lf 8707854109071898132620) (lf 17248985325)) (node (node (lf 118208171532423) (lf 6715389547731715719196) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772813353) (lf 1044926379994693664) (lf 31339772813353) (lf 31339772813353)) (lf 135804653068487) (lf 3375413)) (node (node (lf 53330676293663) (lf 7822284277342989189172) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685058221) (lf 1071984265803923494) (lf 12685058221) (lf 12685058221)) (lf 1876163) (lf 3416479))) (node (node (node (lf 11208351879) (lf 112160655638556) (lf 11208351879) (lf 11208351879)) (node (lf 11068316684945203691532) (lf 8560027915313891016712) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 57729259986953) (lf 7315726417)) (node (node (lf 7748434236364146507923) (lf 116561923440716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 90169885884436) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 53331750395977) (lf 17248813248)) (node (node (lf 18143619751945) (lf 6346436652957855711262) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362543145) (lf 15570108448) (lf 4362543145) (lf 4362543145)) (lf 1810635) (lf 3195205)) (node (node (lf 88255274414891845003001860) (lf 10403086356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516127) (lf 135252279214136) (lf 516127) (lf 516127)) (lf 7852564549) (lf 10940039198))) (node (node (node (lf 110512261243017) (lf 95668786282536) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739076749) (lf 108860778528776) (lf 130303739076749) (lf 130303739076749)) (lf 936859236700815496) (lf 7852564533)) (node (node (lf 99516071190661) (lf 6346436649659320827928) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 9076843000750429503508) (lf 31339772698647) (lf 31339772698647)) (lf 14430134419) (lf 3178765)) (node (node (lf 237595) (lf 7084360459103108497438) (lf 237595) (lf 237595)) (node (lf 833265998702641304) (lf 101166076067876) (lf 833265998702641304) (lf 833265998702641304)) (lf 15101305045) (lf 3539285)) (node (node (lf 100616656707719) (lf 1044925283906158628) (lf 100616656707719) (lf 100616656707719)) (node (lf 17248559295) (lf 134153572876356) (lf 17248559295) (lf 17248559295)) (lf 16040927463) (lf 12885450816))))) (node (node (node (node (node (lf 1138821) (lf 13691543628) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 11141341222) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 565315) (lf 114362497499206) (lf 565315) (lf 565315)) (lf 16040911047)) (node (node (lf 900812294652502148) (lf 112161460944936) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1360112928808026126) (lf 1153035862943596552) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 630859) (lf 16443547861)) (node (node (lf 117110136348821) (lf 6715389545532692463640) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633159703) (lf 6789140491931134230550) (lf 65424633159703) (lf 65424633159703)) (lf 51132995510293) (lf 3375389)) (node (node (lf 1269899) (lf 7896107270340352737310) (lf 1269899) (lf 1269899)) (node (lf 499755) (lf 9076626836764408348708) (lf 499755) (lf 499755)) (lf 1810645) (lf 3440987))) (node (node (node (lf 2483134469) (lf 878301994438541356) (lf 2483134469) (lf 2483134469)) (node (lf 10920940896786378424328) (lf 15570526312) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 112713432342661) (lf 17181573200) (lf 112713432342661) (lf 112713432342661)) (lf 128108541313192)) (node (node (lf 95118293049477) (lf 109962840309806) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953444525) (lf 8560172032700990390284) (lf 12953444525) (lf 12953444525)) (lf 112713566560397) (lf 135805122822326)) (node (node (lf 118207768879251) (lf 6346391615862070296604) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505322663) (lf 17181098006) (lf 135802505322663) (lf 135802505322663)) (lf 9003002017000365523092) (lf 3309863)) (node (node (lf 10551816850382935736334) (lf 7822239238048180518958) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 855787295240175770) (lf 8707691956389057855526) (lf 855787295240175770) (lf 855787295240175770)) (lf 141302345490641) (lf 3375473))) (node (node (node (lf 2617319431) (lf 116558433779736) (lf 2617319431) (lf 2617319431)) (node (lf 3154485291) (lf 738665108095631368) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575462789314) (lf 17181868148) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15906726061)) (node (node (lf 86871016292486) (lf 117659958689846) (lf 86871016292486) (lf 86871016292486)) (node (lf 8929043885775664726162) (lf 127552879132686) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 5033746447) (lf 140753864851676)) (node (node (lf 7896026205551489900690) (lf 7527055294175667142684) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543159) (lf 130854232195104) (lf 4362543159) (lf 4362543159)) (lf 1108007568553951382) (lf 3359031)) (node (node (lf 303139) (lf 85221278220296) (lf 303139) (lf 303139)) (node (lf 1548445) (lf 108863999754296) (lf 1548445) (lf 1548445)) (lf 1892515) (lf 3473791))) (node (node (node (lf 7305658333200028598407) (lf 94568603549726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234469) (lf 8707610875103090622472) (lf 11611234469) (lf 11611234469)) (lf 114912455614661) (lf 202317388120144)) (node (node (lf 46732801155093) (lf 123159664394326) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 1071957876316504084) (lf 101716973625493) (lf 101716973625493)) (lf 14027423944) (lf 3260675)) (node (node (lf 10330428900450345582600) (lf 8264898036627138740254) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 101717107974297) (lf 130857453813792) (lf 101717107974297) (lf 101717107974297)) (lf 1728715) (lf 3375437)) (node (node (lf 6641602578041397330052) (lf 140747891458070) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292319) (lf 1153051259327840312) (lf 12819292319) (lf 12819292319)) (lf 15638241477) (lf 13087637548)))) (node (node (node (node (lf 1138823) (lf 14227767363) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1044936279022436408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 129755660517446) (lf 1614019) (lf 1614019)) (lf 15503777959)) (node (node (lf 13624254603) (lf 95669054717996) (lf 13624254603) (lf 13624254603)) (node (lf 11745452199) (lf 134149546344456) (lf 11745452199) (lf 11745452199)) (lf 15772246155) (lf 1103514964915290292)) (node (node (lf 7822230220957885309074) (lf 7527055291976643887128) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107957911) (lf 8560117995003019984918) (lf 101717107957911) (lf 101717107957911)) (lf 12544308438262509879316) (lf 3522845)) (node (node (lf 85837127663781805736280084) (lf 8264925063722461151272) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 417835) (lf 8560181053094384680996) (lf 417835) (lf 417835)) (lf 1810589) (lf 3375457))) (node (node (node (lf 9463472261) (lf 963877534855512118) (lf 9463472261) (lf 9463472261)) (node (lf 15637749927) (lf 16375832692) (lf 15637749927) (lf 15637749927)) (node (lf 117111747289221) (lf 1108016364176457808) (lf 117111747289221) (lf 117111747289221)) (lf 15906726059)) (node (node (lf 774704907278172292) (lf 123156980039726) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12886327468) (lf 134149814779916) (lf 12886327468) (lf 12886327468)) (lf 130306155323533) (lf 7986815033)) (node (node (lf 100615582834823) (lf 7379409283991684235292) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925158) (lf 828752495148040224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 65426780905495) (lf 3440941)) (node (node (lf 999903581552459918) (lf 7527136368864564609070) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074925) (lf 8560181054193896308774) (lf 4094074925) (lf 4094074925)) (lf 1153045214564942032) (lf 3375481))) (node (node (node (lf 2617434119) (lf 92369446043676) (lf 2617434119) (lf 2617434119)) (node (lf 15772000427) (lf 1044909887320227848) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575395639430) (lf 140753999085686) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 130307497500845)) (node (node (lf 783713206178758790) (lf 116561118134336) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638464533) (lf 6789077440436839301140) (lf 31339638464533) (lf 31339638464533)) (lf 183623408467982) (lf 134156258083004)) (node (node (lf 1253401) (lf 7084369465202851627036) (lf 1253401) (lf 1253401)) (node (lf 35737953542185) (lf 13288128544) (lf 35737953542185) (lf 35737953542185)) (lf 761939) (lf 3522875)) (node (node (lf 1400995) (lf 10402988040) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 8560226100085774745656) (lf 4362592287) (lf 4362592287)) (lf 1990851) (lf 10939990040))) (node (node (node (lf 9740205152082650513412) (lf 105563719991326) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130303739125901) (lf 8560117987306438590472) (lf 130303739125901) (lf 130303739125901)) (lf 114912455614601) (lf 16443662515)) (node (node (lf 117108257235091) (lf 7526974227183351070744) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 8560172037099036901396) (lf 134702322458773) (lf 134702322458773)) (lf 5839167571) (lf 3449251)) (node (node (lf 101715094446217) (lf 7822194193255813709854) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288703145) (lf 140753998102560) (lf 106115288703145) (lf 106115288703145)) (lf 1810525) (lf 3359055)) (node (node (lf 8412526040113556504708) (lf 1269792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568160) (lf 8560226106682844512324) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 15906676901) (lf 12080930868)))) (node (node (node (node (lf 1204363) (lf 14362894422) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 13154607172) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 17181491270) (lf 1613893) (lf 1613893)) (lf 860261)) (node (node (lf 7453250302387237781643) (lf 109962706092076) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745419407) (lf 1153049057083326472) (lf 11745419407) (lf 11745419407)) (lf 59928551710789) (lf 7986667575)) (node (node (lf 1237015) (lf 7379508360984463310872) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 8560172038198548529174) (lf 135802505339063) (lf 135802505339063)) (lf 134704470319253) (lf 3473695)) (node (node (lf 990878240020267148) (lf 7822239234749645635624) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548459) (lf 135250937036836) (lf 1548459) (lf 1548459)) (lf 123160269340830) (lf 3490145))) (node (node (node (lf 10000375941) (lf 92369177608216) (lf 10000375941) (lf 10000375941)) (node (lf 101716168319113) (lf 135255903395958) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670170696942895236) (lf 135255500439656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1071986469458493610)) (node (node (lf 918828892453707908) (lf 112162266251316) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3691421747) (lf 140753461411852) (lf 3691421747) (lf 3691421747)) (lf 8707854109071898132676) (lf 206716105818168)) (node (node (lf 118208171532435) (lf 7379454319987958022172) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 828753594659684384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 135804116164807) (lf 3457327)) (node (node (lf 53328528793629) (lf 8265096203806836424750) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953559213) (lf 135251071254566) (lf 12953559213) (lf 12953559213)) (lf 1892581) (lf 3539321))) (node (node (node (lf 11208302727) (lf 100066027552796) (lf 11208302727) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 6789140484234552836104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 40136939708425) (lf 131407344877742)) (node (node (lf 14161191059) (lf 116561655005256) (lf 14161191059) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 1044916484389994516) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6510223433) (lf 3129406)) (node (node (lf 18143619768329) (lf 7822320292945868685340) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825639465) (lf 130855843004448) (lf 3825639465) (lf 3825639465)) (lf 1558296054108602394) (lf 3506497)) (node (node (lf 29140078338053) (lf 10403037198) (lf 29140078338053) (lf 29140078338053)) (node (lf 516151) (lf 129754720993336) (lf 516151) (lf 516151)) (lf 7047258181) (lf 10469531676))) (node (node (node (lf 92919001325701) (lf 117658348077086) (lf 92919001325701) (lf 92919001325701)) (node (lf 12684992653) (lf 107761266884616) (lf 12684992653) (lf 12684992653)) (lf 128106595131529) (lf 1108019665060905138)) (node (node (lf 86321931657349) (lf 7084261376612771282968) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 134150351650836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16309199059) (lf 3178761)) (node (node (lf 828746454143238280) (lf 7527055295275178770462) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7084382990303170461848) (lf 91270471270436) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 6241820749) (lf 3375445)) (node (node (lf 88859811084653856798556166) (lf 747687708499165220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047669792) (lf 127556503011396) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 1892455) (lf 12214362166)))) (node (node (node (node (lf 1089541) (lf 819738699561877528) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 13959913552) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681079912863791333380) (lf 127557308317776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108474212521)) (node (node (lf 9887797121270128132100) (lf 123156845821996) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16040452239) (lf 140746883858444) (lf 16040452239) (lf 16040452239)) (lf 114912724082885) (lf 135805928259798)) (node (node (lf 47832447049751) (lf 7527136356769936703512) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 1153035863883120662) (lf 100617327796375) (lf 100617327796375)) (lf 1098999269653364932) (lf 3309861)) (node (node (lf 1302559) (lf 8264925065921484406828) (lf 1302559) (lf 1302559)) (node (lf 1564827) (lf 1153056755543883812) (lf 1564827) (lf 1564827)) (lf 1585320401323032608) (lf 3309923))) (node (node (node (lf 13221666949) (lf 100065759117336) (lf 13221666949) (lf 13221666949)) (node (lf 15637749897) (lf 8707529810309797806088) (lf 15637749897) (lf 15637749897)) (node (lf 98531217821732469624815622) (lf 16376512628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7315693645)) (node (node (lf 2080497671) (lf 105565330604086) (lf 2080497671) (lf 2080497671)) (node (lf 12148170899) (lf 1071957875913850894) (lf 12148170899) (lf 12148170899)) (lf 8707854107422429315212) (lf 17248985309)) (node (node (lf 118209782210711) (lf 7822194192156302082076) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813337) (lf 936849882931986464) (lf 31339772813337) (lf 31339772813337)) (lf 122609976533143) (lf 3391797)) (node (node (lf 35736342732825) (lf 7527172400960118521908) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685058205) (lf 7674728341350577111096) (lf 12685058205) (lf 12685058205)) (lf 1876131) (lf 3359103))) (node (node (node (lf 13355835527) (lf 116558702215196) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856059428) (lf 6789149491433807593480) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 57729796874309) (lf 202317388120144)) (node (node (lf 1220629) (lf 117661435084876) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 91269397528596) (lf 101716973740197) (lf 101716973740197)) (lf 5436448841) (lf 3162371)) (node (node (lf 31338296188949) (lf 6715371534432717832222) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362543129) (lf 1949728) (lf 4362543129) (lf 4362543129)) (lf 1810587) (lf 3293509)) (node (node (lf 88255274414894044026257412) (lf 747682760361295894) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 8707908139066776682552) (lf 12953575607) (lf 12953575607)) (lf 7852564517) (lf 10603749406))) (node (node (node (lf 756688309476966532) (lf 98967321215016) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8707709974640019669132) (lf 8560181037701221892104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1044945627757707400) (lf 7852433461)) (node (node (lf 117108257235077) (lf 6641584554839210524696) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508519) (lf 1153051256911921172) (lf 65424767508519) (lf 65424767508519)) (lf 8929188018558074372242) (lf 3293453)) (node (node (lf 253979) (lf 7379508364282998194206) (lf 253979) (lf 253979)) (node (lf 864792845495894168) (lf 8560118002699601379364) (lf 864792845495894168) (lf 864792845495894168)) (lf 15101305037) (lf 3359063)) (node (node (lf 127005875314855) (lf 130852890828836) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559225) (lf 135253084520516) (lf 12953559225) (lf 12953559225)) (lf 16577798375) (lf 13087801408))))) (node (node (node (node (node (lf 1204357) (lf 13690830915) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447522) (lf 1044926383417786406) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 581699) (lf 8560226107782356140102) (lf 581699) (lf 581699)) (lf 16040911015)) (node (node (lf 1006739467) (lf 116559507521576) (lf 1006739467) (lf 1006739467)) (node (lf 1360121175480811534) (lf 127552476479496) (lf 1360121175480811534) (lf 1360121175480811534)) (lf 876619) (lf 16443547829)) (node (node (lf 117110136283269) (lf 7895981166252251250712) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 90170020102166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 64327672045589) (lf 3391773)) (node (node (lf 1286173) (lf 8265096195010743402526) (lf 1286173) (lf 1286173)) (node (lf 516147) (lf 1153022670682914852) (lf 516147) (lf 516147)) (lf 14832803997) (lf 3473755))) (node (node (node (lf 4630618117) (lf 900827139401121836) (lf 4630618117) (lf 4630618117)) (node (lf 11342766245) (lf 15838961772) (lf 11342766245) (lf 11342766245)) (node (lf 125908377215173) (lf 8707908152260916215888) (lf 125908377215173) (lf 125908377215173)) (lf 128108407095464)) (node (node (lf 112710479093893) (lf 112161863598126) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953444521) (lf 108861046964236) (lf 12953444521) (lf 12953444521)) (lf 130305886871693) (lf 1112522164304265398)) (node (node (lf 87421443301511) (lf 6420178592157042720796) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802505322647) (lf 1071984264730181654) (lf 135802505322647) (lf 135802505322647)) (lf 1098999269653250196) (lf 3457321)) (node (node (lf 855771350710796430) (lf 7896026214343152943150) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575925) (lf 1071957877524463654) (lf 4362575925) (lf 4362575925)) (lf 141302345474257) (lf 3408241))) (node (node (node (lf 4764803079) (lf 117657945423896) (lf 4764803079) (lf 4764803079)) (node (lf 7181033515) (lf 747672307484590088) (lf 7181033515) (lf 7181033515)) (node (lf 963880284776317062) (lf 17181884534) (lf 963880284776317062) (lf 963880284776317062)) (lf 130307900154029)) (node (node (lf 95667109314694) (lf 123157516910646) (lf 95667109314694) (lf 95667109314694)) (node (lf 1482805) (lf 15973072910) (lf 1482805) (lf 1482805)) (lf 183623811153990) (lf 140753864851644)) (node (node (lf 7896026202252887867526) (lf 7822203199355556839452) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772715033) (lf 140749836845088) (lf 31339772715033) (lf 31339772715033)) (lf 1108003719927611542) (lf 3424567)) (node (node (lf 319523) (lf 738675560167014408) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 1071965575313932344) (lf 1564735) (lf 1564735)) (lf 1990891) (lf 3506559))) (node (node (node (lf 1122313) (lf 95668115193886) (lf 1122313) (lf 1122313)) (node (lf 11611234445) (lf 7231952413996934955016) (lf 11611234445) (lf 11611234445)) (lf 128106595147973) (lf 1990771)) (node (node (lf 46732801187861) (lf 6346382606463792283672) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 9076626827968315326484) (lf 134702591025317) (lf 134702591025317)) (lf 15034097868) (lf 3293443)) (node (node (lf 84122774184073) (lf 6420241643651337650206) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719529) (lf 140753058463776) (lf 106115288719529) (lf 106115288719529)) (lf 1728667) (lf 3391821)) (node (node (lf 8412526040113757855906) (lf 90170355646496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 1108016362565845048) (lf 12819226783) (lf 12819226783)) (lf 15638241445) (lf 11678277678)))) (node (node (node (node (lf 1204359) (lf 14228676692) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 130854232195099) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 15973531718) (lf 1630403) (lf 1630403)) (lf 9076870068535266164902)) (node (node (lf 11476787339) (lf 98967589650476) (lf 11476787339) (lf 11476787339)) (node (lf 11745452175) (lf 135249057988616) (lf 11745452175) (lf 11745452175)) (lf 1053954476615417994) (lf 2023543)) (node (node (lf 7822230218758660702340) (lf 7822203197156533583896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669491) (lf 1071957876450721814) (lf 135802102669491) (lf 135802102669491)) (lf 12544308438262509764628) (lf 3359007)) (node (node (lf 85837127663781805736280076) (lf 6715425583125804515368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11584834534455200006170) (lf 114360215797796) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 15101321431) (lf 3408225))) (node (node (node (lf 10000343173) (lf 918844288233209928) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335497) (lf 2097307) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670172896167502018) (lf 129757942218856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040943819)) (node (node (lf 918820095354028164) (lf 100067638165556) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12886327464) (lf 17181016076) (lf 12886327464) (lf 12886327464)) (lf 130306960629957) (lf 7852597305)) (node (node (lf 118207768879239) (lf 7526983236581629083676) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925142) (lf 11006148640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1540295949585891398) (lf 3457325)) (node (node (lf 8191210140077751713934) (lf 7896071250339426730030) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 8560226090190170095654) (lf 4094074909) (lf 4094074909)) (lf 140752589668560) (lf 3408249))) (node (node (node (lf 4765048839) (lf 94568469331996) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 1062924286098145288) (lf 11745452171) (lf 11745452171)) (lf 1646665) (lf 15906480301)) (node (node (lf 1543675923) (lf 117660629778496) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 82473304375316) (lf 64325255864357) (lf 64325255864357)) (lf 1712209) (lf 3129462)) (node (node (lf 18143619768341) (lf 7527091322972686172188) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737953542169) (lf 140750776483872) (lf 35737953542169) (lf 35737953542169)) (lf 761931) (lf 3375425)) (node (node (lf 1466531) (lf 1044920334828765192) (lf 1466531) (lf 1466531)) (node (lf 532543) (lf 1071971072872153144) (lf 532543) (lf 532543)) (lf 1990819) (lf 10201096216))) (node (node (node (lf 92919001325703) (lf 109961766567966) (lf 92919001325703) (lf 92919001325703)) (node (lf 12684992677) (lf 8707691939896383438856) (lf 12684992677) (lf 12684992677)) (lf 128106595147913) (lf 16577880275)) (node (node (lf 99516339626131) (lf 7895909108658213191704) (lf 99516339626131) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 108861583835156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7718215763) (lf 3482023)) (node (node (lf 828746454143238280) (lf 7895981169550786134046) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 6789149506826970382372) (lf 106115288703129) (lf 106115288703129)) (lf 6510321749) (lf 3457359)) (node (node (lf 1368103) (lf 127553751547936) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 8707800059272789360708) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443547845) (lf 12080144436)))) (node (node (node (node (lf 1597579) (lf 15033720928) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 13288824902) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412161093) (lf 1153049061244076102) (lf 46734412161093) (lf 46734412161093)) (lf 860233)) (node (node (lf 1155085) (lf 112161729380396) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 1071986462813945864) (lf 16040452263) (lf 16040452263)) (lf 100344827939109294114947140) (lf 7986667575)) (node (node (lf 30238650343447) (lf 7084369463003828371480) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 108861718052886) (lf 101717107859607) (lf 101717107859607)) (lf 134705007206597) (lf 3490079)) (node (node (lf 990895282651873428) (lf 7896026211044618059816) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548443) (lf 17181212708) (lf 1548443) (lf 1548443)) (lf 1843297) (lf 3514795))) (node (node (node (lf 11074117765) (lf 94568200896536) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 140753998405750) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670172895966150788) (lf 17181769832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1941613)) (node (node (lf 1171471) (lf 116560312827956) (lf 1171471) (lf 1171471)) (node (lf 3557187603) (lf 81373390077966) (lf 3557187603) (lf 3557187603)) (lf 8117504253868195217548) (lf 206716105719864)) (node (node (lf 118209782145171) (lf 7822176177757792567324) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 936839987327189024) (lf 1515577) (lf 1515577)) (lf 118211661586583) (lf 3506479)) (node (node (lf 35736342749209) (lf 7084369478396991160372) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559197) (lf 17181229094) (lf 12953559197) (lf 12953559197)) (lf 1925349) (lf 3187075))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 7305649318299359805448) (lf 1417261) (lf 1417261)) (lf 57729796874311) (lf 16040935598)) (node (node (lf 12013723795) (lf 117661166649416) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 1062930883167911956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 663625) (lf 25636552766)) (node (node (lf 31338296188951) (lf 7822338307344378200092) (lf 31338296188951) (lf 31338296188951)) (node (lf 3825639449) (lf 1098992666072973344) (lf 3825639449) (lf 3825639449)) (lf 1827037) (lf 3522881)) (node (node (lf 55528894341157) (lf 1044920335231418382) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 15973417016) (lf 4228243487) (lf 4228243487)) (lf 7047258149) (lf 13087506460))) (node (node (node (lf 110511187370117) (lf 123155906297886) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906218125) (lf 8707745983091911983112) (lf 15906218125) (lf 15906218125)) (lf 128107132035209) (lf 2007157)) (node (node (lf 99516339658901) (lf 7379409281792660979736) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 135249863294996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14295916691) (lf 3211529)) (node (node (lf 101165338640520) (lf 7822203200455068467230) (lf 101165338640520) (lf 101165338640520)) (node (lf 864792845495992488) (lf 8560036937906308562980) (lf 864792845495992488) (lf 864792845495992488)) (lf 6241820701) (lf 3391829)) (node (node (lf 88859811120682653817520134) (lf 891802896575283236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187618913452064) (lf 129755526299716) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 7047274535) (lf 12885426211)))) (node (node (node (node (lf 872488965) (lf 963853888912908312) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 1044949473161969744) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115941660810297348) (lf 15973613648) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 128108541542600)) (node (node (lf 95118293049483) (lf 98967723868206) (lf 95118293049483) (lf 95118293049483)) (node (lf 96218744414351) (lf 90169349013516) (lf 96218744414351) (lf 96218744414351)) (lf 130306155323595) (lf 135805928259766)) (node (node (lf 84023517546404981246148614) (lf 7822320290746845429784) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418983) (lf 127553416003606) (lf 135801968418983) (lf 135801968418983)) (lf 990909030104334484) (lf 3326245)) (node (node (lf 18144022421519) (lf 7379508371979579588652) (lf 18144022421519) (lf 18144022421519)) (node (lf 1466539) (lf 7674674288259443916838) (lf 1466539) (lf 1466539)) (lf 193520556802080) (lf 3342691))) (node (node (node (lf 13221798021) (lf 105563317338136) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160329) (lf 6789077433839769534472) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023060679) (lf 16510730358) (lf 127008023060679) (lf 127008023060679)) (lf 7315497005)) (node (node (lf 3154370575) (lf 109963377180726) (lf 3154370575) (lf 3154370575)) (node (lf 16308936883) (lf 107761669537806) (lf 16308936883) (lf 16308936883)) (lf 8707854109071898083468) (lf 17248985277)) (node (node (lf 118209782145159) (lf 7895981168451274506268) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655861) (lf 12348489760) (lf 3825655861) (lf 3825655861)) (lf 135804116066455) (lf 3424565)) (node (node (lf 53328528777241) (lf 7822320306140008218676) (lf 53328528777241) (lf 53328528777241)) (node (lf 1548469) (lf 107764488110136) (lf 1548469) (lf 1548469)) (lf 1925351) (lf 3383707))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (node (lf 11068532857727317475340) (lf 7305658325498614562824) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 44535120437257) (lf 24696946792)) (node (node (lf 46731190509587) (lf 123158993305676) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573477) (lf 8560036929110215540756) (lf 134702322573477) (lf 134702322573477)) (lf 6510223437) (lf 3187075)) (node (node (lf 31337759285257) (lf 7084306415907579953182) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825541145) (lf 16375513120) (lf 3825541145) (lf 3825541145)) (lf 1827027) (lf 3162439)) (node (node (lf 99517413531813) (lf 10403102742) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 1071984267011883064) (lf 12953575599) (lf 12953575599)) (lf 6778560549) (lf 13087522846))) (node (node (node (lf 900803497552822404) (lf 100066832859176) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433647) (lf 114358336749576) (lf 1433647) (lf 1433647)) (lf 1044949476249747592) (lf 16443662549)) (node (node (lf 117110136316053) (lf 6715371531134182948888) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508503) (lf 828744798566613014) (lf 65424767508503) (lf 65424767508503)) (lf 1744981) (lf 3277079)) (node (node (lf 1286299) (lf 7084369466302363254814) (lf 1286299) (lf 1286299)) (node (lf 864792845361676440) (lf 8707691955289546227748) (lf 864792845361676440) (lf 864792845361676440)) (lf 1843421) (lf 3424599)) (node (node (lf 100617059360903) (lf 828753601303609382) (lf 100617059360903) (lf 100617059360903)) (node (lf 17248559293) (lf 17181474884) (lf 17248559293) (lf 17248559293)) (lf 15638257863) (lf 13423108168))))))
set_option maxRecDepth 524288 in
private def p27343 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f241c787590e9935e61848d778f861d1e3d987469aeb10342f784370b0e146c1fb4d738b0e0fda6b8c31b0a8506660bf81989adf16442d44d6d811202ba6b5c4f50ce935a604480c49acf0734125801a9acb20cc41881b51091004600885d09887310c3578bda9ab70a946ad4d63853a032a6b0c2bb07491aae3558bd28f73072c30385d08e371c6c37bc7b90ded1ef63de87bf0ee9357e42681b510c53576007801501891de63d987789ab70a8c6acc84d110206cc4314d578bf618823d8c3cb07dd1bb637687b0883b101420e4d55838a07626a9c1891099354641a835d11012b360ad815502c22b326a7c833036620fa6a6c847107a04744194d4b8bf6187a134c269074919ae335856a9a931a243644d4781a2042a05ac1ab07ce032a059c0b3000a02d264bc3e5192d34f669e859e9a8b05f41e981170341350e0be83d7017e068a6a0c6850cfe174269fc6910d9d34f61f98d3b8f2a1e5c3aa41ab830206aa69cc56f0b3534de29887350e2508d62c486ca82271b2436586690bd21742086c10d000e044a042c1c9006217c4173823503d5020e042800301051b8e01e84308dc3000437186e09a6b18bc2474d33811a1284058444d80c21132698c5a11a5f1b54696cc670f191c0e3d98702889b103c29f8609089934ae2f2842e8a2f11ac31245118a22145c2b54d2985860e925dacbb30d5a2ed2693c2bb065934965e58c1d0d5a308a691c40d039200fc00d4d2189e615aa4ecc9d90ad51d763c5875c9a3f1ee438d4d1d867223f268dc5ff1a251c7e06983a48dd31ba438f4095830a025268cc293051a0e9268bc0910189111e20784469a27103c2244d0b881e344a387cd0b0e1d1c563778714990700540a0476f99061dba68ac6290ca5344e30684489a23182c1054d0f89c616a262dc58118b534361e081969a171efc3c64d09820603c400d4d0781da03f400d41978b0e065a682c5830a3d340e3048d01881e1132657c40f0c1a1132390c17f0e41324e0e5860d04191db62be84e3096d1bce0bf86f28e871efc3b646f18de21d0a62ec57f077e1b2a4d5c7b90eb51e86306820a8f371e343bec7bf0ef91e06383878e8ddf1bbc3b7477f8f761caa3afc7970f011cd6376877e890f05fc24347218b161bce1db81988dd71d743c5871c8dbf162425e46678b163172320c73f0f661c2230ac12b02ed121e2c68486899706040c280c4809f138c2d284cf0dd6324c36c80cb0922013a243c3c50331013e02780b7195e2292027c6410daa1ef437987a50cc6185430986190cc21f14377876f0e6a132c26488a5090e013a320c3cf07b226aa027c40705120a1c0e3804f048a19043d086df0e421d7c3cd81f7087a16cc17c86930a52199c3508c3e99271b646494cff98ce1b4a67eccd50cc133ee3de87bf0e7533e62fe861e99ef16d434f462796b61abc59f46258c4a16d43134cf58c3233aa679c35503a62cb2678c5c10b8e194a677c5b50b6e194a676c6030d3d33ae3678ce98cc633563de87bf0f49329633087a98dde1ea2649c6eb09c616942be8cd5192623241d58ca5117e338e1ea8c8c992723246718c9310b133061f783830611324e65e8c5d078a06641fb8cd919ae1284050856b01aa006c660889510de0ea41e781b70daa21043de80f70de6324c4594ce7879e0ea4672c35119c3324436a4cd589c615f466a8ce11191338e0bf885899c3216462e889519bf0ea46314cdd866a336e1cf82a099b3029c0cc4cd7839a073c1d24cd589c61bd44644cd3879e0fc4668cc5f0da91bd61d58c6280db1c8436f86f500d9333e245856a999b083c1584ccb8786193c3664cc98c32198a663c051010200140624cc587923272661c7510e0f1eec3834cc1818606b265fc7510e7b1eec39e4cbd8822104c2b54cbb856a0b6265cc4ed0a1932de2768530996b0aec659c24907760e92658c4eb0ad532be6398ca6994b061c6528c97194132b61ae8351122932ae1de8ca981ee0fda653c0bf10dd32960d9886e99471bcc3be8530994321040de8858993f06640ca83bd021d327615a830899370dac0bb4c9981fe05e264bc181025206aa64ac5ef08691c6638c87b70e411bae27186eb078e1b543de86f30e9e19641ef83e3119222fc1a283f48cb3032c5ae465798be0fd2065c6570b7e1962064c0c9001a032a375c4e30afa0fec3754c9386a21d3c1f74c918f92323e1f787578de21d5a39cc6f10e7132361a28c8b87de32263a786f30f7a3212643c6930da1321634986ce99071eac3e24c8187ce0ab2375c3c711921bac43783e5117e0d1434986d70f7a1bcc3a783ef07520eac44a8c5d10b11bae3ff8803078e0e741c881b70366210442c8c5d03320fdc0cb80f7112a028405380dd01d2235445983a900360d4433e83ef0ea21bac39e82db05b2074c15a8883117e31fe1b5806f18fb04b40bb4c7b8daa0a1c63cc7c518ef1eac39a47338f7e1cca63ac0d1003531ce0c081ac98e313cc2904c6f8e9e31b63df870e98d705f41ed86d5034631a63e387178f2e1c5a633c7bf0f7931962a784c898c70f3c36a8c6187e6317e3de87bf0e9d31760bf80ab18b70f040cc4c5989b2168262bc5c70b6e0f142c683f7032e1b3407b868c832f05fc07c819687ef05fc0cb43f587ee0e041fa4c5580f605e2629c489096931461a183c907e9313e31a83a30ad5) (ReplayFast.packedGroup 6 0x23469a4e7584aa0e92318c63104a939ce06a84fc9ce3171c2db868c9cdf00fc21a4db5807a36d2736c49b0f071da43c142cf85ca07aa0edc2cf03b539ae0308d1a883b177c20e4e638bfe398a0edc5dd03b539a624486349ccf0aec1974e65841e1892731c46b05ed398630682089cbf00a416681da9cbb1de42aa4e5b8be207aa72cc2bb07c60cba72bc5570a8939562da81e89ca703fc6384e518bce07a2727c57b0a3e36ee2af85a88a6f14dc6dd4e4d9b8608240f58cb503d1392e2f981ea9c931d343684e47806611cc0404e458be607a2721c27103d1390601881e49c7f015c23780809baf015c6eb4e3d806611d404044bf81ee0ef42c583f6838f17dc10d81c6897312e42ad84be9c770f941974e39874a09b61368e378c5a38aa71ac59f0dca1e3a719c2bb05dd38c630582089c5f09442e84e2d8a3610da715c08b04a938a62af851e9c4f33bc6ab4b938bf6389255dcabb171e130c5c58057172538962f086209c4710041584e21861a051a5c9cd010c0a2e4a70fc02d00f938762bd851e8bb7176c20f4e1b806638662f284329c2f17f43114e15836a06ec42c88c91c270edc1fb4e1187c2069a707c2bd01b538363488b849c1717f46dc4e098ac216a2703c22b00aa1eca6fcc591035136d628d86f89b33015c2234cdd80ae1eaa66cc48b012933164fb856a993f0f8c66e4c958bd610ca3dfccef1a951eee6788dea8f6f164463947b3852e181c104444b8c1a112a3d5c5ff08951b0e2f486c28f3f15cc2cf466b997a19aa105c22904151e760dd8d988f2f05fc64f45498c061522313c62716bd1e560288df88f1717846da4789881a3252355c6a90d5505260b08148831b05ec0c641a382fa068a3acc58b19b107760e281dc83b707140ed418f82f6063a0c8c17b0321062e0bd818a887b0ce466241a582fa06920d0c17d034107d6203843c838f071c0fa47498eb21d22386c7590e191d2e3cb874a8f0f1e5c3ca47718f2e1dc23b5c7970ed51b9e3c586e68ec71e2c3b146fd8f161bf23b4c7ab0ed11c9e3d587268e7f1ecc39f46e58f761b921c7c7bb071d1d9e3dd87668e8b1efc3a246dd8f6e1b722d9c79f0b651e163ce85b28aab1e142aa47838f0e15523a5c7890aa91b963c18554871f1d2c1c740018dca000236ec6dd00011b9e37380009c0b18142224d898b0235ba17bc40f05ed17660e48d8883b317640ec4d35882234d2371c40d0dc534ae2068d2a98b705fc62d40db8306036a12ac1cd04a908260e58208840f072c103448f8822123a0c9c17f032506560bf8194833705fc0cd41ed839207b20f5c1c903d5079e0e481e683d307240f4420583960812218c40d086110de20684368897103c22542c5839e0b1227ec41309f907960e481e4835306040d441af830206ba0d3c181034d10ce2068432885f1034217432980be0ca26eec6091bb9324e0318c92999716246654e03873e0e6c1964e018d2621526ffc4f30a8137f6090801a9bf711a46894df9847201f26fbc0571a0137d63028d129a17015c6854df380aa08ac03e4df1855e32cc1584cb587c632d26f7c055045e36f26f6c48b09750c2e18583a49a2301446884deb8c061a726f4c08f018d379e0298147000e01f2688c07d000a031a194c1cb0652344218cc1cb0632182c103420b8396082c104830b1a31363e2c58d8e9b7b072c6de4de58f1e1dde3dd87769bc7330c1f6466b8cd615ac06c84fc995f018c6574d8781aa15aa2a4c5490d39146628c8d86883f101420f41f7838e07da6f0c3bf0749083602f81cb065208323d0c1cb062e1e826efc08d0ad536f63058dbc9b8f14ec6e34ddd881e018429f844a8893103c02b84489b7f17fc6df4ddb847a020a6ecc6690d3d375e20785ff08de1122293c1cb0f41148e29185590a4d10d620684349bab178c6e9c5fd0c4137462b28dcf8ac215026e6c28f0749372e174837e9b93170c2e2801a896312c4252856a9b7f17946df4dc78a6a15aa6e2c66d07490c7e18f832507491b0e32886c304d1370e0e5820a8def17fc23385e50c4501ae37b806a9b8318a43284dbf88ce187a6dec319041536ee29e856a8eb709441d246f78dee1d6a2fcc1c70bf20c140fb4db98cd21a726dbc6011b6b08b43104db38472020a133c27504ce0e926d8c561096915262e386548a8f151c2af85489b5f018c6854dad89e6151264ac6690bde174237cc40d19290cce3c586f886630cc41cc83329b57001c00181408f47000c0a14445881e111237fc7a30dfd0bde02e844885eb0bdc1c982f49b5315ec6d3c58f0b511e8603187a09b4b04ac6d1c5930a8936462718d909b4311c42f2861e9b3f2cfc0a4c15f15a505160a4800f028936766ce8d9f166208745a04d9f8442088c5964d9d949a292410f8a449b37072401b81e49b330f3469e4d9786a60cec1a689169b2b0d7c1ad89129b2703440844d918af616a26c7c0150142327a6c6c4e30afa12fa397c7ab0e5d362e12282869b1317cc0f64d878a2615aa0d6c397072216440d64d85862a0c3c1d24d8387c60caa6c0c0d102852ab65568aa09ae716dc32a472b9ae61caa556caad0d5e2aaa6bfcd7f183907660e2802504b207626bfcc210d5e2f2a6bec66919d935ee068810e8d4b022405846a18d4217043524d738f761f022d8c0f11ae50836305820c8b5f16c42ab85ae8e9b)) (q (ReplayFast.packedGroup 6 0x235e1d38351191d1ffe3ff868f0d26235c45f81310a8e05dc68583309dd31b4c75c8ee89f2b3ccc46a4f938c7e3e462698f2a9f1f26f44594ee986a23ba27c4c691196d1ffe43787290ffe3bc44dec58119551ffe394886f0ffe26f446483cd0afe369c19b88951f12235a7c5c67d0aea3c627c4c3a91e513ad634884ed090a15d475a86d2937b23247c58ef1079a0f142438f891f1e267c31f89bc9f1f0cdc1d38ce09f173e2c4644f8d878a0fda7c5c4cf1e553e1e1e28f87090d3e260278f87895a08d27b2c72911913d5e1f78f4f98be1b4a6bccc850d2635e2778c8590366232270ac57f1ec9081e3058206994f13ec06d47299e9e21bc3ff8ca70e511cb61ef82aa8e533bc41db817f11b222542c684871c2a03dc45987290c6e18fc7ab88d30142315c39682a71106366c312873f83a60d5430c840116f91cb61ed8895075a05f44528255048a392478788bf0f820f741c782b307491ca677888d90b1a385407b88b301ba121c04b83b7032e23547c3872918ce1cb444182a71ede2292396cf870e5a1cfc33e8f6c9f0f0eb479b88a5054e220c0e982629f0b1e1c7c1c4d90b35329e7a78ca71e930ee436c8e90994f22fc3ff886f1e9e329c7a44f6387721b2a7a4c8951e1e1f043bf873d114a3d2442c83b70b023a5c1fb80971ec6037407b88b31ea60a9c4414f4987be0ec41dc857f0db21b2c36484031ef618dc33b82a7066e22cc7a48882994f21bc7c08ca71eba235a7c0c58f1eff1b647bec57f0b553d761ed86971eb93dee1d9836f0805312630c8c489eeb09147ba4f798c32197a7bbc3dd07493dd605f82869ee71bc435c4f7189be166a7b7c3d70da93db61d681d306aa0b6a24dc7670eee126c2a9850c9ed703dc0c94f6989be33f27b3c5ed03d11ce6143873909913a1e2f48e870ca13d9636c86ca9ec716041db86d91ead3d3e7a7886f108206e446c8e97076e16047b086d90d9612b42d74f618db23b62724c6931c913d3e7a7886e9ebf1ad475c86d29ebb047436b8f5b98d206927acc69316513d367a682869eaf18dc3654f5580be08127a9c3ad056a0cec0e982d51e62098a7a8c5ed03cd3d3e42081b110b13d3638b87369e9715ec7564f4983a609741c682d69e8f0edc2014f4587121b527a1c7c50f523d0626c86629e7f079c79ec5f10bda1b3279dc2631e733cc416d4f37848a098279ac3c50d953cce1e281969e631cfc3964f2f870e0b62796c58f0b593cae1e78cfc9e530fbc3a78f2798ce3be2378c6f10f693c9608a85309e4707fc6c14f218d223c7e1e786d29e3b0cac19681310a911ffe3ff886e9e371d7c2984ee58d261ad23ffcee50ffe232278cc4ed0d2214343de86d29e2f319c78ac3db1df13c4e6338f0f87b61b523ffc1b30ffe2162784c34d07dd3c060ef82ee9d4b158425d4c8b8bd610d23ffc3cd19160f0478385811da61ffc40183f71a1a3c0478480dd11aa0e9c33e8ea5117e0ad419c8f0f05b20454097873b11ae1d14788c69508793a966458f071da63c041e085811a1a235433e87ff10063c241e68ed3025a0e9c0bb806f11060d347524f0f8cfa05dc787806f11053c3e1a683a705b21cf43a883ee9e0f06ec46c4efd8d1e04541984ca983f60caa645cf07037623647838ed31e0e3bf4654833707060f4c6454f01878216041fb80f7116532a67838f0107763c3c2c08ca89e1f06cc42c4f019dfa3c1c0d983d3066e216445983c11a1a16041fb83a711aa037433e8f0105b135de34b83091aee1b4a24bc485092d3c3630c86b69e171604784cc5b07ee00d404f80e900353c1e77288c89e0b17bc2194f038b020fda780c73b18ce321a77fc6930da63ae43594efd9dca232419b81b31da60f3442c8d0d117e23541b58365110622cc1d3867d1d4b18641f787539d4a1d4a77dc58f09ca16a23bdc4f701b51c36386877a9df31a443694ef78bda07aa77ac6190cc93bce1b9806f02ed3bc646c81b510b13bb6243858d04ee1b2a772cee51dd93bbe0ef82f09ddb0f6c15488d9110606d430c88590daa199c3e288d30f52137c3314eeb89e6150a774c67d0d693b9e0f8830693871a4434989c29dcb1b641da857f0d96193c76c4ee38d2622fa770c48509913b7e70484ba9dbb03fc1794edb8c321aca76cc4e50b5d3b5e3c3859a9dab1a4c75d8c8499fb33f436a47158e2a1322769c86f036e2102768c591192d3b3e34b8e49856a3922766c3db0da631a40d14ecb8c121112764c76f098d3b1e2428ec29d8b03840c64ec38daa1dbc2644ec1890a126a75fc10507ed3af63498c4c9d771ad475cc6ed0f851dae3b587c69d6f1f0427586e49d6b1d2c3e34eb38b02384a758c6970da53abe349811b06113ab62c785aa9d57039c0c847738af616aa39cc7390ee51d7e3af87c69d5318242244ea78be2079a752c6ed0d713a8e5628b5b033e2c7a750c48f0ad53a7e290851d007a325274ec03b03c93a6e08a868f065d3a662f381e69d2f16043794e958b020662749c061088d3a461ee836908053a3e0b38d809d1b20e405f88329d17179c01881e899bb11bc66e4c7580b231d26f0c68d05763782744c0d30589176e28485da9d0f171c3464e85855207b2741c03703d13a061fd83a49cdf17cc7374e7f8b2631ca73ec66d058939ee01d85f105da07aa73cc039086114f629e8d009cef17cc01f84369a6b) (ReplayFast.packedGroup 6 0xf5475849d380ae274a4e3c5f1138d1076015841c8397180c0e5453d8c0a14f25ecc0531d1d2e4e2c38ebe946b0f843db4a2d98861aa43568bd88eb305fc3ac4a2b876e065a4eac2e113a927462f789d0944300fc7224a1f8772385250dc58d1e0d08de11b8e8a941711d470d45d9807e1762503c3db18da319c5034a0987c23e5a503c9f703421a3c08a8544940b15c426f85a0940315e47dc49ff89b233f24fec573075e06fc2cf87811f6527ee0cc8fb1016127e6081819a93ef0f6c36949f5877e03fc34482f293df07e46c149e9879e1a447a789e293cf10bc2c58ed285ff31b463381a105fe1b4a4f2c3c11e15278e1ae83f493c334dc0d049df877a065a4eec1190341276e2cf8d2d0da5276609483e50655275e3278234895f00c41198ff48947128c257856a93ab034c73e41c7808a071a4e9c46d1fdd274601e8e2c939f014c0688167028d272e0d881b910c127260018d12938f08c47dd49818476374a008c0130021176e2ef8e5e8acf159c41d80e310a5159e07380e51061072e3148654819b00dc0e5406b944e0334035431793ce084c4f440cd841e2e4c5154085807e3fd2035ca27010a01ac4e68a2504362812035ca270ace17b4107827313023eec7fa803f007600740428317019a27344ef89d50086289450a89db145a3f840a8806b0bb5159e04289cd138e289218bc1830ac6159c0c0805f06520c5c3d085410295271e11089f8930302144e68a250446282a265c4cb139e272410c89ca8f17271c3c589ce8997132c4c049c7938e281c10989fa938f086c11089f49303283410d89fe8f17272410a89c68997088c10b8a06889704c40b94085810a083c500844b140a08444fc444b841e28040428e0708de27f410f8a30810b0214505430582ce01f20e5c5ed04f607a2042c20f0ac6159c0c089d302d6021418281cb1b7a3f4c2a2846f0996112c7eb872913d9132e0e58183030a01dc6e4801b1b860da47ec89ec88df18043c5430593a605ac10785630ace0c1426585e108de3f2c66e44cb810a0c1420781c913ad0e762348080860b0214265808513a6083c18285e10c4a01dc6e48620860b274c107830500ee3fda182c9d3073a05ac2b185670a8602140c1818503021ca47eb8fc11a46287c55d408593a605ac107818100e2014402a8057060a0e740428728873b083c4f78a0113cd021610789d302d601c4028805500ae0c14001816d0aba159c7f18fd713a2322c0428520860b158c2b38543073a0e842f08b931c2e0cd44f18a09142e158c2b4855d0ace060451a89f113b20c14296819f1301274e1078a0113f227944e9820f00aa014c4ee821513c22e4c4f149e593a6083c4f289f71436288418b8a1e9443083c2b1856713c208547ef89dc9437083c0c185630ace06040a089e1042a27746de85270a9527de0c181810286278410a89dd1c0e278a4f2c183073a0e840c085e11ba627dc0a1862113ca180419a49e586fa10044f24a0180623fd24fbc6250ac6159c237854093a7274c4f6802f02fe158c2ae818113ee16ac5008401140528662f0865093ef00bc50089f69407353c4184a01829e276a4fbc18102fe35924ebca191409274e107807d041e1e547fc805700aa3fec4e88b931442015c50d84c31fb927464e88a0313a6130c4fb8a0093a7275c10a89d293a3158c2b4855d0ace2e3c66284c313a1287e5128215140927be4f4821513dd280e5018215143d3fee1078ff49ff3083c041807d08ee01547fbca051fea28664fc8215144927de50c821513ed3fd61398f668e331c646aa4ff3806a02b27f8c23d0c493fbe01680809fdb119c6a54feb853a0322066c295019907260c18185039103360c2818100b603327f4c877036221827f3c5730f393f9663783f09fc73f0402b8fd69fc3118450a4e6180c639827efcdbd0a893f762b485630aba159c4ec4fdb990a31a46a24fd982fe06043eb87df03661ff27ebca15144a114c50b4fc18bd600cc2398fc09fab11dc3124fd383060614206803300353f464698859013622527e7c84d110a026c43c41c9839200c400d4fcd8c0218827e5ce170a8905d609881749f9331647e3cf130f19176e2ed89da9f8b180c68a47b98c521ee27e1c40d081e11f27e0c4a9086537260c181851b911c6e38d80689f7f17ec6d04fbd879a0fc26a4c585077e35227ddc2e703cd3ee604d818e9f6f17ac2f4851c8c5f18bc2b54fb58b0e02442b54fb38ae63b127d8c487006a3e327d7c1c1038620c209dc1350276006a7d6c17b0ae61b927d5c4f30a3d3ea62b88ec09f4f1a0434385d09f4b3214696859e9f470f942c98fa1827a06aa7cfc5c10b6a1a327cec48108f617fc6804f9b87ca04a40d34f998b2604ac0d44f978b2604ac0d54f6587ca04e40d34ed38bde36d421a8c03814e066a387c1a304c71c3c2cf425f84c60e1412f4bf390ae06d44364a9588be117454a4a7997e629e42318c028e533d943948ed2995b0ea41e68cad07dd3d6e0fd83309e0f0f1436447ff87b63d6a394c72910de1ffc78388c89e6b163479a4f8d8b1a3e327cac3a91e6d3e3e2c68caa8927154c249850a9ee315c47b84f6b877a3daa3ffc7290ffe2322778c1f906611ffe43787290ffe3bc2647c0f90a3d1ffe43783cd1f1e3e543ff86911dd11ffe43783cd0ffe1b4c64787c89a1704bc0bb4c8f9f1e))) (q (q (ReplayFast.packedGroup 6 0x3afe15a833d1d7d43c606e82d8a0ff0f6c83f8ef8a1df001400a810ea1db16542b550579f1a3ec40874e379e6a286c1e2817f07c2415c2438f8d06ce275415382a91c6d40461f181f907b627bc808832ca1d70f741b3840293af0f0c4eb50e987860e9286fc583097a437c25d50e78bde1a32872c6130cc5438e34a86b4a1c3005400780c6a1bf108427450dd867a0c22320c6411a4519ce33984fb05890b5e15a82d6a1b711b403f50d9874e19ea868c3ab07e533fe67f874ea19b0d3c6f18d22871b0e3415990cc9aab046c52e46e98dd2355233dc3cf21a119e631b8f628b6719e433d85b2a1af039c33e82d8a1ab13b4285504d87ca4132507c0cb141d434e0fc8c9ea113422438450d186a20fc2867c2c113dd3b3e1e88ecea19b0cb46bbc1ef05050b261c682c904b529761ea8d7685133e6c0948a5d13b10a1614483890509432e1d7857701ce0632745c3d31d15432606b82c4a18f1c1c0c64e4b807e392a862c051018d430e003800f00f9417e23685429683417c5a050c1884a13a285fc037006a0bba54ec0b3153942f61df906d080542ee63386cea0fb41f43a750b9879e1b52819d0ad206602c2130c3a904c129361b88a4ca16f000c08550b5877e3fdc36650b39a8e17c2858c3bf00163e9c857c2f300760bc2856c00d000602c280bc017001602b20f0c1e1202d42ae1ed81a0a1530efc34485850d990bfe1ed82fea14f0f6c0d150a58c320d2470b50a38d2633aa84fc3e7213d33fe1e78cfea1433e6c14a89d8a13f413c0618053034d42762f8803105dd1076227841ca137170431050998a9a14c284bc24f014233621f6c3c907d9341627987b5884234123a4c7490f691a8e30586a29d071ea432f4c93877a324c0828e828be30bbc2f881e8a12b01446b4501989e6160c210851c9a4304e4099801a949b0aec80c4a478b063482522ca4d148e085452250938006031a836d06d1435424670f802d001a02b2601c58b077a300a847c75f0a5d407627d856a82030ef4080901ca11b41e43a7508b87520fca389c71321131c0c0b14fdf97260ef40bf858b097e1d646c78fdea10f1a3c3584fdf9fbe3882842c697188613b408d8f1a82cb0d7c0b24e838be23a0c1774e9b87b631b46338e9a8be30bbc2f882f299530f946544e8f85763a3a7a6c2451e993fde17885ed1fed420e2b085429fbb3f741d24e379c6e0e92840c02f021541fe3e3871713b941f663389f6a0f704f4828507998ce372283bc05100f941d62c981ae98f70f6463d450f8aee143a143c3d9050d143e071850ea0e70f8463950718b0612d2826c593027a06ba531c69509da04742984a5da09a0cba529ca5d14a6087c531506f8aae147a81fd03f14922cd410d8b40a0db0ba47c6506b8c220902834c6db0d9541862bb9060a0cf16347c682e90d9941962c6848704ee1b32831c57707564186071818ca0bf085459a505d825a3c8a82dc3d1190d41662e185c90ca5415e1f084028c0f181c8048654a0231a3c08a9010a07717f481d869ea0ab158404f8094a0a71a4476649e189da2782807c3db201e3c3a828c2bb0655413e03e8e1f005e064a72fc5871cbd4136305805b0411412e30b8662a09336ac029807ca08f13f42b550458e2e1f1c4fb504387b6310c08e900ea083410410e8217165541065238211148940fe81f8219042e293281fcb3b0446291a81ec3d91df140ee2dc8620a0731c5c3e386d6a06f087c595503580a6051a819c007028d40c602a8e30a05f01546e14ca9827232a275fc1170611324e2c38ebe840f081c649820500be151a816c74f07e940ae1a283f520531d3c63383cf190d409e2b48634a04b03fc17a502386ca112a644c3cf068a3222810cf4f07e1407e31b8260a03b078417741d18c6e1aec12e81d105e13b4e3448ed2a0370e6c13e501983f2276280bc0fb05dd322664483f0a02b15642a15013825e11042a3501193ee403e63481a09d3727dc74d81a0a01b15642b284bca0170d6c1fa4ea58aae3a92804c24d074937f63a783f2824f049c6fe500780a202027f1c0ab1fc51d163a2873303e20d04140500582f205cc02980809967060c15e8cb29ff3030c7fc4c038202300a801c05b018d4006397870a9f6b3ed47b542819dce0e341404fb598e602247da4fff81de040400d4eed8b063bb27fec3cd06ba3f944ee4ffb873e0e541784ff98182006a7fbc2f105e609ee01d81e883370eec0828587033609ec17a4fed857a006a7a6cd4307ae3d327f1c58b03353f8621080ff1a093f7e077801a9fbb122424582549c5f335c71783a49fa706641fb80350d493f2e15f83a49f77103c23c4fb9874a335c12685d09f6b06ac6398059018d3ece01c84369f5300540a34f0b8b162d6425681988cdf19bc2e84f07895a139a6fbc4811bee11e277fc05504093bbe1c682829ddb108425a4ed38842148a762c2dd07493afe082819a89eb13d428e4eb1849a39a2747c3e50749390e01b8e4297270ef45c94e8b823a068272fc3bb020a02ac0cd4e4586b20fd271dc27d04920aba716c2bb1c7538861de83f69c370f6467e4e1787aa3bfa70ac17f1f69124e2a784929b1f00146c749e78bde279a6e4c3d90da936f62f28fec991f13cc6474d6589a23ea26a7c1bf1f6534de1e18eec9a470ebc7624cdd87763bba662c0d71c4128061d88a009887) (ReplayFast.packedGroup 6 0x2fcc43b88d1036621828dfc5b50d3946f673784e31ced3b761dc8edc845f01541178080a2df15ec8b751bb8bde31c20c9c3b703252cae522822104362caa81cc3d92072350a8dcc56f0b3d3d3605f8f4ca36f0d141f651b58b220f840d551b38a763b2a8d8c489097546be1388a20966b2cb459a8213149100ae01581dca27b44f478f51ad8b4234b44fb51ab8b1e3baa8d4c5830a39468e27088d2a16f003c85b5197876645f4201516f8a3a157c2d54ff387721b1a76ec6d90d9131c62bd8c709b470ad46aa4bd185760d9476e4bb189b23164330c66104631ea43c9406d8ae601b442b83cf046218dc4ff42318ae601b442b856f10ba42a442983a706a2215c114c3cf19c101b62b9856f10ba08a427982310d1e1a4c42a806d109604f46d1406d8ae615bc42e916f0b2e01b42748421045213cc2b6851d0d12214c118869310aa1a3c26c854f1e1e0f6c3e28ec30dde02fc26388510872465c2a342318d9e1f1437787c30dda15cc2b7885d045213cc8b7856d00da13642a7859709d2131c21084390a3a19dc34488530d621ad4308861906ae11f4426807b106108a62b984d90a9a153c42f86910d9e1f0c3e287c70e6a1bbc3c385310992168c08a80b7033e384442541c786720fba036c5730ade21748b7856d00da215c8d181c7084208a411885fb0c0a11e2118c4d9183d08a642e8421077246743e987d71fe6190c35d84f50ba1071e2b9806d10ae15bc42e856d22de0ee48ce84d910b2185c60e8d4b183d01b62b984d90ade21748b783eb2352275c6a4885306a22f4415882ad045208e41078231047609fc5d88a85171e30ac0228021038e185c03651a987d6469e2cb86daa34b17fc222467b8b4634ec33d51a389b23092823cd2d0b453fce82384b918a615942458d410a4a332c7f951a190ae33fe34883a719fe19ea8cfc3a706a23ca2734c6431cd1467632486850d99466e2cb91998db6275a8cbc7c70e2e1f0c37683db033a04540d08bf313960a9c098884d10be18641aa86910d6d1d36122874d1b9146561d7818c834b0f6c0d2519387b2276a0f3c1e503ce000c2da8dc2a3231d5c1fa506587864192769c0ff1da5363e0bf8d8ea30f06dc8c3513387a644ca75cc36b1d71353e1d78d4e8a7b018429e4e4987aa3922774c3cf1dd1463e1ea89a29a5f34bc2cf518d94ea1174543518b85e236d4177418f8762063a8c4c5ef086d461e1e689dca30b017c6c043e987d20e928c1c00d000602b2176c58d1f1a0bb48bf4b7789662dda8c0c2530c69458e8b08a7522c62a1a8bfc3bf0d9944f689e87c6a2fb0e641c882f0a2f7168c69d83f4a2f3005400380b081ab035408551778fa2070c3fe51758b1a1b328b9c3cf1a610af600382bd01e617c28b8cfa510d5272e2cb89caa2df15cc2b8885a8d0706fc3eb42bf857e1a0a8b6c46117d53a3e0c08e8ea2d7202426d8802a2d33ffc1fb5167882617342e1869f0a9545868b08bf508aa302a8b2d16114ea458e2298a7aa2c3116c2308be8936715c42b789b2a2bf15c42b788daa2bb04c4828515b8b1a3f4a8accfa51181455e2f185e705e145562f28434a2a70efc83351518d2a2c8a4abc5730ae215bc4ab49cb939620cc0df884a9397272c0da8830a29f1bb435b49378ae615bc49b514d9f4a21528a5c3bf1f4e1b328a4c8350372218a823c589096935ae15e82bf208d31561b880ff18a92d5e432884b140221c25a9cb5316ae1abc59e46838d0635aa5a0cb411659451e46481c110b1451644081c110993ee61dd8fb8a2871a0c2904fb38e0e2802762cc05183a116c53f4ba38bd610ba5bbc5eb1f652dbe02b80310101098e13181a085c70b8c7624a5b82e20b940bb4a5591fe0d144804a5394b62dbc52a82150442294a5b7ca5b044608645294a5594aa086c5b74a5b94b62ddc108821d14a52dde5d1821314d9296e5be8b77042e296a8a0d141228608541108a60a287296410d8b74a2832e44543821317653ebe7d78857037e20fa816cc6d2059016e02c805b20a12fce5f981c10376212a89fce8b11793fb666b8fed074944f63c385a09dcf0f44773513ba27606e40e1886ca27720cc0dd883ea2730d1441e5137869622f27d4c00d1f5144d60078003022144ce08e81a499872804661908a9e530f3c79451318b9a16ec346472b9e6e1cac6e44e839d061f12897c245050519e62ae867900d544b62c28d410d9144ae31f809b04bd35ce6ab85fb1ae544a608c871313b943c633b90f0a24f0ad48795125825a07fc19851239b363a740c95121832e1a3288fc6170e51323e2c38c8ea23b161c0cc511b80b2050a88cc0a501ea064a88bc31b06f1443e190910e9adb00b46b65093800a424a88ac00500060312889c03100f919be65e866f0ad544461088b8ea21f035c87ec671058943ee3bf825a9d570ebc7554eff9f1a03a487d8f9a9d5715dc7554eef83e20d247778ee6840b081477f805f02dd3cee0e983ad1e75433e2c580f521f93ae609190ce992332446214c799d721ada142cc7905093b3e1228ecea21b047452e510b8c321a446755109825e01440bb4fe387823f8a883c3a718c527e62c383c1014a27e2882c1d316651cb63968402a2073a9c7a886c6a2030a547cd50ff874e0b6287ec0a7032943ee7d88ff8a1f309dc15650f78d22311a87ac0e5197143ce12283ad071d)) (q (ReplayFast.packedGroup 6 0x29240a88ad090472b3451c814f147d206e40d890106a223f240dc35706ba264240acb7721ce1b323d1c0070f45203e07b8f00901337246348d428cf70e9c33d401386ca3962005cca50026002c20847fd8a5a2d323f8c3a71e111fae2cf878d18ce3c823f2c3ab236d1f5e1f2812906ca399a209c59f0f321d5c8684013994a206c3f287d7001648040099167102a104c40786911dd23e3c3f847d78016329440d920d0fad1f7e15d8e9a8d071a4406244139e66004a062c56f002f166c85d878c8027484400587fd0fd61a0c00980170fae47b440488150b2603143ef84130fe20e9c50b867a8fbf1a0c3eb87eb23da202440a85930fbe203c410c56f1f9120261e7869119fe276c3f8856f0826203a3f5c00b22ed1f9600587fc8fa31a3c65b46a78db63522341c00b241a1ff43e8862386ba15cc2cf8d3b0621104e082841287e30e9c1a783f08b9b13842e4431187560c42208c6db16c5002e652881b001620242b8921708221732005d2170016329440d866700da0a942e6c7eb0b9347646e4401987ba00622e1c3611a4d1046152800a881b0f646984209a3b23212005cca51036082400585c30d4e329440d86230412002c2e19017082210342738589097a18dc5d845c38d061f422ddc59b1a5a34fa0a0c3b120c100661b08e6680170edc2c691f3194a188c27491ed194a082440d85c30b9a1f941db858d10421b340a0817f0412172400b80190b760954153800a803347b46528209003116ee2dd85cd07ba3782410d1dd0c45002e2e185bb0026002c03e8fc28283161c0bf8cbd0412329440d85c30b9a05043f2d2050b261a7482c8815081f1a4461f4141a0b22d7200cc5c30b9a1a7c00c8593105a2d8200cc40f0032004c0a085470b291a9e652881b0c46133c208840d202e208436f86618c6e1982104c7e50b86004c41186a7105e0822353c8231412170c2e686a70d3a2862540cd2d1a711a9e4118a09105a170c2e686a720b230fa50cc36902520cc2417c5c3002644046e148238fca188c2678ca510362864417920707be0ee441184030b8616ec310881b240e405c208840d0c4e1aec36f84e690471f941b4836f0802170c2e6869f001616ec0f48b3316da1a4c41147e58fca286651583b70c46002c00b84870b1a3e3c05884ad22621b323f2c3b9002e172415382550c46133c652881b105e06041f083a505661f943eb87eb02f60ec43a6c3d90e9920be41787df07ae1faa417d20700da34c2413c16b0a8d188e31191d323c5188e311882f241647f4652881b240a164c26c9059102a47344134a17a0b2475c2618ab8905f329440d84d920b22d52413c6911859200e0df90608c47329440d8fbb22d63eec2e185bb105e188c417823d081a209c50b8bef081e30247dd8a8108aa200a50bc5c9143220be2e485bb0ca2209c7dd840f081a30245f78c2708a6200a413cfbb142e209c31f882e9f7710347dd85bb0b86188490b82a710121f943f592198c7e386a185c29f0615485e65284d9103548561f281aaa4271a447745211994a206a907c3cd211548360e087fc8cc319842d1482d8d2620b254aca9514f13f0e3108fc2a3a7103c20691d2a40348043fe520b8822103480b92098b1212da903c7d7036a1f7a8e9c47b0b8616ec207840d23a611e2415c3cd21a120960af8ace904720ac41181d3104948163ef81b90fa1480e15d85f0a347137c8d1520183761f7a8ffcd3b07e13ece7d9878ea3fb05fc2c58cbca3f70d8420148218ae615c44105167881e164c0958fa322cd47e62bb91f78cfa32e28fac18d0e0e1d4418851f3802e27ea8f8d0cb0e1a14328f7c68f1ccd3b062698ec0a2c345843a751eb876647aa209c40d08261a242c28524a3db05fc2c68cbca3d70aec1b082f2a3d30aec1b083dd065541061ec8d2e966b410459a51e18d1e42ea8eccd2d0b353f662b185aa994b17242e18ca51fb1474e03d86209fb3103c20691d308f63f642dd85c3047a18828e9d1d31fb33f648f1516198ce42e27ecc5c9081a103c23c85c3194b194c2bf84cf23c2104420991e91fb215ac8ec85910ffa0f3c8b086d51e6a1f1431b8ca4a3d32dac4f891d8a3c7285c40151e18db247847bec5911ef9478636c85af099e1f7c1ed8cfd0c6e287a8efc2b5221947562c785429cff0f8473f51618fae06cc3ef4fd78b0216aa50bd161081a477c50b8fd7047a47527ebd1df22c208f4206840f1fae285c22791e108a6478a8f0c40d081e3f5c22791e1186d479e1f38f96a3cb155c1fb51e3881a13a48ec8bfe942f103c2068be9089e170c2dd8a17180a117430f8c0a942f103c50b844f182a47868ec84e8a3bf002c009844f010245828ead1d517d6114c60e51d588ae11445fa51659bca142a8b0c40d081e45948ea9160a3bb12b42435165881a103c22785c30b76459430f8a86a3b71a445b051d98822104c2d285a70ad5475e2078b4ca3ab113c8e9c5c30b76187a8e8c2bb07763c028aec36522b9473e1f381aaa39b170c2e6869c86230f3c1f8430b86220c2a8e5c5b50b7e1942837c4f320de3baa5e8c68917a13c1628f8f050a4147263568c129dbb15fc76e51c7809e16aa182c05306094716861810e859f00ec1674fe993963fa442451c3a276212446881b710ed01a67d7884911a206f4430401f803e01a24d3c691134d20b6348882ca383) (ReplayFast.packedGroup 6 0x7343f64d09839a34b2337c1cd0cdd341e0e68d08997b07346834ca5839a32f2093c1cd024d31a60e68ca4985b07346344c09839a30b209dc1cd02752db60e68c08966707345b64ad1839a2cca4f2c1cd13c91e260e687888bf307345684113839a044a2e8c1cd0ba1006e0e6801a809b01342fc4dc59b8a1b227cac8cb10b606cc4384f778dda15527b8c55703553cb62c08da685b7074c16d4c6f9a8a31bc6284ba7970229c41098ba69e1702fc615c245050d2a5631f8c3a950b1b242c4865094f329e454a8c2b08c22a12777cc6718da3bbc0d04b9d83a62e7277ec33f1da934be0368d2e9ddf3bf44fb4edf87ce43a2767c15914953afe510803b0a451b762c486cc86471a4463c8ef8863b0c8c18e83a4819f033c02486dc9d6347940d54eaf84ce02c2653c2c1194d39662e386509b47138c83846c58b0a1b126b5c3c522e91b162f185e10d8935061b486a099f7001c00181468e8b13642d143d187a21d1266bc1bf0f3d12de2c584b6831715dc0c54c8781ce47e263ac33d1b452f462bd8f2c860b00bc1824a37a29639622e1c3dd0b8520be2bd882e93e70efc5e84817847a3f522efc589233900ae2ef802a894f129c63a48118c8e3ac2405c33f1d7520161e88eee871b0e1c1c647f9875a3b3a3f9cfa920651fb61de8d408fcf0e846b547e186963aba004c00921610b261c182c88fb70f4c75f41e186e207823e9cf130e9d19d6161867481570f14665864f01563f8c73d8e3a8f9b0f147858f348cab168c2e7cf170f19172e27b851e8b7b47fc2cf41cd8b7a1f4c0e687f90756172c63183cf075647f41f383e50fce1fcc1a29177190d172e0e687f90b7a1f4c1d585cb1dbe07048fe87cd102e3e5c76888110fe60d1479445cb839a1fe42de86f50fa507362de87d319ae1f6c0e688170b8b06d40e7c06d1f9107362de86d9143e18dc66b87db07721f4c2e281cd0b9e073c32a87cd1e921fcc34f8693146e0e941ef85cb0fcd195636c8cd70fb60ee40e681cf03623f6c4f98f770fe5172e1eb8cfd099e16ba2dec5cb0b8a173c8a585bd225a0f7c3f986550fc2205c36c869f1d791f8666b87db22960f7c3f3912d0fe637243e387170fc2478c3e647e1a2960f7c3f38dc90f8e1e1c3e08cd70fb605f489687f3078e3e3c3f682b521e61f843338f71100916f68a587f90b7a3e54906921119be1f822dec7f91f2a1f6c7c680dd22960f1c1e290f90f9a26f40cb85bd0fda202c33e921b0fce0f8c3f9869321fe33ec369521b84fe486a87cc1b706ba3f6c3f983e30fce419e32b8f6e9f2b1fe424383c52296172c2e285cf07ce0f943f986551f2a1a7c1a2869317ce486c87c90670b7a0de27cac7f922960f9c3f38487012e205c7ca8637243b1b6c79a4f959b921f043bf8f951e561f8426f8667100943fe19c82b521fd48469088d36a4374194156512185d20de22dec5bd0b9e26f48905217877e3a3a62fcc5f20b5335e0c08cd6a4230fec36d520d8fb6205c0dd87f894fb134c67e4a5f94be085453e520b82d61512903c3ab0af20632902c57f1add3de63e287a91ef148066e481f1050941ee7418f0e9fb30f9483d455d8aba3f628fec1b30fb543461b190d0a3eb037486351f383660c42831c3ab1e513ff60db8ffc9bc70eac6f1906295f32a44592815115f147c623d823f08f106562c68194a3db02fc7ae51e3837235128eec3ad02fa475e1228e4899af0f841dc8cd6a3a7474c535815d1475474e0a4815b15c12b3e8e9815502b62b3a8e9ca3b029e29028e6c16102aa2c2a8bbcc5f0f613b7e3fc81bd0fa52cae2be8ede948b2cac5228b3b04262cc28b5c67705b145a60be84851cd943361d781bd2199459e27185aea29705fc1e28cd6a25b05fc896513187220caa896c3dd076e335a86ec2b521b944062698ee09ca71a2472950d183f2349a85dc693118d41e627384e908e212f2830c00d000602ba64ec11d067e1a541e98c9c9fcb3f940d042f385760d9417950598932154c285501787ce1eda734c2511cd1066e344819b21513ffe33382ac80170f9c0054ff986ba0ea47944fed833e2afa7efc67d1e311c3e05f870e9f8741e43c64fa7876e160474a8fa707ed3eee33e850c9f730f3c0de835d1df2317c18844c189821b943e086ce9f4f46d477f8a349e130eac8fa400b8b221edc00581aa8e271c4c0d049e18aee039c8f84719823227820fbc0210426011438c81f684f309ac13c83a49e0301dc038801a9dff022401a800a9dd331cc1c881989cb315fc2c883c507ee3a547d887b7035602240054e2f8c061b2c31481129bff017422340438c5218142e8401f8086007a25bc425014e12da6fdc58f1bfd00e601c8b77086e359e2f786cc98eb18ac046848e8017002c63a4d41801645a269dc00b1f7134b6005914a9a43002c7f64d09801644b2683c00b1ffd32f60058d20824f002c0934ca580163bfa634c00b1fbd30b60058ff8984f002c71747b980161ee24f2c00b13c9072600581c88277002c09d4c098016341a5b6c00b1f4d2cce0058d0895ff002c6b34ad180163502089c00b0225174600585d08037002c00d4acd9a2616fc2474a49958e130c6074a3980ae37ea50cc03308611c6e754854283b71c6c0ed4a178476189247ec5fd0d3920be279851c8317038c0c5482d873e0e54177425f83a6097a411c82315fe)))) (q (q (q (ReplayFast.packedGroup 6 0x9143a68c7b056a02dc7cd88c48e2b13442428d43017e1c52130ccc30c7e026c500838920020982644c4e1209531660728fba98a30d7440342ff85fe21d462c88e50fc6233c644885f146e0f941f388c5115631846e483a70f9222e43ab8f8f18a2211a644cc891f5a211a644c2ff10ea316447287e3119e0eac7688c8911893eb617f887518b223943f188cf07560d746694c61879e31846e44c5998b23eb47d9889aa0230d748bd4fb3919e165c40e857123322372679c0d719e53eb662c88cf1f5a1d543c387449f5b0ea48db8fb3118931667d682ff10ea13642c68e1301ba3ec41e28c590ade23845c98a2b0b6222e442383570b461e343c88c670e0637240b188ab1c6b04549184c5989b231646988e350f253ece17f887521160fd41e5835b06ba0d444558889108e293445c4fad80da316440e84d90f2634c44678e358f520f6445582a719922222679c05f028d324e2689172903b13648b942ff85fe202445541e583ca3a9c75f47dd85760d8c80842ff85fe1f7440e40ab854602aa40ec8b9220e233a3eec81d05fe1f7415283b71172226c20082a7224633cc44447dd876e22e415287dd1135207e1538888903b0bfc45c885f075e38d440e88e505fe1b64152889b077222e43eec2a711121336881910485ff1f740bf82ff11ca26f44238fdb118a0f8c65a889b080e233c1ae83a919a5101e36c90bc85ff1f740bf8407119e133444d8cb50cce231446e8a050f1a1e6417f9190899b1f7420388cf0b2e0f6c84587550f0e1b6c8dc8d4911c1101e2c682a51956211c2668fdb080e23142b782a70576324c47047dd90be1f7444d83b1103a239440f8e3598c6233a40fc3bf07be1b642668402903b1fec42f440787b63e9413189db080e2312409cfb314091fee2b98fc88fbb0a9437a88ce899b0dbc1b088471fb62312205c39b1d35102638887c113ee42ac203c68f022a00621f8c4cd07e215cc203840b081205ec71a440787e213340e087fb0fba0f843ee8407103a3e5c409481d880e1334205840907e23eb43e08c850fba06fc40e8fa3103d1f761f884cd036a1f727f2c3b91a0d3ba61278ca49c2b06f48fc4ddf875606cc08e8fe4997703841ab8cba997f0f842c992351cfd06be2c9813b035d279e65f90fe901b422c917874e8feb17f408186208fdf12ac2f547e9878a1fd44f392390329161e09785868fab01c42c3c487014f0284053801a8207178c2f08d6a81e33e342c984f301e2040c2858e150276006c220915a8a17164c279858702fe06a47748ddf027510161228c7a87e3101c409850b099a1f541f892370fba48dc20287cf89b2411c78744058fba06e43e743f18a1613343ea87e901ba1fec8b28405101a45949199161079e1fbc1f887cea2cb070c3e747f5807a36d46458d6a8fd33e343ea450b899a1f5420388130fd23e3407c80dd02fa142c4064405880a102c2b7916523711fa63ee8f9707220f9c0cb8f8d0fd2101420580dd101a15bc3fa8dc88fb71f6c3a39228a4732ddc6b552378b2639fc1f084871f1a48d60e681aaa46716342798689020a1482707c4fb026a03bc707523187ce30240d3450b880a102c204856f0a1548be777922d83f20ac2915c6771995273e348922a8bd70f142c68039032a00f44e884370bd635aa40cc3c51f1a363c3ac8ca5139d133626688188feb1fd43e04f7187c23dc47094739848a1ce2915c3570d6948a63e189f6899b101c26652278c2e1ac2203c6910816101c29787350f861b3a4eec3db03622772266c4cd1025489636c89d6899b3e0426687fa9d931a3c91144cd9d9213328e3c57d238e16a2911c58f1b5948865b6801b085a147a90fc68919953b2626b840708123b2272ec445088e16d40018432900310cc41742f78a86182417b400b8782316c04f83f7014a002a266c4cd1001142e72e850aa43700cc02b807ea42318dc906c6771ad547f626984c6a33b0eac1144de38afe369a403c1bd1bc5133626684e3100e0fac8ce44cd899a47f2902c4291f5547fe11d8239090147f690287dc93c319f44f0508f8d22423c77c51e58dca4792403c7fb0fc6201a7bec4d31d85201e26687dc8feb1ddc28547e38db23df2266c8070db21fec8fe857f080e102478787c30f8a1cd437784cd0fc6067c6d3840b080e204c34885328fc710242038f0f0f8a1bbc26680bf0f921d5c8fe857f241e369c2d485630fd21f8c40990d920861fbc65a87f4a3fb201c36c84e32339201e8fe85af09c6201a8fec407081247f28cec40708121fec8ce8ec99d9242e28fec4d31d923c3a8fcc35d06211e0e3c18498a3cb1f0477c51e38b0216a28cec4d3100d343e2be8d0e85f70bec5d5474b8e961f1c78751758e6a1f0c78a515b8b263baa8a5c3b31ac128e63048a3899530aec1b181011952006a896c6430ba144763c391b8a1f3205c5254cd58cc6335478750b1868a0d2c19f8912a0e315fc36650338b2232940d54fe389522e8a7eac3a907dd3e9e1e2915a976318fc5d84cdb99b629ac1098b7a99b7084410b8a58937f2dd410e8ba092ab006c084810f013e447248fc3c10331245612482a087330e6466d48eb922a255447580e7123d255607080e512a924564a5891501c626fa77fc5e90c5617420e6c1cd1dfd3c060e68f00808707340214e2f839a38ba005c1cd001534b60e68fa68fdb) (ReplayFast.packedGroup 6 0x9433383070bbb15c42e445b390ce06e441c4307908606e443841f183e203d45158667004a0c1c7c684870bd603a404f801b0b66177445486e99f8e34e22eec66703e228ac2f58f8d01d2121c04f80f5003616cc8af85c88b67133c8d18f01088211ea1e8c3d7017e3eca183c6671456457c4388d4310cd0a169088e1a848f006c7808d0a83e30f04012913b032e07c40dd887310ce199c43884d1150237220f8c0250cce07c443641f38882150a0f8c8a307ae02fc0f94025804a48dc0f841f39f66232a0f8c0250b2e1b6c69b40698782203a012c02507ce3e5c2cb82a500d100960f882a91f5e3e6405b8fa3004a214442b8855068a32143e4875711721ec2012c1f104ae3ebc0e08fa3117a32143e187470f821cf438386930fee228c0bd806d1f2e0f1c095820f050a05c40bb80dd066e0dc445883af056a392416a819105b20c1c12385dd004a07cc37485b2850b3ebc03d9147050a0f4226ac4d50b350f4645188cd1b92138454042858256164c7758ea91b590a061428dc883e33e8c7918faf1f3202dc8a281f10382214442a835b0d2632141e887c30e9e1d1c3d883831dcd07c67cc80b71f2e0f1c7d188bd11461a4c642834903e21f0c3e2874718ee0a02791cfa3141239fc05b8f23037e20f441a920110713c8e428884d24022152253c12d1e464494161869d09fa3e7c2538d6a9e870b0c47e4f3b93f6022c72cc3a513aa3a246b585b91cb1101e1aa81d3080d129e25390ec9ddf003c001810e83fb07f47774f39805e4712798c1fd055539d600a80d31ce93c2e74d878c9d633e1c2d74e7d89c6108423d4e378cfa1ae237fc3e7146d0b263bf82c883af0ea469e41d5814a006a08fc1d503ae1b9a000c11f0dfe00025d8c57117612d6636d8b589b37192c32285d093831a4c4e049978d26265a351c31f0ce21a8a661c3e704920f044d38ca924623024093905518e532a609080e91d613236029814a990300cc0bc4b9d8c2e33524d3c3c12231239605387208dcf1b9c3c248e18c320d5435c48cf9c9612f2462c26504de0e920c9c693134d03d607a80a5032522e61c28c7a87e300ec0f5400b8b02002a067c3f1019d16ce1f885b280030fc4000478587e21e12373c3f10dcd1b861f886e0915702dc08a8df891370f047dd48898c2e1ada43ac3bd1f75217e1608c08908f302484b465f8e421d642d880a1194a48c2203c40116590c0e20383030fc6233c1e7865f1da223141a28c850f921d5c1f783ab074e217c7c788b88cbf101c18187e3119e197c1e182ff108e06f442f8f8d146e41947dd83e7118a1a8489083430d2621d232fc40706061f8c46783cf11360ea432f8ed1191a231232fc4070fc6233c17f8847037a217c6408a368607101c0c082ff11ca0c0c32f8889119e07047d6885f11563e3c7c6848720ca0f9c63480e91cfa099a444c30311ca0aa415288891156207e30c8f431b91197e18188e505fe211c0df81c310be233c69b82a9054a1004444835f103d0c0e47282ff0cbe0c0c46781c110be3e3c45c83510606233c44d8819875208a2181c89b080e20642008b9d11560c0c1228dc907b231ec3e380b70f0e3e6c462833f09b227fc45c8d390c6e42a44704b9d880e0a9c44484d90c32428c67588c50d1e3e6c0948a0f852a0cc2181c89b060622e41d688190802101c4558a0f19850c0e40c8401080e226c18188890556186426c90a3118a237615d90a086073e3c42f83b102f6101c15388ab048a37241ec874d18f61f1405b8c771f360a0c46286a1060621d60658be69033101c1f083b91136100c7488f7b06e6350446288b91112440c3498b9c8cbf239420382ff108e06fc42f8f8d090e0f1432f835f06ae0d2c44488b9118a03bc747808b1951197e47282ff108e070c46781bf10be226c32f8401090e206445c8875054e22246cd81d316f521d647282ff108e070c46781bf10be197c200881f81962f5a40cc8e5080e0bfc42381c3119e06fc42f889b0cbe13642008fb11f1a2e4c0778bcb17ae139c0658cef054e48c414b827b1112355c40c8a528cbf121c04b8f8d01ba101c1f083c51c6e286c79a8403217a222433b8637066e3cec45c425f9e72097a144c2bb0511101e17f840710ea197c46781b310be3e3c45c8351074e0f34670465f90ea0bfc32f82a91112207c47281b510be199c46e84df18af186466a481f8cbe0aa444484071e923b7446286772149197e20388751136315c4728f49143e231431b869313ee1f1463b87a91e16197c4558619103d315e44d83b9080e21d417f81b510be3e3c7998f8d1172238406e867d1e620fec62b82a711123d6630c8f6d06aa3dca62bc89b080e3e3c45c83ad090e025c0bf887502fa22ac395874d0c6e0acc62b8e2b07493cc62038f8f11723ccc470867d075a121c04b8f8d01ba0ee47488f35118a18dc15a833f1ea60b644448741054e1cbc79b88aa880f21d417f8847036e06c40dc88cf10be239436c84071eb22312203c6d91a6e226c76e8677143e18dc75980dd1d2e025c1db83dd21d6101c44488b91eda3cc412f5033803246142e15017817e1012800c3e7202e06ac0908c089f77160474a83f7006a0f9481980890f6d3d660a281170d423d620e6cf8d039a121a7d9c4d11d8d3eb617f81c3108e070442f8f3311c215bc33388dd1a87372426891d89987)) (q (ReplayFast.packedGroup 6 0x1dac6b25127812e35926efcddf004a449c41b4ddf87a2377c8d34ed78ae23b5a8d3c785037245ce012912710c9452e7c683b702fe0f74649871f20ad449e26f9218a1a306fc42850a18ae2350a808c11706961c4a7d9c3d9224d1e167d988a707a23ecc820857310b648dc40488708ec71d8c3c24ddf9cfe02dc6ef4ee19dc2123a7d9c4d10b2e139c0658b549dc318cc1d24ecf8b0a481266dc07319b5377e1ec8fb29af30f546bc43d387a6377a637c1b718dd368e2688ee09b3f474c6cf4cbb8782490a1b8c3af197501a61b880689a63070c8084587824a161a649c3dd229526b62108da29307055c7674945804a0c0a486c4692435242e1f190d091f30d2c871441b804a225a1e8c41b07a223e40e1884291f3106c012923507a116f62b983ab0b790fb61a183ec87a345941e8441b89a20f42206c3a719a50f461e890a108350f4620d840d07a224342b891728dcf13c4372459d8ae615c44a2441b881a16744b983db07a226b42b88d30881b23e41e890110b3a0f4420685711012260a20cc41b08321b9a206c3d1081923e6485859d07a2202464988f8849b092c126848e9983026c449459d8b3a469c66083d1246b337c44b50a187a24042660c59d07a2324e2b88c9287db0eac1f6459d919615c41e8859d0f1a319c7d190a09217242c48e83d10ae2103247ac3a90f610f4689d83d103863e8c2c98839107a210c1a283cb0d263ecc6e480b70f861f240d487470eae045466045dd827606a21e8d2351f460f440dc89730bba260a1e8c91d12160f4447a50a1a1421b5291ac8bd119648ae2b88208a30312348c0403783da00ec01b81949f5b00b47d645258d121492012d1a7054a0092841c4d110b541e640488509f873e9441e4ef78bfe1502740c3d520f1081e5168c32804b00948d38207141248443338e80840f081c77b421d87ba47ea103c025248a081c84191a7043a34446f98e7f1f623a06036859f1f863a0210ec401167e292c111821d16b62cbc2f38db6840f00949229083234e165c200922b247234441039200a4571894041903ea10721ec84183d90cce34ba841c87b110a15c491a507987b22282740cfc910cd3986081861e9b9f3cd42c68dce9c6348fc2a34dd1a49218826e7cdc51b351e261ee8d288a2f0da4198420d84024902103c4e707f6100473f82070196204428b8e61041a1e2402a8e310a8d1e2666585470c1637543c4420d9cc2193c915820d015210948068dcf0dbd145e2738ccb0a2e11dc7408b3b0006014c8288e5a840f100410384e70c9e145c239846d08ee412459d8271201a420c36f451789ce1624665864f166a40fc138851720f237546e850f985be1a32740c47722262cea59ccb3f16723a0410b90f8a4973e7c31049959f4a2652924c43f0bfa151a6d8c5571b61491e1cf80db15fd44462ac85570a852cf623f847b0bca355a59bcb3722222cf267bc5b919ed491615491a6a48716c40ea52418d360cc291fc4f90d3d48f6279923b21fa01fa91dc033005e147a87ec05300ae3baa479c9f711e519d627c8674a06f36bc754833099b711040fd8064994f04dc65346758d3219d25a0c54709f233b2339c015000e43840d74545874a19cc87e854494c305e44e8847c937f298466d89be96772d0459d8219206d2cee598821116752ebe0199188973f2e3c5cf821f04222eba5cfcbcd042a2e7a6cfcd9f149548e659f8a4b042e2ce2740cb5b04322ce238fc1830e3d298666d8a60923f13cc48f46738ce60e925b3c3b504ca3a025a7cb4f16cd48d626f840c9ca71614729522f88f200cc23f522b827e04dc66c522990b6105c42c51a7a34e3bda908c59709ce480626c8b50a38b13cc2a080611b5946de1738e3aa34717fc2a351998b1234226d2cda52195463e1a883cf0b793696383878f2371254e2b9856f12a52d3e2298b4e85ef04ac2c982f71b493b7e1248edea30b19f4429517b90ae432c458501d8306407266cccd90146006a2b3c56710ba211407088b6886f16d421b5139a27220fa89bc35d226d459626f88caa2b70f041fb5145825e049488c46458c8a448e7388d6aa16345148589122a28b42c48a25147827e04dc00d514586ba0d444885123922e0d5c4db51218696264a88cc1d5090d441664288bc9caf156472b51038b6a17f421b847c9def00945b1464d85760cd2323c64d0c8e17423c4c78908f9336666c801a919f3bdc46740118d361a6400850db88e612f2850c3d9231d412e04f904aa0ab2b342b54cd995fe3362825c0a502753eb601781949d43005427d8ea09ee704c400948b9825e22e20eac09f03a93d06097854300ae05c2791c2c121d1247e1e0855909f6247c1fb80a5021d342e02b90da9503123c2e385bf0d3d07c636d8a1a826b164c1f38c73035604d4604402583e22a0401285972382342c773c6191dab136466a4d0b8552357a664d22b10b520163498804950300942cb81f123820a94012859703e247044338dc90f8a1ea454086191e812a0615488628937166c1188cc883e300940f8849b054a44ea24dc1f1054a0f040cb8667150206ec46688cb09be3e342438f8f01ba025c24d88b095030f040cb8667004a21c443984df1f1a121c7c780dd012e21a424dc67d0ade165c36d8d391e6a1e3c31b849a9173049400d480f86963b520f8c02503e216cc333830709be) (ReplayFast.packedGroup 6 0xc8a380cca30e013c361a48f0ca15b1a2480c5069877e41a206fc68f1ee5000606f80009fef39a41008b329efb19248cc4f3d8c2e135c3324037878a163479e80369d8f15e48664ebb8d223aec81e4b6d80362db47674ec3a11a23d2755c73d0ea223d2402c3d910093246886838319210d361a6905a9c0718dc7c84c91879e32426bbc6bb1fed34760d98cba99b702dc20c48ab8db622aa65dc3ab19a5321e6e8862488170e7c2054b6b875e435a386ceab0e1a321a55ac2431aee380a24bc4d3092d27861a88fd4923703ac07d801a920b16346558f3311573cd47438a1a87a70d141e9420b89da278205cc84901723e04105476f8d9e1dbc8804651865634fa314c2a71069082e42187e30db2082c15280c901963a34565420b84163b7450f85e90db2194405992590c522ad2105c6d91a6e3a5c76e8a1f0bd21b642bf83b913f6472c6e0808b041622ac481d0eb055516b62bf86d90b5922ae3508c4d09e31a4427847cb890a05f41ed870a83c7078c00d47bd9b4e0c0a39cc0bf0e7113c6349891a833705f475a40b9908620fc0cd8849120602e43de84f107ce20e23dec4d301720f2c1c287bd07ca20f23dec7b70f6302dc7634385868a416c3e487570f8a31dc3e187470d261ec41c28383050e22ac18444f1920a1eda20cc4851ef902e641f8843017220ca05ecef90f7a435205cd0b90f921d5c26983cd090a3b0c05c80bd033e3a340be8a0316d60c0c2c784d3090a42e43e286ef098e10e43e186ed0e8e1f043e58c5b012e0f047c886370c7241c433b8419108a2e4c65d8dfb1dd620ec09f868f087a20f220cc7670aea1b9424c84eb09e213bc2a084190d1e184c3584b6b8e1621145c9883b0fe20a8c41a4a9d9e2a1a443e186ed244d244633b8e16920b134c05b83cf1d8d240e421883f1f2620da385c5750e15201624284d3100923fe7b783a706a245da47dc3010349201605f8ec2869b1f1463b87c30e8e20121a0c34d068234721a6c8ff069a2442478c57b0a41239e1ca824f13f51c2e27691e486571d7c65b41df8c7e077a0cdc19b1091077e2bc870a8337066c0ef82a505df1b645b541df908615fc1dc86d9143e472c76e85e90ca218a431681df1d2e2dac105c17f07be100c8568fd304160a820cdc19b055a20fc17786ff0656337c478432b879e458484590d907ea402c481834511f61f7448242ef98c6337c1d588e683bf496454e419b8336498c157419b9086498c92d883f078649940cd883910663eec41e919120b5066e93283cf078620e47b7906718c2403c3e087c5066e0d441a28385022a1ddc63b883b107a0a0c63d81df03360aec0f780b705e22114177832b0cee1aec2ba80dd01de0e6c65c827d0606075466d925d173a2102932cc63075620c2931c2a3107e0f3c41a926199a2402a8c8c7c9068a464292fc3c30c96178c366525d89ba2102791c24907c63c8a5b5c0cb16d5496e1e1857f0d9618dc7c8883e8ed312042ff847a8e17026c500870b0ed23b0292cc831013620da92bc619106907d6309861703e949560ea8c5aa4a70464844d0891a45328e2a68ca2a4a31e343478ca2a49f0f5434b8f1b0a9a276a183c52b060e49240e188caa49b3e143674307860e0f8488284d90d221b3c00b87c30f8a153c2a687350dde14c42648115016e069a924d105208f1a4426c90470d9d49162c2868921690c1e882852b060e14ac83f88709f0b3e143e3524389b216ea78dcc4302363c6a8fdc3b323f542260709088a4830d8c8284cb19a6a32c2416c11b023221aa132c265105948fe1ab88b0a46b19f487a521d849e2492774cee91d1d464e151887ca03f407c6b551598e3e043a78dc6971e35448e6e488a08a57137c88285710a5544162d083029e0f09b48914ef589be14ae2cd878d0f1e319c3a184850d9e1b54263852b07161b92698c11b16452ec67d88d7b1f192d6635091da8c471a448c945a189a2210c2cb83d11762070c2d08487243a3c1c26c8b588b43134442d84d1176216843114bb187a2134446543d197620f442688d31246e0c1a698c3d109a216821e8c3d11763134442143d1976248dc26883d11762216c03689fd22b2481445a4bb189a21f3c438476b81ba1a248f545a1837e216a268c4d90ed613442c983d107ce31cc05b8fa3090a20f41ea8ec289a3134469885a08f0b0ea41d3888e8b4313443b583d10b4204d47d18fb1037e15c476b45a189b21dac5d892370ae216843c68c670e8644143c2904c97631dac2b883d117623bd440988569deb0f442b885a10f1e1e4c38387a9140218fc77a82a710992ec601288930b421e343c78c670e0e2ec4902921b990a2242902c181209a04f4893cc93053e47a27e3c20912653b5e10488549763213c691888e85b70d5c1d682da8ed71dac5d888329acb18fc26f85711aca1d9c6efc78f0b351dae6ef8bb1004a20dc4e584870c7e025c3b54ddf89be15c47e385a097632ec40dc802510ca18fc26f89cb0ae2166c3c784870ece449a5d8cbb1140936560fc824097633f1c0128bb110c935861e7908a924b0f8c6b0481b875224921a9c81b06a636526d1cc8512b91e1605b8da28e6f1e1c39b47318c7e137c76b87311e6d0f466ef878507a20c1c42181bf246e216a8e9c4d90411469e05f8c7a9bbf377c3c283d10b6620e491b90d0a03b407400d476b9e1e))) (q (q (ReplayFast.packedGroup 6 0x947c78f69109d102e2058192897f3e9449d440b8092029438a849109a23e3c0128a050f1e1c1c5ab41938092102c26a8193036a12fc7c7885a897f12fc0da8025202e213a26ac4d50815064e0c9840a89ab012401288090372405c41b440b809202942058871097e394c0fe90e288170124052840b139634ba205d23310e615bc8714381860e248a145c17d1b921f043e287c718ee1c5c14542899a7a104c40d41fd8ae615bc49841d7a27612fc5f94193901201220c7c3d70e1d02662568d6a8093227c000c289014a02640008867036a3e3c4284023923605e2000c86700023e3c1b7819307ba0aec4f985b280033e3c729814d0046167c3c787070f1a31b4294802507b63e944ed90a721561a3c0248115003225044d288290002266a04cc289014a075c04c81bb036a3e3c4a1409992e6070420540238ae615bc4a340018762063c04c818d004600020ebc0a503ae219c14481fd1f1e0e042ce859f0f1a319c1e68f2110050e061c0859717310e061e68f8f10060e047c783cd13e6104c26a8f27128d0e061c0874f0eaa31b43c38e8b0f3e2502401c413129107f61448f8f135e250c2e7879e83af0a2405281fd03ad1f961b281310d360cc4306854683fb0a240fe8e5313663f220fec5970db60a2472983bf0b122e6411a86c90c862ccc7c787e5079a200c3c687990eae483c805838113120d940fe48038f3e3daa3f2c9531f910e061c087e509a9075e294897303ae25d426f85a30f321d5c1e7908b128a259a205cf8f124d075e72989770ade25cc2cb83cf1732075c4b342898512227a1c0c38113450a26052840b05111f7e8ec8f148b6716cc2b98f0b0b3d16ce4a38f0b2371102e2d98867081620e43ef806d0b3d1f7e1ed878d18da319c6a286d321561a3c08a80191141102e5c9817f10ce1f7c48791b90f1a319c4798693081624223efc7df237222a23efc86702fe1e346368d450fbe15bc4d2840b86c2102c64947df8f1a219c3ef83611e491f7e79283dd0fbd1e761d4879c89ab483c49c4381a41e266a144c0a5227607862cb8410814b13545ee8381113e200c45183e106de078415480a50512167465f41e1903e15cc15581e1197f228445384df0411207e7da88509007228c1f0836f10060aac1448ccb0cee2284852887a9007200c2b981e123a622820f0c3b305763a3c7cd91f303c2438475f4803897e21421c0c4d50702227a3b5cd3f06050e0640f84d5217a20e43b5866721a22514428806d19ae2de43c783810e0e200c90f88a88ed732fc44683030d223f74868885100da335c1d88f250f1e1c1c0a0818d0ed622a27eecb93193a22a265fc3b3197e4344012859307c20604446885100da0ec4792859f05761e3c7ee8707148e200c45450bd860e20e2792cfa51141207e26a8bdd1145135626a8f2517ba22c4154881f10f93c9626a8f2517ba22c45048303111e091463d80b71f3622bc34b903d81961a8461f4f2589aa3c9481e8fe1128a01b4311503d9076199c1834f2589aa3c947f08d2f87b234ba792c3c509aa2f7444788b11b9209141e887c3060631ec39a869109b2172405b854d1e4a38427f0c83b037e214a75fc08f0035362e7288b3498cb03fc34490a905ea3afc7b349c18d2227024ffc57302f613b481280c489ab27fc5ee8c6509aa15cc50483031f0a40f226acc650ae605ec6c5802509a9362e632857302f6362c26ac3030d2240f43e187c70e6a1e1c2cd916509aa232481284eb09da3f844665025898214ba6c5c89307b237243e28c771f3202dc6c54c65a04a42f23b8c7870ee231942cd50259f6a2824181836f227a1a248549025095e326289ed03d0f8e1e1c42e84d91a713ed61f08cab0aae3ed285ecf8f10ad27fe89e8bdd13fd41a61f090bc93ff46444ff88310b2e48dc26c80cb20d2139c60f5069860641a46165191a44237243e3878709b24642910c9ff060e48dc6168303019641a68f986a1081d27fe41f8597060e16244ff9068a3f30d2c77249ff8c6e0f644ff43d1997e0f428f9c3e106c2016c7b2519180da166a65fc58b1c2632fc0cc513d8ae6438e7c28dc8a18b1a5c26f913c9ed318fc7b44f6b87d6165c8dc86a7128d064e350819316c1241e5008906882707042094f27a23a1d5264ec4d901892f761f5859701961b6c6204bb980da104c69e8ba58752213a5ccc5890c9e41a25bcc59f1e4e1e32195c6970656310a052c0f71ed63884052809f0aae049c0d490c502dd2d0e62188c2882715cc2094749993a1d248714ae38b064882537c39301b5299600380030295056e5378b4302b62b8a111c22314ca087c1088bb894cb2e6410c8b7884472f745bf82151749085e8c882170432088c53242179772085c54951e584760dfa8c8cbdd14de086c5d2518da31a29fa8abc03d086544c60308142849b09342b5464b8c961a146b5508982ee0ba40b848fb88a21ca2378c6f11c6d0a2e1ed8245017e0e3c47d828a8e330f6c3488718a0fb0d1483e41d1877e074283ec69320511dee1c9913081db0b04076877aa05341f48f94b0f816e1012380d02923f117762c985dc82c703840b18701211129c68e58e24948729c40b08157148529c65388155161d3f361b082bb22ae18847e685fd0b853e2e1ed8f8aa2ef040c6ab510d816e39fa86bcfb30f8143567d987c1190943361af8ca38c32) (ReplayFast.packedGroup 6 0x42a431b8149058e004c0528107125e3b4c49684e101b503ae1638013081602940a480eb0002041c7c785b3126105260838f8f00da0b1c009818f0001047608e885481d715cc06fc2c70026102c311800081b708c42d14013820e004c72980c193e6080a009c1071f1e036c00980df12da07f41df810723723e943c6879112d61df437683650fae0bcc33b814912de03ac060414987c605247b9859d12b5037e3fd8013127a15bc08383db13b62de425f868f1ee624fa009c0df01b6004c0fe828881bf004c06d879d10d9004e0098263079a041c3aa908b0e9e319c7908c8513ee256406f895084c71984009c7fb10ba15bc3fd879d020e0f6c4ed8fa504c61a3c4a6811500251e7615380c08eab15bc3ce466187623f9a144c3cf051105260fc915c81d70aec485814913dd03060838f8f020e03041df80eb01b601b40e7917081d70aec1b280ea8c030dbc1d982bb01d71f5c84e40c1820e03041b780eb1ca63e3c300895306ca3e9445e46018c02041c7c783cd1771180608380eb1ca63e3c060836f066e036c33040eb8182036c0838f8f06de0c0c1b2833701d6388c6a440eb8cc203ac4a9860081d70f3407583f50b7a1d5488e89508cc307f42cf87990eae0fd443646018b3e1e34636913e81d740b474540c181b6041c0bb817901d603ec33083bf0fae030409788f31b8616d4300827b1b391986083817919320efc3eb8660900741f444047d7857641743e8891a8183052c060805f1b1519864438661237100261df82bb04020a5c68c828d204e00223e8c18524390bd68af859e8183367481f805f0296370c0038e5480470304061802281b70f9c08387d1057604a43eb836520ba360c1008f97192e3e6c2af80c1123605bc06d9231006236e417a47d187ce041c7cb82028cc31e346338255990a21fa083c107058e095433089ed19691986083866112891e061838107058e09542cb82a517311c0e104883c8d0f0f8c0ff864c829304543e8410783c20efc0a485a1020e0b1c12a82a70d0e0aec1b0924513da324c0c6824f0f4642cc05884868d0f198488243818b420e0448388ee8ca7149c474902e8b2b1eec5ae446f8b6a16dc7be441198a6194a0a4c14916c50a766ae911a8293165c0a486a7058e09541538401248a0aec10185970d120b1c12a86a7054e42b427484d90c4a2d4a0a4c597029210420b2c58b1b1e1fb20a4cb63053a0d8415d810702ca165c2ca83b3058e09541538d7713da06343d190b30292136439084a116a10a760b282038cc20c0a0b2cb63058e09541538107080216240b28295053a4454734907712122cd426c86870f02168a0b2c58908020b1c12a82a7020e11bc0bf90971f1a1fb406e82030d0e0592101c3df07660a5c1468203103d0596414806709b2168c3c6879118da319c381890f02ca200a487c83510fe3514431482989b220a2479cd8b207d20a62d192390f031e346368c671b4621fc6a2883488df162420082c704aa0a9c083868709b220a43c088f3052e37cc73489091b3a11bc3008d0892133fd40f485b51a1123ce1ef83b32472430c08585f1073e0a847138cef03d22cea343c589054e0aec85a86870d0223cc14b8ff691e70aec1ef83b30b861a6c4f68c269053000c26c8dab0f0220a42938dc311d3182c2a34829a47200c459b88171675207e7e58e69103d200e78788328f03168c3c08802904b431c3c7481b88b2302a401c879110e21340a088348cd70e7c1ca90ae8cc314a45ac4525963214b46024107820e2d8a0c6c2bb076634648f441498b1a19ac6b54107a422165c36d82c704aa0f9c0c083b30cc2052406080c3224e0a3c20082a5054e34840d58c2d0abe155c0c68107085a14920c6c2c704aa13645a885a310061e3c383818c8cc3206c29482c704aa0f9c0c081490182030c14783b31a42324c67d4149858e0954153814885232ff42968b128293100470882c704aa0a940a4829105764912148d201103614a41638255054a0ecc0a482bd028e2e4c8c18597099e41cc2b0866121bd052690084011c22206c2948597058e095427482a503020524649829116b905261d98de7029230b43908061095611f47138b5c8293379c5258cfb167e42cc6a38cf302922ce441a481ba20a0c0c40d9200903f466432485d09037206c73f81e09037165c27490ad03c225145b184cf07660f4416382550b461e3c3839205054e06342008803852a2ce226ace310a85063649b8fc7106a06340718994831b3f1c0c683b11f4a262a118c2311e7906be1f38e0f1806302484b81ae84db102c02480a504da0952195c32b107909b62cb8fe9172609b426a4715823a454226ac84509a31a4464e426da27613440dc830713962e4c8a587211f1a0f64439826d01ba15bc9068f1889a314a43508145037221ac3488d3084ab09540f080a509a20f741b082bb10663a6c40144d1814a102c12a88330e2a31b43c691b909a21e7c5c984d490071e343a247159d1620f2387c825148108761d9821c84ab102c0f08049014a41fc3878307243e1c5438783070a520d8415d8583076642a434490b50c8647ac17890330a92089c8f48d81001a09544f88c928e2b1c3c5c9924f208215cc494470f90e616ce2b786228b3b186484344d5a08623a2268d0431231102e1818193809202940c9840b22e606d41eb849109a2)) (q (ReplayFast.packedGroup 6 0xb5a2cec001111d160e0988c9a89b715c426d84171bbe15b63b3877720b114ae4f381c78792071a268c4fd21d9126e000859711550cee33e88e085e70dac6ca40f980120bcc19d82630b2e21b436d8f35143619dc78787c70f0e46e446680f909a2126c0ca8303095a12cc8218a9d117a232407687d50ed10bce1798001111e1e1419d835119a50bce17983cd07520cec7898dfc89a30f1479a86431a0d126e07c8c8f09660652179c33b09b219ec004800105e50cee004849b112606ec43242d786760b5a24dc49b09a2098c79988cd09b21ba2268c00910da126e1318f8d001206ec79988730ade03740008869075213642cd83510cfa1e3c3cc873d0eae0b641c389e081db048c076426380122fcc24d82630ff621b224dc00917e6126c25fc5731039126e5f982628123061404844139e261c12205c3d71f061cdc7ba432b874e463a179ccdf12d109ee08881831b0d02462c1856b09162b8a004c00904f60c0c179809085ef47d43e042f3801209ec18184f30b2604ac2a18dad0c12060452384890bf240648d482f7094641d41c886dc8123164c0958dad09e6150c0c085851b8e0bcc82680ed05ee01740488b6c85e7164c0958dad030213cc2a185851b8e182434f85c7091e02447cc4289856a0ce452e427b83ae3ccc004426da342214a131c84f19be215a118c5732485075e0369242838304540c9c33f056a35e2093c63719f9036e31f8ec0801300240e080a5024e226445480db060613640c940db890e025c7c680dd14123e8c46680db1185064e6e487c70f0e166c3b88551016e3e6c0c941c1801200040a4c12103ad049e00481271f4e3e641818f9b1f1a03740a480a50ade07040b2ce810da905268f38164824f00240908149060628247cc80b7024e228c2028892824f00240a483031f2e0f1c7cc90cf090e02840938f8d01d2029c09080a5074e01748848547066e1a3c7ab41499f1a037409080a509b205220e0c1c10f8105262b781488243433c1188121108e049a118c3e7246206ac0748ca90abe29ba0a4c1490b35075e1f381811f1a163463483c513f6093c72c41c18eee47da0a4cde523ed036e12283a706723aac47a90ff0ea219dc3bf901e8013052450481c10012036c00088b7119a0f3c1a885bc8293075c0528231038205ec00480db000222a417f8899029223320ebc231038215cc00480db119a080c0948f9b03ae1a3c9264231860607042b980db0fd5070642e800981b607041188da5014a09b4131800902523e6c0eb868f060646e43cd89fe84db000450488b08013000400482fe84c70004458423183820f3c20941c18382036c2b7904110a1089e1b58ef08383036c8f382ff23ce036c5ac81c110ae15bc2cf81291f361e3463381d70d1e1b3a0fec3551db5075e1b48a0e8383036c0008cff10a506be1ec8fde81b701b406d414983263e6c1b481290291064e46190d71685002600488ae831f3e8c18140db81b607040c788cd1412490c181418f81b6063c0e0817b0002224c45883b109a20c0c7d191e7117a475c45140db90ba036c0c7ca0902cb13441814149a1264384088817281b7134418191e701b5051e19f8eba81b7036c26c85c91285036e0528013879e42e446b87c88003004c00085730ade15c406d8149028e05945c9818d908a06e44394165802600042b9856f0ae2036c0a481471395052618388ed172624820a3c001028e2e4c036414781b6004c000856f0ada01b41de83f701860594163826d01de300c918805f23e606bc81a82a720d211bc13d818d110d036e000856d195601b2000c00101b6004c06185a106060c1c07dc4d91f5e2e4c341884481873ebc5c982c704da44ec0b281af1806003c0618f65060648c408a80fb107e22f484288cc81f7070c195884481bf03ec03b817881b700041568f8f0002004c5f980db06ca237206dc01300022fcc1f38f970d420c0c2cb86db21ed00060a480df00020ecc1e882c704da0a9c84f90691f1a3ec424380ef24623ba40a387f300be11bc13d80db031b10044df414980260004163826d01be06041ef82a70766165c0a482bb06c247ec6bb87d1124a0634652828f0cd642fc63986bd0ac2063c25e90c11d49063e2cb830709b2210c2739259155105260a481bf23a621520a4c4d90e0503ae34986b681bf000400982c704da0a9c8a484d9093500067c7836f058e00041f080a51f2e0a9c18188dd0d22036c30c84d919d5002634980091885036e26c820910fd00263e1873513fd000606f801301b600241b782c710e627cc4fa80eb0566357c42582a702f60ec43a6800080130b1c00490e300010026009836f01b6052418184ed07660a9c6af872d01d60aec30087d71aee17c40b78009022a13642e192510b35052600980db058e064c0a482a701d6357a0a4c2a706de0ecc30087d702f103ae30c886b0d2632141a48c7881bf0dbc16380df014a23747c2921a81bf219406dc0db002606ec0dc819d01be075c7c7852b1239037e06d8013033a2fca06dc01301b60b1c13682a703723b9c41a40db81b60dbc0098f8f077e06d40ce8f150f861f1c39a87870b36037c42e84e118ca315439440df8a523e24531811510aa00648f482bb0c1636e434e82f123d616e4113827a81b7004c7c7819d058e102c1538ee71abd004e08380eb13be037c2b8857301d6) (ReplayFast.packedGroup 6 0x20ca1c5c38b0c020c0c42283d10ade3f24419438b8cd621142b791b909da1a445bc878d018a0e2c3be90248cd719640048cc3081507960f28601128a20fc66f883683cb079433586c483cb165c36d81e50c02441c41f440b8cda1984422840b106519b68af859f0f1a319c33680091e2a20ca336c2a50cb1079650d8f350bd20b1c346866d1f3e1a8c8dc878d18da319c0f280090d89079632c8307049207941f187319e421a0a381cf2f0da91bc67b286e9816e13643b887c71a7d0f4650483d08d8b33fc41f46bd8cce0bda351c8b719fe233234fc7170f8e3be2341d13f10d919ee0dd886883c70eec1b287d10a2e0aec719905d03c519ae68680088cc3199c00445a18b4200940044655a2f62332311c009106d0cee42e833b109918064a28008873302fc42841cf839e0e622f8c1071075077e449885703be232a0a1c0530285064e0c988648bbf228c05f886c8b9f219c0dd88a28b9b111c749805d034d154e2a984c68b930d548a745c586ae3aea2dec12b02e1167666d8f988b371a444cb45998ae21f7a048c09115c5030e06181068a2f0d943eb450d959e2b4a270c3571c6d126e1d98fcc83cb0f040f241c7874e071a1e8c3b707a10fb60de83ec880f136405c439f83063c8a183c1811dbd0bfe0a6878085ef053418341e582fe373a0e7c39f0d4506d60c18ea081f3060c73a40998c12440a024d19b0013012407c800901321fec43240f98132002402481b510c9012604c80f9009228ac42740998132126c0e780f9009228ac841809907b6216c31f8cfc839f03e402481e5013228ac0048001039e28ac31181d706063c3c80b8d0520321f0442880dd0cee1cf41538f6d1099079604c849b01f20124515885901f207940248a2b00da0a9c2e6885084ab32143498c7883cb03e404c804900020ee42c28f3f093628ac0f286251456106c286893483cb14344a5419383a6218a04cc40701f201240c98099001207941d88573102621c411882ff04aa0bdc68241e5801203e402484070326026400081e50772204c434886310e2074c20d83550bbe18842fe84e105fe34146e88169165913863488b94880f002407c80491456212a0c9c0f9001221bc0c984e10132168c3c68c6704ab372428b419381f201240048001077216143128f3f0326185c434825510c5064e4be841b12c1026600480f90132101c1b981930a2f0a9c43341939b921f0c3e287350f523224394807b02ee04540c9886b02620c0c34885310a9a438a203c00901f20124515809900020ee4203804901f2026451580091abe0ee400085851e7e106c0e9836910d6145c20086250b0a1b2c3628a711ba205a468245178606350434a8b94880f161479f84071abd136e7808c7d0035106e30c8254880f074c1aa8b7a84ab074c39f8b9a8133000400480f9009228ac3114049809222642038255090e025c7c680dd013215bc024867d07b63c6477e83030a2e19f407c889108360da409884df09b634e444a87910dda05dc470807b10f1145e2b7867d07b63e3406e8f1906063bf407c848701423e340748fb111220da412388950a1b185c76a44078092167212ac049013220840da884e8133002443280498002143401b8049116e002443980f90a2e457c04c84d91f1a03a43e686550606101c443837304aa2e7446a40999f1a03a4243915f014e03741d6817d0b3202644438373054e01bc45482451c923354461861103f6090204cc1d31eb22e3c33b80988a2f0124004887309b24764787450d8012012443985c510b9102e2e791b884ab433c39080a1048d0826906850c8093000407c82090a2e00247c680dd090e025c12a8049075a03a47d8856f0816166c1b9807b0cfa0f6c77e8f190606091c0bb80a10262230439888a08b370aac205c00101f2082428b80091f1a037412a8049054e121c04b8f8d01d203747d8840b060619f47ac8efd10fe0da412380a11aca2212205cf8d01ba1722024c56f0b36102c024459b854e3b9c43e42558ade21a433e82548a2f145c410859b01f215bc00081b5230a16f442682a7081621422dec3550c321ae478987ac8b37000433d451781f215bc004800110d2212c33e80e704ab3d6443182a721c6219a104c0f90c0215bc004800104121ca4459867d0b3e1e3c39e8f8d01ba3db444182a720822292104c0f90c0200240008f8d01ba121c04b84db0ade198410484d91f1a03742b7859b0f1a1e3c3c88c670eee1bb42de91f7060619f47c680dd090e025c26d856f0c2e38dc3588337067e1a3c12a88850be20a9c45342559f1a03a424380a70b0e09542f891231eb621ea12ac2a7224a0952104c8b509c2166c3c68c671f1a03a424380a71e2a17c44fb82090606012434788af0b0e07fc28b46618ade21a42de8863054e17c4433460180120004330856f10b221bc45983b101ce1802330c0f9001200042b786610cd6167c3c787910e0e1bb433d90cb0be2185c4288e37054e0d54426467b8936214a335c56f0c4606d42708d390be2185c3c888510dda0a9c71b83551abd19862b788691096039c6d285f10b7a219c1538d5e8c4721a40da88528c0306d4412859e8be341042e687288b9315bc8fb8f170ee9170e19f91de893706d43fd426398ce3c5418140f981f2098c799849a8b7b19f41aa861b0de23db22d9c67d067e1d2216bc3ad03a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e8c41e8339004a3b0c41b40178012012400081c300da005c41d406d8012012400081c307d603ea00bd19f0001002600b8009004a034a00bc00900da330c00b406d80da02940008009004a467c181406d8092000400481bb07d6165c8e085cf1a1a199c8af8d4310e1005e0248001037600241f5859723823434439802506063e3c909867a8003005c06284d90092061c7d789cb07c206fc2b985bb060600947d18593000201b441e40c5802e00240128231060502ee15d83b51d220da4719817302f22d9c09681c880db06ac0e08fe0802f005c05d804900da03144e584d91dae3e8c069c1d70605031600482a510a237243e186ed00120094181806d0552213434885bb0c32137c66486b08177215c00bcfb1078a034c05d83d10606047c0b28107002e1a5c78d854d2499005e34884d9018a1b3c00b88c30f8615342d887351c6a14c2083c1650276000408f83d10606041c1e28fb1107a136441d8697018a21142d881c12461059609d811f07a20c0c08380a501961a840b2869106ae31342008be682cb032c41b883d0d2220e451987f88277047c083866705ee101c421922b1079047e1e88303020e3ec4243811f054e04ec17b80a1081632948a5828f1c2104ee26c910b1069047e083811f00020f4418183c5090e05942d8813b0de2029a09dc2f7080e210c41b92191071047e33382a505ee210c85088388177041c09d8303004a000405d811f10d220cc435833d0b4201243498c851dfa1f0c33b867d0dda063435b9019223d047e083813b0606009405d8193054e047a0c9c0011f1a03742438097032621a4433883310d621946e4833d056a0eb439587c10c6e1cf48b58d6a83270004024817d0372188c41d883921aa20f205dc04902760c0c0128001006e16840838f8d01ba02ec1539149023e21a4432841b1eb2189433b867d2032063208fc0491dce452205dc10702760c0c0128001090e168405080971f1a0594568804103261f64434886710ca136412283d91c3637241d690e318f618ec3e087c50aa202ec3bf90f30f52096c15c82b721ca047a0c9c0490372188c80b883882770124083813b0cce000424380970d22078415391490c320794434883310ca0d5c0c986b7075a0c8c3d7838921f50796348804903723c5441d85c90f850786083813b0cce136400081e110d2219c41982850b89078602481b907b61f7c31188390a9e1ce20b2c3dd078a3e34243905722963c1c07c413b85ee101c42185991065041e00486611456041c152915f1f0a0592083c009145600942438f8d01d207547c7817f07ba0da4096906504ce3e7c161869d066201540bb40d380923ec424380d3227620fc17b86670142224c08383030b2604d409d81a9161e228a083c04901a620fc17b80c31162121c050913b1f6231d445e8ca507ca1ba40d340d380123434333802522be232c77a83028093012400081070cb2092401280d303c20eec74740d381a601240008659054a165c1058b990ae6012408381e505ea180443590c510e10bd602480010cb20a94436420b8ff6034e069884b0092000432c82a50b2e2e640698049020e180482181e5129e15c426f8691235907960248107000219640f1c39f03c501260f2858505ea15cc0248fa5115e167c3c687fb0e8621a40c092430415079617a865905fe079415285730b3e1e3c3838049111e050445b42ff85fe01242f842ff8cb2002415281e585ea15cc2cf84bf0f1e1c1c0f242f58092034c429404980920bd417f85730b3e1e3c3838d4f1f850bfe069806d22990bd6004802503c31a848ed8600809301240f082f50ae6167c3c787071a9e167c3c687430b0a3f244198181208e082e18184f304150bd6024858501a601b42cf878d0e86411c18184f30f9e212c0c0820b8b2641342b580b70906136426441e183c21e7c3c68c671a7e18020f0c65900120a9430080d304d90126069804904160784036832a8417180406985730b3e1e3c383856723290786069806d0b3e1e3c38380d30cb219543c886ed054e0cea024c04903c227f4105884483c3034c024806d01a6167c3c78777106221748c290f4809319640f082f500910796069865483c3034c4ab859f0f1e1c1c0f28cff03c1079617b80d30c0225141c041e183c2492417a865883c3034c4ab859f0f1e1c1c32a40d381a6079417f81e10cbe223a0f0ccdf03c2168c06981e505fe0bdc32c88b107a2102c181924f115d07860f080d303ca0bfc45b856f103907862d180d303ca0bfc45b88b123720f440f045a381a6079417f87cf10d10e1e1f38ca50402327c42f833483c31e34633876a81a7034c0f081e505ee19641c383d10816080a1c3c65f01a6079417b87cf10ca13641d685a306ae1e343c7879318ce1cf43d486d51a7e0e1c181866b191221ba335cd0521e24062069c1e1076e19641ef81e505ee162c17f814d02fe19ac70987210eb23bbc6bd80a71c22034c6e6466b8cbe07943a2878d18ce19ac2b78f0f10e519ae33583ad0f1e1cf43c68c6706ae3f2443980e50cfa1c0a335cfc910c9197e35e81e488170edc32f438b854a02aa17ac2a5001107960f286590be2002430082f5198628ac20542f582fe19642cb80090c02330c055838b0f1a0bd43538a0511690e2e32c8c6d18ce1cc465a8f1510d107960f2838b1456411c18183d10f9e) (ReplayFast.packedGroup 6 0x6ec19b828104b6070c3ee82859012078212dc2bb04b50a0615d83372382096e7cd89d9149a02dc0f7828103c103de01280f7048f112c181423186ba0022113cb5b183a302c47d8bf4842b11d40198434841735ac1e28e39090d081e1df82bb0d761b6c1b090ae81730aec1ee83610d360cb41008f308003000405c41fb800242ea0f2c001118d078600088ac83af000446f41c98002238a0e1c00110ed0706000889c837f000443041bb8002222a0dcc001133106be0008848833703fc3448520828f10ec26b8146832f2dec0c9cbd3042a2e820c6d0611fdd062e2c08cab002d05961ed8691028d05266028e931631051e36b87c30f8a1cd437785530a5d048662087bb188d047e2c78d0e820706c40c540e98b023882062c7fd16c1029e2108eed0d761472050c1b319fd02660508206802f3e3400b8487007203a404c80a700de0ac2050c6770d5628b461a4099804a0c0c09080170b023bec01c807b0561005e012830302fe04842c785811b4e00e42438fb11a6615ac27c84eb012e3e3479983c5099e047c04c81030d1a41c431b84ad14e2160c05083c7002e1e1467280c4823f00e40a482ac813304842438581078a00e401283031b4e026483884ad0b1e18dc7c6814702d20cdc0bf8fb11a6615ac27580971e66133c0b2811f078e065c00bc86d119a005c4654099831a048401283030b02051c19b8da70072133c04c83cf032d06360908f33004a0c0c0bf858f0b02369c01c84871f6234cc2d586bb1f1a051c0b48337078a343c0c68dc702ca047c1e38193032f1e1467041939126232c54a8693117905961b582b0828f04842c080250606369c0bb81930b0e1392090c1211e66065c36d8165143504860cb8f331f1a009418186db14363cd42f4814702ce04820a3c0390db6065c0008f330fd224147c38146832f121c7c680e91e6600e41e2858d004a0c0c36d8a1b1f3e39c40899013014e24120c9c4871f623e340748247011a3ccc2c6817f02ee14dc0c6c47f0fde11f20b2cf9f1cc1051e53c88d8827712ac73c412fa31a04bc60e845f17e904be231916c82433e7c34686690892151a08fd1790162022c2a240f580022362032c00111760d44468403980720a9401c80f50cce00941818a09023e16046d389e5025e3bcc2728025060604bc007800d2026110403882470192019208fc0390cce00941818a090187000446f88ad100a21da032c31900c902ae00088ad207221da04cc86d173a232201cc025060602ac4f283c10b02269c333819718b6369c2c780390c8a0034012830302fe13942479013088201c404c847d020619ba055c0010012030c05580250606451466188bb10ee0e9c1a88001079a237c36d84e709a6106458e819f19a503ee21c85428187000445d88ad11a20e9c1e58ce480930e9c29540259f1e012406180fb0049031645a8f93111d009608f8667024200dc06184871e6600943c28f29068a0d6c45780c510f9048601288b0823f030c02480250dfe3ccc08f8869116a22dc1e7819a823f25ec4dc87cb1375041e2c89000804b009402480c301f728ac36c8a1f1dba0a947588e86804b467c01280c3009222f419f86ff23be21b2012d19f1e66009424380c3006e0ac4062c0490a523ae41b580c5014e01bc82e91251e860bca062c04903f23ae47c683c507c63b442c0852902fe3f4c47389fb0bd624141508d29011a37ac27e856b044e14f42d28bd919de11ec6a582f2804b030c76885810782199c01283f68187000445d80fb018a012406183df1456041c0908001118e238c2d98876820f02847c640fb80920a9406140c58002030c02482a5054e28ac7c680dd01f631a44b88987018a259207dc0c31f1a03a424383690b1a0124515852902fe067407d84a711c903ee0618a2b00920edc152819d090e3e34074858d0a5205fc47389fb0f12023426840d38d220f6c7af40c58cfa3d62061d19f001102f61e7880c8093012406189bd113e02f40618d2d137a01244348f4923da22ba05ec0c50092030c05e83cb1da226f41c288ae818b030c4de8049116102f606189bd009221a4799817d07ae22dc78a87c10eee02f480b888e817b3e3406e8667116a1c2c2ba8493017a125467e40c380923e3c052c0011175028624383c50b1a05fc79d40498002012405088ad1e6634b44549213114502868cf8049014234b476888bd1e66233433e81468143000402480a501422342052c00107b23ccc4718f8d01ba1a4433e86d70f821f0c3e287770e6a31dc65c8f890aea045446f8e110cce02dc615889c814300049098f3311c501268cf80a50092028436c8eb0814302940248001219e162c70980e90e42028400d80dd0cce28ac1638037018625e44da899d0d2219f42d98f15153a3d644d487c3136226341b486ed0faa07ec83586b0818700041ec858b1c26037439080970cce28ac061898712e2372433e8fdf075a1f0475d855105921d32061c17d0002238c44e8dc9075a19f43e0874d05923aea024c0a500921b6469b8904809302945158f8d01ba000447188ad0092237a052cfff1e663e34012c0dd004901b674483e8809315d40d74025919a21b47c588ca802f15d48b4400991a2000600480490002070c0dd83eb1f5e20cc00b8303004a20e47d88134804b012400081c300120fac00b83030b42030c41d81bb1066)) (q (ReplayFast.packedGroup 6 0x40640eb910d08310c063498f0c81170be429486a100ce14a41ea86930da61f0c376874705f20f840c0827f069a06ec18081af01160d2c3f088f902360ecc1b68be7056619dc58883a519ba3ea43184301869a06ec1ea86930da61f1463b87c30e6a1f040bd82a906e607041d88fb3048a1d34052828305660c044fa8f890391103e00481bf075601940f283c903f63d5a049c093074906a67d885930a162ec40d4440b8c820dc2203c11b1e210ffe0658abc864309fc033431f853e0c7a07bc36501ed08fe11f8624863b3b1418e832114f50fa62dc91be87a306c492943cd8ffe3c3a1e5c38510010e8e0a78ae8871323340de885c870b20bc01e8c70870310bc5d18d6686f72c1c5bd815914b10cfe6fd910f1dd50cee324912c86570d8c8e84221979e2f8c32d8bde842708845d6821317190886110821b16e50c8622b8a86863b118c40d43198ab236ea17fc35d22410bde1a08d9712250bd61c8901a85e715fc92f4151959e1434525815116010bb62f7907082eb0d940ba424d87460932171cc8b08621be436e42db8ab6382216bce571b4d0b561ab91288323064477c42d189da423a164c6771ebd0a361e7902084d33ca4181425f89e613ec087425d8db22f4476e867f09e6163c2bf8f630ad6127c77f869b1bf610fc27242599f020c0a128c20f07ba0aec1d9857f0db23d8c33c8269055508d62bf85a8844b0f2c1c242178a722a042b54207875606f466941e78d2219420e9c1191e2a06463af8f8882df307c3dd8c22828f1a440a34139a2c23912033c2c303c206ec0b7806706be06ba033c16f00ce04e40dd81d3077208940c841d3869207920c8c355014905be15281c10376019c09c8191014a074c0b783ff170d05be0b7806702720a940e081bb032202940e98b7f07be100c0e081bb03a61aec5c1867d0e7e072453885e10c4a188480c85fd1c1a0c0a0c8c3b300ce0f7c20181bb02de01ac033813903223fec64982c883231aec5ea416f854a07040dd8067027218dc0dc816f0cee18640f381af06be06440df86b9006e1eb478981c283cf0ee40dd80670272079c1aa8349014a08940f241e78272019c15281c10c6e06e40b781e7037618641dc867707be081c0e980a5042e089628b8e32842f385c0f24207837618645be8dd50bc62e143108db703f6349c7cf41e7877208d40dd90a90d0a02940e9873f06aa079a0c8c1bb0c6e18641dc823506be06440e490a90d0a02940e9873f03cf355c5c04191876219dc2bb80e30d721ebc383819104b22dea033c2a508020ff40338637046a06e2033c2a5080207041fe820703ce19dc0dd8337014a074c1d68067037e121c7c6809701ba097a033c1bb014a0f7c1d681d30cee019c0f28369035e038416d873b0e82319c3978f4504b9019e0dd80a50c320eb40e9867700d60cdc17c82d706f61d04393872f044a44ac12e806703ae090c2c48dc5074a275416280d702e1081e152840107fa079c05281bb0c321b1c36485850b1207240eb8a7109ce19f42698c2883cf0d841644139854a0f7c09c840107fa271c0dd816f00d63fcc7a885ed05c60944542416f8c6e05ba09cc2a5040e3a9c7a8813902df06e41dc86dc8273081c05281bb054a3a9c7208e9d1d323d4410b81e7051a04e45f28afd05a2312a09cca2707fe04e418e816f035d081e1ef83b3040e0a940dd861914420b540dc846f0b121b7472184bd05be12e42b08569074a133c1478cd518e6070a16ac3df0766100c10381bb0c320a940e082ed037e0b5472881e908de075c059809b15610b561038031007604e40bc81ae840f0ecc15283df0c6e3d9c2018207059306ec0fd8f790d9d0b0e16182a703c10b0e15382c30fc6219a161c2a705860aa436c83b921d6287c76e91cb1bb2032c75e88a085870a9c0ce80c90196287c31b857f0db20ee432190eb11420f6c3498acb19fa313426181130c12306215cce831a7d0ade4d685611b210a063878b0a84b705b46e542319a2a10420dcca1f03ae18fc0e0415b814a3e3424380dd012e056c0f082a7037606e415281c083730eb40f2833f056a18640e98f5305aa18dc39e8d6b0f5e19dc0fd86b282b702940ad81c1006e070c8ee81e482b702940f28037038600e40d781fb0fb500de91b8036827310040ad4037806e34b40f28303004a06bc0458b93210a0722045c1af03ca31d40524037806e34b409c808b0cce384405b81c1080a07820aeca43168904e601b8e1107c206ac2ab86f31ee200d4604828f0461022e01b8e1107c206ac2ab86f31ee200d41818025076e00047e982a920ee022c60482490461022e69684e70196075c2698b551506055458d4037860600941f083b702fe04e40e690730aae1bcc7098035194a022c1d28321006e413c15381338196103a01bc3b707c20c0c012813902fe073483985570de6384c01a8ca501160e946628321026607544728001006e472c68a869116c22a640b08be6806f04cc09c88e51a5a0c0c01281cd076e41cc2ab86f303aa384c01a8ca501163a3c0bf831d07c20e9466284e7006e35ac6ba8f9d0b9a26fc0ae82a702bf032c5248c1e82bb189409781b882b7056c0af8a4f02ba28f20afc15f02c22b5a118c3e1076e05fc11881ab01ae0e92118c3e1076e155c38f8e1280cb0024032834503c9019611881af00ca0cdc07b800906b6) (ReplayFast.packedGroup 6 0x16c00b81af069e0e9c1e783ef00d2458400440bd8cee02e63488f5e81170704122805b006e469c0e14069814a022c03481c90cfa02f40d780e500b600dc0e183db06ae3d7c34780c30382038c7b787c30dda238405c40e380b60784124914a81870f7402d803703860eb47ac81bb06ce019c0be8f6f0e9a1f1463b838c817b016c01b81c300d205f404583dd076e02940bf80390382019c1d6827f0e9a121c15983a5041639c471540b9855206ea034c05b006e01a419080c280d3029402d8a2b035e0d5c045803703860edc033827f017e03241ff84010cce240a027c06901ea013c3f18728809f03d43f1804f01ea042c120886e809f21bc05c80f503963b7450f804f1d0d02e608288d2809f02f443780f910820f6c07a8edd0d02287c36c8109009e216446a80e30282040c38c9011117e09444eb833b01722682128c0f5009e3f4415282a904a2220a05ec25d017a087212ec0f50db2097407a41cb854a072a084c0f502121f8c4374109821222cc3828c670e0e27dc2048ee283970bbc07a410b81f22102084c10901ea1c2407c86ed1dba19dc3f1841311ee273c4c2410981ea1b64163810901f2013c08680f503962b62084cf4b01e903e607a8f8101ea3d2408587e301e902f636c80f9009f02f42c58069076e03d4084826b004a3a44181804f1b4d09ae420827900d203d401b8729017a0906135824084f301a401b886e821302f403480f5006e1ca4084826b8b1e471a132c6d91f0e16b212ecf4b021102f605e80f483af1f4487740bd9db21b64034c8c900d20f3c12e926080d3220c1e7806910b2334405e41d18d220c0a05ec3ab079e09741f9406980d2199c132889480d301a445f825d205501a61e7825d00d202f40008cd113c502f607a8ed110dd01a612e81d1117e02f4452906718c223fc459835d07560ea415d800110b201a444a40bd854602f20e8c25d01ea0fac7ed907d03a2000205ec25d0fba02f43e981d6817b09741f5833706a202f44cf426599be097607a87290b2215fc132825d1b4d099607a872904d63b4445f826510b20d141d5826884d73284132c0f50e5216446c4825da38e1392125cc45186e091e3548c4683af06743948fbd21b20ea44cf4105820a03d4248819d0e52075c7a48001048e163c2798a070e0a067439486d91a923f5c42c85791a4622ca123c19d0e52090683f830283af0674394810909ca36a2082c0f5092206743948105117e1a4c82189f706061f1c2c784f30e2e42ac08a92230a8633dc3048dd9079504160ce872901ea075c0f7874f0482067439481ef0e9e1c1444a88b31192402c441832b01ba041490388588483436446441ef87b631b463390ab0da63c5408a81ee83af03d40ce872903ae1c4485581150f820f6c78a86d303df3b2418141d781ea12447b081d718da1d3c0ce87290e0e280442c8b931e6632b446441d781ea067439487071402216478787c90eae3584248819d0e5205fc799800120fe351445f88c904ba0c0a0e8c18b10b1072e06e8eb311d506fe0a88000834f0d1c4db418f8ac216aa0adce6f2315051e0db81bd109504a621991bb0861042e39481098d42270c5b040ab80fa020c02b84788117056c02dc10b0212022c02d812903f60a9405541298382070c7a680668217042407c808b021604a40e083b9014a43ac26681ba8253042402d80f913ae0a94061410b821203e410e4109811601940048cbb037d03e636d806700b6070c404808b80b64704033805b2382022c0f281bf069a06ec0e182a903820ec4145408b80b64704190805b0386022c0f090170381022e02d81c323823fa40df82a9037618640f083d71b9241ec3e087c30f8a335431b86ed18ee133c0458355014a126c07c80cb146103e615d836907ba0ed46e487c518ee0f5c64988c52012090c12582651ff62ad4143891b1666067c0968603164d022e39e83b503c20da41ee82a9037618640bd808b014a0ebc08480f905662dac0e485850d9a19dc76d82d90d2203741234109942235cc50640f9918a43a41218ab5071e0a0c34781ef03fa3c741658b8081170ed41ee83690576126c1108a0d0c0e3c7202dc08b037e016c00483ab00ca3e8c134408b881e016e1f0808b03ca016c0d7812914120da464b81a70606155c2b080b700ce101413f83d90382424c8708147083203d40eb84db02ee193c04490db1bd9016e03381bf0116079402d81c9021602941ab80e1075e05341f0818102f609fc1ec8dc90f821f0c3e286ed18ee0ee42c28fa306061a444e7888919460c8c33b80f5037618443668367031e03e401d807904820aa40f7912f038103e60848d9305821c7c19782430c5a072c1c780f9059609e45c0418f95ca1524573410b8302019c6e487c10efe0d841d982bb215235243448c9305e2090c13581c10762074202dc08b03ca016c3e08dc900cd016e0df80e30aee05343bb805b014a48d40c7405b837e15dc27f83e10302324c1b0810b0cee32e4181904d1fb2016c14f8de882170d8415d83b907c206048f590af05e242dc6a3810b23d238b4305830107d21a7472685c703f2337407c43018302413418f8672811706fc34983d50da61f043e1873d0dda022c1818a09035e0d2c18081bb111203d41b881c9054e3b94065867d014a0db45eb4371941206bc208867706e21a24052441187aa))) (q (q (ReplayFast.packedGroup 6 0xb4a136c1030012163c0b5816d068e0cfc019826d0956391c87e8f41086a46f427c85b5051a0ac219fc0090b1e040c073862505a63aa4905816b068e274c1138ead09ca403435d834285a708fc5ad428d8786366c71d426d806604a211fcb4d05e22d22114cead044f156472b8ea923a9040e0b6834101ce01dc0818303044e08a41ed888106060cdc82188bd06ca22c434886191df22d843e183e90dda07ac6e98edb16620b4c56a4229866e0eac1464227866e215c648885506ca09b20efc65713ed06362c785af0b5611b480a4103831a05ac004811f02fa039c1a082271196077c2bc83db06b222f43498102844f0cdc8ce818d8012039c1a0885705620d64815885481cf0d0419f823f01ce21344258f9509a6315a073c337067e08a40d98341047e039c04b833f1f2a0634004816b044e0a041b883030e1a22c41b2836086e315e40bd8de308da151c34783db0205089e0c68071047e0cfc1a0800902d605b419b857b044e0c0c6d484731f55089e2bd8f9506e2148c28f867709d60c642368477044d0dc61c68e47063215ec29086770d223c543e186ed1db5039e19f8341047e3e540c6807101ce391c0b683710312134c578437189a62aa2073c341067e08fc7ca818d001205ac0b6833701ce0a042bd85231f56147c33b830309d60c642368477044e08a68ce886c844f15e40bd838d090a1864135868f1eee1aca073c22706820cfc11f8f950af205ec0c6800902d60f6c073836504f21a4c08183030d421c52081c57f0b1e369c23686d30a86121475b40e7844e06cc45880e7068213fc19f823f1f2a0634004816d06ee19f411483030d22040c57a4229836605b4114809b11260d6603b807102da329c57f8f01030a05ac2bf83c31b4e36142368546845306cc45880e71535089e19f886d07560cdc114886c831b08fc19f834102da063402b8081006600b41138f95075a089c0c68057010200b4004816d0af648ec27987ab03820d62113c18d00ae020400482270af648ec2798d98844f08fc19f834102d60e3c425418d847e0cfc1a0816d044e06341b88a190382205c1d043ad85020194575818915450e861d083ad1f2a0194140c28110e50eb6576818915490e865fa922910b90e3e50c8f95050201945898cc71fd90e360d9888086e308fc19f834102d605b419b837120de148c18186770c4a0e340e0818d15e61ae455587ad0312319c790892a871b0cdc0694371801208fc0b680330252282c1b6c30306cf07040828c0a844f08fc004816d0632089c019834f0861089e19f822686c31a8438a8278844f18940e08226869f15ec78243478b1e0c6438d82d6831f156c0c7423f82d600241a3834f067e08fc59583610b5d08fe271823f198e0d321b0c64f1c450d66579835583122aaa1a7c33f069d0d4e19b886d233a212a1a3c33f068e0d3e436834110960eac19b8228868f00b4004857d02d60d1c1818da7023e08fc803834d83823a8a1a3c00906820cfc016816b02da0cdc294834d1b3204141a3819f162d0d360be807109c60a0c6b4828109da034c3488f150f861cd4298819f156e2b0c2839024868f401c6cc810515810d0e66582b085230a445f443418316002219fc00902d616440d583e7055d0cbe0b580090b2206ac1f390931bf10c8e150824905610a36348828c8643113c20f404f88c2013a18fc4d7009d0c7622f804e86171174027430988b6013a180c459009d0bfe22b804e85ef115402742f188a6013a177c451009d0bb6231804e85b3186c02741cf8742073a135c26b181506a67cc81a8837318dc0dc41c383862d72168c3cf05a10b2e12488e68593163c19f4191879e0642160c14d06a5066e2c2819a837716140dd42158bca0852159c10b22fd0a7e1ac834f0686263a145c34105ee2402142cd99234a04ba141c3190f69049627991c51b5a0494048428190ba06cc4664279917a06cc42a426b963e14b461a423f88ee08fa062c0c51601099e770856a84bb11f404584e313a109462ba856c848b1834031858f1a0109063a990d883f70d7491f41f182fe06040a3c14703cb21b40d8885683c31a8404c41cb8d9616ac7e08e288283208c0a08280837f05c40df41c98196270461f41c39642055454541c18c2e013a0ddc67f09e904be0978481009d06be26e804e8283054c0ac8a3a822f32541768432821715fc0044109809e2d3c5a541058876013a081cf9f1b722bda07cc591001103de083800881eb36c4072cd0f0011038e1f387b70011030e061835f06b60d2448b40c385fe2952052d1372271022e23f831d009d01a61e780b880cf458c0274065882e013a004c0a500d2022c02d80a500d2030c1f2806700120f3c03282bb077a05fc74780e30cee02e47af83030d1e413409e808f1cce0cd418590028187019c00483cf035e019405281c32386030c06e8713022a03941f1828481cb019c00483cf00ca01a405280e30cee0ba48f78f5e81c7016c03381f081873e3402d408b81ee016a033c0a507ba01a402d82bb02fe019c133848680cf022c03340a583ca01a402d858d014a32ac0d7800906860f5402d86930db60b2450d40a583ca0f5402d858d00d200dc65581c3035e07ec08b834b13ee1f043e186f30efe1d1c376809706120e0c8fc8f0d0cee06ec8bf82a7055218dc0f08f37038101a60348009014a) (ReplayFast.packedGroup 6 0x2244144889306ba419c44683cf01420c0c44c8807109e0f1444c80090afe05347c681d713f6047c008888f0cfa0902008cfb1228e0f140bf83e305761fb4237875b0021116e1448893079e0d7405083030012116c44c8807109e0f1437f8fbb091f2234112889088b7334c203c785246610121f0c0a106060f4e004857f1d590eb67a58008871b0eb486c424186ba070412042898142099e181816d9f020022050c0a11126099c447816d113213b417b821d051222441ef83e1111a219453187350f86416a17bc6d900110a26133888f043a3dec4488f1b106d05b6050889304ce223c14488651e2a1f1c38b816d106e27745c9884e82db00241b780ff02da05e2144c0a11126058e3f180088143028444783eb0012058c4488f210f821f1c38b828910ca05f48c38837031627cc4278899036613b4168857720a61314372428980123b4443a88371f72213a0b1c34508b6028444783eb0012062c5c98837210a2262050c0a1051220da050c3a7001202840b1840711220f147dd8ffd10c9058e3a387c31e4102861a8884f014206f444886950236058a144c267112600240c5884f014222441e988650b220894144888d053f04548e7426784ce20dc0048f490fc622442e1886484cf0d5c11680090fc6034c432422d801219dc76e40a1909e02847dc88368143002476880a110c90116029804483b7051c00040bf817e21440d988a2835b2f845e182f11791069e36c818a807326f401c4161930629aa083c38d16c103a628a8e728127024c1334037801226f40008037036e2e4c4668881119600dc00483bd1d2a025c07480dd137a00042c083db020e43343de410786be15d40be84cf0c32121478787c10f86094437286ed0a021ae201bc009137a00042c0803710c621b40838da706060f3c8664107806e218c267861900ff33a485c4075853e069a01bc075006e0ac203ac009006e002c157404780ea041a022c57b00fe48f467d40418c4a187c010ccef091e307c40b822d0476123c2f385e10bc6187430885b5041e13a40228e631a2639ac0d6804102ee12b401091cd19aa20ca010cb3f16be2cbc58089830041011611d861d0bce17942f1820f097212b40b08047008a2eaa0b0c49f094e05840108b8905ee2e2a010c02103b512e65258b4905ee2d32256ccef1515129e5358bbf05ee2f1224fcbfb18220bdc54641ad835a41c224acbeb14fe0bdc60244939b8e3b2a247c61d063d120e8ab8519090316d4215800d1a250bb650e82ed144911fe240847f063a0c2c5364481977a29a40278bcc88ff299c1768bc088c72a2c60f82ed063a0c046188bf91b7e303a008c0110d0d01a61ae867700d1118685b806102a1117e4af8f9112c511763dd82a088b7101479444598d763a7a22bcc2f181a0c24544445595122fdc0278c2e8127024c2b5445395122fdc17b8c0c88a30c745fb442b8b6e10ac247440587562e92161cc3705da3092113cbff184a0c74548405b80b604c41b2822702ed016e15c805a856f155c2ac82b68573160400442b79ae215020fec1c10d6d052618f81c119a9010e0828c06803300240a491b5056e00647468405107100660048303029246d400086911a7e1f0c3768edd0db2287c32486771066059427182b905860064626883b1a2a33c43dc804303fa3e7c1988835084247c2161c3b900121b6476e80010afa38bc7058c490c510ae63508d4d16510ade0048001244a20da0a4c3030292002415b8001022a0ae408a8e8d079a20ca15cc5911b22114215bc27f0012052416182b70c6e495c15c42b78002045415b845183ce21120a4c1051d260454228831f029213a451a8d63181d11460b28832889f19a4873443b84920f8c65a9158883f00043338a028837130c55e433d8a4a308a0d3c28b034e264c19e8990834f365c0d34417957e2b041788ac48827039c016900488232aac207caa305e22a9a204cb61167e1ab45ad43ff804a0c0a1dbc08d076d0fce127824901590f66338869c87af0b4c01e8c80876f12842474089811235a409a80c6876b163c52343b180f6039a02cc0c9018e01648da43af87d6216c0c58001036e21c21d6c1ef0e9d0576521815d14a2056458143a184222eea1c7cb0b178a14b45ed438d9646055454740ab815604ba1b8c5af00110d4e2c080251d5a0c0a19fc0090b1e0c0c348859110da0f6c0be8ef90f861cd41a988cd09da0cfc297883f02de1304012857710ad0596082831f02c90d4e004858f06061a441a985610aae157c090816f0b4a029c18f43618af2215a0b7c58f02dd0d4e00488cb0b1e0c0c34884d302df04842d2816e867f00242c783030d221644436811922ea32da197c3b51d2108be2a3846d05ad072e2d7877308e6157c70e416d8af61b6419740e78012039c117818300e201dc1b7816b02da1b641dc8edd0afe287c7bf91670b5e072c7cf8e870abe366c92383f91b890cbe1dc81cb0b5d0c8e23684691c9d08be07380091f0208ba135c26b060508be0738625060635040e086911869039e004816b045e039c6fc832f200d09b672b8eac845f01dc00480e7020e0aba073c34101ce0d4a0c1c18503063c02081d0e90561039e19f8033020608bc0b580e7020609b46cc8303018a067466382af04da1eec350831506450d661dd8e3a867f0cfc0818624867f09b408180e71b32)) (q (ReplayFast.packedGroup 6 0x31c4004425fa37a002212cd16f0011090651a800884633d240044229943e0022112ce950011085e74b8008841b3b4400441ff9bf200220fbcda9001107566c68008839f35bc00441cd8eda00220e4c58f001106ee2bd8008836b138c00441af8b56002208dc5a90011045e2d2800880fb15f40044075801215f42fd823080c71a840e4405f877646dc159400f801216041e083f70012003c1e0824900be0f8c38f925480bf0a8c00783c100fa05fc6e185c11d123462007c00900720a94151807d03fe01d41ba8063001e002c0d7400f80120f042c083f7001201f401c800f0006018c02f825f23a9003e0049255054601f400784fb01a2045c1cf8dc2822f00242c7860b0c1a152a055cf03001101d603a828a80fb02ac08b80090016046c15180091f5a00e4824807d00ae247c8ea411b80123eb401c82a506f242c400582a300fa015c0d741178012045c01c80ab054a0de4858838b001606bc151811a835f0c0c0a286a1071d046e00480390b02046c92f903b190e37ec5d8411b8012163c01c858102fe019c2f58dfb2356085c0068c82822f002401c80ab054a0de41c580010016095c2c08117035e17ac6df842708ca0a8c7258a531b4e0de48588303028a1a842cd811b17a617dc5d441af8012045c01c80ab054a0de4858838b0002002c12b81af0bea16d42ff8609087e0a8c1818145023705041f88bd306f61a442eb8b1114e62ea408d81f6835f002408b803901560a941bc90b1071600040058581035e163c22081bb0c8a06d482b41bb8012163c2c0817f0c9613cc0dd8fab0ad617442468ad0835f002401c8145039d045e004803901560a941bc90b10716045c0e68e61035d0736004811700720de485885ff035f139423f411780120f042f589f9022d02ae1518f8d07c6092405581af22ee073415041af801202ac1828039073e0f040d789f912aa4194030851b00cd06be0048039176102ae7d8800900720a941bf83310fea0e2c00082c1078205fc12483e31a520be400582571f1a10ec32581eb01560a3413e85f50c06083431b82a1060641dc529845f02322c245868a3f160a175c0fb40ab801205fc01c83c11f1a10ec152837f06621fd41c5800105820e7c1f1824903aa34dc832851b0156073c2d2907721fa11720b0c1af0179019e23e806682b305640b041ef9cfa00220e7c15914d506f60018e1882c3058452041a78f76073a0c5c16720bd017602e8d1682b3473459f8159160102b627d91d480b7016c274818a80b7016c0c580ad0262163c2d3822503de40dc2258eeb23aa00bc0de8565034e09ea112c18b09ca04c40bb83690b0602b41a1405b875a04c4112800906a63ab4136817102ee0adc02d869b226a344a112c131045200220c5c3710262062c1128177056e08ae6d38008844b04c410ec3470011062e098818b206e07be1b580e6831704c46d7818b06620da416b86da831704c434d853b0a6a344c006800301da04bc07081710316128c25881b1965600220c5c6e3086610ac28c40ed8c4a008467c40e185da2732056c0091e9200240c5858f07a604c42bf86bb0d7e16a427280ad01c207bc0d880ed1f3e11248ea41ef80660b8a076c4fb03624034016811108960dac20940e1826205c42c190890c4a36d489a8f9f1a26019a056c00907a6163c2bf85a909ca1aec0c58ed1026203b4279922301c23bac33f868501221a6c7548daf0ba2187c006800318fe3d042448c4f03d6146c52386df01961e2c0568d5b13d906c60048131211206c481141bd82620d9481b810b1b4e151c34c87e509ca0cec15941b18262163c1b290370a8615942a382290fca0bac35d851706ca032c0ba822b206105d6828839b0c6a2cca070c58f06ca04c407f8eeb206e05d205ec0bd116a038446580090db206c410e88c0836302f445a80e11196002436c8d4911b606f4438869313ee1f0c39a8a6304b103860d8885b0756038463141b1817a22d400489bd000205fc07081bd10e20d747ed88c103621d3c7de83a9112e32d483388a6836306f4789887081c30fac05e88b5037a21c40048f95036e26f400040bd837a21c400480bd119603840d983ae81c302f488388ca817b02f40de887103de00040d8885b01c20f6c0b682d5060506c60f7800106ae02f40de887100123acc06e83db2252099a05ec009037a21c40f780010362216c0bf85811d2e3acc01a80bd0b1e0b1c12f8a1f0b5a15ac13b8d32817b06f4438800903de00041ed8357060602f476e41ef837a21c4004816d06063d242e188c0837b00240de87e3119506f60048591044a22d40de830303de000476888c106720ad40eb8a5d053e229a0f7c1ef07ca0f9c46081d7114d07be0de8303001228dc7dc885a837b3e8c460800903ae229c8f386ff0002216c0de81ee844b002412080011da22304144830323ce0892144c0090482000476888c1068a26f4831885a84830024120885b10ea230437f8225844a229a120c3cf00123ee4628830311b63e8c34488c1070a089409a88a683df1c0400041d7844a0022050ced90011004600480a106060a244498011106e062c427840518c600240d988651da2479c24740118512224c0508303001200440db81bd10ca213c7d188910dfe0894446401188b62194144889306ba02841818009002207bc3a784071f79004622d88651fb6) (ReplayFast.packedGroup 6 0x42a43448d9b0a4610a4232847101ee032c7aa860e88a30ea4225ccf51ab111260df83b102e5085622584492152066c25482e2824b0854092444b81fe1a242914449814206f48544283836a0a0a21bc0cb1899022602880888867051c18542fd85fa2d6a070c12f01c2022a179c2f32496332a19ac2451a02018419a44319982215a109c1bb01fe450a027cd990d2230d45fe804f151d0656109819487e330541f88bfe885f05e40199004884f36c408d40ad825e109c056442b909a218c401887e86930d6c1a488bc884f10e40c6441d886e3402207c2f706e10c6618c83fe832b297c52b40b1a2b602c40ca403b81a200ec00d43f781f248521cdc9cd144a013c50a40f3837603cc2e5435f883a1bac0154305856224541574253852a038a0f8c35f1aa104a60f889ea800b001422b800508a63efc61c404184a60102002c005082a0c9422a4005838230bc0948005144e469468d800322aa0d5c24e81f6825307041928c00800b0fdc513800509ca11445f740059cba07241cd8129000a000c6898acd0b6a10bc288830487ef070453b8a931b7a2a5a1ebd1b307a61824765839b1a26000c09443d380fa1274249439b89061b8a1aac37f0c9a0df206ac4f301a90d3e854837e86033094548830118290ca633a85d0864b17fc020431d952230dc0278bfe8087070402141bd85ee0c940b081bd0bc233e402084e50bfe0b8c127839b02161aec1e58e9f039e0c0c19e831d17b23e320dec6bb0652058419284e5025e3aa40de4329864a1394056432589ca2e8c0dd82e308b10c7634880bd050201945fe423f847e2f12185ca4b16b6013c5a442fd94960c245a641bd8616308c3548c1c81c303840de8d1a81c30bf472e84f3039206ec070856b090210cc8ab8003069d0bf6695842f143210c42da89c901150bbe0e481bb2479093e24a824f14ea0bbc53d4147828e280a17dc1051831094e129810b05f608ac0e842fb85f6189411e84cf04a6184417e90a30d22335403f83030b0625fa17ec2530c4a205c11d861503a10bee0b683030d22094e2fe85fb187d093e24a8301063a2fa20c9c18d0872072403e80e5032613cc91d838b042a0a220c9c1c9056e064a11fcbd305e22efa0c9cff10682064c02d818d08720b4c11f80b5050207045118bf5049e059c57985030a0a3fac18f8439082e131437287a70cc5093e5a08384816b072409580b4842b072445c853907a5064e01984350df2085402d818d087233dc4138098831b0634014819300f601bc6fa823f838230c20c9c18d005201ec0e08c0a831b08f4014418981ce05cc3298517206100a60e48189005208d20c4c42b01ce014c884805700e201547cc805b03120fdc60541898c2208fc20b8bc5162e2eac129819f04322572014c0e7005201dc0168031005e016c0c48ae116f606540c68bc50a4e184459f8aa10326354a0c6c62517a506260738029005e05cc016819500ee016c018818d0a4e14fc6eb8189049e070417d8bb5042224cc17e8c3485f70d545ad424f849e087c57b8add05fa21fa127cafb15be0bf4108887e8313065454f8adb176a093c0c48b2e849f2e445ca821905fa24ca0c6c81701ce00bc016819500ee00c421583d71816103c5778b8b0312087c4264029810211b423b818d181610ac5f480e702ce2f14098812b01022d34577824f1756086401485db17161abc60a8c110d76396c7c782291ab100a601485d50e3a1d7419085090d5a30446098d7d181d093e0738bc5065247220c6c081031a11b46778c0e831b11b423b8c0b08da093c0c6838509f2151c6768c0e84a70bec58b418d831a11b40048f01070a13e42b285590a8e072421581830316039c34d866f04a62f1421386bb1bc21a340ba83e30195093e23680091e020e1427c85470856060c0c580e70ca640c4192824f1bc2109c5e2418b839206ec0fb84f321fa48ec1bd818b010110ae0e4842b03ee43f4723442b873a039c5e28215073a00cc605842b15de059c1c282e308e61be4213442b83920e7410a8c0b0066039c06e900501ca2ebc213c6af18210e7601980570739101e6188dd7181d10161e182a087ef151c2fe81c909a90fc61788c3687330e6442543e78c5e46021a7c1bb069e0384002905487a701f40c28cce8797072402080ed1ded0ed6279837a853f0e2c51c829e875f010407691a28753134c05e430b98422fec1858c32873f016c1bb439b96922d341778b5085ff041416c8c0a815b02b45f58be905fe2fd2056c0ad180a0bc460e40ad85de0c2c6054009815a00221c6c38d00110bce1798008807300e40044047808e00221c7cc5d001101160228008831b0634004416f82de0022191c3230011072e0e5800886a70d4c004438ba3560022117c22f00110e168ea8008869f0d3c004437b9c3a00221abc3b50011016602c8008868f226c004426584ca0022122c24500110a0e141800884bb0974004411f823e00221a1c8f10011063e0c78008867715740044339870a0022094c12900110b26164800886333cb4004430587960022176c87500110bae8f1800885c70c6400442db85b6002211ac23500110b5e756800885ab16b4004400b80160022160cfbb00110ade7bf8008856b378c00442a1a0e2002214fd22300110a364d6800885172f4400442899bf6002213dd167001109b6417800884cf)))) (q (q (q (ReplayFast.packedGroup 6 0x179c2e8848918a603349044029807e10e4107804f00ae11a40189113005234042da804103d1013e01f81b5041e04bc21184251c863fd40d8404184e609c40ea403f813600fc020804f041e09cc7a882ab07660f7c17b8402809f08a401f4041813600fc02080610042083c5b7804f088a00642da82cf02a1013e07b803e808301f40798446807f00fc192809b0082013c0e4820f16de01f405d82b104e609c413784bd201a122c185819900be14fc030803b1a26147c6cf81790b6a107c04c90f9060d017e0bb91cf0865013e765804f06050106107809b0082111c22280030b6a07ac0f4827304e2017a020c20f01362dbc192803f0166016c056834106ee0b942de8a5b00820c2a059c09b041e0dfc16e837d16de0c9401f839b01760f8c6f8409b864a026c21c820f0166063404140b3864a02ca05dc20f055d026e6d78d99228100fe10786f7041e0e746d791410136083c12f85f3007e392c90f81e88137083c04d80bb0be6031e72181b0818308940a340bb841e0e74059cdaf228102be03e822a8137083c1ce8daf010a4502047c2771c4501de23d824e80eb05ac004405182ce0022021c1e70501010602083031d260d9a020c02105b2083c0c9805b00820d241408bd302d20ddc579804300ce2fd43d0850922820b9c6194043804239bc7f1813b06b20ac2020c0df01fa07240924039823a212a004c0210072010c03d807707620d040048193060601046ac8595081238fc06240418012010c0728021067e00e402183b10012064c181835b0d221864675805117a50026021807b01660024020804300f601dc1d48075076205cc3138e7b0812060c037808f00421aec35f8e3a811f19a407489d100420d04057808d0d3a042c304856b022e11e2004c0410042010c03d8077075201d41d881730c4e27440478409068200e4037818d031610e435f86bb070a00242b2811105c2062404d869b0855026e6ec8d83019605d2047c043076201ec0b986271cf62cfc5ad821f165d01d623b8b5080830ea4020802100720d04021807b1ab218641d8817300ea11b4047822f04d5023e021803900f600843478341089501d61d8807b1a4a35fc73d89d1173e182c15a8df68083010c03b807b08ee38fc02082e3070a0c0c1d488fd0679014623b82db00ee01ec71f847500ea073484a8a488087010c21c818d1b31010e02184e503260c0c1b3804309ca064c18186110f7e04142034043843a014418180ed0085014610e8303063e0cf201cc0f9239e0084156803901f207fc02891cf018e028c07c91cf00420abc01c81ab0c9e023a01cc1ff01f206ac1c8809b057200e47e9409b81f2473c0ff81ab00de02ec0de8d6d0136023e010808e817703e48e7807b0135023e156823305e901be037808f01f2473a047c3530042023c03d8371099e06d45b18d59017a02ec7c983cf1e5642e431b87c9071e042c3ab86cb0fe20f0c44740bb80420cfc08581ae81670084158408f811e366404a4043863e010a037c02100de0aba04dc021055d0256181810503820c0c3488c1b01da305a037c08f00de01ec18180cb088e0bea047c18d05ae10e4888405980fa046a010c16d004208c40e886a101ce016417b83b90e5a0a9421b4059847a01ec0e08c348043008402c808f08020c74047805908020dc42728091895208a2047c05902da0ffc010817902ee0344749808b00ce139424e84ab1b6a00f403e808f012204441d9815b232e045c3f34091804205b402c81771d26019c0bc851301161394068809b022e0254048409b80b200840e08c36812b0164010816d02ee3a4c03381791b6a04b40f0408f80fa17cc73780711d0a233a02cc2f70042016404581b500ce023c038836f1ef639dc530917c811f058c0c7802100b2022c0da806702da0ffc0478369065e3a44530817902ee02cc2ec8395007a048c26d809501920a9c14a8a531f9e2ab2047c16d0d420cec0108059011606d4033816d011e05e40b883fd07f229941259189045219fc86483a50c5a1b0a047c02104ba092a02cc16d07fe008417b837104f6119404d836f06d2016422480bb011e3a244ea85c104b203fa05dc16d1a81023e1fc83fd06760e940478d01226a08a43168fe4811f0fe419d85bf011e0964361822880b30fe41fe836906de0cec0b6802102d201842268d010b8243241d280590482052c06c837b011f3e7c1254059811e0a3c02c409b85ee05b4657817902ee0344030844d0136058c0a5409b87ba0cb41c98e90808316e484d40218462010401081b5081d0086099816d0042389c060402182da0ffc099802105520a9c05981d1017a0bdc1f081b9060630ec0b18dc11566026c05d4133846205b435040ffa26a3402073c37301cd03de03e80f388020b5a06fc1c9076a10b409240c183a230fa05dc85510960e647ae407181fe085462a8283089203041b78c9901be01c41028e4701e60ed418180f7054a02ec350813281ef0dbc1d99203191a03dc1554205842a03041b780df19320ecc07f8283089231540dd81cf0456081490182bd1919081610a80c106de315464c807101fe0b8c1bd8e3d0376148434582130456073c191818303960a0c22482a50176032c10286a1191a183c1fd80d71a75030610a8c550562085462a80ff050606ec2248e530606030434889f30d420afc7c78451039e) (ReplayFast.packedGroup 6 0x476a033c03301f207240a2831b010a092a019c1c901f2155c2af851f0066019a042c0f90a362d8c7c68146810302045b14043982a010c62340838ac63aba040cb2502aa2a4203ccbcb00eb0ea4333833f01f206dc40c886480af000407c80c901963a3402b8ab880df08e46f7830480d723344228fb910b900660358019105a0c0a035c021028a1a84591405f906a218c0db888080bb045c04a40579ffe051a02ac31f183d014e27280e0803701e4039801a809b12148fe402f81aa0e1200fc00508da0dc2002c02f00aa007c0028009000201f40d783f103923662016c02d000900be002814d1b66053402a8371003e0014592804d005e342c0d6815702110136592804d02a6055c56c404d87462d1a00fc00500de001448680a100fa06bc0e48094800b0014180822700a60b0c5484005964a015418e8057145e2a4461b8309182a017462384e5093a12a42558daf000a2abc5db821b009a1c8c3928d1f0666076400f8b971592097c1ab8dfe80bb2a441848c15145e0f5a02bc055063a2be46da831d145e2a446228c370612305427283d3048d015602a83af0606010c0768c468033008400c4055864a3052029cd1b234a000c1459154809f371c68140438a5a2c92020c2b902fe0f0421d915a806701846c040319bb60db2016c0751b6500a627b837a800f001c018802c803b403c4364007841e18940148007003a00c4019808b00ce12a42558ccd0082127416c8043144a0d5a021c2ff06050106033808b04be083c71d83bb021a159c16c8af2806700c400e8029041e00cc7328067095212ac020825f055e0ac41ac800e808300c410782af0562397c0074033803a00a4732808a806301f401981b5039e001c0208033003a00a40da8077084a00c40f78019041e2cf40e1820f0032051424d8d7b015a367a020c11f00673994018c01d0052019c048808a805b083c003802d06fa0dfc0da82af056200c4019801d000e01f40c0817f0ad201ac0a38637138a12ec13883168067083c15783e3057637c2016c01d005207bc107802d055e0ac401880330846010c265804080870abc1f182b10c4217f469382f28083083c5298cb51c9500ce00e8029036a01da018c1b5003a00a414b8201102217442118076805b00b4014801d041e06d459e402d841e001c0618029178e083c15882af041e001c0618a11036a2f3c00e841b052a0a645d3804104e6231472582df056500761078007003a00a4688802d02bd00ae1988d830ef6069a00ec007041e00b400e802b0066083c003802b0062020c01682a507be0b6c0e6909105ee3d1a00ec0290062001c107802d010611e49178df30846007425780c68063083c003802d015a0ac41078007005a01f40e7820f000e010c018802d015d010e88a87948063001c10790c3028600b4056802900620a6c7038deb06a900c601680ad0606095c0418491102200c4015804106fa0dfc55d83e3058e0d7c1828def052100c601680ad010611e491784231be61744182860f07c61a82016c1b5010500ae23a8082800f00a4003802b036a00b423c8077008208da016c02b036a001c107802d010a06c2016c007041e46ba015c007041e00ac72580711cdd00ae0148007041e1894033803100ea01448024007805a001c107802b008611d43124043804200ce158804f04ee0b6c904402d805200cc0f78007005a083c01082b119960bcc15a908900420c0c10782b1055e078c03e81cf06320454101803f8042010a019ce65000d00b6003802b841e06d431240078052001c015808b0956019a015c007004200a403e820f005a064c03a805107fe00240298413036a11e40c181cf0966425455d82af056209d466c80d707e60e9468c829b173e088c32d83a1044100760cb802b00b9001e00e80068057087c10c8b74803b083c01082b1036a193c0d84007805200fc028807503260084248820f05b2017c02a8081000e00740198411047e2bcc5c882cd038a0abc15880570f660a5412b8811082e021c04e86fb0dfa033c38e81dd0056174c58a85d10402323202fc029007e014403a820f085e08fc02e821f04322dcc1788b7080bb2e441088bb2807f083c010808b00ce12a41588e3b072e0e4c01f820f00420abc149820f00420ac415782490205015e0108253055d00fe04581b500ce12a4010820f032a0ac471d83bb020a083c010808b036a294c1cf8302805301f4107803f036a00a402b809b0042073c02f86050c1a333404c84bb05ea0174182409981360084054405f8136008401f80990846015c0da805f1999026e01f809908461084107839d00ae06d404d805f199a085c07281c91a02118400c409b807e0264107839d00ae028c01481b50c1a294c04d80ad88020dc204dc03f0132083c02b80a3073a00a43068443084a1824302809b0153193c666409b836a01f41078ea51bda0bac00d82b114a6083c17a82af01360e1c6598374814717fc2338e2503a9026601f8057039a06d416d405780ae02646664057841e008405180571c3d028e0518029007e09ec07282450802294a051c03f0bfe083c3108467036a178407a4099813200fc0da827701e90266107839d005200fc233807d0152028c2528099195e450204dc147148902660e484412039017e03e85d10c8e46c2027c07d084d00a601f820f005206d403e85ff08ce)) (q (ReplayFast.packedGroup 6 0x1c2b584a10449001e002804309e613e446680071102016c41f886d00120704787802f0f8622c437684e0808b000c02c401d822a04f400e404380060ada010c1c107962f4a00cc1b5045500260e080c90bbe2b1c3df8ac4800b002400288bd07aa1b543e186ed0032008402b80548043080c08f812b016a07041d78b648033002400288bd07aa1b543e3871710da1a0c8558303022a0ad40da81c1075e2d6a002c1630032008408f804305ee0012021c003022a36ac028869316c203b46ee8043008a0bf2028d00f10d5010e0768cf71bba10d416940098086058c0018043117a015c02e8c850f861f1439a8c770dde01448e781ff0012228c05b83371856224c0e089111995014608a812b00a20c0a02ec8bd00ae32143e186ed00ab015445e40578006039202ac0a5038203aa028c697009f0c7c08285530a65010e021804f028e01441ed800305aa08a4267812680a320cc43583d506961a4c1168f5e809f000c021804f04ca21b2027c00304ca20fc45e86930fb622c45c988cd210a013c181811f0381013e1a582548087000c0728021029221b200cc1d1003100be1f1802e8047008c0714041829a07c201fc10b070100f600b8bb080730144840403383763eda00bcf8f0042005a018c1bb0a3900be0fc83bd24820d8c15d87d10202451a016c3db079e21b2015c4310179007e133826d085211946c9802e802b11940174003803e005417b8002803f0724181401583921a440904003867e000c07c801503920c0c69f87c90eae1f0c37686910ac20f3c00f887300e221a44f0835110ca07f401583a902dd00ae327828c803f07241818691003e05ec276857705a213040b7401f800603e400a81c907fe212a00ac003002a032c07c80c903920ffc00f80bf158d007e00180151e1e1f243ab833f03920ffc4159078802b072400183ff06060f6c00a833f208600ac3a78d61003e213c42a81e30546214c3f8884c803f00ac3a7833f000600541ed8311066e013c4fb87c70e2e007c0d0402b8392098a00fc115001300240bb40158392000c1ff80f907b60c0c19f90b903661f243ab8015079a045401c800902ee0dac1b28d590fe2214a00ac19f0392000c1ff80f9067e42e43e4875703660f6c181803f00e2214c3f88ce71ab200361518010800700340e48303000600b40e480030d420c0c348801516c1000e018800d03920c0c00a907f00620054019804f003e00341ed800313ee20fc3e387c90e2e1d5c0d0900b022a00ac0fc8834802b00340e4830301f2051c00a819f03ce0cfc422919f172620ea019c00d03920c0c07c8e8d002a41fa018c00d009e411400f800d07b6000c07c81a3034a005408a8057083e48b4015c1c90055007e07c80c9052a007c0e480f9053a02dc006800306060cc4018801509e227dc3e38717226620f2018c1c9016e00341ed83030d3e429a016d053001a072407c80151a9a0f3200fc1c901f20a7488a80c9016e0034001868f0d420fa41f1802d1b061dec82883d90bfa007c15181ed1b2a42540608ecc803f072400186a101f20a74064802d1b060f642fe83e320a20fa43479115016e003483b81eb14a6007a016c0f9052a032200fc05f1d9900560db833e801b00540e48303001a0cfa00ac00303920c0c07c833f10660f3c1ae80b90cee286c59f811700f1000e07c8003028e0cdc0e48303067e003483f8691205220c2006c0f910663ee44254003800600340e487e9002a045c142803100ed00561b88f87014100360068003002a007c2438b7723fd007e1e285571f1a045c00181c9060641b450d8bb11f3e39c477781131a02010a00ac37f002a045c8364015801a0dfc1de8225011e0dc2006c003001a454c5d8400d80060cdc0e4830301f215842ab800d036a12dc25a84bb1f1a0f148a98d6b102a043c777837906fe113c7cf8cf11aba340486980c5067a01d402b400d80020724181800d002a045c040801f00861a843dd831500dd005600a915306fd005600a8363000608e411d81c9037e47fc0458eef007a107200ad15306f1003600180f90aae03246ae91150f2e1a9402082a306f9000e001800d04720d3a006c55f0aae158400a8371001a029c1d4800303920c0c07c85630d761b0428e834308d22f6419e8b510d420c541878d85028e0b2c1054015801a000c2ab855f022e11cc0e5851d0472096a006cdb3000700540018117005a000c08b801500b9000e0018033002a04bc00684210002041c027c1c903a1003604581c91c0a0152001c03303921a8418a830f00c2022c0978ecb0842022c2b085630aae013c001800d01f20ea4033814716a1019e041848680c307242ab855f00c23b2c30484651b721472030c1c9022e005404a805d836a02040004033802a07242ab855f0066018402e8e0b0bfa368428e406188d60c9202ec1170392010c1814033839200cc1f489808067072418180150aae157c01983251b7e147402e8561051a1aec13d4033867a01dc1d484210f7e118a00ac1c901f2051418d8033002a045c0e4830300bb0ea43488c22802b005401985570abe0dc427284710a3a147c17491e4806703e40e4814506260c3418d8015006607242ff8334806700540f78a16802b072400a803308423a4c02e808a802b03e40e4814506361e8c181855700ce045c04580612262360400a80b1028e) (ReplayFast.packedGroup 6 0x1ac447086b50c22220419b807b14c100360018303001a001c00280bd090a002c26786d508321f043e287c7016e1d9c37787171f32013443685df087205f400781150342005c42b85790dca13ac2a0868f002a33d46ad4015800a02f400388570af2224c01580da8023001c00280bd0af2061c2428497093218dc202802a801f001c0068005017a106405b8f9910da05f436a801706c20022006c3c71f2e00b2004c003000a02f424280088017000c11a40098f821f1437286ef09d603ec0264007800a02f400c800d000e002c4618005001200041ae83eb017a003c035885d07120c0c2bc8d1d1c2a3c24439874f0ace06048268733242e32d405b8243050e22a2007c00d000e002c4618005001200041ae817f068e21cc0db9067115232d4007400d801a0c0c002800900020054008801f078601a4150401f800a380c05e4015800a00247fc8000801b000c0058009000a13cc006801f0a821a6c2fe802310d6008400a401f887e17fc00ac2ef00a5003627980050012003417783cb00a500360148fa3000600a427981bb000a0024000835d07d60eb401982b5003e15ac0c28129002a1aec00685f8802b099c19c826d228e0052006c0030376001405e8a27069e313c31f800d0195007e00181bb07d6002401982b5000a076c1d6802909e600041ae80bd0ad200bc854801f0d7e17e4319862f07ce00f409f91471d9e00d401d827d002218fc5b4403d800636b46c28b3e8067000c1d6802909e606ec002817f078a15ac01782a10bf20f9c7d885b113f644648a381f2805f13cc31580330d760ca2014c00b004221ac011c005001200040db800b06ba34741c68855246622ba010c00b000a0024000835d01e2081c42a400b800a002c1d48f2a8027000c007817f0786042c002824d00da3e32005c005017a008c2bc863f002218dc1f5800b06060be4004800106ba0f0c1508677002613cc8548379004200f401780f11c0200a4429403d800a00246378000805f21a4349802990163c7a009c005017a18fc00880230af2001c00583030012000442e8c6f0025008e00280bd0c7e0044003863700160c0c1e48009000231bc3498023215221cc021885d1e9e0fb2011c005001200040118c6f017a18fc00880070c6e002c18183c907860a8401488b710e63b1c021885c805319dc17c800907d60de4002800118de002c181802f001e00a40ed884b081621a2014c67f060e0b1486489d500520a7c0a0402f87d6002c18182f900120de4002800106ba13cc010802f01e200f400280090002214c44f8c5f07d900f61e480050012000405e8ec7038e317c428402f8d260014004800118de0f241ae886900aa43740a7804880471a4c3a387c307921b42009c04310e5002e002800900160002003c00909fe001a005c35d1aaa0e0c67140098006002400583ab079e08d42678013068a09a400280bd0f623e62009c3cf0012001405e80130b3a0c0a009c3cf001605ec004820d000a02f477c801300e23ad4461401380121f243ab83cf00160eac0ce802f07dd002e1f583410012083442a83c9000a02f40eb804510a1002600280bd00320fac1a08023009e00240f1801310a500261f5800b0682008c425804f005a09e4700834513ee1f0c3e287350dda1ea41e1803d10a601c415182811ab2298c30c8edb0606002433b82a0807b001405e884b13ee1f0c3a3843d033e1062005c3eb0682008c00583eb0682008c425804f03c600f2011c3eb005a008c1d58ce08047011c027827f07d60d0400280bd066e0d141ad802f0046218c15d82a313de004408a813104c20c0c0c880710501011e027827f000a02f40d9907d1a3a09841ad83510022464c0f18046809f014437a804e80a3000c085804f07560fac0168341000a02f40d9811b10ce133c0288f9314fa01fc85c80110c6e184430c87c519c60f0c6ac86ef10d60a8403d804d06d610e453040518382198c3d28c671e42416c181805b10d5013e1f58341000a02f4425880510a1011e43f82a31141008e43588a110fe011c011403d87d60d0442a83451c02077a017c34506a221a410688ae8017441c42940098c6e0ad42678664800f013c005800500020fac0168051000e3e34002800107d6002401b837f1e7200f40ac4009890e3e3400285eb00020d7405e802f0752002400884852172027c3e287c90dde1d5c263843907de01fc1d3861110d211f40398cbc805f3e3406e8487012e0014000835d017a058403281c104a21d443d78fd50d72004433b9064800f0d744f483030272218c00280bd1f260044003802f10d60a8c02ac8670cae416a017c02f10ce42341fa4051800a00040db835d0fa60fd2027c00b000a00041ae83eb03b600b4628884b20ce2144027884d0fa63912027c005017a0a8c00ccf930021002e005801900060f940d58fa3022a06441814019800a000405e8019079e011666d80e280330f3c628885503ae2142005c00500020064008800b068e010c0e8903c80870f04112809f015600d4005904b0bba032c04481c2803300147c980bc800b000c00280e5063e070403f400986ba2062003c40d10d1001600180e5000a010c00383030d221b3c0b287c30f8a21b439a86ef07ee0454027400780fa00640028fa3000a010c436805b000e051c00e8c6b075e02dc1a640078006011403e817f078a))) (q (q (ReplayFast.packedGroup 4 0x25c00280bd14262fe465887828023001405e84e50382019401f8bed0f7e2fc2004c18702f6001c0068303000a02f400788cd0aea002c00080110d2622f47d1886d03ca3c3c00e80088023000c085800d060606bc0c3817b000e00140058001001e0efc05e88cd0aea121436787c10f861f1400487670eee1b9437686ef002a13ac02684390a82004415086770a1e47e435886b5082a22f4308804108fa04dc01c832a8023001405e85750c6e1aec7e284970a0230f2007c003000e00341818005017a13cc5c981f710ae13942bc90a90d1218dc136841508ca125c2a091e10ec9003600180050016000400380bd0a521a44085800d10ae05ec2bc8011090a1b3c00787c10f8e02dc3b386e50e2e005427589dd049a21b490b80e300c500460018005017a001c00688570af2002c0008691116207ec63a83d1117a21b41f28c73016e003e002876f0179003600380050016000434880bd090e0f1404b800d116207ec63a88bd058221b408c8f1501a61f043e186770ece1cd4150863721323b02006c007000a002c0008b93119a074c842886d05da22f2005c00d000e1a4400280bd004a215c2bc817b0016133c27284850d9e1f043e187c50ece1b9437686ef09d613b402688cd0872066c458800f00221054018400f801a1a4400380050cee) (ReplayFast.packedGroup 3 0xc9c86e88bc802b316427084ef03ea184c3b14011800a02f4003800f0f8a1bbc880804d00961ea43e08767001a12141d487f7092e3b0432e8097004e021c17885d503ea121c3b0885713561b840bd86e70641003e001800d0606001c36a8c85078e00b47d088bc8013000c00280bd000e003c4668575090a0ea400683030016000408583bf0022002442b817f1f1a121c7d880ef0bd6005400b8a2916ba00dc00c84eb0a0215ac4078c3d011a22f4174801b228e057200cc487012e3e3406e8005017a15d473685550c6e1de410440178006001c00280bd090a003418180cb1a6a04d42b5886d09d605f43a540158006)) (q (ReplayFast.packedGroup 2 0x15d442b88cd02fe121c7d883c5035213cc16481f705120e2c2b58093076e34cc19385c7002500060018005017a001c00787c50dde4404026804b08721f0c37687470f821ddc00580010012003418181fb021622c43fb80110c7e18f431c88930786005446684f305920a241c5868f222e04540948093078e) (ReplayFast.packedGroup 1 0x182b7000600341818005000e02f4004810b001e1f14377804d220210e405b80010af2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27343 : (runProg 6 (evenMask 217) (s27343,get4 s27343 0) p27343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h39 h44 h56 h60 h63 h64 h72 h80 h88 h103 h108 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s27343 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4011 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,Z6414,Z980,Z980⟩,⟨(R u88 Z1650 88),Z7754,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z190 u72 72),(R (R Z4788 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1169 u24 24),Z6858,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z1870 u108 108),(R u126 Z2979 126)⟩,⟨⟨Z502,Z4941,Z502,Z502⟩,⟨Z1374,(R (R (R Z7300 u44 44) u80 80) u108 108),Z1374,Z1374⟩,Z2144,Z3432⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5252,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1468 29),(R Z7518 u55 55),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2359 109),Z3722⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4156,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,(R Z6614 u55 55),Z1005,Z1005⟩,⟨Z1749,(R (R Z7800 u44 44) u108 108),Z1749,Z1749⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z282,(R (R Z4814 u8 8) u72 72),Z282,Z282⟩,⟨Z1200,(R (R Z6985 u44 44) u108 108),Z1200,Z1200⟩,Z1954,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z539,Z5022,Z539,Z539⟩,⟨Z1402,(R (R (R Z7379 u44 44) u55 55) u108 108),Z1402,Z1402⟩,(R Z2185 u108 108),Z3498⟩,⟨⟨(R Z747 u47 47),Z5467,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u93 Z1494 93),(R (R Z7581 u44 44) u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R Z2459 u47 47) u64 64),Z3810⟩⟩,⟨⟨⟨Z88,(R (R Z4741 u8 8) u72 72),Z88,Z88⟩,⟨Z1039,(R (R Z6772 u44 44) u108 108),Z1039,Z1039⟩,⟨Z1800,(R (R (R (R Z7829 u44 44) u55 55) u64 64) u108 108),Z1800,Z1800⟩,(R Z2759 u62 62)⟩,⟨⟨Z340,(R (R Z4840 u8 8) u72 72),Z340,Z340⟩,⟨(R u93 Z1292 93),(R (R Z7138 u44 44) u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u39 Z1978 39),(R u126 Z3199 126)⟩,⟨⟨Z559,Z5103,Z559,Z559⟩,⟨Z1418,(R Z7438 u80 80),Z1418,Z1418⟩,(R Z2236 u108 108),Z3568⟩,⟨⟨Z793,Z5657,Z793,Z793⟩,⟨(R u93 Z1534 93),Z7691,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2512 113),Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4763 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1119 u24 24),(R (R Z6811 u44 44) u108 108),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1834,(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64)⟩,⟨⟨Z471,(R (R Z4883 u8 8) u72 72),Z471,Z471⟩,⟨Z1343,(R (R Z7241 u44 44) u108 108),Z1343,Z1343⟩,(R u56 Z2047 56),Z3319⟩,⟨⟨Z582,Z5198,Z582,Z582⟩,⟨Z1440,(R (R (R Z7472 u44 44) u80 80) u108 108),Z1440,Z1440⟩,(R u109 Z2319 109),Z3644⟩,⟨⟨Z923,Z6270,Z923,Z923⟩,⟨(R u93 Z1582 93),(R Z7722 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2549 113),(R (R Z3990 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4016 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,(R Z6434 u55 55),Z985,Z985⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7771,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4793 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1173 u24 24) u55 55),(R (R Z6864 u44 44) u108 108),(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,(R u109 Z1905 109),(R u126 Z2991 126)⟩,⟨⟨Z506,Z4967,Z506,Z506⟩,⟨Z1383,Z7321,Z1383,Z1383⟩,Z2156,Z3454⟩,⟨⟨Z682,Z5313,Z682,Z682⟩,⟨(R u29 Z1474 29),(R (R Z7524 u44 44) u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u126 (R u109 Z2363 109) 126),Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4373,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1020 88),(R (R (R Z6637 u44 44) u55 55) u108 108),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1753,Z7805,Z1753,Z1753⟩,(R u113 Z2708 113)⟩,⟨⟨Z292,(R (R Z4819 u8 8) u72 72),Z292,Z292⟩,⟨(R u88 Z1238 88),(R (R Z7009 u44 44) u108 108),(R u88 Z1238 88),(R u88 Z1238 88)⟩,Z1962,(R u60 Z3054 60)⟩,⟨⟨Z544,Z5061,Z544,Z544⟩,⟨Z1406,(R Z7397 u64 64),Z1406,Z1406⟩,Z2189,Z3527⟩,⟨⟨(R Z772 u80 80),Z5527,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1502 29),Z7586,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2483 u80 80) u108 108),Z3829⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4746 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R Z6782 u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1814 u103 103),(R (R Z7839 u55 55) u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u126 Z2777 126)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4849 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1309,(R (R (R Z7157 u44 44) u64 64) u108 108),Z1309,Z1309⟩,(R (R (R u39 Z2001 39) u47 47) u55 55),(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z563,Z5109,Z563,Z563⟩,⟨(R u60 Z1422 60),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R Z2240 u108 108),Z3579⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5978,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),(R Z7704 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2516 113),Z3886⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4771 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1125 88),Z6831,(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z1848,(R u113 Z2921 113)⟩,⟨⟨Z486,Z4909,Z486,Z486⟩,⟨Z1349,(R Z7247 u64 64),Z1349,Z1349⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),Z3328⟩,⟨⟨Z594,Z5209,Z594,Z594⟩,⟨Z1445,(R (R Z7479 u55 55) u80 80),Z1445,Z1445⟩,(R u109 Z2326 109),Z3675⟩,⟨⟨Z932,(R Z6298 u80 80),Z932,Z932⟩,⟨(R Z1604 u127 127),(R (R Z7734 u44 44) u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2553 113),(R (R Z3995 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4026 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z991,(R Z6518 u55 55),Z991,Z991⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7779 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2628⟩,⟨⟨(R u65 Z233 65),(R (R Z4801 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1178 88),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u88 Z1178 88),(R u88 Z1178 88)⟩,Z1924,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z510,Z4979,Z510,Z510⟩,⟨Z1391,Z7351,Z1391,Z1391⟩,Z2170,Z3462⟩,⟨⟨Z696,Z5341,Z696,Z696⟩,⟨(R u93 Z1484 93),(R (R Z7546 u44 44) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2412 109),Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4733 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1026 88),(R Z6658 u55 55),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1760,(R (R (R Z7819 u44 44) u55 55) u108 108),Z1760,Z1760⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z296 u72 72),(R (R Z4827 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),Z7022,(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,Z1968,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z548,Z5066,Z548,Z548⟩,⟨Z1410,(R Z7405 u80 80),Z1410,Z1410⟩,(R (R Z2212 u44 44) u47 47),Z3533⟩,⟨⟨Z778,Z5546,Z778,Z778⟩,⟨(R u29 Z1508 29),(R Z7611 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2487 u80 80) u108 108),Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4754 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R (R Z6789 u55 55) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1819,(R Z2783 u120 120)⟩,⟨⟨(R u65 Z434 65),(R (R Z4854 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,(R Z7191 u80 80),Z1323,Z1323⟩,(R u39 Z2032 39),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩,⟨⟨Z567,Z5131,Z567,Z567⟩,⟨(R u60 Z1426 60),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2301 45),Z3615⟩,⟨⟨Z883,Z6114,Z883,Z883⟩,⟨(R u29 Z1564 29),(R Z7711 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2521 113),(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R (R Z4775 u8 8) u72 72),Z176,Z176⟩,⟨(R u88 Z1133 88),(R Z6835 u55 55),(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z1856,(R u113 Z2934 113)⟩,⟨⟨Z492,Z4922,Z492,Z492⟩,⟨Z1355,(R (R Z7265 u44 44) u108 108),Z1355,Z1355⟩,(R u45 Z2090 45),Z3339⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5217,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1453,Z7491,Z1453,Z1453⟩,(R u45 Z2331 45),Z3686⟩,⟨⟨Z941,(R (R Z6334 u55 55) u80 80),Z941,Z941⟩,⟨(R Z1629 u64 64),(R Z7744 u55 55),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u113 Z2557 113),(R (R Z4000 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4031 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,Z6578,Z998,Z998⟩,⟨Z1729,(R (R Z7793 u55 55) u64 64),Z1729,Z1729⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨Z255,(R (R Z4806 u8 8) u72 72),Z255,Z255⟩,⟨(R u88 Z1182 88),(R Z6879 u55 55),(R u88 Z1182 88),(R u88 Z1182 88)⟩,Z1946,Z3041⟩,⟨⟨Z519,Z4995,Z519,Z519⟩,⟨Z1395,(R (R Z7370 u44 44) u108 108),Z1395,Z1395⟩,Z2180,Z3488⟩,⟨⟨(R Z721 u80 80),Z5377,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1489 93),Z7552,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2450,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4737 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1032 88),Z6753,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1765,(R (R (R Z7823 u44 44) u55 55) u108 108),Z1765,Z1765⟩,(R u56 Z2737 56)⟩,⟨⟨(R u39 Z315 39),(R (R Z4832 u8 8) u72 72),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1261 29),(R (R Z7078 u55 55) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z1973,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z555,Z5088,Z555,Z555⟩,⟨Z1414,(R (R (R Z7416 u44 44) u80 80) u108 108),Z1414,Z1414⟩,Z2231,Z3543⟩,⟨⟨Z784,Z5599,Z784,Z784⟩,⟨(R u126 (R u93 Z1530 93) 126),Z7618,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u113 Z2508 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4758 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,(R (R Z6799 u44 44) u108 108),Z1114,Z1114⟩,Z1825,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z4863 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,(R (R Z7201 u64 64) u80 80),Z1330,Z1330⟩,(R u56 (R u39 Z2038 39) 56),(R u126 Z3306 126)⟩,⟨⟨Z573,Z5172,Z573,Z573⟩,⟨Z1430,(R (R Z7467 u64 64) u80 80),Z1430,Z1430⟩,(R u109 Z2314 109),Z3620⟩,⟨⟨Z906,(R Z6154 u55 55),Z906,Z906⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7715 u44 44) u108 108),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2529 49),(R (R Z3981 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,(R (R Z4784 u8 8) u72 72),Z183,Z183⟩,⟨Z1139,(R Z6847 u64 64),Z1139,Z1139⟩,(R Z1865 u108 108),(R u60 Z2950 60)⟩,⟨⟨Z498,Z4928,Z498,Z498⟩,⟨Z1360,(R (R (R Z7277 u44 44) u64 64) u108 108),Z1360,Z1360⟩,(R u109 Z2121 109),Z3357⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5230,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1462 u124 124),Z7496,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2338 45),Z3710⟩,⟨⟨Z967,(R (R Z6374 u44 44) u108 108),Z967,Z967⟩,⟨(R u88 Z1637 88),(R (R (R Z7750 u44 44) u55 55) u108 108),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u49 Z2590 49),(R (R Z4006 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4012 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z981,Z6418,Z981,Z981⟩,⟨(R Z1655 u80 80),(R Z7758 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z192 u72 72),(R (R Z4789 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1170 u24 24) u55 55),(R Z6859 u55 55),(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,Z1871,Z2982⟩,⟨⟨Z503,Z4953,Z503,Z503⟩,⟨Z1375,(R (R Z7303 u55 55) u80 80),Z1375,Z1375⟩,Z2145,Z3434⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5259,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),Z7519,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2360 109),Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4268,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1009,(R (R Z6629 u44 44) u108 108),Z1009,Z1009⟩,⟨Z1750,(R (R Z7801 u44 44) u108 108),Z1750,Z1750⟩,(R Z2678 u124 124)⟩,⟨⟨Z283,(R (R Z4815 u8 8) u72 72),Z283,Z283⟩,⟨(R u88 Z1228 88),(R (R Z6994 u44 44) u108 108),(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z1956,(R Z3049 u124 124)⟩,⟨⟨Z541,Z5023,Z541,Z541⟩,⟨Z1403,(R (R Z7381 u44 44) u108 108),Z1403,Z1403⟩,(R Z2186 u108 108),Z3500⟩,⟨⟨(R Z748 u47 47),Z5521,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u93 Z1496 93),Z7582,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3823⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4742 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,(R Z6775 u55 55),Z1042,Z1042⟩,⟨Z1801,(R (R Z7830 u44 44) u108 108),Z1801,Z1801⟩,(R u126 Z2768 126)⟩,⟨⟨Z343,(R (R Z4842 u8 8) u72 72),Z343,Z343⟩,⟨(R u93 Z1293 93),(R (R Z7145 u44 44) u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u39 Z1984 39),(R u126 Z3202 126)⟩,⟨⟨Z560,Z5104,Z560,Z560⟩,⟨Z1419,(R Z7439 u80 80),Z1419,Z1419⟩,(R Z2237 u108 108),Z3570⟩,⟨⟨Z796,Z5666,Z796,Z796⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z7696 u64 64),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u113 Z2513 113),Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4768 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1121 u24 24),Z6812,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1837,(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64)⟩,⟨⟨Z472,(R (R Z4884 u8 8) u72 72),Z472,Z472⟩,⟨Z1344,Z7243,Z1344,Z1344⟩,Z2067,Z3320⟩,⟨⟨(R Z588 u44 44),Z5199,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1441,(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),Z1441,Z1441⟩,(R u109 Z2321 109),Z3649⟩,⟨⟨Z926,(R Z6278 u55 55),Z926,Z926⟩,⟨(R u93 Z1590 93),(R Z7723 u55 55),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2550 113),(R (R Z3991 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4022 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,(R (R Z6506 u44 44) u108 108),Z986,Z986⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7776 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4794 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1174 u55 55),(R (R (R Z6865 u44 44) u55 55) u108 108),(R Z1174 u55 55),(R Z1174 u55 55)⟩,(R u109 Z1906 109),Z2992⟩,⟨⟨Z507,Z4968,Z507,Z507⟩,⟨Z1388,(R (R Z7346 u44 44) u108 108),Z1388,Z1388⟩,(R Z2158 u44 44),Z3455⟩,⟨⟨Z693,Z5315,Z693,Z693⟩,⟨(R u29 Z1475 29),(R (R Z7532 u44 44) u108 108),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 Z2364 109),Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4424,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1021 88),(R (R (R Z6638 u44 44) u55 55) u108 108),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1755,(R Z7807 u64 64),Z1755,Z1755⟩,(R u113 Z2713 113)⟩,⟨⟨Z293,(R (R Z4820 u8 8) u72 72),Z293,Z293⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R Z7016 u44 44) u108 108),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,Z1963,(R u60 Z3056 60)⟩,⟨⟨Z545,Z5062,Z545,Z545⟩,⟨Z1407,(R Z7398 u80 80),Z1407,Z1407⟩,Z2203,Z3528⟩,⟨⟨(R Z773 u80 80),Z5532,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z7598 u44 44) u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2484 u80 80) u108 108),Z3830⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4751 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,(R Z7847 u64 64),Z1815,Z1815⟩,(R u126 Z2778 126)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4850 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1316,(R (R Z7169 u55 55) u64 64),Z1316,Z1316⟩,(R (R (R u39 Z2002 39) u47 47) u55 55),(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z564,Z5117,Z564,Z564⟩,⟨(R u60 Z1423 60),(R (R Z7452 u64 64) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,Z2241,Z3591⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5986,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z7705 u44 44) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2517 113),(R (R Z3973 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4772 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1128,(R (R Z6832 u44 44) u108 108),Z1128,Z1128⟩,Z1850,(R u113 Z2927 113)⟩,⟨⟨Z488,Z4911,Z488,Z488⟩,⟨Z1352,(R (R Z7250 u44 44) u108 108),Z1352,Z1352⟩,Z2083,Z3331⟩,⟨⟨Z599,Z5210,Z599,Z599⟩,⟨Z1447,(R (R (R Z7485 u55 55) u64 64) u80 80),Z1447,Z1447⟩,(R (R u109 Z2328 109) u125 125),Z3677⟩,⟨⟨Z933,(R Z6306 u80 80),Z933,Z933⟩,⟨Z1606,(R (R Z7741 u44 44) u108 108),Z1606,Z1606⟩,(R u113 Z2554 113),(R (R Z3996 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4027 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,(R (R Z6541 u44 44) u108 108),Z992,Z992⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7780 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R u65 Z239 65),(R (R Z4802 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1179 88),Z6869,(R u88 Z1179 88),(R u88 Z1179 88)⟩,Z1925,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z511,Z4980,Z511,Z511⟩,⟨Z1392,(R (R Z7355 u44 44) u108 108),Z1392,Z1392⟩,Z2171,Z3463⟩,⟨⟨(R Z718 u80 80),Z5352,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1485 93),(R (R (R Z7548 u44 44) u55 55) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2421 109),Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4734 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1027 88),(R Z6693 u55 55),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1761,(R (R Z7820 u44 44) u108 108),Z1761,Z1761⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z297 u72 72),(R (R Z4828 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1254,(R Z7032 u55 55),Z1254,Z1254⟩,Z1969,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z550,Z5076,Z550,Z550⟩,⟨Z1411,(R (R Z7410 u64 64) u80 80),Z1411,Z1411⟩,(R Z2215 u47 47),Z3536⟩,⟨⟨Z780,Z5552,Z780,Z780⟩,⟨(R u93 Z1527 93),(R (R Z7612 u44 44) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2505 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4755 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1088 93),Z6793,(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z1821,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z4859 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,(R (R (R Z7195 u44 44) u80 80) u108 108),Z1327,Z1327⟩,(R u56 (R u39 Z2033 39) 56),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z568,Z5141,Z568,Z568⟩,⟨Z1427,(R Z7462 u80 80),Z1427,Z1427⟩,(R u45 Z2306 45),Z3616⟩,⟨⟨Z894,Z6118,Z894,Z894⟩,⟨(R u29 Z1565 29),(R (R Z7712 u44 44) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2522,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,(R (R Z4777 u8 8) u72 72),Z177,Z177⟩,⟨(R u88 Z1134 88),Z6837,(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z1857,(R u113 Z2939 113)⟩,⟨⟨Z495,Z4923,Z495,Z495⟩,⟨Z1356,(R (R Z7272 u44 44) u108 108),Z1356,Z1356⟩,(R u109 Z2110 109),Z3341⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5224,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1456,Z7492,Z1456,Z1456⟩,(R u45 Z2333 45),Z3688⟩,⟨⟨Z954,(R (R Z6346 u64 64) u80 80),Z954,Z954⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z7747 u64 64),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,(R u113 Z2558 113),(R (R Z4002 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4032 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,(R Z6586 u55 55),Z999,Z999⟩,⟨Z1730,(R Z7796 u64 64),Z1730,Z1730⟩,(R u60 Z2648 60)⟩,⟨⟨Z267,(R (R Z4807 u8 8) u72 72),Z267,Z267⟩,⟨(R u88 Z1183 88),(R (R Z6910 u44 44) u108 108),(R u88 Z1183 88),(R u88 Z1183 88)⟩,Z1948,Z3045⟩,⟨⟨Z522,Z4996,Z522,Z522⟩,⟨Z1396,(R Z7373 u55 55),Z1396,Z1396⟩,Z2182,Z3489⟩,⟨⟨Z722,Z5419,Z722,Z722⟩,⟨(R u93 Z1490 93),(R Z7556 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4738 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1033 88),(R (R Z6757 u44 44) u108 108),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u39 Z1770 39),(R (R Z7825 u44 44) u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u56 Z2738 56)⟩,⟨⟨(R u39 Z316 39),(R (R Z4833 u8 8) u72 72),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u93 Z1281 93),(R (R Z7088 u44 44) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z1974,(R u126 Z3195 126)⟩,⟨⟨Z556,Z5090,Z556,Z556⟩,⟨Z1415,(R Z7417 u80 80),Z1415,Z1415⟩,Z2232,Z3563⟩,⟨⟨Z787,Z5601,Z787,Z787⟩,⟨(R u93 Z1531 93),(R Z7619 u55 55),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2509 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4759 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1116 u24 24),Z6800,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1828,(R u56 Z2852 56)⟩,⟨⟨Z455,(R (R Z4869 u8 8) u72 72),Z455,Z455⟩,⟨Z1333,(R (R Z7208 u44 44) u108 108),Z1333,Z1333⟩,Z2041,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z576,Z5193,Z576,Z576⟩,⟨(R u60 Z1431 60),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2315 109),Z3633⟩,⟨⟨Z907,(R (R Z6206 u44 44) u108 108),Z907,Z907⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z7716 u44 44) u108 108),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2530 49),(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R (R Z4785 u8 8) u72 72),Z187,Z187⟩,⟨Z1140,(R (R Z6849 u44 44) u108 108),Z1140,Z1140⟩,(R Z1866 u108 108),(R u60 Z2961 60)⟩,⟨⟨Z499,Z4937,Z499,Z499⟩,⟨Z1368,Z7281,Z1368,Z1368⟩,(R u109 Z2122 109),Z3372⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5236,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1463 u124 124),(R (R Z7515 u44 44) u108 108),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u109 Z2356 109),Z3715⟩,⟨⟨Z970,Z6378,Z970,Z970⟩,⟨(R u88 Z1641 88),(R (R Z7751 u44 44) u108 108),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u113 Z2602 113),(R (R Z4007 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4014 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z983,(R (R Z6422 u44 44) u108 108),Z983,Z983⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7769 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z193 u72 72),(R (R Z4790 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1171 u24 24) u55 55),(R Z6862 u64 64),(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,(R u45 (R u39 Z1873 39) 45),(R u126 Z2989 126)⟩,⟨⟨Z504,Z4954,Z504,Z504⟩,⟨Z1380,Z7309,Z1380,Z1380⟩,Z2154,Z3451⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5271,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),Z7520,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u126 (R u109 Z2361 109) 126),Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4324,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1015 u24 24),(R (R Z6630 u44 44) u108 108),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1751,(R (R (R Z7802 u44 44) u64 64) u108 108),Z1751,Z1751⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z290,(R (R Z4816 u8 8) u72 72),Z290,Z290⟩,⟨(R u88 Z1229 88),Z6995,(R u88 Z1229 88),(R u88 Z1229 88)⟩,Z1957,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z542,Z5058,Z542,Z542⟩,⟨Z1404,(R (R (R Z7382 u44 44) u64 64) u108 108),Z1404,Z1404⟩,Z2187,Z3505⟩,⟨⟨(R Z750 u47 47),Z5525,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R u93 Z1499 93) u125 125),Z7583,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2469,Z3826⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4744 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),(R Z6779 u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1812 u103 103),(R (R (R Z7831 u44 44) u64 64) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u126 Z2769 126)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4843 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1304,(R (R Z7152 u44 44) u108 108),Z1304,Z1304⟩,(R u39 Z1990 39),(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z561,Z5106,Z561,Z561⟩,⟨(R u60 Z1420 60),(R (R Z7440 u55 55) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R Z2238 u108 108),Z3572⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5970 u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z7698 u44 44) u108 108),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u113 Z2514 113),Z3884⟩⟩,⟨⟨⟨Z139,(R (R Z4769 u8 8) u72 72),Z139,Z139⟩,⟨(R u88 Z1122 88),Z6813,(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z1845,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z475,(R (R Z4889 u8 8) u72 72),Z475,Z475⟩,⟨Z1347,(R Z7244 u55 55),Z1347,Z1347⟩,(R (R (R Z2079 u72 72) u103 103) u120 120),Z3323⟩,⟨⟨(R Z591 u44 44),Z5203,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1442,(R (R Z7475 u55 55) u80 80),Z1442,Z1442⟩,(R u109 Z2322 109),Z3671⟩,⟨⟨Z930,(R Z6290 u64 64),Z930,Z930⟩,⟨(R u93 Z1591 93),(R Z7726 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2551 113),(R (R Z3992 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4023 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,Z6510,Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7777 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4799 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1175 88),(R (R Z6866 u44 44) u108 108),(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u109 Z1917 109),(R Z2996 u124 124)⟩,⟨⟨Z508,Z4970,Z508,Z508⟩,⟨Z1389,Z7347,Z1389,Z1389⟩,(R Z2159 u44 44),Z3458⟩,⟨⟨Z694,Z5335,Z694,Z694⟩,⟨(R u29 Z1477 29),Z7533,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u126 (R u109 Z2365 109) 126),Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4492,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1022 88),(R (R Z6642 u44 44) u108 108),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1756,(R Z7813 u55 55),Z1756,Z1756⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z294 u72 72),(R (R Z4821 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R Z7019 u44 44) u108 108),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,Z1966,(R u60 Z3061 60)⟩,⟨⟨Z546,Z5063,Z546,Z546⟩,⟨Z1408,(R Z7400 u80 80),Z1408,Z1408⟩,Z2209,Z3530⟩,⟨⟨(R Z774 u80 80),Z5533,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1505 29),Z7599,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2485 u80 80),Z3858⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4752 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),(R Z6787 u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1817 u103 103),(R (R Z7851 u55 55) u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2779⟩,⟨⟨(R Z352 u103 103),(R (R Z4852 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1321,Z7177,Z1321,Z1321⟩,(R (R (R u39 Z2003 39) u47 47) u55 55),(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z565,Z5127,Z565,Z565⟩,⟨Z1424,(R (R (R Z7454 u44 44) u80 80) u108 108),Z1424,Z1424⟩,(R u45 Z2298 45),Z3596⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6002 u44 44) u108 108),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),Z7706,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2518 113),(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4773 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1131,Z6833,Z1131,Z1131⟩,Z1851,(R u113 Z2928 113)⟩,⟨⟨Z489,Z4912,Z489,Z489⟩,⟨Z1353,Z7251,Z1353,Z1353⟩,(R u45 Z2084 45),Z3333⟩,⟨⟨Z605,Z5215,Z605,Z605⟩,⟨Z1450,(R (R Z7488 u64 64) u80 80),Z1450,Z1450⟩,Z2329,Z3680⟩,⟨⟨Z934,(R (R (R Z6322 u44 44) u80 80) u108 108),Z934,Z934⟩,⟨(R Z1627 u24 24),Z7742,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u113 Z2555 113),(R (R Z3998 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4028 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z993,(R (R Z6542 u44 44) u108 108),Z993,Z993⟩,⟨Z1712,(R (R (R Z7781 u44 44) u64 64) u108 108),Z1712,Z1712⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z244,(R (R Z4803 u8 8) u72 72),Z244,Z244⟩,⟨(R u88 Z1180 88),(R Z6873 u64 64),(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z1930,(R u60 Z3009 60)⟩,⟨⟨Z512,Z4981,Z512,Z512⟩,⟨Z1393,Z7356,Z1393,Z1393⟩,Z2172,Z3464⟩,⟨⟨(R Z719 u80 80),Z5356,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z7550 u44 44) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2433 u103 103) u127 127),Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4735 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1029,(R Z6694 u55 55),Z1029,Z1029⟩,⟨Z1762,(R (R Z7821 u44 44) u108 108),Z1762,Z1762⟩,(R Z2731 u125 125)⟩,⟨⟨(R Z299 u72 72),(R (R Z4829 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1255 29),(R (R Z7033 u55 55) u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z1971,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z551,Z5078,Z551,Z551⟩,⟨Z1412,(R Z7412 u80 80),Z1412,Z1412⟩,Z2229,Z3540⟩,⟨⟨Z781,Z5567,Z781,Z781⟩,⟨(R u93 Z1528 93),(R (R Z7616 u44 44) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2506 113),Z3864⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4756 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1091,Z6795,Z1091,Z1091⟩,Z1822,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z4861 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1328,(R Z7196 u80 80),Z1328,Z1328⟩,(R u39 Z2035 39),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩,⟨⟨Z570,Z5150,Z570,Z570⟩,⟨(R u60 Z1428 60),(R (R Z7464 u55 55) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R (R (R u45 Z2312 45) u47 47) u61 61),Z3618⟩,⟨⟨Z900,(R (R Z6142 u44 44) u108 108),Z900,Z900⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z7713 u44 44) u108 108),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2525 49),(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,(R (R Z4778 u8 8) u72 72),Z181,Z181⟩,⟨(R u88 Z1135 88),(R (R Z6841 u44 44) u108 108),(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z1860,(R Z2942 u125 125)⟩,⟨⟨Z496,Z4926,Z496,Z496⟩,⟨Z1357,(R (R Z7275 u44 44) u108 108),Z1357,Z1357⟩,(R u109 Z2115 109),Z3351⟩,⟨⟨(R Z615 u108 108),Z5226,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1460,(R (R Z7494 u44 44) u108 108),Z1460,Z1460⟩,(R u45 Z2334 45),Z3707⟩,⟨⟨Z959,Z6350,Z959,Z959⟩,⟨(R (R Z1631 u24 24) u64 64),(R (R Z7748 u44 44) u108 108),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,Z2575,(R (R Z4003 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4075,Z35,Z35⟩,⟨Z1003,(R (R Z6602 u44 44) u108 108),Z1003,Z1003⟩,⟨Z1735,(R (R Z7797 u44 44) u108 108),Z1735,Z1735⟩,Z2670⟩,⟨⟨(R Z270 u8 8),(R (R Z4808 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 Z1184 88),(R (R Z6945 u64 64) u80 80),(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z1951,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z531,Z5003,Z531,Z531⟩,⟨Z1400,(R Z7376 u64 64),Z1400,Z1400⟩,(R Z2183 u108 108),Z3495⟩,⟨⟨Z724,Z5426,Z724,Z724⟩,⟨(R u93 Z1491 93),(R Z7566 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2457 u44 44) u47 47),Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4739 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1034 88),Z6759,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1789,(R (R (R Z7827 u44 44) u55 55) u108 108),Z1789,Z1789⟩,(R u56 Z2746 56)⟩,⟨⟨(R u39 Z318 39),(R (R Z4838 u8 8) u72 72),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u93 Z1286 93),(R Z7124 u55 55),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z1975,(R u126 Z3196 126)⟩,⟨⟨Z557,Z5095,Z557,Z557⟩,⟨Z1416,(R Z7436 u80 80),Z1416,Z1416⟩,Z2233,Z3564⟩,⟨⟨Z789,Z5608,Z789,Z789⟩,⟨(R u93 Z1532 93),Z7689,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2510 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4761 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1117 u24 24),Z6807,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1830,(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩,⟨⟨Z459,(R (R Z4870 u8 8) u72 72),Z459,Z459⟩,⟨Z1335,(R (R Z7220 u44 44) u108 108),Z1335,Z1335⟩,(R u56 Z2042 56),Z3317⟩,⟨⟨Z577,Z5196,Z577,Z577⟩,⟨(R u60 Z1432 60),(R (R (R (R Z7470 u44 44) u55 55) u80 80) u108 108),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2317 109),Z3639⟩,⟨⟨Z908,Z6242,Z908,Z908⟩,⟨(R u93 Z1580 93),Z7718,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2531 49),(R (R Z3983 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4786 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1146,Z6850,Z1146,Z1146⟩,(R Z1868 u108 108),(R u60 Z2962 60)⟩,⟨⟨Z500,Z4939,Z500,Z500⟩,⟨Z1369,(R Z7286 u64 64),Z1369,Z1369⟩,Z2133,Z3378⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5237,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1464 u124 124),Z7516,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u109 Z2357 109),Z3716⟩,⟨⟨Z971,(R Z6386 u55 55),Z971,Z971⟩,⟨(R u88 Z1643 88),(R (R Z7752 u44 44) u108 108),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u113 Z2603 113),(R (R Z4008 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4015 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z984,Z6426,Z984,Z984⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7770,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4792 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1172 u24 24) u55 55),(R (R Z6863 u44 44) u108 108),(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,(R u45 (R u39 Z1885 39) 45),(R u126 Z2990 126)⟩,⟨⟨Z505,Z4960,Z505,Z505⟩,⟨Z1382,(R (R Z7313 u44 44) u108 108),Z1382,Z1382⟩,Z2155,Z3452⟩,⟨⟨Z671,Z5293,Z671,Z671⟩,⟨(R u29 Z1473 29),(R Z7521 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2362 109),Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4332,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1016 88),(R (R Z6634 u44 44) u108 108),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1752,Z7803,Z1752,Z1752⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z291,(R (R Z4817 u8 8) u72 72),Z291,Z291⟩,⟨(R u88 Z1232 88),(R (R Z7002 u44 44) u108 108),(R u88 Z1232 88),(R u88 Z1232 88)⟩,Z1960,(R Z3051 u127 127)⟩,⟨⟨Z543,Z5059,Z543,Z543⟩,⟨Z1405,(R Z7384 u55 55),Z1405,Z1405⟩,(R Z2188 u108 108),Z3512⟩,⟨⟨(R Z771 u80 80),Z5526,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),(R Z7584 u55 55),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2475,Z3827⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4745 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1057 29),(R Z6780 u80 80),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1813 u103 103),(R (R (R Z7832 u44 44) u64 64) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2770⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4844 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1307,(R (R (R Z7154 u44 44) u55 55) u108 108),Z1307,Z1307⟩,(R (R (R u39 Z1998 39) u47 47) u55 55),(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z562,Z5108,Z562,Z562⟩,⟨Z1421,(R (R Z7443 u64 64) u80 80),Z1421,Z1421⟩,(R Z2239 u108 108),Z3575⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5974,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,(R Z7701 u55 55),Z1553,Z1553⟩,(R u113 Z2515 113),Z3885⟩⟩,⟨⟨⟨Z141,(R (R Z4770 u8 8) u72 72),Z141,Z141⟩,⟨(R u88 Z1124 88),Z6829,(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z1847,Z2893⟩,⟨⟨Z478,Z4906,Z478,Z478⟩,⟨Z1348,Z7246,Z1348,Z1348⟩,(R (R (R Z2080 u72 72) u103 103) u120 120),Z3325⟩,⟨⟨Z593,Z5208,Z593,Z593⟩,⟨Z1444,(R (R Z7478 u64 64) u80 80),Z1444,Z1444⟩,(R u109 Z2324 109),Z3672⟩,⟨⟨Z931,(R Z6294 u80 80),Z931,Z931⟩,⟨(R u93 Z1593 93),(R Z7728 u55 55),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2552 113),(R (R Z3994 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4024 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R Z6517 u55 55),Z989,Z989⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7778 u44 44) u55 55) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2626⟩,⟨⟨(R u65 Z232 65),(R (R Z4800 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1177 88),(R (R Z6867 u44 44) u108 108),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R Z1920 u103 103),Z2999⟩,⟨⟨Z509,Z4972,Z509,Z509⟩,⟨Z1390,(R Z7349 u55 55),Z1390,Z1390⟩,(R Z2162 u44 44),Z3460⟩,⟨⟨Z695,Z5340,Z695,Z695⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z7539 u44 44) u108 108),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u109 Z2409 109),Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4556,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R (R (R Z6650 u44 44) u64 64) u108 108),Z1023,Z1023⟩,⟨Z1759,(R (R Z7818 u44 44) u108 108),Z1759,Z1759⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z295 u72 72),(R (R Z4826 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R (R Z7021 u44 44) u64 64) u108 108),(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,Z1967,(R u60 Z3067 60)⟩,⟨⟨Z547,Z5064,Z547,Z547⟩,⟨Z1409,(R (R (R Z7404 u44 44) u80 80) u108 108),Z1409,Z1409⟩,(R (R Z2210 u44 44) u47 47),Z3531⟩,⟨⟨Z776,Z5536,Z776,Z776⟩,⟨(R u29 Z1506 29),Z7606,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2486 u80 80) u108 108),Z3859⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4753 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R Z6788 u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1818,(R u126 Z2780 126)⟩,⟨⟨(R u1 Z408 1),(R (R Z4853 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,(R (R Z7181 u44 44) u108 108),Z1322,Z1322⟩,Z2030,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩,⟨⟨Z566,Z5129,Z566,Z566⟩,⟨Z1425,(R (R Z7460 u64 64) u80 80),Z1425,Z1425⟩,(R u45 Z2299 45),Z3614⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6006,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z7708 u55 55),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2519 113),(R (R Z3975 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R (R Z4774 u8 8) u72 72),Z175,Z175⟩,⟨(R u88 Z1132 88),Z6834,(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z1854,(R u113 Z2933 113)⟩,⟨⟨Z491,Z4915,Z491,Z491⟩,⟨Z1354,(R (R Z7258 u44 44) u108 108),Z1354,Z1354⟩,(R u45 Z2089 45),Z3335⟩,⟨⟨(R Z612 u80 80),Z5216,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1451,Z7490,Z1451,Z1451⟩,(R u45 Z2330 45),Z3684⟩,⟨⟨Z936,(R Z6326 u80 80),Z936,Z936⟩,⟨(R (R Z1628 u24 24) u64 64),Z7743,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2556 113),(R (R Z3999 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4030 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z997,(R (R Z6574 u44 44) u108 108),Z997,Z997⟩,⟨Z1723,(R Z7786 u64 64),Z1723,Z1723⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z247,(R (R Z4804 u8 8) u72 72),Z247,Z247⟩,⟨(R u88 Z1181 88),(R Z6874 u55 55),(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z1945,(R u63 Z3018 63)⟩,⟨⟨Z518,Z4991,Z518,Z518⟩,⟨Z1394,(R (R Z7363 u44 44) u108 108),Z1394,Z1394⟩,Z2179,Z3465⟩,⟨⟨(R Z720 u80 80),Z5357,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1487 93),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2435,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4736 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,(R Z6710 u64 64),Z1031,Z1031⟩,⟨Z1763,(R (R (R Z7822 u44 44) u64 64) u108 108),Z1763,Z1763⟩,Z2734⟩,⟨⟨Z300,(R (R Z4831 u8 8) u72 72),Z300,Z300⟩,⟨(R u29 Z1260 29),(R (R Z7046 u44 44) u108 108),(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z1972,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z554,Z5081,Z554,Z554⟩,⟨Z1413,(R Z7415 u80 80),Z1413,Z1413⟩,Z2230,Z3542⟩,⟨⟨Z783,Z5587,Z783,Z783⟩,⟨(R u93 Z1529 93),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2507 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4757 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,Z6797,Z1095,Z1095⟩,Z1824,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z4862 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1329,(R Z7197 u80 80),Z1329,Z1329⟩,(R u56 (R u39 Z2036 39) 56),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩,⟨⟨Z571,Z5158,Z571,Z571⟩,⟨(R u60 Z1429 60),(R Z7465 u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2313 109),Z3619⟩,⟨⟨Z901,Z6146,Z901,Z901⟩,⟨(R u29 Z1567 29),(R (R (R Z7714 u44 44) u55 55) u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2526 49),(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R (R Z4779 u8 8) u72 72),Z182,Z182⟩,⟨(R u88 Z1137 88),Z6843,(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z1863,Z2946⟩,⟨⟨Z497,Z4927,Z497,Z497⟩,⟨Z1359,(R (R Z7276 u44 44) u108 108),Z1359,Z1359⟩,(R u109 Z2116 109),Z3352⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5228,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1461 u124 124),Z7495,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u45 Z2336 45),Z3708⟩,⟨⟨Z960,Z6366,Z960,Z960⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R Z7749 u44 44) u108 108),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,(R u49 Z2579 49),(R (R Z4005 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4099,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,Z6606,Z1004,Z1004⟩,⟨Z1736,(R (R (R Z7799 u44 44) u55 55) u108 108),Z1736,Z1736⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z281,(R (R Z4813 u8 8) u72 72),Z281,Z281⟩,⟨Z1186,(R (R Z6952 u44 44) u108 108),Z1186,Z1186⟩,Z1953,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z536,Z5014,Z536,Z536⟩,⟨Z1401,(R (R Z7377 u44 44) u108 108),Z1401,Z1401⟩,(R Z2184 u108 108),Z3496⟩,⟨⟨Z729,Z5433,Z729,Z729⟩,⟨(R u93 Z1493 93),Z7580,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3774⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4740 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1035,Z6768,Z1035,Z1035⟩,⟨Z1799,(R (R (R Z7828 u44 44) u55 55) u108 108),Z1799,Z1799⟩,(R u56 Z2750 56)⟩,⟨⟨(R u39 Z320 39),(R (R Z4839 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1287 93),(R (R Z7130 u44 44) u108 108),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z1976,(R u126 Z3197 126)⟩,⟨⟨Z558,Z5096,Z558,Z558⟩,⟨(R u60 Z1417 60),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u60 Z1417 60),(R u60 Z1417 60)⟩,Z2235,Z3566⟩,⟨⟨Z790,Z5610,Z790,Z790⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z7690 u44 44) u108 108),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u113 Z2511 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4762 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1118 u24 24),Z6809,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1831,(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64)⟩,⟨⟨Z466,(R (R Z4871 u8 8) u72 72),Z466,Z466⟩,⟨Z1342,Z7221,Z1342,Z1342⟩,(R u56 Z2044 56),Z3318⟩,⟨⟨Z579,Z5197,Z579,Z579⟩,⟨(R u60 Z1433 60),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u109 Z2318 109),Z3642⟩,⟨⟨Z920,(R (R Z6266 u44 44) u108 108),Z920,Z920⟩,⟨(R u93 Z1581 93),(R Z7719 u55 55),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2532 49),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4787 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1148,(R (R Z6856 u44 44) u108 108),Z1148,Z1148⟩,(R Z1869 u108 108),(R u126 Z2978 126)⟩,⟨⟨Z501,Z4940,Z501,Z501⟩,⟨Z1370,(R Z7296 u80 80),Z1370,Z1370⟩,Z2136,Z3427⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5247,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1465 u124 124),Z7517,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u126 (R u109 Z2358 109) 126),Z3719⟩,⟨⟨Z979,Z6406,Z979,Z979⟩,⟨(R u88 Z1647 88),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u113 Z2604 113),(R (R Z4010 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27343 ok27343)
