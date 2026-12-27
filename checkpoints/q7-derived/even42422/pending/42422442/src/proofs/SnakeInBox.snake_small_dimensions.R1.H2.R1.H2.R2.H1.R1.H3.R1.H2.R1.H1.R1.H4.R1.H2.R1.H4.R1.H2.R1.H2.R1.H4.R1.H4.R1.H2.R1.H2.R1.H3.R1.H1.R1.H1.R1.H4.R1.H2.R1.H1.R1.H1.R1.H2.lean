import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s15492 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 954875282731991116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 9076653869361651925142) (lf 7852630117) (lf 3539325)) (node (node (lf 112710479093893) (lf 1044920335097200652) (lf 112710479093893) (lf 112710479093893)) (lf 97926090784102505085681668) (lf 909417) (lf 13087014990)) (node (node (lf 118209782145159) (lf 127553751547972) (lf 118209782145159) (lf 118209782145159)) (lf 5839167571) (lf 16712130805) (lf 11678220316)) (node (node (lf 860217) (lf 936838892378947604) (lf 860217) (lf 860217)) (lf 778315) (lf 3473693) (lf 1572942))) (node (node (node (lf 4630683653) (lf 9150539933640156676168) (lf 4630683653) (lf 4630683653)) (lf 94905178124558540946620442) (lf 16040927463) (lf 13087408224)) (node (node (lf 783705509597364358) (lf 1130531059751780372) (lf 783705509597364358) (lf 783705509597364358)) (lf 57730333745223) (lf 68727597867061) (lf 10604380190)) (node (node (lf 10537312397) (lf 138004682899566) (lf 10537312397) (lf 10537312397)) (lf 134704738771093) (lf 136904835801273) (lf 109961766567966)) (node (node (lf 1062952877763674252) (lf 114361557778470) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 9224371956932425629850) (lf 3178821) (lf 13691224140))) (node (node (node (lf 10134610055) (lf 738675560167014408) (lf 10134610055) (lf 10134610055)) (lf 4094074909) (lf 1117020816129425608) (lf 13691805772)) (node (node (lf 12013707411) (lf 101165472088102) (lf 12013707411) (lf 12013707411)) (lf 972891882211819656) (lf 66528440377431) (lf 85771571281948)) (node (node (lf 12886179984) (lf 1130538762373087342) (lf 12886179984) (lf 12886179984)) (lf 119311441649815) (lf 17114783983) (lf 1409120)) (node (node (lf 16308953267) (lf 972891882009591878) (lf 16308953267) (lf 16308953267)) (lf 8523620447) (lf 3539285) (lf 1015904))) (node (node (node (lf 11476787339) (lf 1130531058946473992) (lf 11476787339) (lf 11476787339)) (lf 17114325175) (lf 130307833233580) (lf 112161730093132)) (node (node (lf 117110136348821) (lf 138005084799014) (lf 117110136348821) (lf 117110136348821)) (lf 1062970472298815690) (lf 140204310421687) (lf 954862086713409588)) (node (node (lf 319525) (lf 1044909887320522760) (lf 319525) (lf 319525)) (lf 66526963769429) (lf 3318163) (lf 100067638165556)) (node (lf 103915996881045) (lf 106994141370981130044981282) (lf 3285391) (lf 954848891231698972)))) (node (node (node (node (lf 1138823) (lf 963870387493060662) (lf 1138823) (lf 1138823)) (lf 1515577) (lf 16443580645) (lf 3506559)) (node (node (lf 7526974222789667537028) (lf 698140415144149006) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 56630151012359) (lf 7852679251) (lf 963886881576763476)) (node (node (lf 963870385950048390) (lf 138004682096708) (lf 963870385950048390) (lf 963870385950048390)) (lf 14295916691) (lf 16712130777) (lf 112160655638556)) (node (node (lf 11745468587) (lf 972867685371396132) (lf 11745468587) (lf 11745468587)) (lf 1810635) (lf 3408159) (lf 16644571256))) (node (node (node (lf 10000375941) (lf 1144031961552699470) (lf 10000375941) (lf 10000375941)) (lf 2056381) (lf 16040911047) (lf 10469531676)) (node (node (lf 114908697059469) (lf 738675561106538518) (lf 114908697059469) (lf 114908697059469)) (lf 48933166948361) (lf 112434528969722038816768052) (lf 12214992950)) (node (node (lf 10551960982613777399830) (lf 1044953871208480856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1098997070630109332) (lf 2089211) (lf 10603986974)) (node (node (lf 104465350082702) (lf 1044949475108126776) (lf 104465350082702) (lf 104465350082702)) (lf 6510321693) (lf 3211591) (lf 1015886))) (node (node (node (lf 110510650499207) (lf 1130504670667014152) (lf 110510650499207) (lf 110510650499207)) (lf 12953559213) (lf 16040960235) (lf 786467)) (node (node (lf 7748434236364146507923) (lf 108862053597222) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 5302231115) (lf 69826975260759) (lf 810734804009386014)) (node (node (lf 1351843) (lf 936838891573641224) (lf 1351843) (lf 1351843)) (lf 9076798002144061571270) (lf 17114800321) (lf 12081020980)) (node (node (lf 64324987297813) (lf 1071984268622545000) (lf 64324987297813) (lf 64324987297813)) (lf 8523604047) (lf 3359067) (lf 17046683772))) (node (node (node (lf 42333143932939) (lf 1130534357481406472) (lf 42333143932939) (lf 42333143932939)) (lf 1581245) (lf 8523735147) (lf 117660831973462)) (node (node (lf 954862087049461892) (lf 114361558589496) (lf 954862087049461892) (lf 954862087049461892)) (lf 1062970472298815628) (lf 135805189939383) (lf 109964048859208)) (node (node (lf 319497) (lf 8707754990291166740488) (lf 319497) (lf 319497)) (lf 119311441764553) (lf 3449251) (lf 117659824472116)) (node (lf 9002857885867424759956) (lf 1876163) (lf 3211639) (lf 94568604205086)))) (node (node (node (node (lf 1204363) (lf 963886880167477332) (lf 1204363) (lf 1204363)) (lf 106115288719541) (lf 16443547813) (lf 1597584)) (node (node (lf 1215988393071165446) (lf 698140415546802196) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 118210990497927) (lf 16577880275) (lf 1144030866671910996)) (node (node (lf 1286299) (lf 1130522267014070342) (lf 1286299) (lf 1286299)) (lf 64327135158341) (lf 16712114409) (lf 136349911810076)) (node (node (lf 15772016811) (lf 8707691955289546227748) (lf 15772016811) (lf 15772016811)) (lf 1827019) (lf 3211559) (lf 117661166649416))) (node (node (node (lf 4764803079) (lf 136347764326496) (lf 4764803079) (lf 4764803079)) (lf 2056383) (lf 8121032777) (lf 1597612)) (node (node (lf 114908697043081) (lf 891797948437413910) (lf 114908697043081) (lf 114908697043081)) (lf 114912455614601) (lf 136905641205973) (lf 1179726)) (node (node (lf 8191210140077751713934) (lf 1130537661385048152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 48934106587207) (lf 14020088513050675347516) (lf 12081004596)) (node (node (lf 130854635823246) (lf 114362497417284) (lf 130854635823246) (lf 130854635823246)) (lf 8389369885) (lf 3342663) (lf 136353669906516))) (node (node (node (lf 900799099506311300) (lf 1130512367248523272) (lf 900799099506311300) (lf 900799099506311300)) (lf 4228309023) (lf 16040943787) (lf 1015875)) (node (node (lf 46732801187861) (lf 118757658394662) (lf 46732801187861) (lf 46732801187861)) (lf 1053954476615417994) (lf 136905775538391) (lf 86871083286558)) (node (node (lf 99517413499013) (lf 1044909887320277000) (lf 99517413499013) (lf 99517413499013)) (lf 9076798002144061472918) (lf 2031808) (lf 13691633740)) (node (node (lf 101716973740181) (lf 9076861061328427384936) (lf 101716973740181) (lf 101716973740181)) (lf 14967038111) (lf 3408225) (lf 711654509474201628))) (node (node (node (lf 95118293049483) (lf 1130538755527983112) (lf 95118293049483) (lf 95118293049483)) (lf 581699) (lf 140203773485231) (lf 954875284275494988)) (node (node (lf 47832447049751) (lf 1130537659237564472) (lf 47832447049751) (lf 47832447049751)) (lf 12322920488879339945998) (lf 9372063017957162926262) (lf 109960827093064)) (node (node (lf 7046750217) (lf 8560262102494514708488) (lf 7046750217) (lf 7046750217)) (lf 119311374647496) (lf 3244303) (lf 139650057355316)) (node (lf 1499191) (lf 1892547) (lf 3449251) (lf 819742001921966110)))) (node (node (node (node (lf 1089541) (lf 1116991671688233012) (lf 1089541) (lf 1089541)) (lf 105565532897460) (lf 7047274535) (lf 112163273441356)) (node (node (lf 96217938927759) (lf 114359612375060) (lf 96217938927759) (lf 96217938927759)) (lf 1646665) (lf 2007157) (lf 13087244384)) (node (node (lf 1286173) (lf 127557308735592) (lf 1286173) (lf 1286173)) (lf 64327403610133) (lf 136905641238713) (lf 11678236702)) (node (node (lf 130303739076749) (lf 1044949473765949476) (lf 130303739076749) (lf 130303739076749)) (lf 2056403) (lf 3522871) (lf 139651399532616))) (node (node (node (lf 4765048839) (lf 1130481580922486792) (lf 4765048839) (lf 4765048839)) (lf 1400987) (lf 136904835899593) (lf 1573027)) (node (node (lf 1204243) (lf 1098963531296833558) (lf 1204243) (lf 1204243)) (lf 119311039013001) (lf 1117027414004498644) (lf 16644178040)) (node (node (lf 12953297041) (lf 1130538761970434152) (lf 12953297041) (lf 12953297041)) (lf 47834326425623) (lf 2089087) (lf 13691617356)) (node (node (lf 12282405043) (lf 127557308317764) (lf 12282405043) (lf 12282405043)) (lf 121510263619740) (lf 3359055) (lf 136353804124246))) (node (node (node (lf 1006739467) (lf 972862740790706184) (lf 1006739467) (lf 1006739467)) (lf 12953575599) (lf 8389501005) (lf 900827138327379996)) (node (node (lf 117108525670547) (lf 129752774836262) (lf 117108525670547) (lf 117108525670547)) (lf 12249124504285601153092) (lf 136905775440087) (lf 109962840899656)) (node (node (lf 1026919682631049378) (lf 8707691939896383438856) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 48934106603593) (lf 3227907) (lf 1425504)) (node (lf 103916265447573) (lf 193520556818524) (lf 3162467) (lf 810733701276532764))) (node (node (node (lf 95118293082253) (lf 85221546704908) (lf 95118293082253) (lf 95118293082253)) (lf 1663171) (lf 139654017663150) (lf 1117004870861127756)) (node (node (lf 118209782145171) (lf 13959913540) (lf 118209782145171) (lf 118209782145171)) (lf 114912656949392) (lf 66528440393817) (lf 116557897236564)) (node (node (lf 3825508361) (lf 9076770936559321677832) (lf 3825508361) (lf 3825508361)) (lf 136354006204616) (lf 3211543) (lf 12214829110)) (node (lf 93696104730989123407855638) (lf 1925283) (lf 3391869) (lf 1144001175227056158))))) (node (node (node (node (node (lf 1106053) (lf 112161729544268) (lf 1106053) (lf 1106053)) (lf 1107986675685277846) (lf 7315693637) (lf 3359103)) (node (node (lf 112711552835717) (lf 1071941932861472780) (lf 112711552835717) (lf 112711552835717)) (lf 97926681079912863791333380) (lf 893033) (lf 136352529055822)) (node (node (lf 819742003734659206) (lf 138004279394372) (lf 819742003734659206) (lf 819742003734659206)) (lf 102158438002440724053245970) (lf 136905775554793) (lf 98966515908636)) (node (node (lf 860169) (lf 936838892513165334) (lf 860169) (lf 860169)) (lf 104576584825608356753915930) (lf 3490077) (lf 14228652116))) (node (node (node (lf 9463472261) (lf 954873080487510088) (lf 9463472261) (lf 9463472261)) (lf 1548467) (lf 16577798375) (lf 136352529252472)) (node (node (lf 783713206178758790) (lf 1130533258775068692) (lf 783713206178758790) (lf 783713206178758790)) (lf 48933166964745) (lf 66528305913909) (lf 1409168)) (node (node (lf 14832345229) (lf 134154378502260) (lf 14832345229) (lf 14832345229)) (lf 1098999269854716114) (lf 9187586568371679461560) (lf 112160789856286)) (node (node (lf 8707709974640019669132) (lf 1044936275599491110) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510321749) (lf 3195205) (lf 139651667968076))) (node (node (node (lf 13355835527) (lf 85221278269448) (lf 13355835527) (lf 13355835527)) (lf 8389107765) (lf 136355080093896) (lf 639043)) (node (node (lf 14161191059) (lf 138001057775654) (lf 14161191059) (lf 14161191059)) (lf 1044949476249747592) (lf 69827109511255) (lf 954848892573876252)) (node (node (lf 319523) (lf 1130538762775740532) (lf 319523) (lf 319523)) (lf 135804250415255) (lf 17114783967) (lf 16644407416)) (node (node (lf 8929043885775664726162) (lf 1044949476047650886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6510338079) (lf 3424599) (lf 17046683744))) (node (node (node (lf 13624270987) (lf 1062934733338279944) (lf 13624270987) (lf 13624270987)) (lf 12819226783) (lf 130307833036972) (lf 112163273670732)) (node (node (lf 117110136283269) (lf 138005219033126) (lf 117110136283269) (lf 117110136283269)) (lf 990906280989769868) (lf 140204310323415) (lf 98965711192116)) (node (node (lf 3825524773) (lf 936857583271591944) (lf 3825524773) (lf 3825524773)) (lf 66526426865737) (lf 3326211) (lf 12886376500)) (node (lf 134702322458773) (lf 1892581) (lf 3457393) (lf 963856090486456348)))) (node (node (node (node (lf 1204359) (lf 1144014372588208182) (lf 1204359) (lf 1204359)) (lf 3825655861) (lf 15638241445) (lf 13086867491)) (node (node (lf 1171471) (lf 85221680922638) (lf 1171471) (lf 1171471)) (lf 98531217785703672605851654) (lf 7986896979) (lf 116561319559252)) (node (node (lf 963870386419851398) (lf 138005084799044) (lf 963870386419851398) (lf 963870386419851398)) (lf 16309215443) (lf 16712130745) (lf 116558702215196)) (node (node (lf 11611234443) (lf 1044925280483065892) (lf 11611234443) (lf 11611234443)) (lf 2056413) (lf 3440927) (lf 1572988))) (node (node (node (lf 11074117765) (lf 9150548947436481200212) (lf 11074117765) (lf 11074117765)) (lf 1564851) (lf 16577781959) (lf 13087506460)) (node (node (lf 9731956873) (lf 85222217793558) (lf 9731956873) (lf 9731956873)) (lf 57729259970569) (lf 136905641320661) (lf 1573008)) (node (node (lf 10551960982613777399822) (lf 1130531064315183192) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1098999269653364884) (lf 2056435) (lf 10604216350)) (node (node (lf 130854635823274) (lf 1062963873617641528) (lf 130854635823274) (lf 130854635823274)) (lf 8389369941) (lf 3227975) (lf 17046683726))) (node (node (node (lf 110510650499205) (lf 85221278515208) (lf 110510650499205) (lf 110510650499205)) (lf 12685058221) (lf 15906726091) (lf 786499)) (node (node (lf 1220629) (lf 138001997414438) (lf 1220629) (lf 1220629)) (lf 99740291179273090748661770) (lf 69826975031351) (lf 86871082909726)) (node (node (lf 1400995) (lf 8560027915313891016712) (lf 1400995) (lf 1400995)) (lf 8191327264458147414166) (lf 2081016) (lf 12215238710)) (node (node (lf 93089501971846011145191444) (lf 1071986467645800556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6375989279) (lf 3391835) (lf 774706007795548188))) (node (node (node (lf 42333143932933) (lf 1098963530357309448) (lf 42333143932933) (lf 42333143932933)) (lf 1581241) (lf 7449960527) (lf 13087801468)) (node (node (lf 1237015) (lf 138002669436984) (lf 1237015) (lf 1237015)) (lf 61028197556239) (lf 9372063017957968363734) (lf 116561118625876)) (node (node (lf 860199) (lf 9002902895471056437256) (lf 860199) (lf 860199)) (lf 136903762043093) (lf 3482023) (lf 12080382004)) (node (lf 9002839869819446395028) (lf 1876131) (lf 3252619) (lf 95668115456030)))) (node (node (node (node (lf 1597579) (lf 116559910502484) (lf 1597579) (lf 1597579)) (lf 136901614297269) (lf 1099008067021611172) (lf 107212853870620)) (node (node (lf 1216014781350232070) (lf 85222083575828) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 127008023044231) (lf 16577880243) (lf 117660831187030)) (node (node (lf 1302683) (lf 1044943975603830854) (lf 1302683) (lf 1302683)) (lf 64327135158293) (lf 16712114393) (lf 10469998620)) (node (node (lf 8633859947400709554314) (lf 114360215699492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 2056415) (lf 3309863) (lf 13422559304))) (node (node (node (lf 1543626759) (lf 698134917183275016) (lf 1543626759) (lf 1543626759)) (lf 1466539) (lf 991337) (lf 1425443)) (node (node (lf 14026940557) (lf 1044920335768289302) (lf 14026940557) (lf 14026940557)) (lf 119310502125705) (lf 136905641205941) (lf 14228258900)) (node (node (lf 10671595665) (lf 1130538760896692312) (lf 10671595665) (lf 10671595665)) (lf 65426915254343) (lf 14020088513050675216444) (lf 12215222326)) (node (node (lf 1071961176664260750) (lf 972886377069330500) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 14832804045) (lf 3293515) (lf 14228095060))) (node (node (node (lf 109960357789828) (lf 114359612276744) (lf 109960357789828) (lf 109960357789828)) (lf 8523341879) (lf 9224444023324234301610) (lf 1597564)) (node (node (lf 10182981046450943836164) (lf 138003205521446) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1679437) (lf 136905775538359) (lf 11678351504)) (node (node (lf 125906229502117) (lf 936849886690082824) (lf 125906229502117) (lf 125906229502117)) (lf 9076798001593970114710) (lf 3187075) (lf 1425486)) (node (lf 99517816152213) (lf 17114587295) (lf 3473761) (lf 9150296715071022415900))) (node (node (node (lf 112710479093899) (lf 1130481581190922252) (lf 112710479093899) (lf 112710479093899)) (lf 614467) (lf 140203773452463) (lf 963882483530252364)) (node (node (lf 10256777044238822162438) (lf 1130538758749208632) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 114912724066449) (lf 9372058511608756486326) (lf 109960827240520)) (node (node (lf 466981) (lf 8707836055084459556872) (lf 466981) (lf 466981)) (lf 136354006221012) (lf 3195157) (lf 12886392886)) (node (lf 65424767508503) (lf 1892515) (lf 3187075) (lf 105563720106014)))) (node (node (node (node (lf 4630585349) (lf 98964368785460) (lf 4630585349) (lf 4630585349)) (lf 136351858475188) (lf 7449927751) (lf 13087408206)) (node (node (lf 96217938911371) (lf 138002669142036) (lf 96217938911371) (lf 96217938911371)) (lf 48933166964805) (lf 68727597867123) (lf 139651063988320)) (node (node (lf 10478164980977407000588) (lf 138004280246376) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 64327672045637) (lf 16712016089) (lf 98966650126366)) (node (node (lf 846771849111306380) (lf 1098992669294493732) (lf 846771849111306380) (lf 846771849111306380)) (lf 1728667) (lf 3359035) (lf 117661435084876))) (node (node (node (lf 9597689991) (lf 698139315229851656) (lf 9597689991) (lf 9597689991)) (lf 2056363) (lf 1117020816129425608) (lf 1572931)) (node (node (lf 1543675923) (lf 90170355662884) (lf 1543675923) (lf 1543675923)) (lf 128107132035209) (lf 1117027414004498612) (lf 1179772)) (node (node (lf 10604478608) (lf 1130534364192292972) (lf 10604478608) (lf 10604478608)) (lf 65426781003799) (lf 14093884496544902529118) (lf 1409102)) (node (node (lf 12148170899) (lf 134154378182724) (lf 12148170899) (lf 12148170899)) (lf 1826911) (lf 3293523) (lf 14362312790))) (node (node (node (lf 5033287691) (lf 972852294557827080) (lf 5033287691) (lf 5033287691)) (lf 17114341567) (lf 130307900154029) (lf 107212987547678)) (node (node (lf 117110136283283) (lf 130852286480422) (lf 117110136283283) (lf 117110136283283)) (lf 12249052438445024641036) (lf 136905775440055) (lf 116559910666324)) (node (node (lf 1026915284114751620) (lf 891787497708224520) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 53332287348809) (lf 3260675) (lf 16644423800)) (node (lf 101716973625493) (lf 193520556818520) (lf 3195235) (lf 819740902410338332))) (node (node (node (lf 112710479126669) (lf 85221546950668) (lf 112710479126669) (lf 112710479126669)) (lf 1728707) (lf 139654017630382) (lf 1144026468625399884)) (node (node (lf 100615985488007) (lf 16846028868) (lf 100615985488007) (lf 100615985488007)) (lf 14027423888) (lf 66528306077785) (lf 139647641436284)) (node (node (lf 7046897701) (lf 9076861008551869251592) (lf 7046897701) (lf 7046897701)) (lf 778333) (lf 3277079) (lf 139650191573046)) (node (lf 135802102669463) (lf 1990851) (lf 3416479) (lf 1116979577328959518))))) (node (node (node (node (node (lf 1204357) (lf 11543740512) (lf 1204357) (lf 1204357)) (lf 1107989974287310998) (lf 7852564549) (lf 3383707)) (node (node (lf 112711552966797) (lf 1130534357749841932) (lf 112711552966797) (lf 112711552966797)) (lf 97926681115941660810297348) (lf 202317522370664) (lf 13087244366)) (node (node (lf 963857191810515078) (lf 138004547862596) (lf 963857191810515078) (lf 963857191810515078)) (lf 14430150867) (lf 136905775554745) (lf 100066027552796)) (node (node (lf 7046897673) (lf 828752495148056612) (lf 7046897673) (lf 7046897673)) (lf 1827037) (lf 3522845) (lf 14362869846))) (node (node (node (lf 10000343173) (lf 1117002666804510792) (lf 10000343173) (lf 10000343173)) (lf 1548459) (lf 15638257863) (lf 13087408252)) (node (node (lf 79724190736521) (lf 1130534358286712852) (lf 79724190736521) (lf 79724190736521)) (lf 57729259986953) (lf 68727329300565) (lf 1425552)) (node (node (lf 8117414155484147122316) (lf 138005085552756) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 990910679573217428) (lf 1024123) (lf 10603839518)) (node (node (lf 1062952877763625100) (lf 1044953867785797670) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6510321741) (lf 3293509) (lf 14362001486))) (node (node (node (lf 13355901063) (lf 137997836402696) (lf 13355901063) (lf 13355901063)) (lf 8389107741) (lf 136355080077512) (lf 1597518)) (node (node (lf 12013723795) (lf 10402431014) (lf 12013723795) (lf 12013723795)) (lf 1044953874296258696) (lf 69827109511223) (lf 85771571658780)) (node (node (lf 352291) (lf 738665108229881864) (lf 352291) (lf 352291)) (lf 118211661586583) (lf 17114718431) (lf 1409148)) (node (node (lf 1482805) (lf 8560262136579375169606) (lf 1482805) (lf 1482805)) (lf 8523604055) (lf 3211609) (lf 16644014200))) (node (node (node (lf 7453250302387237781643) (lf 1130533257969762312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 17114325167) (lf 130307430383788) (lf 13087637628)) (node (node (lf 810733704834072708) (lf 138001057873976) (lf 810733704834072708) (lf 810733704834072708)) (lf 1062963875027697804) (lf 140204310323383) (lf 954863186225037366)) (node (node (lf 7046750245) (lf 7969885227341442498568) (lf 7046750245) (lf 7046750245)) (lf 66526963769417) (lf 3350935) (lf 112162266251316)) (node (lf 6936804533563976614036) (lf 1925349) (lf 3482023) (lf 1116978477548699676)))) (node (node (node (node (lf 1335431) (lf 109962840358984) (lf 1335431) (lf 1335431)) (lf 66524279136309) (lf 16443613413) (lf 116561319460899)) (node (node (lf 43432789794827) (lf 137998239055886) (lf 43432789794827) (lf 43432789794827)) (lf 98531217821732469624815622) (lf 16577896691) (lf 1117009268907638868)) (node (node (lf 237595) (lf 138002669551686) (lf 237595) (lf 237595)) (lf 14430134419) (lf 136905775456441) (lf 117658213859356)) (node (node (lf 15772000427) (lf 936849888569131044) (lf 15772000427) (lf 15772000427)) (lf 1810587) (lf 3490079) (lf 17047224446))) (node (node (node (lf 11074183301) (lf 1117009263874277460) (lf 11074183301) (lf 11074183301)) (lf 1564843) (lf 1108016365787996358) (lf 10603749406)) (node (node (lf 14026940559) (lf 137998775926806) (lf 14026940559) (lf 14026940559)) (lf 57730333745161) (lf 136905641320629) (lf 13422952520)) (node (node (lf 86441664369572064459407374) (lf 1130533263338471512) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1098999269854716052) (lf 2056427) (lf 139648580960286)) (node (node (lf 130853629149326) (lf 8560262128882793775160) (lf 130853629149326) (lf 130853629149326)) (lf 6241820701) (lf 3260743) (lf 117661971955796))) (node (node (node (lf 79174032212100) (lf 137997836648456) (lf 79174032212100) (lf 79174032212100)) (lf 12685058205) (lf 15906726059) (lf 1597536)) (node (node (lf 29139004465171) (lf 13959913510) (lf 29139004465171) (lf 29139004465171)) (lf 15772262603) (lf 113039213253971786519593046) (lf 954849992085504030)) (node (node (lf 1466531) (lf 828737101985267720) (lf 1466531) (lf 1466531)) (lf 9076798002144061571222) (lf 2080960) (lf 1573038)) (node (node (lf 93091568025198314593337380) (lf 1108015264664830060) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8523603999) (lf 3318163) (lf 783713207050289180))) (node (node (node (lf 95117487743115) (lf 1130537656016338952) (lf 95117487743115) (lf 95117487743115)) (lf 1597507) (lf 8523735119) (lf 109964250021960)) (node (node (lf 30238650327059) (lf 1130522266074546232) (lf 30238650327059) (lf 30238650327059)) (lf 61028197523471) (lf 9372063017957968363702) (lf 12886081660)) (node (node (lf 3825524745) (lf 972891877848842248) (lf 3825524745) (lf 3825524745)) (lf 136903762043081) (lf 3514795) (lf 136351522422836)) (node (lf 9002857884217955877012) (lf 1925351) (lf 3309943) (lf 95668115832862)))) (node (node (node (node (lf 1597587) (lf 7822320306140008218676) (lf 1597587) (lf 1597587)) (lf 136902151184567) (lf 1892455) (lf 11678277776)) (node (node (lf 96216999387275) (lf 1130504671472320532) (lf 96216999387275) (lf 96216999387275)) (lf 1035937878814244998) (lf 16309182643) (lf 117660831416406)) (node (node (lf 1269907) (lf 1130531063107223622) (lf 1269907) (lf 1269907)) (lf 64327403610181) (lf 16712114361) (lf 139648446742556)) (node (node (lf 130303739125925) (lf 936857585150640164) (lf 130303739125925) (lf 130303739125925)) (lf 1826971) (lf 3326247) (lf 136352864600136))) (node (node (node (lf 4764852231) (lf 1130480481410842632) (lf 4764852231) (lf 4764852231)) (lf 1466523) (lf 860233) (lf 1597614)) (node (node (lf 14026940553) (lf 1130531059885998102) (lf 14026940553) (lf 14026940553)) (lf 128106595147913) (lf 136905641074869) (lf 14362476630)) (node (node (lf 12953313437) (lf 1130533264412213352) (lf 12953313437) (lf 12953313437)) (lf 48934106488855) (lf 14020088513050138345532) (lf 1573036)) (node (node (lf 1466419) (lf 1044943972181000260) (lf 1466419) (lf 1466419)) (lf 14832803997) (lf 3457357) (lf 139652204838996))) (node (node (node (lf 109960827576454) (lf 138002669043720) (lf 109960827576454) (lf 109960827576454)) (lf 8523341855) (lf 1941613) (lf 107213927710748)) (node (node (lf 10182981059645083369476) (lf 127553751547942) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 59928551710733) (lf 140204444672215) (lf 100067102031926)) (node (node (lf 125906229436549) (lf 7969822176946659196936) (lf 125906229436549) (lf 125906229436549)) (lf 1777753) (lf 3195139) (lf 14228504660)) (node (lf 134702322573461) (lf 1585320401457348696) (lf 3490145) (lf 711654511353249820))) (node (node (node (lf 95117487743109) (lf 698139315498287116) (lf 95117487743109) (lf 95117487743109)) (lf 680003) (lf 139654017663206) (lf 112161125564492)) (node (node (lf 100615985488019) (lf 108862053597252) (lf 100615985488019) (lf 100615985488019)) (lf 14027423944) (lf 2039929) (lf 112159850725452)) (node (node (lf 303113) (lf 8781623031379431981064) (lf 303113) (lf 303113)) (lf 1117012018962530504) (lf 3277077) (lf 12214452278)) (node (lf 65424633258007) (lf 1990891) (lf 3219847) (lf 963857187447881758)))) (node (node (node (node (lf 1409392645) (lf 116561118462036) (lf 1409392645) (lf 1409392645)) (lf 136352328261814) (lf 7986798663) (lf 116561319952468)) (node (node (lf 96217938911367) (lf 1130522263658627092) (lf 96217938911367) (lf 96217938911367)) (lf 57729259987013) (lf 68727329415253) (lf 139651063988348)) (node (node (lf 10478164998020038606868) (lf 129756331991148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 64327135043605) (lf 16712016057) (lf 100066161770526)) (node (node (lf 1062952877763674276) (lf 1107999868549251108) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 2056395) (lf 3350935) (lf 13690994764))) (node (node (node (lf 10134560903) (lf 1130484879457419272) (lf 10134560903) (lf 10134560903)) (lf 2056347) (lf 136355080093924) (lf 1597632)) (node (node (lf 5570207763) (lf 1044925283906158628) (lf 5570207763) (lf 5570207763)) (lf 128107668906121) (lf 1103514964915290292) (lf 17046831230)) (node (node (lf 12886196380) (lf 1130537662727225452) (lf 12886196380) (lf 12886196380)) (lf 103367511432038939215151126) (lf 14093884496544902398014) (lf 14228488276)) (node (node (lf 16308936883) (lf 135253889826884) (lf 16308936883) (lf 16308936883)) (lf 6510338135) (lf 3342675) (lf 139652339056726))) (node (node (node (lf 9597722763) (lf 1130522262853320712) (lf 9597722763) (lf 9597722763)) (lf 12819292335) (lf 130307497500845) (lf 11678351523)) (node (node (lf 99516339626117) (lf 138004682096678) (lf 99516339626117) (lf 99516339626117)) (lf 130306155323595) (lf 136905775308983) (lf 819754097892048948)) (node (node (lf 1026919682161262724) (lf 114358336651272) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 66526963769431) (lf 3285391) (lf 1425532)) (node (lf 134702591025317) (lf 193520556802136) (lf 3309923) (lf 918820092333621276))) (node (node (node (lf 112711552868493) (lf 114359612309516) (lf 112711552868493) (lf 112711552868493)) (lf 46734412161093) (lf 1144045712696983726) (lf 116561319460942)) (node (node (lf 118208171532423) (lf 118757658394692) (lf 118208171532423) (lf 118208171532423)) (lf 14027391120) (lf 66528305946681) (lf 86871887822876)) (node (node (lf 7046733833) (lf 936838891842076684) (lf 7046733833) (lf 7046733833)) (lf 761939) (lf 3391773) (lf 13423345736)) (node (lf 855785096552530070) (lf 8929278100447367282850) (lf 3441021) (lf 954862088592457780))))) (node (node (node (node (node (lf 1597573) (lf 100067235708982) (lf 1597573) (lf 1597573)) (lf 1107989974220161174) (lf 15906709733) (lf 3408255)) (node (node (lf 6346382602072256233604) (lf 1098963530625744908) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1630279) (lf 7986913395) (lf 139651063988302)) (node (node (lf 963870386419851410) (lf 130852286480452) (lf 963870386419851410) (lf 963870386419851410)) (lf 16309199059) (lf 16712130793) (lf 12886179868)) (node (node (lf 1400875) (lf 114360215453732) (lf 1400875) (lf 1400875)) (lf 1810643) (lf 3359007) (lf 1572960))) (node (node (node (lf 11074084997) (lf 9372062994310682837068) (lf 11074084997) (lf 11074084997)) (lf 1548443) (lf 16577847527) (lf 10940022812)) (node (node (lf 9731956877) (lf 1130537656821645332) (lf 9731956877) (lf 9731956877)) (lf 57730333745221) (lf 68727329169461) (lf 12080775220)) (node (node (lf 10551960965571011592206) (lf 138005219770486) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 9003002018649834406036) (lf 1040507) (lf 117658348077086)) (node (node (lf 131403384971407) (lf 1108015258624950310) (lf 131403384971407) (lf 131403384971407)) (lf 8389402717) (lf 3162439) (lf 786510))) (node (node (node (lf 1122313) (lf 828747552714588168) (lf 1122313) (lf 1122313)) (lf 12953559221) (lf 7449976939) (lf 14228676692)) (node (node (lf 14161436819) (lf 16844881958) (lf 14161436819) (lf 14161436819)) (lf 1044953874766045320) (lf 66528440148023) (lf 1144000076923781148)) (node (node (lf 417827) (lf 6789140484234552836104) (lf 417827) (lf 417827)) (lf 135804116066455) (lf 9408965512754617893054) (lf 17047060606)) (node (node (lf 64325255864341) (lf 1062977069367787624) (lf 64325255864341) (lf 64325255864341)) (lf 6376054815) (lf 3277145) (lf 139654620758136))) (node (node (node (lf 1155085) (lf 1071941932593037320) (lf 1155085) (lf 1155085)) (lf 17114325151) (lf 1957999) (lf 116561320198228)) (node (node (lf 954848892909928580) (lf 1130512370469748792) (lf 954848892909928580) (lf 954848892909928580)) (lf 1062970472097464460) (lf 140204310192311) (lf 100065222819894)) (node (node (lf 466983) (lf 8560181037701221892104) (lf 466983) (lf 466983)) (lf 12691900403601495457864) (lf 3416479) (lf 12080234548)) (node (lf 9002857885867424759972) (lf 1990885) (lf 3309941) (lf 1116978477817331740)))) (node (node (node (node (lf 1597575) (lf 116559910174798) (lf 1597575) (lf 1597575)) (lf 8120639541) (lf 15906676901) (lf 139651063988259)) (node (node (lf 43432789794823) (lf 138002669092878) (lf 43432789794823) (lf 43432789794823)) (lf 127008023060679) (lf 16443662515) (lf 116561319788628)) (node (node (lf 253979) (lf 972886381565771846) (lf 253979) (lf 253979)) (lf 1744981) (lf 136905775325369) (lf 10469769244)) (node (node (lf 11745452171) (lf 8560118002699601379364) (lf 11745452171) (lf 11745452171)) (lf 1827027) (lf 3162407) (lf 116561655005256))) (node (node (node (lf 1105927) (lf 116556554829908) (lf 1105927) (lf 1105927)) (lf 1564827) (lf 1908841) (lf 1409187)) (node (node (lf 9731940489) (lf 85222218039318) (lf 9731940489) (lf 9731940489)) (lf 128107132035271) (lf 134706483601589) (lf 13691387980)) (node (node (lf 10671546511) (lf 1130534362850115672) (lf 10671546511) (lf 10671546511)) (lf 1761367) (lf 14020088513050675347548) (lf 1425580)) (node (node (lf 1071961176664260750) (lf 8707908139066776682552) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 8389369933) (lf 3293511) (lf 14227865684))) (node (node (node (lf 900799099506311300) (lf 891797947497889800) (lf 900799099506311300) (lf 900799099506311300)) (lf 12684992669) (lf 16040943819) (lf 1335420)) (node (node (lf 29139004465157) (lf 16846028838) (lf 29139004465157) (lf 29139004465157)) (lf 13758980235) (lf 113038991888536552793096246) (lf 1116979578671136798)) (node (node (lf 1351717) (lf 114358336405512) (lf 1351717) (lf 1351717)) (lf 9076770979996205891734) (lf 17047683264) (lf 13423198280)) (node (node (lf 101716973740197) (lf 9003056061838852423768) (lf 101716973740197) (lf 101716973740197)) (lf 17114587351) (lf 3375457) (lf 6715326497336932417564))) (node (node (node (lf 112709673787531) (lf 1107970729612066824) (lf 112709673787531) (lf 112709673787531)) (lf 565315) (lf 69826438324303) (lf 112163272900684)) (node (node (lf 30238650327047) (lf 1130531062167699512) (lf 30238650327047) (lf 30238650327047)) (lf 12322848423038629232654) (lf 9372063017957968232630) (lf 918844284810657864)) (node (node (lf 7046897703) (lf 1044949471886901256) (lf 7046897703) (lf 7046897703)) (lf 136903762026697) (lf 3211535) (lf 12080611380)) (node (lf 9002857885867424645268) (lf 1990887) (lf 3424633) (lf 7527091324072197799966)))) (node (node (node (node (lf 7158066364012550996100) (lf 954862083492184116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 136902151184565) (lf 7047274567) (lf 13087654032)) (node (node (lf 96216999387271) (lf 137998641954836) (lf 96216999387271) (lf 96216999387271)) (lf 1035945575395639430) (lf 9224480056519836713138) (lf 1144031966183538774)) (node (node (lf 1269899) (lf 138003206504536) (lf 1269899) (lf 1269899)) (lf 48933972254741) (lf 136905641238745) (lf 11544018974)) (node (node (lf 130304812884133) (lf 972891879727890468) (lf 130304812884133) (lf 130304812884133)) (lf 1728715) (lf 3424565) (lf 13422788680))) (node (node (node (lf 4764917767) (lf 698136016694919176) (lf 4764917767) (lf 4764917767)) (lf 2056371) (lf 136904835915977) (lf 13087703092)) (node (node (lf 936828446616682632) (lf 1071941933532561430) (lf 936828446616682632) (lf 936828446616682632)) (lf 128107668971721) (lf 134705544077493) (lf 1179744)) (node (node (lf 12953313425) (lf 1130537662458789992) (lf 12953313425) (lf 12953313425)) (lf 65426781003847) (lf 114852565098911132447113276) (lf 13423181896)) (node (node (lf 3691421747) (lf 118761215164484) (lf 3691421747) (lf 3691421747)) (lf 14832738461) (lf 3490125) (lf 14362083414))) (node (node (node (lf 109960827576452) (lf 972852292208517128) (lf 109960827576452) (lf 109960827576452)) (lf 12953575607) (lf 68726792478797) (lf 107215269888028)) (node (node (lf 99516339626131) (lf 138004279394342) (lf 99516339626131) (lf 99516339626131)) (lf 59928551661581) (lf 140204444672183) (lf 139649520631934)) (node (node (lf 810742502000967812) (lf 8560117987306438590472) (lf 810742502000967812) (lf 810742502000967812)) (lf 53332287348821) (lf 3219847) (lf 14362722390)) (node (lf 103916265447589) (lf 1585320401457348696) (lf 3514795) (lf 819749700650844188))) (node (node (node (lf 112709673787525) (lf 738675560435449868) (lf 112709673787525) (lf 112709673787525)) (lf 1630403) (lf 131407344877742) (lf 112163273048140)) (node (node (lf 118208171532435) (lf 138001997414468) (lf 118208171532435) (lf 118208171532435)) (lf 114912656949392) (lf 66528440393833) (lf 9664692302)) (node (node (lf 860197) (lf 9002983960264349253640) (lf 860197) (lf 860197)) (lf 136354006221000) (lf 3326229) (lf 12214599734)) (node (lf 65424633159703) (lf 1925315) (lf 3375485) (lf 1116979577060179998)))) (node (node (node (node (lf 4630618117) (lf 7896161336625625464904) (lf 4630618117) (lf 4630618117)) (lf 516157) (lf 6912794663) (lf 117660831580246)) (node (node (lf 711647915559436422) (lf 1044920335634071572) (lf 711647915559436422) (lf 711647915559436422)) (lf 40136939708425) (lf 68727597867093) (lf 10470162460)) (node (node (lf 10478164998020038606860) (lf 138004548681836) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 102762974726248130400632852) (lf 16711884985) (lf 12886196254)) (node (node (lf 1062944631225090188) (lf 8560262117887677497380) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1663131) (lf 3547567) (lf 136353133035596))) (node (node (node (lf 13355786375) (lf 1130485978969063432) (lf 13355786375) (lf 13355786375)) (lf 9224227824150015983770) (lf 128108541542600) (lf 13423370312)) (node (node (lf 10134659219) (lf 1062939682415673380) (lf 10134659219) (lf 10134659219)) (lf 1044953874766045382) (lf 2023543) (lf 810733704497758236)) (node (node (lf 12886196368) (lf 1130537662861443182) (lf 12886196368) (lf 12886196368)) (lf 135804250415303) (lf 14093884496544365527102) (lf 14362706006)) (node (node (lf 12282388627) (lf 1044953867785797700) (lf 12282388627) (lf 12282388627)) (lf 6510338127) (lf 3391829) (lf 16643981408))) (node (node (node (lf 13624254603) (lf 1044920334828765192) (lf 13624254603) (lf 13624254603)) (lf 12819292319) (lf 130307833233612) (lf 13087654060)) (node (node (lf 117108525670533) (lf 134150821412902) (lf 117108525670533) (lf 117108525670533)) (lf 130306960662733) (lf 140204310421719) (lf 105565197041716)) (node (node (lf 10847144912192639614982) (lf 972852292208853000) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 53332287332425) (lf 3293443) (lf 17047076990)) (node (lf 134702591025301) (lf 843877) (lf 3342691) (lf 918820094212669468))) (node (node (node (lf 95118293049477) (lf 138002669076492) (lf 95118293049477) (lf 95118293049477)) (lf 97926681115943860034904130) (lf 909421) (lf 117660831105102)) (node (node (lf 118209782210711) (lf 138003205521476) (lf 118209782210711) (lf 118209782210711)) (lf 114912656949392) (lf 13872496542763149099064) (lf 11544002588)) (node (node (lf 466953) (lf 936838891976294414) (lf 466953) (lf 466953)) (lf 778323) (lf 3440925) (lf 13691781196)) (node (lf 1107989974287311026) (lf 7047258181) (lf 3506557) (lf 116561118855252))))))
set_option maxRecDepth 524288 in
private def p15492 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9e41684125822204920aec14902b905660a4815882b705240ad44538a5a114a0e1c14d0385055e0a481568263044c0984555848a163a0d2c233045a07fa0cfc19f044a0692190c021064112a62148a0a889709744ec43758b3a1652187c427061d00664c3816b00310d9e1e78a16865b17ec2df432184de0ffc51c428d84e20a32142c26f05090c3e2a084ea851b0cd4146427f808627f20ecc44b074100664cc81d9084a09dc00c8299149609fc4a442958b2a0f842ce85de84ff00fc14a42238782286210ec35f0f6107664ca81d9043a146c4cc4221880a0c74254421d80320a64221899883b307644cb421b804a014a0ecc0190536264a044c6050b36088200cc019011200fc1964089803200bc4cc8995131a0cb401e8983130e022420f84f50a42143428c8997133a266c19a8a43090e07dc0ec4089930e00bc01e8983083e050c1388003001208744cb8335051a16a42d785f50b9a168c2b9859302be07c410d81c51326088c4c081df13360d4418a8405003e09fc4be82d3024202bc044422381760c5c01080d4843b261c01d897f005e00f44c1841f02860af411180af12fa0d9c4c08321133617b4187815f03e209ac10e4367817600741ba431986320d9a196ca4b12910ca620d82ed051507ee1fa8476820700940274019949625244cc801904ee109415a829481a7137410140199332006428e898c81730094026409186520e1c19640199332292c4a4898d132a110c15e89971326024400c804d000a00944c083170d6602e435a8a35060a1024192838514a60d2205cc32f066628f40844019932e292c4a4899504e2260c01b8335130e050c20f828d0b5217d42d185550ae6013400c8025004626044be80bb062e00040698069050102464cc8a4b129226544c6844313260af44cb80af12fa007c0488987083e00e40a18271015625fc02c81fb043a04dc081810701720cbc000828d1482158a048c999149625244ca8443132602bc4be801f057a265c1388983006e0cd44c3841f051a16bc2d585cd0bd6164c2b8841f028600dc055897f06ea016404880ed02bd07ee20f814303e207ec0af899d0b2a29045214375883e00e40a1827100b228cc2b1855f0aaa16742e685f50b62164c2b7828d02be03c4048430f883e00e413885910b2a17d42ce85a30b620a341978375061e007c4c94a55812617a42d54a53884610f21c8c39707220d224c6c98702ce2632528c2330351169616b8738899f008c057804c83b316bc2d284ce83a307640e8823e949f0b0422143f387e20fcc00b4a4d8062290a2f6c4051325176e2fa85db07c116962e685ec8ac315842d24a4b82d2261a524c191047d291e00d8350861f0c3c1428992948b04840148a1c948709c420e8333051929062ce85b08643000c005832103be03a251fc39105c128f60fd899c871f11841fa84b886a309bc202831505090d3e1a7838f06a128ee182834c94730c5c1424a378052048402e4205807a014a101c2030456081251ac305065128ce0198059000117a62f585708bc300140018102820b000c082457b8bc215ea111c2bd00a907be021829483d707bc11181ea899b043c29383c104aa14f42c6812882170f8426685db0bea17a2083c10b0016041a232c1490056055a231c46507ca118a518c25d03f913c605f810489df13bc1f784f0940309645004a2f83f60d2a02ec05d011128b618384969457017404f418b8296062c00b4a29801a0ff2145c2710515289e1388039051928960dc823e8dc32894371849f0dc1289625084a30df1284e0058a12944706240d4449187fa14ac24883a08bf3108421e45678bf2159c2f7c5d107ad15a62b485ee8be70e9c297428384de0a0a2d3c5f30b4d14c62928530944311dc50fc189047d287605f80e68b870ecc171458b87460d7c1ea433d867a170c2c540578292009c20881dd02b9015602b800300a9155e00085570aa9286e22782d0852f011414b4a1987b214fc1a3c6030b9d0a5e13b834708560a5a50bc2650a8d285619083729427004404f4a11838208fa2e3c1b903fd15762ae85c706cd151e29485468bcf0c141d045618ac2179a507c2af084a282a503c3170f1d15de0978a068acb15942bb4065822e0192506c5e10b8d282e13b8294940b10a40d54587940a161a504c467035d14be292852e940f027c0088102818b03140814a058c0a173a501c0df01b2005a500c189035d27fe1d9832493fb09dc14b49fb93ea0f624fcc305065516e630285b88aeb17842ba49f78bea168a4fac9d30ba1170e2b485c293e709244ef45c586ce168c2fa85c493e3044c08b809e93df1284121853293db112423049eb8b2e17c42fe4445831206aa221c44307c611124f4c3ef07ea11d24f3c3e307ca11d24f2c56d0bfd278e03385e388aa277a2b5c56b0bc514ee30185f68793149c1e4846d0a75277612089dc93c3052c0a6823e93bf06240d0458f8a4a163a4eec52507621284299457d8bf615f24edc27904f60e82193c0cb09320c9a4ecc1b913af0624125823e8bb304341d8811c83f306dc0fc458f876214ca23dc5f30b1d11e623c83ed08f5154e2a985d907c12756182832693a717ec2fc46098c0a161a2c6c6090bae1632301c6050c051fde125819c8b070efc1e187f68adb15b42c143dd877e0f621edc2cd05c10dee1ee837b07b5) (q (ReplayFast.packedGroup 6 0x21ae08881130275211e088811302791b6e231804682b315740238407022a045c230846307ee0fe41f680170db6210c0b3884102b2211a36dc239045e06ac420886b10960e341cd802d10760cac21f831d05e61b6a3fec51d0879157602384490aba1ff442fc40708c1082610482a3053e23f23fec1df0cbf1ff442f455d83be157432f87fc90eb108423a465f808e11242108a688abb077c02382270472066c207865f022e04540a4884b10be1084507884f10ea216443d8017005a20ec21e831709ea210c01c850710b2213c2ae886e90f7283c421800710ea21644278421081e0e541cd843d02ba21ec43783490666059c3348217108d21ee286887782ce211a43ac421081e0adc21f465f853212a432f884f1096217c14d84210cc310ec28d88588cbf0a6432f829f0552244c487842105f1197e14c88f512020a8c210843b0a3623f201ac05905da00d232ec40f08bd077e0c1816b1085039608a8111071a0e6c07381df01c916960a8819a87e7045408b83f285f3146c21d4047808e0be4431839f9002247217cc047039305a446c40478cba089c11c81a1073e0e343308047039221dc17382f90b4a23e415d865e85f30e341cf82e710ea02d417c48778cba19840238227047206840e4839f071a212c16b82e7044e08e40d087389003044408980b5027507261cf838d1066009c01282e7090622040e4880110eb21f439c480188420aec4be41c990ea21dc43d8227071a08d41cd888703da0cac0e44047808e05a443c4047808e120c3fec16911a9082648782a911e9011e02388410cc21974113823903420e7c1c6839b005a102c4ca82e704121ff40ac832b02d2231444988df05ae0c7440047fd82d22302104c227046a08244c381e883930c740e487fc8cc70f0c5264661844e08e40d0839f071a0b9c23f89070b4a220a051c1170226028a32ec2270472068445f838d073e0b9c32e89f10cc202b443e4661822a045c3308663002d21f643e82d711f1197611c822f03521972420c84102c205d44214841917605a442048bd917a05dc0b588ba917b22f40b088d494d308e411784770352299e05689f0917f045408b8a67002e23640a488be94cf089c11c81a111b2299c45fc161117d299e1f4815a8cbf120c480465d822a045c32f865d002d1576199855d148505660ee815894cb10341914a6387a2137407f834c94c314b422783a094bf038c25a809094bb03dc07e801694b70c141b4832494b3063c0d74a5784f20b8252ac2c7058210944fe408181020492526c12b1373161c1eb496f85fa0b920d8c9b912de0a7c4e1405f80be0e820d6c1b1045a06b2525c1a50355208e25084a3104529061d3859a8a7f09541e6853e9417032c5054a3d875e14d2504c08b141127ae2078158839b27ac0e64a398a8207fa51ac3a306c20f5250cc3c5143101d612184a70a6501b603a806c94370f2c12a8a1a80db01b400b44c5879a13122cac459059214d416cc59505b128ce301853e945b025c0d445c18b0a170250dc46d0a7d2866261853c942f066c207815c941712640f449ef85920bc24ecc35d06f516362c6812a93a3181c4e9859a939b0eac24f8532934f127c2aa499d8a7614ca4cdc259035d132e265853c898b094c262853c8bfb02640d745958b2a17fa2b4c41102b113fe2fe856909fd26660168156932f03ac25f8200932b102c0ac45c5862e00842e282849327102c4c6c02702b5030e0618016818303040e149878842144421e4983808612a22dbc31d0b6d07ee1f781fa930300ac0ad455f805a2602228c48f0385078e016841103c6057202fc05f0abd064e22881929303102c4bfc1db02b925f62048511087507be21281ee88a70b34229497b837208020f7c2af03dd175e2eb897b02d2269a4a4c2b90bcb02d402a45d78bca175a302c41102b917ee1c2834c8beb0f8c50545f1804e014a2f6c24b13bd17ae210843e8bd3102c0ad45e5816a27322efc3170509175e02a85d713a205ac4d345dd807601322ebc2bb13990a3614683350abb15742d64329804e055a174c02700990b96172838905d10c3e2a0830e851b00dc1464035806a295419445d583220ff22e6c4b50645172e210840708791726130823e8b7f00f402645bd807a13c22ddc42913f9077e0ef83228193036c06445b7880a0a122acc51d0885024e2ac80928883108c28684408b6b146c22145b3837603222cec59d131e05ac4c245598bd215622d8c325072e0b8a2abc0590aad16be1e981308b570b3c03245a386ba1e422cfc25d03fd0c3e4f4830e8b3b06040b3898a8aeb15d40004577808215da08ec10d023904ae087812a8a6f149429b411f821a047a08dc10d02350a061378280825b043c0964129821e04a2093c10f024d057e0a1815e8a7b149c29e459b8a4a27ba299c5250a6514d629285348a7f149c29f4321854e0c822ccc59f0b3116162cf85848b2f175c2ea45958bae16da2b1c59d0ac5156e2e6855a8597173416545938bca16d22c8c5f10b2d15ce2fd8572870718141c143e18bbe0f822c7c5dd07c10e0e2e483828ae7172c1c143038b7a0c0a2adc5bb06050b2e2d982ca8003156c00045598ab200022b1c56300010e3e206838e865300d41944571854629320f7c27703dd15be2958a2c8abf09e450d40c9822a032224bc52b092d064e0a5819285a3) (ReplayFast.packedGroup 6 0x4a20f9c25503e5157612a855c9303038c4ff494587660b9c1cb832a8d371a6c23686809253240401381e486c71efc3d783630f25109e1f8842714b2005a039c18f00e616aa491c40b081207aa48ec467011606b248cc369060a27fa489c40d08c1243e0aa81ea920f28c402081ac8a8f0f3c2a3458d8a7e09541e6858c9203079446f815a91fb103c23048b3837212cc26945e78a5a29220fac30506d203ee1d9832281eb03ec07a80168327094c1e683c503ea04a2043c3b30bcd01860308192804722cc0118009010d23d624d8552809f00f40274081876e093404046758cea19dc00b40e1896a0ed407048e991be26040f24881879a095430486031101237e0f2841103d1038607088d891b7079c207883691b30dac4ea48d587a204c2100c4d7040123461d982e0878f0f4407f813082f725344a2817b12a10c961cc838b06490cf61e3833c919b00ec0d442bd857a06a2443c24b02a2221a464c3f107ee11d244cc24b02a22262462c0b9004a002c07348c182fe060c0b489a2917f09142ec483b86161344256883a917b14442a548bb8576015245cc5290a9522de14e89628db706e40fe403d807a1b6a454c067115121e612283b110f122ce011804c916321240c08860915f17e421e84230a8d16be1da85ae9157074c11f48a98ada0e5244fc1b909ae07fa44cc0230335224e01e803b0261224601281ea91070994441488b84c6275a443c07f0335199e1da866690df06e44378886817f06ec05f81e49113139c2a348878372112c12e852d09a5220e2398471102122061e28997025121f61c3839705cd05360a6883290f714fc504855c90f314d44f2839490ef14b40c6823e90df092c0a984b303cd219e01d8050901f02144074863822a06ec4eb412387620914091811c90b310e4259852290830274420408181ba02022ccc5990c01048e4f2855480bf048c042805e90a7035c06e8016909f08cc0d5484b849608cc0e9819a908f08cc11282390ba9210e119822503cd210604d8016907706f424b42218442153a41bc1e703d200b40ad436789aa0d9a419c1bb002d204612589d713c206f41fe45b5876616d4191480f876e049232fc4e50cbd17564f085d5047d028611a83fd00260282400c04d05851ff62df838c8023004408446db80760e320e7c1cf047d1b4e1e982670a8d199e07081248cc311cc1fe41a3839e068a32fc4e107f9114e0c684528c2b155406584990121177e12780850341176e23884528b97093c04289de8b6f03c41e381288b6b0e5c17045af8496038404281248b47116451e457586de038404844d389a607fa24ec49d0bb5134e26984db07f9088e29382228ac30aa450340218042177a2adc3650b45143613a855a860709d418142cb84e60b2a1e2c3cd0a190eae12983c4872b09141ca4075875601d22acc2a9148d153e01085b68a7b286c1a383dc8a430e941ec40df81be0492286c2550a79132e12283b10afa274c08e8a0b0aa90f161e284ca83e70f343048603025207cc29e44cf8496044403c844b07160492220c3bd07520f5a19ec33d02510abe02c801d055d0fce1e1852707b2088c2e784670c122804045812a873f0f5c1a3853c873709740d443958762047a1c6c2670b5d0af60538a36846b003c514422f814e28aa0e4c6a701a21a7a0acc9fb0a6900360e4815907e6003411a4159801a08d40ac822f08460af2117c38d045e0e5421085470736003411a815904d6153a1cdc00d046a14740ac438d857a00340ac8234814700ac05142bd880e1ff2110c5610441039615b85170885028e207819902b50036006880111d2059c466400d847208bc1c6839b0146039401d803f007a06a44558889116205ac0b088b3115200342af8057116e224445c832b05da22bc08bc31d101d039626780468147028c0018023008d028e286839f01d60e541cd80a3007e22f420380e5057a1484220835306ed039607281170ae9028e1cf804d015e028a286c39f081e056c0cc8047007608bc11c81a90a1a156402486a4873f02d40758395071a0e6c02a82b905760ac41a580e5064a15d40b58901113e244c1cf89288aeb0e6c1c68325072a03ac1a588d111922314449839f866a0c5c3d641c9873e0724431455d879a04aa28cc3b1048a14d2286c91902d623321f9c169030623520acc16902fe2302006c00d001e10840ac42af8aea035211ac113022204f4421826b10ed082626a8348808f011c40080a2822f058400c40a3919a011c08a838d0736045c051820902d605840b38919003223a40a480270abe015c00b88f91132248c195831d0ccd082611c822f03bf02ac0d440a393e2011c11c8115044e08bc08b81a90c2e185400b802703361b4a023c0a3008e214a0acc407046a0e6c22485cb07fa146428684968147011c0b488cc808f077c32f855d008e08e4113822f080e05640cd82091066219c42583f3055e213c0d580a305320a6c33040a3806a028c41b43f3847208bc212842307e606ac01686db056e16d236dc83b10de213c4258395071a0e6c42c8349064a0c5c199881084130824533855d1082109436d48418412299c2ae8047080e0abc36dc16910f2236c464803511150abe157843e8413011c20382990db60824212843e8db70a642da4159908e1b6c0ac887b02d205fc4208443132a085c460487b85e6))) (q (ReplayFast.packedGroup 6 0xd2449e8905125a08f42eb40b18a56078c19284b8804300bc484892f1276250400d84030ae216a44fb8351004224fc0f188a4814714a433d869d0d221164482892d062e0c5445181e3127900d601a840b0bd600bc11d823103561b6201ac0ad0166102c2f58231047606bc0178035110a21cc176880c806b028420585eb005e00d40b488dc806b00d40b4888c8143028405a88bb0143102c058803f014614b4294883501ca0bcc43a840b005e14b411d852b046205244348035107206cc0d580a0836714a421b854a81cb110c4228167036502c605880e510c902c615d899300aa08ec11480b081cb102c143839307160e64426840301ca21b41038443087a0adc211832310ba0d24438823d862a13e4199882a840f081c2838870840f21b4426840b050e00bc296852b07260e2c1cc8149097e146c191885d06920c54199881f0d1210dc1fe41b38a3a2122072c84d081600bc29581e301ca20f4192885d097213d428188710666171201fc52d08bd00be01f802f0366289c48841f7873a0e2c17180a305c106ce0d9803f005e26e20d9c02f007e06cc428829d109906ce01788f6816302c40d0403f805e06cc486803f036600ec118823b0352223c294847912420bb43a941b38532179201fc2990be100be01783c7120600bc14c84ba805f09dc296823b073a14ac11e839304620e2c2948237029209bc4df83ff05560cfc24883fd082a10a41f0802f008a010c01f8293107e081c0d9884510e221a40fb81431012201c405815f08de132414a43e1937e0aac14c85f106eb05ac422433f937e0a9c15582990822103c1ff826f046208dc2fa802f008a00fc41f884510ba2194436841908fa21a4223837510e20cfc0fe84f286eb050c24381f707c20dd40af49bf878e26fc4308299007e17c21e3c14908160f1a4dfc16911ad143e477816d11ad13ce2958529085613ca19fc52b0a52143c19f41dd8a56077219fc42b067e13aa25dc47d137d07760ee84ba88fb14b411d82310a5210a44c181a908f90f1e296852b04ee0f1a141c2d7050513ce19f84f291ef0a9415588f6944f146c45c4911944e2174488829f11fd289e513884d054623da513c29b0552214250cc52908e9278e4738039118527164678039121926fe240890893732454481829f10c126ce22c81588183074c06048838a52220a4d6c3c302b1265e1248590850b006c20182848c0b0774302498f8496275c43b8476931b107c513498b872e0e24191400b8016265a0d1c24b0466068a1eac3b107aa27d42aa45d38ba215f44e983950a32019c4f141d994ca117c29681d88ad715ac2e9498587521a7a4abc2551431227e1de835d07ad0476120811c825b095409645db8426227a2bac4b50ae908e60c885da844f08e40068455044e06821f9c25507e505661d3815892a30934429814d03d917363be835f0f05030e1e0895107ad024625a89d514be1734061809088271e641ad87bc843b0d9410e415582aa104a4aac35b06be1a2224bc1bd095e125a0bdc17b07b120ce41986ac928f23044af894712e1254651985ce929b05244a64667800a06ec06d89008613093433340c9861203222b7c1bd0add22c6458817f030623ba460c8c1137e0a7c4e2494d829606724a5c8c112be251e14e896491830a9415589b290670d7c359482f905e05fc0c08970905f25540c189ac8813102420581e6903b0e9c1d1881c8fc31ecc1ab87ba873f0f041cf47df91821f7c0b5818112991f7e460895102ce255a28ac51503d91bd6126814d03d2079c0a4885280ef01dc00b40c9837603222e4c40f1319161e1d383a9074a1f7a2b7c4af0add075e1d383a50de9073e1d383a907461f820e0c57d023d05f613084e10381014601f802700a105ee2c3812882f30f0c4dc812882eb075c0e741658a5206e42e4416382c605e40ba816502fa05ea0bcc163030a05bc0bd4175928e05c44c24163905e05d40b1817902f520be4c7898b02da252a3dcc24d02222784419823e87df0fbc1f184b88ab70f642c3812a8963156c3dc835b0f2900462cb837a8013002400844ab895612c2232c9eb08ca0b9229dc53b0a69206e20389ec8977104425d4805900a20bc40d480589422012249c49303851f46086810f0fa1203e127880e81bf0ed4127807f01bd266612e8a06902f15a44f5846513322512402c49f102d1346268830b0691124621584908a6f090c29b4803900a116440142d187660b9a031c06305a128de26a8a3693e30ecc195482f894620ba247c48f097507fe12c824913e107060e081fe91b30974222487b8c12180c43d45d98bb2155406588d89473090c2d149e593a2279403a4a3786d628ea444c2611111109630383c4878f10941fe425f84be0f1a515c39b035a28a61198a3891b3126446c4a0f824e03ac1018a310a82213a0e3c245038d01860d38060941706244ef819d00562826205815c940f18243018881046621ea4f8c1890b22181c2c4887a93c7115417249d184820eb4068811c8b2309141d8857d13a6164243dc25510f516de12885b68b230e544f18534898b0ec44e884c48aff15f408e41cb8afe16440e541c78afa274c2ec81c70aa912c625883fc8c0b00ac302417582ea255a4eac27b064500a6015802903c919862388660932f000c0734995943a24024c3c1e9005a079a1e6c3cd04aa) (q (ReplayFast.packedGroup 6 0x57c338401d8c9a02c431f83b10232007401f8385022e174c1ec411784ee09ec1de83bf078219fc08b8686823318fc1d8827704f60dbc05082bf0ba2141c1ec83bb077a0efc1a4867e803b09dc4d888f911f602c41d88119021a149413683b913b60eec1ec85cf0ba215f44e988bf072a155428c801d08021904034845705aa0e0c05e848902860c4c28683030cfa18342c782890ac5050e19b8331137a14244db40a186de028208bc36d041102c612283b104f219340a180b1072a16042be85850b26174430083d90a320e041df845505b619044688683139a19f2058c067028619341f4827907f605740b680b10cde170c25c81170cf902c6326814300ce05741d883bf07b217444e980b10a3105b61d886790d060b941df845507b227d428c415d82be19320a1c64d0c7e05740a182f302be19020aec64d07620e542be85d1014b02941ec41438c9a05740338623028618640afc245076226cc2d1845907020b620a1c27905a2186c0a1861c82bb0ec41fb83e908aa146422f854b0bfe0b7c294859707b20eec1e183bf13b6044c32d414386c2127c1df83d4802b1a0412283b1002a003c003801305e6165433a4117893e26ea072c3950a32019c058c45505ca1902052c3bf0c8902862be89d30c2a22fa048c57d13a622fc18e855480af1264065812280a309ec2be89d3117e15540658499065500fe13c8a5705c6115401dc06710f100e613b82a3136100d6224844d035d00c6283843a805f05cc4d44021886610d4412401f851e0d2200dc01f00360084017891502d6232a017c02f10a205a4465402f8576110c46581670a3a239a010c3c7005e235c0b4802110c100be0b58183108a008615880b500a1007e29681f70062006c48683c70041006e00d801f123605ac467401f803607dc205803f081600d400d81f7050e00bc296823b0a5608c41c583990292247c01d89210836111c04883fd0846249c46789c5003e21fc0d5816902ce2154475803900ae157c447892511360cac1768116803f050c20182710a520b5c00f85a10b4e154c4c68a43090e13042648917124a145c4134091800e17a400d891f00762484223841b006a100c138802f047608a41c5839903420244475855f0a3a181444d832b124a0c742a7868f0c1a06cc346409182ce233a01dc52d0842286201cc03b014a0ba201ac01b11f500c632e891e8043120c48d401f803e0a0a00dc02106aa006c1438031058a00d448188610072078c1928561114100e601c801b006a240c018886100420d5414382c5005e0e2c1cc8323126e0c542ac88210b42169c2b8893911ae05b428588ee8073006c01a890300420d541438031058a00bc1c5839909ea02441918937104613f418a84f9102a23bc49c81db00722282048c411016100d6018818306e900c60108355003600bc01380310822078c0588057006a0284048818111290286017801b0042009c01881e308220d540588057014200d2048c02f00360084013803103c610441aa80b100ae00d419085a10b4e0244280828711e6278c5214091805e006c01080270062078c20883550162060401ac4f51206228418b80b50b7e22d419a828d07be1712018c02106aa006c1c58399064600d44818937012200c445a4091862a0d541438393073203ac19a834b0f5900d601a816b11c100d601a8021005e105c27d816b118e0c541464035806205ac4564031804e02d42df40218062024401a80910062008445c850911e605bc471409180360244018c0e5006100e648188d70072107c294815e8063008400d8287005e14ac1c98529073224ac47f8933082e0574498850b02e2227401883e309d628bc27641718a52234c01c815f8a9e168423d85a7131a0cbc27781f102bd057628281dc812323bc0b388d68043024401040e58a3e22e2048c52904d61532010c0210036179445840218036008445c82b90a3e02442878860814704e417d4091804222e428f82b901210286463816f11c902460488845030a230a048c16f02e22122010c02100360a1c0178529125623fc49782c5004e00d402b8931090e13dc4f3803102ba22740e28220806b23b40b788d2806300b44bf4021897e119c00d8287085a008401a80310a2622e2018c1490a5614b41fe823500361204018800702ba07140178903126e121c11088a103b622c415c8052806b103c23f801b090224d2018c4f51171008600d84811255006e296852b0716052420580a1006200d415b801b05e600fc45c843707fa08d400980071412024401080a30a2224c2051c5290a5a11d449781490a56028c1fe4021829214ac296840b07fa004c11a838b000e2824048852908ea00c401080e5040e028e20d8271005e028c236846905161a1433e860b0b52129424e4207921224ec18a867108b21a3a072c5070a22250a010c287072614a41cc84bf06660d24010869708da19fa00dc035056e028411e8207014200bc19985710b5216b44fb8a0d02fe006c27c8559063223942af8896803702841038035056e12fc137840b016205fc2b885a913ee00bc48588f10036157c18b88a68037006c142828101ca0b4c01f426f881614b42958149086e0ff41c98287073212fc1a4861f066608f60b488d2840f028411e8507040d08f6050840b14a6081e0b488e2836723d42d040e587320e2c1918393050e) (ReplayFast.packedGroup 6 0x1724172426d889210a40be425f87460f5a11ec8bf055e0e52003c0070de908d60038950829b001c0a64231800e1ee2114c00710a5088600384aa81eb001c07a4209800e22ca103c0070cc10806003884083fb001c44141f7800e20420f8c0070ba9078e003884683bf001c43741dd800e197a0edc00709a507060038a5c8367001c501406d800e01b20c5c007031505f600383fc802f001c00b40a5874e0f04052416d874e14f2090c1210275042e12d8546820b08cc11281e480ef001c0378076813f00140824013800e05f43304007800e18f2007c2630bf9001e0858139000e04d40b640078c62001c0078013013e280430b416f84ae05ba0c2c2110b8d05ee12c844482e701e40cd417187820f620b7c21112f505862ce817302ee05844d1415f8a2e0b0a054c9cb0902271a052c5670a69028e00d819a8123026412f403184a6088a00ec53b0a7d00560538046800f029400380150cca007432a4007919205bc018800706f205bc0888529076a276c1e78376800f04e404888c902de001a048c8c90a5202440af80a2812315144644015919214a41fb83f1002a0444052825b08ee0244054817081232324294811101220ed40b8c54513b502460b883f707d2117c464803102de093c1fb83f108ee14a40888373079e0242054c24f07ee0fa41db82fb08be02a2052c17b1191024613d805f13bd005646483f707e205b400a826708ee00e60c480990351005609e80a50312232413280910c9a05b4018835508ce09dc00a8039058606140d7c0a7035106162178249034211541bd856b090900e60558a22802b0624132864d02de0fc41f4843b002a077c01c40a587ee0fc423b409187ee0fc40b680a508ee0bcc04840a98312068405481a881230fdc1f4845f0122062412480b3034102960b680a5119205bc294803106f20ddc1e789db07660bd200ac659002a19b2003c3f107d209dc0078007030905b60b68612814b003c052419d838217420c2c43d100100c608583f707e200c423a4181803608ec114819c806300c4294817b02720bec2a2815e82f705bc2a8403187e20fa413b88c902de00c421e82be82e309e41db808505c505be2a4863c82db0074312403984ee00e40d8829d054a257201cc277136200e44e1402f82ee00ba0afc111076e276a0aec9d10b820c7a0a1c07b061104661238118825b06e41308200823306e410881e8822f06e4108825703f9042e315801d0ca503962e889d300e902c613085da814b02cc0234031806218fa050c17702c22692048c657003a19aa02dc2591445014e1308a2a806300c414c800f000e014a018c29907e20fa413b8031087e016a008c0110bfd016e46082a3055a0aa44da4051879e0e82018c29907e209dc0188051129625f44b840518062028413b829907e20a6c153897d12cd00c605083f707d209dc018832f00a20a6c1ad80b102be19dc22f869908b225a2028c29907d20fc413b894b087e25c2018c27705320fc41f480e5129625c421d803100a2152433440518d2e0fdc1f8867f08ea0242018c0a507d20fc414c80e504ee252c4b8843b09ea01444bb896510ae216c05083f704f6045c169803112f20d241a783bb079e0f44075847512ea1a6c02d867d08da1a4202dc487083a1014188831b04da016c307810b08d61a1a02dc26d08da11a42c5860b0cb6163c2e78609070604b402d82ca8063039413b894b12e20a641f483f10061045e14c82f4814b0fa41f8829901ca09dc4a5897108760fdc13d815f06460e1422f8973022e0292072c0a107ee0fa413b829b01ca02c40af845f014a25a2072c3e907e20a6413b80a105360a9c4b3843b12d609ec0728323070a045e283834881cb028418a86468163255434983590d15029633984590d29028614c83e907e2257c13b895b054210fc4b0409188da25d2028c96d04ee26dc14f89c0807f0f0c128817a80730aac45b401d81220a64007800700a600740488277007200fc4ae829b12c500fe14c83f107d209dc4b6895d12c60a740284039803a0244326803f0ba20dec1548038807f15f44e980e501220a641f883e904ee00fc01c89b1054a26dc028c2f90361007632680a1003a0294048829905ed007632383b3003a01441aa85d106f50296050809105320bd405983b1014a17441bd83d906aa0efc00e867c814b15f44e988bf0aaa1464065849908aa251432340a1812219341af89e50c6a0dec2e889d30a3211542be839500ce18dc2f6863081230054326401d84f627fc02b815e802b0ec4052801d0c82005431f85d10afa274c04888bf072a155428c80cb00ce126422a894505ca0bcc30e401d802a00742e8803f8afa274c1ca82d70a3100761d880a4802b0074058863f0762046401f80a10ba2045c00a8620807f05740a1803f0d1505760a18119016218fc1d8827b02ba05b42aa85ff0ada165c45f80cb13fe1a2c08bc11707b105b60a1815d0932191c0afc3b313a9057631f814301620dbc3234143803a18fc0a182f30c21050e08c80b10c7e0ec408685250c9a045c1ec85cf0ba215f44e988bf072a15540a1851882330ec4086852504f20e141dd864d07b2173c2e8857d13a622fc1ca85550a32019c22a82e70232050e189838305aa190208cc27907760ec41c2864d07b217444e9851908aa15f41ca806705ce18fc05880a1007f)))) (q (q (ReplayFast.packedGroup 6 0x156a0e8c3cf024a0e1c09f830906a5067e184834e821312f42288a1f03f503a60888219085220ec1368108805b13540fb86d304ce14a40748439056a06341fa883b08be00b40cf40e9858e00940c580e903a208fc0ea8522857703fc03881f7049e04441a48391070e049409781c101ba0aea158c0ff00e213540fb86d304ce0f3c294824f02220bec1db880f0562020415d83450852079c1d0847705ba172a15dc4d10576070c16a42af89aa07dc36983cf049e0b7c1a6834f061610a414880f3024a0abc17d80b9031b0b1c21c82b904da06340d042af869a0c2c16c82ae86131b4c4c1838c85f300f417bc1990dd10bd63ad83610ea9018e227806285db1b9436e89fb00e90b9e36680750d910b8637586ed00ea1b7a16fc3870bf50b6e038813e85af0b5c35942d988ba116c0be42d786c21ae216ac87705710b4e1d383a30df10b2e097813e8583127c18f42bf8a02142c0f442bd803622aa155c233110d070607e81c103160192038c07105550aee01282c4857310dc21c817c856f0efc3d541e794c2079a110c305044203ea158c0fd025e07040c585aa855f0f4443e834c855b0e941d387a0855701fc0e042a98aee06a2153c353069a0db44c1844481e701c407942a58942129c3d840f380fe005a000c0f30af6000207ac38d00e603d208fc241023d0a8e22a887c85430f0c1df87f4834714ac50841098346263a02cc10900b108f6084823c80030424000429f8212158a14ec4990a5d0a6e1af87ac85330efc3d24297848626ca144c3a90fc507762c885d082cb119c0bd405380a6022c50741538492059410881dd02a6210a0c9c18911b20e6c233808b13dd048e10b800c81770954293810f0c12180c0c9808880670424250803313ba048c2ff80bb019e15b407983950aae15e2021c42b0085042632881090c960ea408685250c860efc144416f89ce05ba021c9fd052e010c1c6429584220032149c6d3060a0f4c1c6829306990426084864a82630f440e08130821304243144289851217441ec427585e6262c171410982121942139c3b501fa06cc52d4109852a0f0c29283a7021e09cc13a83830b9e042432142958c5a04d431d429386a60da44c140d7861a03dc06b85b282db0e9c0b6859a85070404101415d8946057201dc283093216d44c584550076170a146c4590a310a2e263825101e20cf2059c2471449028605080b2851309cc13a8572850f09745254285848a0562141c3b30246155406585ff115216c2140c805103220b42538830829309ac006402d805a2822017c149005d09b60a4826c83b705240ed4077829201da009c149002508d60a482348453052411442218292088207ac14901e909ee0a4842683bf05240ef42078292081a100c149040106c60a481b083bb05240ee41c1829207020d9c149036501b60a4806c82fb05240be40178292005a11dc3a706ca0efc2b3859a845b135436941158b2e0f72084c3a707b9024e4ce895680b300cc02c8092800700140018108805f04540368226803300bc00c422b84ba288a104c2611451077e10981de832b006c0ca41fd8226222a0fbc3d104f5061612b8184825b084c09641af845a06ba0f3c45b08a5078e12285d880bf044402f41df84ba08220e9c22b109d06c610981de82eb006c0ba41af8476078a0a5c9d9068e255a0a4c62f0c7209244a6814b0292066c0d7808507f20fac22f41af8492253422a814b0292066c033862710f2193a0cec265047d05ce127817282d71824301816a82db27d444f416b8aba247429f415193a62902090c34306ed02ce4c4816b133d00ae1e78a36801b09640c4800d044e06bc435800d83ce09644318189048e2784225815100ce02cc00687f702a600ac0d5846703fa048403e808502da0674363819d130a00c41f987ce833b0ea40d883c104460f6410f819c83630ea40d883d907860f743fc41b18ba2265c37d416d84b2062410081a8824306240a88259035e06240a88259001a1fdc015812102a606ac0fe80b302da1c943d587a9074e0fca0b6c6bd0d7605b4350412184b204dc09a81d28167054412c81e7048e27844318189001a1fdc0a981ab036204842f5851b0d6e02bc059806d050a0b020d8c18902a2079c12c8863048e27840d886b7015e02cc03682850585074e02e81a88363062400687f702a2096401581ab0352029c4c188670de60bf40ccc435036100360a882590312079c006819903d610340e9845b050206aa0e9c00d02a206640f5840d04b2079c4eb845f0892213a0a8c2470312066c0f385ed02a2103c12c817b089210840fb415184b2091c0c4819b02a2079c4eb81d3029a06a404a82e90fbd074e12381890336054412c81e70bda2784431817b144611241008097048e00342f681890336103c22f880f027504862fc817a801b06240f3824704b200344258227047d003612c8189001a1fdc12381e703a608fc141807d02260482142c04303510a0e12c81890579003612c8189001a117415e400d84b2079c22a800d031206ac0cc8449050307dc210816083cf08dc123801b03ce14a445e801b02c107e6078820d098e09440fc425f877a097a13dc30d01ee0d3213cc3c104ef0e8c2b3807484e315f44e985d8832f15f44e988bf064e14ca0aec3ad01a205720cac195032e08fa0edc3ed042606e41f181da84df) (q (ReplayFast.packedGroup 6 0x2f61de83bf10510046008877f002202f40168738817b04e400887390022161c38480bd026e1c8c1e1824907b217442c887a0806727742fb8609079a00cc2ae415182a21742008c16b002204cc09b81650f020efc29085d113a606520b2c0bd002200e613180388023059438f81650d4205940f08549027200420f0c1e102ca00b438b41e1817a059439683c10e560e941ec85d10e2e04e412485910df905960b2816b805a1a8a0b2c16502d61cd405e816502d615441b3847100f204f20b5c3c302d60e941ec85d113a607ea0b5c3c3017a04e40f38149074a0f0c1ec85d10afa09240b587790e261dbc128811f03c207da0f3c3a507b217442be85cf0b72092405e81b3052a119c0b587130f521dbc16482f1023e07860458067033905ae2c882970e0505960b2878d03ce173c0b580bc82cb059435e8165005a02f41e183a507b2173c17d860308c6286c0c581e104d626ac0f9877482cb08743a380bd0786087429085cf0b720e940b2877b04a208840fb41658456022c3d582c902ca0bc210ec1e70b9e02f42e889d304b221ec0c481fb827206520f3c3c30a410786135899882e7097451240b9817224a203cc24f00f2277c22f824f031201e40cc40dd899e03740b941db89fe166a05ec0bd0ea1076609c8708817b02f4016872e83af1d0c1b0873c817b1d3409c81d70e9a04dc3f687cd048a02f2008c32f03b21bf439580110e4907663fd87d308b2160c14241d78e9a1d7409c83a507860f642e889d3051a1c020e6c4a90691067e25b80e3121d065637f828d0e89062e22c874482cf1d3c1b2875a82c71d4c29e875e824b08743ca83610f1d03fe1d9827481e709ac0b140dd83c20af206ac35704bd02ce12b80b281a700b435a40c584ba076a060c24504e102f64d983bf0fd501fe1df83c30fe5018e380828d0eb90046292810d05920efc1d2801107b2173c2e883830afa274c1ca88bf0b36155403580bd01aa126c2b2830280bf20ec259817c806303f4254402d805a1a940a480310a96017c01686a5079e22242738473039a017c01686a5018a00c4031807f03ae0f642e785d10c12274c136825904d6014a031c54b01fe139c149405f80be0304062802d0d4a04ec06f8085033d017e01686a50182031402f86a10d5e074435e405f879e14a4182824910d604ec03883b500be014450980630926042a060c031018a00b4352854b04b2062406082a9052503060c48541035500c60628305005a1a941b58031042a298c069813b01be016c117819e806300b42a486a50062037412c8189049221ac09d880f010a177c0bd819b13d203040ca40dd806200b42a486a500fe075c1ec85cf04b206240bd8467024a1af2018c3d102260314182802d0d4a096401883b303ce016c06e8166806300b409a89850a921aa40c586b108da00c2062c02d0d4a05240fd807f018a0b5c01686a504b20624124854b079e0764088807101e6031401686a505ae07ec35c86e1043e0886045805a83f7031401686a505ae092435883bf026a076616983d70ba215f406c81fb0b220762062c02d0d4a09640c4854905a61af435880c504460f72062c02d0442085426e80c4844300b42a486bd026a03641e082d304420f6401885d108da15f437b88bf0d81088e2e785d110f6274c111421f85a60dec2e889d3044607dc10f82510a661b9a136c6cf0d9229043684219804e08620e0c8930381088e17386d084430b4c17686e68433009408288988407015417e804e83f71afc36282770d85076608e86e282ff13740bf412590f604920e8c3a507e5073612c8189049209ac43580c5034604ec16c85de81e7222427381a3037e081c0cc826b018a04ec14180f2818b03fc10140418082031202fca0100be0672028c52900a107261c28a3e838302e417481ea83670f3c444417f89ce152a0b3c577054d013e027817f02cd067e0c48249142e27ca0c5c2b70315067612c8189049227cc0cc803508bd02a6054847f090627220b3c167129d06660d0840f033506360d182d881a70404069418b8f921dc414b87a282d30f0439641258782088c018821f0fde26cc3f84109839a14da081c4b701f503a61bf8a348023269c1b0801080af07d402b891881bb0dac26c8220805b00b40a040d983921aca03fc3c3077e1b2a038c52903120672027c95302d22682016c54d005a03642a8402d827e1544016854d09aa01c406e836d0a360bf4184837b0b9e16e4074807f009e066435640e9879e0c241a98397070e0bf43698467071a022c12781d105c60be408181990de21bbc1df89ee81bb1354157819e80e300b42a68355055e20ca016c551027e00b428d834106da0bf402a82f6805b153426a86d3079e099c07480dd057610a41a282b101fa01c41278111005a0edc0f382cb144611da06ec54d0da603f403880f7106612a41bd82cb072217440e089d301ba0b82074c54d09aa1b4c1e78125070e0d2421480f7071201c407f85770382099c294811101d20aac4c740e98a9a135436983cf024a0e1c1a4842901fa12a407b807101fe093c2bb880f05f6099c2948111021203a415a818d144607ea084c3e707ca070c51040e9849e044407481090a450366015836b09aa0f3c1828349008a044429483b50742037c127812501b206cc0c580f3059e07640d04125849e0b6c09241f78786) (ReplayFast.packedGroup 6 0x1ad401b89b70d5e1acc13e86ac80070024008800d038a018c13180030136027417d80230bba0534012800700ba028c3514025895a009452a803502bd008e0048011038a018c001821f013a00a410c802309320ab41ec85d10e721d144e9818b0be500a600481c500c6000c17d809d0022003413180290086295401a851b058500d6502827e8053003428887de804b06240c8806108c60ae40544003838a018c1318003004a1ff402688cd046608940c4890100522312012c1c500c6098c0138025020a06a2001c009001a0714031826300060bec04081a9031200d43ef4081896612b40d481890322056c15c80188007071403182630006010c0d44003801200440e28063001a087c17d8263022612cc2568003036206e406281df035e14b42f380b3049a00f2001c4ad04c6000c0d4838d0322035c15c82c280bf06bc0d540358466089401a4043846608944c34035881220da011c2e9112100260068023026e0024058854c801300240e280630046026406d838d001a00e409b813304c6088401a88fd10be06a41198225108607b428f8a1d148a009405b82f30b9a0282004c1c500c6008c04c80db071a00e4099800d04c606a41128009046614742888987132900260e2806304c6008c04c80db071a04cc0068039026e017c00180430012048450e80bf040a0dc4040877c817f0bcc16180af035207ec13782250a2a02fa02fc239071a098c41d836701fa03dc239820702a6017c0aa40db8456008a040c94706b60a6a011c00d038a018c01180db0a9204b40a0812f010203d206dc029042606e408982630282091c2f381df0232261c50e811680e71ccc1d58746804700340e28063004614a42a4814101b604840fe807281b70204126852904c6026c04e82290262053415f81a70da501ce00680230a921cd201bc35706b61e3a011c023005304d42a64023804600340e280630282048c014837b0b9e180c06d402986ae1aca011c00d038a018c06986b500e6050410b8029040604bc0398141042e0f4413180230a02141c0e087de80470db441d807307a2098c42c834d069e0b7c14781af02fa06ac4f6887d07b6008c0f787de80530714031800d01a61ad413188d501ee03f40398141042e091c05c80290a0200da014c1a902a602e41198221005225ba05cc1a902a608cc4c3403786da216441d826311aa03f40d48233032206bc05c82b9006d054e0f081a88263020411840d784c206b201ec03d03e61e2a01ec2ad07b217444e9878b0b461ce200fc207060e035a006c551026a1544135801f038a018c098809902ce17444e98551048e152c04e809b04c6003401e814d04ce067c07141318aa20714031854b0242091c09b826b00790486119816a807b0f4c0e2806304c600f2071c233037a081c0d540db8dae0eac36a40d7861e125c103403d807a015620488ae80a320bc13780a0809f09ac3ef401f8aa204dc0b286b501a615440e2806302a6007c136809b013a036c02a826b009d007e2a88247038a018c138801f0a960ecc182826311aa044c02882cf0262038c06b89f9024212dc25782070da509c62a8813504e109b609a826c82a7154409a80d3038a018c0a9809b013a0bf413680db86d2246406b80da82a715441238135038a018c13882fd003f0c1413188d501ee03f41e8811306d2054c0fa80d70206179c257817d04f6007a138c0d304db0b5c1bd85d113a6099e35d86b90d6607cc4e640db81b6005a130c1a913d2279c21481ae844300d448940458312092c2d24043808a010a06bc305130101ce13180d701020804039813083ab227c290879e832f03c401f4167877a27641ec83a70f89058e38f85b70ee5054e48c81d503e9052e1d383a90e2503be1d383a90fa903b61d3828880c71d243a6806304be1d741d387190a92058a035c53d0ea5018e12f874d0e320f0c0a5813900d61d4429085d113a6018a035c7010eb601ac0b382f50442015c3ae406b8e020ea412f871907861d6c3a6824707ae1744035874b03720844265875c80d70ea412f871907860f5c2e889d30afa18cc12881790cc603b4077806b0eb9052e0cb81650e321d6c3a883bd0a420e940a585cf0ba21d7c30489d30b6e1d2c3ae872f00c6116414e8152832f04ec3ad872f005a034c2d7880f04420ef413080cb07ae1744196875d032e1d52130c3a70746204a12fc6a5026e1d320e1c4950385095e0b083290fbd010e02185bb0da508f62e880d4845f0e5428c8067054500f63ef8161007a0ba210ec35d043908ae09b854c8447274c2be8245072a22fc29a8067019611544a2422186ba1d5a01dc2f30075087e1de829883c70ecc0f1421d89860e7a07fc5c3059a0b9448980fe83f7012c024801683ef025452c414780ee0b920a2c145028e0222049c4a10486024a0f9c2450dfd067612182450e05065e18082c0824f09140cb406b934e08f2034c263144500de14782c480031d0435b800102721e1a000c70f0eb21e1c3e0879d0d6e04dc394826b051a17fc2b688bf0bee16e4304845910f201ac0348067021a14941d78649033a00343d3808b0ed60b241e5812705de03341c1812b006e0ce4128800083cf0444127807083c3063c00b419582721ad20b5c2670351059600886b480a7096c029415384c2092c0dc811110ee08440a985c68147092c0c480a303f9))) (q (ReplayFast.packedGroup 6 0x62412489f3044e0632031c02d00de1ad202cc72f00e204e401680630a920162038c14b0eba1524031875b148217fc08a875280831c4c3e280410f6501be35d816d0d71019601e86a680bf15f408f405d85a225bc1b7898a80a3072c08e404d8072000c09b8762807304cc01c8137001a011412183a700121e043c183dd076617442be89d3117e14cc0658499045e0caa01cc1370e0d003609b878a8013004400483c300a201bc00681d9001a1e84026806f00120f0c3a883d90ba2265c39c400d800601bc00483c3001a1dbc4d981390339003602f806f0a9200241e182970f8a00e43bc804d001a173c2dc805d0e8a064c3d4405d80120f0c02e405f8012017c1e1801100a3000c028876880bf000c026806f00120f0c02f825900ca1d943b8819704aa087429087610eda173c10a8a0680cb00241e1806500de017c09c806f001201c43d0870903fe1ce2038c3c303a20a5c3a2405f80c600241e1805e80df00241e180030efe01843b140698a7a1d9a004c011000601bc09b800880cb01943d14051802201a4028406f8e461c9c38d83bd052e1caa004c00300121d8a034c2970f75019614b87c880131dfc00483bd00c30a5c3c5405f8ea2017614b875c80b31d5c3ae816d0eb501562a0834c80a70164175808f011a0e0c14f833b09160c0a028c0110f35013e0928362809b0ab4000404b818e070a024c3d90ba215f44e98048806713140194049845e049a023c24107460344012c3c3004a0f5a022c0e501a9010e06085d0808327442be85d106c203a40ae403f86b61e1201cc35d04a203c4145837d02f1001e1e181688007001c0e28063007a000c01c8295027a09740c4811101b900e601c8007038a018c01e824b0006010c0148011055a087c1ec85d1007e01e40f3847103a500fe008803f0081010e01c854c80831eec2c8870c807f058c383878b0b22162201ec003027e00e600381c50292018a014c52904ca218c125807d0052089c038402980fa00d40228029002d007e393835b0e41001e39a8007007200f400f8041032a00fc0e28063042e06e42a48185097e28c407584cd0e8d00fe1d38043007e1cca021c0f10e6501060ca81c500c6096402085cf06f61f841ad85750f2d010610b86090b6e1de40dc854911021f2200fc039007a001c2a480e1003e1d1a01ec0030e2d00e6001813d0006001c2a4814b0e2e1d1c29e873a803f1cf439d83a30a79002e29e8780800f1cd400382ad0006002c00685cf0c121c5c2db873303720714031825d042222043a38007055a000c005800d0b9e182438b85b70e6608441de81c500a6018a006c3bd03a9002e008873e800f1a8c00581431172000c0e28063027a001c2a5826b0019005604b8014801b06e412c8247006a199c0c2854109c213944838077008e005c0cf81f0800f000c351800b028604f413581c500c609641238035000e0d5400684b1020e152c17980c903f603fc16380a7035206b41198409003d0036182854b0206003201ac18f012a0b3c03780648053025c528400780061a8c0058143027a09ac003802906ee110c01c4029801600d425b8003000e1a8c0e28063028604f4123825904d6041c02180c905e6010401e840712460b940658067005201241be83a7075203b43ed828b0fcd01261eb85cf0ba218242be811b0fae16dc386402981de00a42f74043877a0a82020c0ab009202e201ec0030286013c09e403580061a8c0058143027a0714031824704b209ac00381070a96032400f803506ee110c0208003038a018c0a1813d04b220bc05580af016a0884172403583ee0bcc0fd803d006a01060718836807b10f445783ed08c2072201ac2c7142a038c0d581e511d2064447e82e4800f071403180030d46002c0a1813d04d6152c182800d096e040c0fa8443000d00a607787cb04461fa2003c007015e1f7a006c041009a15bc006400b83ae1a8c2a580290aa209ac01e824706e600d41f1800b015609fc527882e801700a42a581c500c61a8c2a88247027209ac01a826506e606b40d485450466015446f80430016086c4174035838a018c132837301c620dc1f7843d105e1a8c01a803d85e6012a01bc09f120100a645c86a3038a018c2a58551048e09ac01481b302de082407c8101007a05ca014c55104d61a8c0148379088600dc025c44306f202d4417402980520f942a8826b0d4604e412382f300961024491885f0376002c0a3404b80521a8c179855104d604e402181bb00a20b941c7840f03d6039c025804f0aa1014617980af00ee0a4416140438d460bcc2a8826b048e010c46d82e5015e013a021c41102c100a60e280630006152c2a8824704ca1a8c09c826b005201041e788af009a042c103830b069a010c1bc404d84ca150426f805e808707140318003048e09941358029079e042c103830b069a0d4c159804e808311cc271810a807b01dc0234039905e02bc05a8050806f1f7c01ac0af00a100a62f08995046601040d4400d840e042a003c7df02c225241374003801a00a40e28063000600e40918113031212d413180690136027400381750282037c11a4007813a026c0a080df000d00a635181370e6900962bf85d080470f0405e400980221e12001c1c500c6000c01c8003001204dc008821f026600f2001c00d0006085c35540038012000c17f801106e2) (q (ReplayFast.packedGroup 6 0x160d280050001004e4d78177030626440138958800b00141cd400380060de40278021139d001600b800500ee004c00a80ad05ca206c12b4013826e119c12e818900da066451180130116011c2c6802c802f167c0df8017006a000200ac185002a04dc108825d0db6006c2a080370b7a152c28387de806f150426e854a803706e41088137002a241c0bf84f0802b04dc1088247052a09740c28037048e06e40c2821103d2123446f801b04ba07c40d78015035100de0dc84e9006e1b6a029c137007d01462368008803708dc00d81e4809b0ec4049400380060a02010c0030041012e00187d08093000c401404780061ca2022c0030e81010e00187588083000c3d7403f80061e1a01ec0030ed500ee00186488073000c3db403180061dda016c0030f8500ae001870e804b000c3e0402380061efa00fc0030f25004600187dc801f000c3ec400d80061f92005c0030d6d002600187a68003000c0004007879e0152001c003001a001c09b800e800f0024003871b000e002c1d48068801f001c3b1400d800e0192005c00700161c0a004c0110ee2001e012800d0752003c004800706aa00b41d9803b003e0c1409385d102e200441ee87aa803f002401580110046007c1ad82850e7e115402d803e803f00c40158791009a007c3be81ff0e6d00c60088412805b009400689e5001e00443da83c1001200ac142873d005a1e0a006c025001e0ea400887c90f5214f4006872a805b115402d4025801e0184008800b0e2a0f0412180090056056437f845500b61c1a007c059000e00b401286bb13ca0f041d48355001e1aca012c02d0d760f0414b86ae801f0ecc02440078056011400380250062149c1e0803d021a0ea412083d70b9e00e40208253036e030c0448467030e003c033403987820ea41eb85d10afa27444e980090f161c7c2cd80390f061e140f18788808304dc38e403d804a011402080428063011401280110e5a04dc3c64025800e00c401282550786002c015870502961c4c1eb80c30cc6090c2e78467011602ec3838187133500961e1810f07520904023802507ae033c06685cf0ba2014c02f403187860114004800b002200f41d4804707ae17443e487b513a601441d9803101821ef2003c045000e0f04025810d075209041eb85cf0ba215f408f811d13a2033c066805300c604dc033c00900561cac052845500b61c5a031c02b078204341d482410b9e17442be811f13a2047406780cd00a61c7c01c80910f0901761e4872480a7180c304852704aa15741e6853f078a0514029404b808a010c025804080b701f44f9404180160102025c02b0086001c1e0800b00960174003404b842a26642e7814b07ad010e0058706808304dc37e4007808a012c020800907660ea401580110f9201443de805701221eac3cc800704760f5c02187c680a30ea40158011088217442be89d3023e14643c6806708aa27cc3a3404180960114015804100221ed43de804701221cb2022c04500a200b41e0805b07520f5c2e785d10c06274c35586bb00d6166c03186b502ca0ecc06086b880c70044039405b805a0f040228061074e090c1eb85d113a614cc24c805b0d6a0594182805d06d603ea02ec3c100c20e9c031405b80a200b403083a707820f5c2e7860300160172028c05100b61aec351806b8056034c12481dd0881016e02880610486012c052805b00161bfa02dc455001600ac02d84590e11018e1eb85d113a6166c005871080c3002c389405b8302016c09d40458016073c01683c107ae17442be804501b20472022c00b005a0114385405b822609740c4824913e608fc04181bf0402016a022c00b039e0f041eb85d10afa09e4022405d87561c1202cc00b0d3d0106008804080a3002c0a0404b801600f2020c0410f69002e028804b02721e2c1d3813300161c7a028c04b027200443c6404b80221af435581350d421aec1d3853d0d6100ae12f802a808b1c4c4e887b2808301644e8402b8e3200ac3ae83a700d500f60088714806300443e4877114821f1a016c0110d7900ae3af8011800600f43b18011007a0504008803d0e0e00b41e9804b001201343c284d5045a1e2c4f2878300560dac02b830501fa0732016c04100230044099803d0e6a00f4008800900f6093c03f8063048605642f1874c80230444025852900a20f4c02284d5045a0044016808700560dac167839104e600c2016c045005a00f440e87ff00c601d42ff81150f01011601e8735007a012c35a83bd00c201140428063074e090c02e83d880c700f43c5405d82b2174422a89d30a66126402e40458d6a00f4022406180c21dfa022c6ed008a1baa02cc57d0479014601e813e809700f42a84041827a00f602c803d001204dc09c8063049201f40c48029034211542a480410e361dbc1e1819d02b1010602c803d0012018c03e806f044e092412d8529031208fc0da819b029e068422a81390296010438887130e0a083412184a10211010601e800902720164031813700fa062412481a108aa01bc113825b0a5208fc0148199091e012c0da819b029e0904038820b0482052c02880cb13e20104152810880e31de44d6871c80df096c037847302f5018e2a48079007a04dc038403d807a018c353407980061cc2031c54900c61a8a038c74500e20f0c38b4071874e0f640a8874280df) (ReplayFast.packedGroup 4 0x7e003c012802b0022008c00f8005007a27742fb8609002e0ec4122852500020054023803b0096002c4f2800d008200b402b8305002600241e58043000600c40db820d04a2022400c81290256061c1aa80eb0116001c4cd40058022152c021800b000a0112008c02b008a00941d8824500220054023801b08aa014400e401b8002002c00d803e803f005409e40198942076a00bc045004a00e400c800b003e005c018401f800204e4015802d0756181c4e9851908aa006e02d80428033002c29c8011004600e409c80530056011c00b8031003200f44ee859903f100660028042802f000c0214011802200b200ac0530015004e218801e8023152401f400f8272002a006c04d006500160148000800704e4001802d001a181c09b8005097e0f1402e400d808a09240c48259002e00bc0d18025000a00544e98013001e090c51c801100b6115416c853109b612840064013849216440124003800a150c2a084d70036005412c82690042111413580190ad227ac0ab80130092205c23282f30005006613580f3016a0062010c8af080e282c022401b802a006c01e820f0045006e00a8137008e009400284bf09ae00f409c802b005a071c212400584d60a1c0d2801704d2001200bc25d1459)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15492 : (runProg 6 (evenMask 217) (s15492,get4 s15492 0) p15492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h40 h56 h64 h76 h80 h83 h88 h98 h103 h112 h120 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u23 := (R u56 (R u24 (R u20 Z1208 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1214 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1219 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1220 20) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s15492 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5474 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1409,(R u49 Z2527 49),Z3879⟩,⟨⟨Z291,Z6078,Z291,Z291⟩,Z1734,(R u56 (R u24 Z2847 24) 56),(R (R Z4632 u103 103) u112 112)⟩,⟨⟨Z558,(R Z6546 u98 98),Z558,Z558⟩,(R u45 Z2084 45),(R u128 Z3079 128),(R (R (R Z4907 u12 12) u23 23) u76 76)⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R Z7207 u40 40),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,(R u45 Z2303 45),Z3455,(R (R (R (R Z5004 u12 12) u32 32) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5771,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u29 Z1483 29),(R u113 Z2602 113),(R (R Z4032 u8 8) u112 112)⟩,⟨⟨(R Z349 u103 103),Z6212,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1826,Z2959,(R (R (R Z4734 u8 8) u12 12) u76 76)⟩,⟨⟨(R u80 Z708 80),(R Z6616 u40 40),(R u80 Z708 80),(R u80 Z708 80)⟩,Z2178,Z3098,(R (R Z4927 u12 12) u76 76)⟩,⟨⟨(R Z1145 u88 88),(R (R Z7580 u40 40) u83 83),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2328 109),Z3632,(R (R (R Z5027 u12 12) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5974,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u29 Z1506 29),(R Z2678 u84 84),(R (R Z4088 u12 12) u76 76)⟩,⟨⟨(R u65 Z440 65),(R Z6406 u83 83),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1866 u98 98),Z3002,(R (R Z4760 u8 8) u103 103)⟩,⟨⟨(R (R u80 (R Z829 u76 76) 80) u112 112),Z6696,(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R u80 (R Z829 u76 76) 80) u112 112)⟩,Z2224,(R u128 Z3242 128),(R (R (R (R Z4961 u12 12) u22 22) u76 76) u112 112)⟩,⟨⟨(R u93 Z1293 93),(R Z7769 u40 40),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2385 45),Z3715,(R (R (R (R Z5049 u12 12) u76 76) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6008,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1592 93),(R (R Z2782 u120 120) u126 126),(R Z4334 u22 22)⟩,⟨⟨Z504,(R Z6440 u83 83),Z504,Z504⟩,(R Z1971 u98 98),Z3038,(R Z4831 u8 8)⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z6842 u98 98),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,Z2254,Z3326,(R (R Z4979 u12 12) u76 76)⟩,⟨Z1350,(R u49 Z2505 49),Z3823,(R Z5176 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5526 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1413,(R u113 Z2550 113),Z3885⟩,⟨⟨Z295,Z6106,Z295,Z295⟩,Z1784,(R u49 Z2901 49),Z4652⟩,⟨⟨(R Z562 u76 76),(R Z6556 u98 98),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u109 Z2116 109),(R u128 Z3084 128),(R (R Z4912 u12 12) u76 76)⟩,⟨⟨(R u93 Z1070 93),(R Z7494 u83 83),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2315 109),Z3462,(R (R (R Z5009 u12 12) u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5827 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u93 Z1488 93),(R u113 Z2613 113),(R (R Z4051 u12 12) u76 76)⟩,⟨⟨Z383,Z6238,Z383,Z383⟩,Z1833,Z2970,(R (R (R Z4739 u8 8) u12 12) u76 76)⟩,⟨⟨(R Z747 u16 16),Z6630,(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z2186 u98 98),(R u109 (R u93 Z3147 93) 109),(R (R (R Z4932 u12 12) u76 76) u112 112)⟩,⟨⟨(R (R Z1195 u83 83) u88 88),(R Z7706 u40 40),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,(R u45 Z2333 45),Z3644,(R (R (R (R Z5034 u12 12) u76 76) u103 103) u126 126)⟩⟩,⟨⟨⟨Z174,Z5988,Z174,Z174⟩,(R u93 Z1528 93),(R u113 Z2708 113),(R (R (R Z4101 u12 12) u76 76) u112 112)⟩,⟨⟨Z455,(R Z6414 u83 83),Z455,Z455⟩,(R u45 Z1873 45),Z3011,(R Z4771 u8 8)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6798 u40 40),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2236,(R u128 Z3297 128),(R (R (R Z4966 u12 12) u23 23) u76 76)⟩,⟨⟨Z1327,(R Z7804 u40 40),Z1327,Z1327⟩,(R u45 Z2396 45),Z3733,(R (R (R Z5056 u12 12) u76 76) u126 126)⟩⟩,⟨⟨⟨Z256,Z6016,Z256,Z256⟩,(R u128 (R u80 Z1648 80) 128),(R u56 Z2789 56),(R Z4532 u32 32)⟩,⟨⟨(R Z509 u76 76),(R Z6502 u40 40),(R Z509 u76 76),(R Z509 u76 76)⟩,(R Z1976 u98 98),Z3045,(R (R Z4849 u8 8) u32 32)⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z6851,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,Z2270,Z3333,(R (R Z4985 u12 12) u76 76)⟩,⟨Z1356,(R u113 Z2509 113),Z3852,(R (R Z5220 u22 22) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5566 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1440,(R u113 Z2557 113),(R (R (R Z3976 u8 8) u12 12) u76 76)⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z6170,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,Z1800,(R u113 Z2933 113),Z4672⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6576,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z2144,(R u128 Z3089 128),(R (R Z4918 u12 12) u76 76)⟩,⟨⟨(R u93 Z1083 93),Z7517,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2319 109),Z3500,(R (R Z5015 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5866 u112 112) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u93 Z1492 93),(R u56 Z2645 56),(R (R (R Z4064 u12 12) u22 22) u76 76)⟩,⟨⟨Z392,Z6258,Z392,Z392⟩,Z1851,Z2986,(R (R (R (R Z4743 u8 8) u12 12) u76 76) u103 103)⟩,⟨⟨Z776,Z6644,Z776,Z776⟩,Z2191,(R Z3180 u64 64),(R (R (R Z4953 u12 12) u22 22) u76 76)⟩,⟨⟨(R (R Z1199 u83 83) u88 88),(R (R Z7733 u40 40) u98 98),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,(R u45 Z2339 45),Z3651,(R (R Z5039 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5996,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u29 Z1565 29),(R u113 Z2720 113),(R (R (R Z4115 u12 12) u76 76) u126 126)⟩,⟨⟨Z478,(R Z6422 u83 83),Z478,Z478⟩,(R Z1920 u103 103),Z3028,(R (R Z4782 u8 8) u126 126)⟩,⟨⟨Z926,(R Z6812 u83 83),Z926,Z926⟩,Z2240,(R u128 (R (R (R Z3316 u112 112) u120 120) u126 126) 128),(R (R (R Z4970 u12 12) u23 23) u76 76)⟩,⟨⟨Z1336,Z7835,Z1336,Z1336⟩,(R u109 Z2421 109),Z3759,(R Z5068 u112 112)⟩⟩,⟨⟨⟨Z281,Z6024,Z281,Z281⟩,(R u49 (R u1 Z1675 1) 49),Z2828,Z4596⟩,⟨⟨Z531,Z6524,Z531,Z531⟩,(R Z2001 u40 40),Z3050,(R (R Z4860 u8 8) u103 103)⟩,⟨⟨(R u20 Z999 20),Z6863,(R u20 Z999 20),(R u20 Z999 20)⟩,(R (R Z2290 u76 76) u112 112),Z3385,(R (R Z4990 u12 12) u76 76)⟩,⟨Z1360,(R u113 Z2513 113),Z3861,(R Z5256 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5644 u112 112),Z35,Z35⟩,(R (R Z1460 u76 76) u84 84),(R u49 Z2579 49),(R Z4016 u8 8)⟩,⟨⟨Z334,(R Z6202 u40 40),Z334,Z334⟩,Z1818,Z2946,(R (R Z4704 u112 112) u126 126)⟩,⟨⟨Z671,(R Z6606 u40 40),Z671,Z671⟩,Z2152,Z3093,(R (R (R Z4923 u12 12) u23 23) u76 76)⟩,⟨⟨Z1140,(R Z7540 u40 40),Z1140,Z1140⟩,(R u109 Z2323 109),Z3579,(R (R Z5020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5960,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u93 Z1496 93),Z2668,(R (R (R Z4078 u12 12) u32 32) u76 76)⟩,⟨⟨Z406,Z6282,Z406,Z406⟩,Z1862,(R Z2993 u126 126),(R (R (R Z4748 u8 8) u12 12) u76 76)⟩,⟨⟨(R u80 Z817 80),Z6668,(R u80 Z817 80),(R u80 Z817 80)⟩,Z2204,Z3211,(R (R (R Z4957 u12 12) u22 22) u76 76)⟩,⟨⟨(R u93 Z1281 93),(R (R Z7742 u40 40) u98 98),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R Z2381 u112 112) u126 126),Z3680,(R (R Z5044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6002,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1581 93),(R u56 Z2748 56),Z4152⟩,⟨⟨Z492,(R Z6430 u83 83),Z492,Z492⟩,(R Z1945 u40 40),Z3033,(R (R Z4816 u8 8) u23 23)⟩,⟨⟨(R Z931 u84 84),Z6834,(R Z931 u84 84),(R Z931 u84 84)⟩,Z2244,Z3321,(R (R (R (R Z4974 u12 12) u23 23) u76 76) u112 112)⟩,⟨Z1345,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3765,(R Z5122 u112 112)⟩⟩,⟨⟨⟨Z287,(R Z6050 u83 83),Z287,Z287⟩,(R u113 (R u65 Z1704 65) 113),(R (R Z2837 u103 103) u120 120),Z4612⟩,⟨⟨Z554,(R (R Z6538 u40 40) u98 98),Z554,Z554⟩,(R (R Z2079 u103 103) u120 120),Z3055,(R (R Z4887 u8 8) u126 126)⟩,⟨⟨(R u20 Z1003 20),Z6867,(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R (R Z2294 u76 76) u112 112),Z3424,(R (R (R Z5000 u12 12) u76 76) u126 126)⟩,⟨Z1383,(R u113 Z2517 113),Z3874,(R Z5291 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5476 u22 22) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1410 u83 83),(R u49 Z2528 49),Z3880⟩,⟨⟨Z292,Z6086,Z292,Z292⟩,Z1735,(R u56 (R u24 Z2853 24) 56),(R Z4640 u103 103)⟩,⟨⟨(R Z559 u76 76),(R Z6548 u98 98),(R Z559 u76 76),(R Z559 u76 76)⟩,Z2107,Z3080,(R (R Z4908 u12 12) u76 76)⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R Z7312 u40 40),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,(R u45 Z2312 45),Z3456,(R (R (R Z5005 u12 12) u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5772 u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u93 Z1485 93),(R u113 Z2603 113),(R Z4040 u8 8)⟩,⟨⟨(R Z352 u103 103),Z6216,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1827,Z2962,(R (R (R (R Z4736 u8 8) u12 12) u22 22) u76 76)⟩,⟨⟨(R u80 Z712 80),(R Z6618 u40 40),(R u80 Z712 80),(R u80 Z712 80)⟩,(R Z2183 u98 98),Z3102,(R (R Z4928 u12 12) u76 76)⟩,⟨⟨Z1146,(R Z7582 u83 83),Z1146,Z1146⟩,(R u45 Z2330 45),Z3633,(R (R Z5028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5978 u83 83),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u29 Z1507 29),(R (R Z2679 u84 84) u120 120),(R (R (R Z4091 u12 12) u76 76) u103 103)⟩,⟨⟨(R u65 Z441 65),(R Z6408 u83 83),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1867 u98 98),Z3005,(R Z4761 u8 8)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6704,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2225,(R u128 Z3243 128),(R (R (R Z4963 u12 12) u22 22) u76 76)⟩,⟨⟨Z1304,(R Z7770 u40 40),Z1304,Z1304⟩,(R u45 Z2386 45),Z3719,(R (R (R Z5050 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6010,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1593 93),(R (R Z2784 u120 120) u126 126),(R Z4336 u22 22)⟩,⟨⟨Z505,(R Z6444 u83 83),Z505,Z505⟩,(R Z1972 u98 98),Z3042,(R (R Z4836 u8 8) u126 126)⟩,⟨⟨(R u20 Z991 20),(R Z6848 u40 40),(R u20 Z991 20),(R u20 Z991 20)⟩,Z2256,Z3327,(R (R (R Z4980 u12 12) u32 32) u76 76)⟩,⟨Z1353,(R u113 Z2506 113),Z3829,(R Z5181 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5531 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u20 Z1415 20),(R u113 Z2552 113),(R Z3942 u103 103)⟩,⟨⟨Z300,(R Z6118 u83 83),Z300,Z300⟩,Z1788,(R u49 Z2907 49),(R Z4656 u112 112)⟩,⟨⟨(R Z563 u76 76),(R Z6560 u98 98),(R Z563 u76 76),(R Z563 u76 76)⟩,(R u109 Z2121 109),(R u128 Z3085 128),(R (R Z4914 u12 12) u76 76)⟩,⟨⟨(R u93 Z1076 93),(R Z7495 u83 83),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2316 109),Z3463,(R (R (R (R Z5010 u12 12) u32 32) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5840,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u93 Z1489 93),(R u113 Z2615 113),(R (R Z4052 u12 12) u76 76)⟩,⟨⟨(R u80 Z384 80),(R Z6242 u83 83),(R u80 Z384 80),(R u80 Z384 80)⟩,Z1834,Z2975,(R (R (R (R Z4740 u8 8) u12 12) u32 32) u76 76)⟩,⟨⟨(R Z748 u16 16),Z6632,(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z2187 u98 98),(R u109 (R u93 Z3150 93) 109),(R (R (R Z4935 u12 12) u76 76) u126 126)⟩,⟨⟨(R (R Z1196 u83 83) u88 88),(R Z7707 u40 40),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,(R u45 Z2335 45),Z3645,(R (R (R Z5035 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨Z180,(R Z5990 u98 98),Z180,Z180⟩,(R u93 Z1531 93),(R u113 Z2713 113),(R (R (R Z4103 u12 12) u76 76) u112 112)⟩,⟨⟨Z459,(R Z6416 u83 83),Z459,Z459⟩,Z1894,Z3018,(R (R Z4776 u8 8) u103 103)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6800,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2237,(R u128 (R (R (R Z3311 u112 112) u120 120) u126 126) 128),(R (R (R Z4967 u12 12) u23 23) u76 76)⟩,⟨⟨Z1328,(R Z7808 u40 40),Z1328,Z1328⟩,(R u45 Z2397 45),Z3735,(R Z5058 u22 22)⟩⟩,⟨⟨⟨Z265,Z6018,Z265,Z265⟩,(R u128 (R u80 Z1651 80) 128),(R u56 Z2790 56),(R (R Z4548 u32 32) u126 126)⟩,⟨⟨Z512,(R Z6504 u40 40),Z512,Z512⟩,Z1993,Z3046,(R (R Z4852 u8 8) u32 32)⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z6853,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,Z2271,Z3335,(R (R (R Z4986 u12 12) u76 76) u112 112)⟩,⟨Z1357,(R u113 Z2510 113),Z3854,(R (R Z5227 u23 23) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5570 u23 23) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1443,(R Z2574 u98 98),(R Z3980 u8 8)⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z6182 u83 83),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,Z1811,(R u113 Z2934 113),(R Z4676 u112 112)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6578,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z2146,(R u128 Z3090 128),(R (R (R Z4919 u12 12) u76 76) u126 126)⟩,⟨⟨Z1091,(R (R Z7523 u40 40) u98 98),Z1091,Z1091⟩,(R u109 Z2320 109),Z3505,(R (R (R Z5016 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5954,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u93 Z1493 93),(R u56 (R u20 Z2646 20) 56),(R (R (R Z4065 u12 12) u23 23) u76 76)⟩,⟨⟨(R u80 Z394 80),Z6270,(R u80 Z394 80),(R u80 Z394 80)⟩,Z1853,Z2987,(R (R (R Z4744 u8 8) u12 12) u76 76)⟩,⟨⟨(R u80 Z805 80),Z6648,(R u80 Z805 80),(R u80 Z805 80)⟩,Z2197,(R Z3181 u64 64),(R (R (R Z4954 u12 12) u22 22) u76 76)⟩,⟨⟨(R Z1200 u83 83),(R Z7734 u98 98),(R Z1200 u83 83),(R Z1200 u83 83)⟩,(R u109 Z2360 109),Z3668,(R (R (R Z5040 u12 12) u76 76) u126 126)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5998 u40 40),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u29 Z1566 29),Z2731,(R (R (R Z4116 u12 12) u76 76) u126 126)⟩,⟨⟨(R Z481 u12 12),(R Z6424 u83 83),(R Z481 u12 12),(R Z481 u12 12)⟩,Z1924,Z3029,(R (R (R Z4799 u8 8) u22 22) u23 23)⟩,⟨⟨Z927,(R Z6831 u40 40),Z927,Z927⟩,Z2241,Z3318,(R (R (R (R Z4971 u12 12) u23 23) u76 76) u103 103)⟩,⟨Z1341,(R u109 Z2424 109),Z3761,Z5070⟩⟩,⟨⟨⟨Z282,Z6032,Z282,Z282⟩,(R u49 (R u1 Z1678 1) 49),Z2831,Z4600⟩,⟨⟨(R Z536 u12 12),Z6528,(R Z536 u12 12),(R Z536 u12 12)⟩,Z2069,Z3051,(R (R Z4863 u8 8) u112 112)⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z6864,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,(R (R Z2291 u76 76) u112 112),Z3413,(R (R (R Z4991 u12 12) u32 32) u76 76)⟩,⟨Z1370,(R u113 Z2514 113),Z3866,(R (R Z5260 u32 32) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5645 u112 112) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1463 u76 76) u84 84),(R u49 Z2587 49),(R (R Z4020 u8 8) u103 103)⟩,⟨⟨Z340,(R Z6204 u40 40),Z340,Z340⟩,Z1820,Z2947,(R Z4708 u112 112)⟩,⟨⟨(R Z693 u16 16),(R Z6608 u40 40),(R Z693 u16 16),(R Z693 u16 16)⟩,Z2153,(R u128 Z3095 128),(R (R Z4924 u12 12) u76 76)⟩,⟨⟨(R Z1142 u88 88),(R Z7543 u40 40),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2324 109),Z3589,(R (R Z5023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5962,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u93 Z1497 93),(R Z2675 u120 120),(R (R (R Z4079 u12 12) u32 32) u76 76)⟩,⟨⟨(R u1 Z408 1),(R Z6350 u83 83),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1863,(R Z2994 u126 126),(R (R (R (R Z4749 u8 8) u12 12) u76 76) u126 126)⟩,⟨⟨(R (R u80 (R Z825 u76 76) 80) u112 112),Z6676,(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R u80 (R Z825 u76 76) 80) u112 112)⟩,Z2205,(R Z3232 u64 64),(R (R (R (R Z4958 u12 12) u22 22) u76 76) u103 103)⟩,⟨⟨(R u93 Z1286 93),(R (R Z7745 u40 40) u98 98),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2382,Z3704,(R (R (R Z5045 u12 12) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6003,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u93 Z1583 93),Z2770,(R Z4224 u103 103)⟩,⟨⟨Z495,(R Z6434 u83 83),Z495,Z495⟩,(R Z1946 u40 40),Z3034,(R (R Z4819 u8 8) u23 23)⟩,⟨⟨(R Z932 u84 84),(R Z6839 u98 98),(R Z932 u84 84),(R Z932 u84 84)⟩,Z2247,Z3323,(R (R (R Z4976 u12 12) u23 23) u76 76)⟩,⟨Z1347,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3767,(R Z5136 u126 126)⟩⟩,⟨⟨⟨Z288,(R Z6062 u98 98),Z288,Z288⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z2838 u103 103) u120 120),Z4620⟩,⟨⟨Z555,(R (R Z6540 u40 40) u98 98),Z555,Z555⟩,(R (R (R Z2080 u103 103) u112 112) u120 120),Z3066,(R (R Z4903 u8 8) u126 126)⟩,⟨⟨(R u20 Z1004 20),Z6876,(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u45 Z2297 45),Z3427,(R (R Z5001 u12 12) u76 76)⟩,⟨Z1396,(R u113 Z2518 113),Z3875,(R Z5310 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5501 u22 22) u112 112) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1411 u83 83),(R u49 Z2530 49),Z3881⟩,⟨⟨Z293,Z6088,Z293,Z293⟩,Z1736,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R Z4644 u103 103) u126 126)⟩,⟨⟨(R Z560 u76 76),(R Z6552 u98 98),(R Z560 u76 76),(R Z560 u76 76)⟩,(R u109 Z2110 109),Z3082,(R (R Z4909 u12 12) u76 76)⟩,⟨⟨(R u20 Z1009 20),(R Z7490 u83 83),(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u109 Z2313 109),Z3458,(R (R (R Z5006 u12 12) u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5780 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u93 Z1486 93),(R u113 Z2604 113),(R (R Z4044 u8 8) u126 126)⟩,⟨⟨Z380,Z6220,Z380,Z380⟩,Z1828,Z2963,(R (R (R (R Z4737 u8 8) u12 12) u23 23) u76 76)⟩,⟨⟨Z722,(R Z6620 u40 40),Z722,Z722⟩,(R Z2184 u98 98),(R u45 (R u29 Z3115 29) 45),(R (R (R Z4929 u12 12) u76 76) u103 103)⟩,⟨⟨(R Z1147 u88 88),(R Z7612 u83 83),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u45 Z2331 45),Z3639,(R (R (R Z5030 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5980 u83 83),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u29 Z1510 29),(R (R Z2680 u84 84) u120 120),(R (R (R Z4092 u12 12) u76 76) u103 103)⟩,⟨⟨(R u65 Z446 65),(R (R Z6410 u83 83) u98 98),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1868 u98 98),Z3006,(R (R Z4766 u8 8) u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6793 u83 83),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2230,(R u128 Z3245 128),(R (R (R (R Z4964 u12 12) u22 22) u76 76) u126 126)⟩,⟨⟨Z1307,Z7776,Z1307,Z1307⟩,(R u45 Z2394 45),Z3726,(R (R (R Z5054 u12 12) u76 76) u126 126)⟩⟩,⟨⟨⟨Z244,Z6012,Z244,Z244⟩,(R u93 Z1594 93),(R (R Z2786 u120 120) u126 126),(R (R Z4364 u22 22) u126 126)⟩,⟨⟨(R Z506 u76 76),(R Z6496 u98 98),(R Z506 u76 76),(R Z506 u76 76)⟩,(R Z1973 u98 98),Z3043,(R Z4842 u8 8)⟩,⟨⟨(R u20 Z993 20),Z6849,(R u20 Z993 20),(R u20 Z993 20)⟩,Z2259,Z3328,(R (R Z4982 u12 12) u76 76)⟩,⟨Z1354,(R u113 Z2507 113),Z3830,(R Z5184 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5543 u23 23) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1417,(R u113 Z2553 113),Z3946⟩,⟨⟨Z315,(R Z6120 u83 83),Z315,Z315⟩,Z1789,(R u113 Z2921 113),Z4664⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6572 u40 40),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u109 Z2122 109),Z3087,(R (R Z4915 u12 12) u76 76)⟩,⟨⟨(R u93 Z1077 93),(R Z7514 u40 40),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2317 109),Z3465,(R (R (R Z5011 u12 12) u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5844 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1490 93),(R Z2626 u83 83),(R (R Z4055 u12 12) u76 76)⟩,⟨⟨(R u80 Z388 80),(R Z6244 u83 83),(R u80 Z388 80),(R u80 Z388 80)⟩,Z1838,Z2976,(R (R (R Z4741 u8 8) u12 12) u76 76)⟩,⟨⟨Z750,Z6636,Z750,Z750⟩,(R Z2188 u98 98),(R u109 (R u93 Z3151 93) 109),(R (R Z4936 u12 12) u76 76)⟩,⟨⟨(R (R Z1197 u83 83) u88 88),Z7712,(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,(R u45 Z2336 45),Z3647,(R (R Z5036 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5992 u98 98),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u93 Z1532 93),(R u113 Z2714 113),(R (R (R Z4104 u12 12) u76 76) u112 112)⟩,⟨⟨Z465,(R (R Z6418 u40 40) u83 83),Z465,Z465⟩,(R u109 Z1905 109),Z3020,(R Z4777 u8 8)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6807 u83 83),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2238,(R u128 (R (R (R Z3314 u112 112) u120 120) u126 126) 128),(R (R (R (R Z4968 u12 12) u23 23) u32 32) u76 76)⟩,⟨⟨Z1329,(R Z7810 u40 40),Z1329,Z1329⟩,(R u45 Z2398 45),Z3756,(R Z5059 u23 23)⟩⟩,⟨⟨⟨Z276,Z6020,Z276,Z276⟩,Z1659,(R u56 Z2795 56),(R Z4584 u126 126)⟩,⟨⟨Z524,Z6508,Z524,Z524⟩,Z1996,Z3047,(R (R (R Z4857 u8 8) u32 32) u126 126)⟩,⟨⟨(R u20 Z997 20),(R Z6856 u40 40),(R u20 Z997 20),(R u20 Z997 20)⟩,Z2276,Z3337,(R (R Z4988 u12 12) u76 76)⟩,⟨Z1358,(R u113 Z2511 113),Z3856,(R (R Z5233 u23 23) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5610,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1446,Z2575,(R (R Z3994 u8 8) u23 23)⟩,⟨⟨Z329,Z6192,Z329,Z329⟩,(R Z1814 u103 103),(R u113 Z2939 113),(R Z4688 u126 126)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6580,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z2150,(R u128 Z3091 128),(R (R Z4920 u12 12) u76 76)⟩,⟨⟨Z1128,(R Z7531 u40 40),Z1128,Z1128⟩,(R u109 Z2321 109),Z3506,(R (R Z5018 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5956,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u93 Z1494 93),(R u56 (R u20 Z2647 20) 56),(R (R (R Z4068 u12 12) u23 23) u76 76)⟩,⟨⟨(R u80 Z397 80),Z6272,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1854,Z2988,(R (R (R Z4745 u8 8) u12 12) u76 76)⟩,⟨⟨(R u80 Z806 80),Z6656,(R u80 Z806 80),(R u80 Z806 80)⟩,Z2198,(R Z3182 u64 64),(R (R (R (R Z4955 u12 12) u22 22) u32 32) u76 76)⟩,⟨⟨Z1254,(R Z7735 u98 98),Z1254,Z1254⟩,(R u109 Z2362 109),Z3675,(R (R Z5041 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z6000 u40 40),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u29 Z1569 29),Z2734,(R Z4132 u22 22)⟩,⟨⟨(R Z483 u12 12),(R Z6426 u83 83),(R Z483 u12 12),(R Z483 u12 12)⟩,Z1934,Z3031,(R (R Z4801 u8 8) u22 22)⟩,⟨⟨Z929,Z6832,Z929,Z929⟩,Z2242,Z3319,(R (R (R Z4972 u12 12) u23 23) u76 76)⟩,⟨Z1343,(R (R Z2456 u40 40) u64 64),Z3762,(R Z5071 u126 126)⟩⟩,⟨⟨⟨Z285,Z6034,Z285,Z285⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z2834 u103 103) u120 120),(R Z4602 u112 112)⟩,⟨⟨Z550,(R Z6534 u98 98),Z550,Z550⟩,(R (R (R Z2077 u103 103) u112 112) u120 120),Z3052,(R (R Z4874 u8 8) u126 126)⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z6865,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,(R Z2292 u76 76),Z3417,(R (R (R Z4994 u12 12) u76 76) u103 103)⟩,⟨Z1376,(R u113 Z2515 113),Z3868,(R Z5286 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5736 u32 32) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1464 u76 76) u84 84),(R u49 Z2589 49),(R Z4024 u8 8)⟩,⟨⟨Z343,Z6208,Z343,Z343⟩,Z1821,Z2952,(R Z4732 u126 126)⟩,⟨⟨(R Z694 u16 16),(R Z6610 u40 40),(R Z694 u16 16),(R Z694 u16 16)⟩,Z2156,(R u128 Z3096 128),(R (R Z4925 u12 12) u76 76)⟩,⟨⟨(R Z1143 u88 88),(R Z7544 u40 40),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2325 109),Z3613,(R (R (R Z5024 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5964,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u93 Z1498 93),(R (R Z2676 u84 84) u120 120),(R (R (R Z4080 u12 12) u32 32) u76 76)⟩,⟨⟨(R u1 Z415 1),Z6378,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1864,(R Z2997 u126 126),(R (R (R Z4750 u8 8) u12 12) u76 76)⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z6680,(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,Z2212,(R Z3234 u64 64),(R (R (R Z4959 u12 12) u22 22) u76 76)⟩,⟨⟨(R u93 Z1287 93),(R (R Z7746 u40 40) u98 98),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2383 45),Z3706,(R (R Z5046 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6004,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1590 93),Z2779,(R (R Z4314 u22 22) u23 23)⟩,⟨⟨Z502,(R Z6436 u83 83),Z502,Z502⟩,Z1953,Z3035,(R Z4826 u8 8)⟩,⟨⟨(R Z933 u84 84),(R (R Z6840 u40 40) u98 98),(R Z933 u84 84),(R Z933 u84 84)⟩,Z2248,Z3324,(R (R (R (R Z4977 u12 12) u23 23) u76 76) u126 126)⟩,⟨Z1348,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3773,(R Z5160 u112 112)⟩⟩,⟨⟨⟨Z289,(R Z6070 u40 40),Z289,Z289⟩,Z1723,(R Z2839 u103 103),(R Z4624 u103 103)⟩,⟨⟨Z556,(R Z6542 u98 98),Z556,Z556⟩,(R (R (R Z2081 u103 103) u112 112) u120 120),Z3068,(R (R Z4904 u12 12) u76 76)⟩,⟨⟨(R u20 Z1005 20),(R Z6951 u40 40),(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u45 Z2298 45),Z3452,(R (R (R Z5002 u12 12) u32 32) u76 76)⟩,⟨(R Z1407 u83 83),(R u113 Z2521 113),Z3876,(R Z5436 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5524 u23 23) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1412 u83 83),(R u113 Z2549 113),Z3882⟩,⟨⟨Z294,Z6090,Z294,Z294⟩,Z1765,(R u49 Z2895 49),(R Z4648 u103 103)⟩,⟨⟨(R Z561 u76 76),(R Z6554 u98 98),(R Z561 u76 76),(R Z561 u76 76)⟩,(R u109 Z2115 109),(R u128 Z3083 128),(R (R (R Z4910 u12 12) u32 32) u76 76)⟩,⟨⟨Z1042,(R (R Z7493 u40 40) u83 83),Z1042,Z1042⟩,(R u109 Z2314 109),Z3460,(R (R (R (R Z5007 u12 12) u32 32) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5815,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1487 93),(R u113 Z2612 113),(R (R Z4050 u12 12) u76 76)⟩,⟨⟨(R u80 Z381 80),Z6224,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1832,Z2965,(R (R (R Z4738 u8 8) u12 12) u76 76)⟩,⟨⟨(R Z746 u16 16),(R Z6624 u40 40),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2185,(R u45 (R u29 Z3121 29) 45),(R (R Z4931 u12 12) u76 76)⟩,⟨⟨Z1190,(R Z7625 u83 83),Z1190,Z1190⟩,(R u45 Z2332 45),Z3642,(R (R (R (R Z5031 u12 12) u76 76) u103 103) u112 112)⟩⟩,⟨⟨⟨Z141,Z5986,Z141,Z141⟩,(R u93 Z1527 93),(R u49 Z2682 49),(R (R Z4096 u12 12) u76 76)⟩,⟨⟨(R u65 Z452 65),(R (R Z6412 u83 83) u98 98),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1870 u98 98),Z3009,(R Z4767 u8 8)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6795,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2235,Z3263,(R (R (R Z4965 u12 12) u22 22) u76 76)⟩,⟨⟨Z1323,(R Z7803 u40 40),Z1323,Z1323⟩,(R u45 Z2395 45),Z3729,(R (R Z5055 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,Z6014,Z247,Z247⟩,(R u93 Z1595 93),Z2787,(R Z4396 u23 23)⟩,⟨⟨(R Z507 u76 76),Z6500,(R Z507 u76 76),(R Z507 u76 76)⟩,(R Z1975 u98 98),Z3044,(R (R Z4847 u8 8) u126 126)⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z6850,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,(R Z2266 u12 12),Z3331,(R (R (R Z4983 u12 12) u76 76) u103 103)⟩,⟨Z1355,(R u113 Z2508 113),Z3848,(R Z5190 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5559 u23 23) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u20 Z1428 20),(R u113 Z2555 113),Z3970⟩,⟨⟨Z318,(R Z6140 u40 40),Z318,Z318⟩,Z1799,(R u113 Z2928 113),(R Z4668 u126 126)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6574,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z2136,Z3088,(R (R (R Z4916 u12 12) u76 76) u112 112)⟩,⟨⟨(R u93 Z1082 93),Z7516,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2318 109),Z3498,(R (R Z5014 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z5845 u112 112) u126 126),Z88,Z88⟩,(R u93 Z1491 93),Z2628,(R (R (R Z4062 u12 12) u22 22) u76 76)⟩,⟨⟨(R u80 Z390 80),(R Z6254 u98 98),(R u80 Z390 80),(R u80 Z390 80)⟩,Z1850,Z2982,(R (R (R Z4742 u8 8) u12 12) u76 76)⟩,⟨⟨(R u80 Z755 80),Z6640,(R u80 Z755 80),(R u80 Z755 80)⟩,Z2189,(R Z3179 u64 64),(R (R (R (R Z4952 u12 12) u22 22) u23 23) u76 76)⟩,⟨⟨(R Z1198 u88 88),Z7718,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2337 45),Z3649,(R (R (R Z5037 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5994,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u93 Z1534 93),(R u113 Z2719 113),(R (R (R Z4114 u12 12) u76 76) u126 126)⟩,⟨⟨Z476,(R (R Z6420 u40 40) u83 83),Z476,Z476⟩,(R u109 Z1906 109),Z3023,(R Z4781 u8 8)⟩,⟨⟨Z883,(R (R Z6810 u40 40) u83 83),Z883,Z883⟩,Z2239,(R u128 (R (R Z3315 u112 112) u120 120) 128),(R (R (R Z4969 u12 12) u23 23) u76 76)⟩,⟨⟨Z1335,Z7820,Z1335,Z1335⟩,(R u109 Z2420 109),Z3758,Z5061⟩⟩,⟨⟨⟨Z277,Z6022,Z277,Z277⟩,(R u49 (R u1 Z1669 1) 49),Z2801,(R Z4592 u103 103)⟩,⟨⟨Z529,Z6512,Z529,Z529⟩,(R Z1999 u40 40),Z3048,(R Z4859 u8 8)⟩,⟨⟨(R u20 Z998 20),(R Z6857 u40 40),(R u20 Z998 20),(R u20 Z998 20)⟩,Z2282,Z3384,(R (R (R Z4989 u12 12) u76 76) u126 126)⟩,⟨Z1359,(R u113 Z2512 113),Z3860,Z5249⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5633 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1452,(R u49 Z2578 49),(R (R Z3996 u8 8) u23 23)⟩,⟨⟨Z332,(R Z6196 u98 98),Z332,Z332⟩,(R Z1817 u103 103),Z2942,Z4692⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6604 u40 40),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z2151,Z3092,(R (R (R Z4922 u12 12) u22 22) u76 76)⟩,⟨⟨Z1139,(R Z7539 u40 40),Z1139,Z1139⟩,(R u109 Z2322 109),Z3566,(R (R (R Z5019 u12 12) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5958,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u93 Z1495 93),Z2662,(R (R Z4072 u12 12) u76 76)⟩,⟨⟨(R Z402 u88 88),Z6278,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1861,Z2992,(R (R (R (R Z4746 u8 8) u12 12) u76 76) u112 112)⟩,⟨⟨(R u80 Z811 80),Z6664,(R u80 Z811 80),(R u80 Z811 80)⟩,Z2203,Z3183,(R (R (R Z4956 u12 12) u22 22) u76 76)⟩,⟨⟨(R u29 Z1255 29),(R (R Z7741 u40 40) u98 98),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2364 109),Z3677,(R (R (R Z5042 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z6001,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,(R u93 Z1580 93),Z2742,(R Z4148 u32 32)⟩,⟨⟨Z491,(R Z6428 u83 83),Z491,Z491⟩,Z1943,Z3032,(R (R Z4812 u8 8) u22 22)⟩,⟨⟨(R Z930 u84 84),Z6833,(R Z930 u84 84),(R Z930 u84 84)⟩,Z2243,Z3320,(R (R (R Z4973 u12 12) u23 23) u76 76)⟩,⟨Z1344,(R (R Z2458 u16 16) u64 64),Z3763,(R Z5090 u22 22)⟩⟩,⟨⟨⟨Z286,Z6046,Z286,Z286⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z2836 u103 103) u120 120),(R Z4604 u112 112)⟩,⟨⟨Z551,(R Z6536 u98 98),Z551,Z551⟩,(R (R Z2078 u103 103) u112 112),Z3054,(R (R (R Z4881 u8 8) u103 103) u126 126)⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z6866,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,(R (R Z2293 u76 76) u112 112),Z3420,(R (R (R Z4997 u12 12) u76 76) u112 112)⟩,⟨Z1380,(R u113 Z2516 113),Z3873,(R Z5289 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5768,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u29 Z1468 29),(R u49 Z2591 49),(R Z4028 u8 8)⟩,⟨⟨(R Z348 u103 103),Z6210,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1822,Z2958,(R (R (R Z4733 u8 8) u12 12) u76 76)⟩,⟨⟨(R Z695 u16 16),(R Z6612 u40 40),(R Z695 u16 16),(R Z695 u16 16)⟩,Z2159,(R u128 Z3097 128),(R (R (R Z4926 u12 12) u32 32) u76 76)⟩,⟨⟨(R Z1144 u88 88),Z7546,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2326 109),Z3620,(R (R Z5026 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5968,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u93 Z1499 93),(R (R Z2677 u84 84) u120 120),(R (R Z4084 u12 12) u76 76)⟩,⟨⟨(R u65 Z434 65),Z6382,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1865 u98 98),Z2999,(R Z4755 u8 8)⟩,⟨⟨(R (R u80 (R Z828 u76 76) 80) u112 112),Z6692,(R (R u80 (R Z828 u76 76) 80) u112 112),(R (R u80 (R Z828 u76 76) 80) u112 112)⟩,Z2223,(R Z3235 u64 64),(R (R (R Z4960 u12 12) u22 22) u76 76)⟩,⟨⟨(R u93 Z1292 93),(R Z7748 u98 98),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2384 45),Z3708,(R (R (R Z5048 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6006,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u93 Z1591 93),(R (R Z2781 u120 120) u126 126),(R (R Z4316 u22 22) u23 23)⟩,⟨⟨Z503,(R Z6438 u83 83),Z503,Z503⟩,Z1964,Z3037,(R (R Z4827 u8 8) u32 32)⟩,⟨⟨(R Z962 u23 23),(R Z6841 u98 98),(R Z962 u23 23),(R Z962 u23 23)⟩,Z2253,Z3325,(R (R (R Z4978 u12 12) u23 23) u76 76)⟩,⟨Z1349,(R u49 Z2490 49),Z3774,(R Z5163 u126 126)⟩⟩,⟨⟨⟨Z290,(R Z6072 u40 40),Z290,Z290⟩,Z1733,(R u56 (R u24 Z2844 24) 56),(R Z4628 u103 103)⟩,⟨⟨Z557,(R Z6544 u98 98),Z557,Z557⟩,(R (R Z2082 u112 112) u120 120),(R Z3078 u64 64),(R (R (R Z4906 u12 12) u22 22) u76 76)⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R Z7087 u40 40),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,(R u45 Z2302 45),Z3454,(R (R (R Z5003 u12 12) u32 32) u76 76)⟩,⟨(R Z1408 u83 83),(R u49 Z2525 49),Z3878,(R (R Z5457 u22 22) u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15492 ok15492)
