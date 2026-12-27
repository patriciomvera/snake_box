import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s31356 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 57349) (lf 57349)) (node (lf 130303739125901) (lf 95660598951952) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874309) (lf 1062934734143586324) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 828759099599945766) (lf 15638241477) (lf 15638241477))) (node (node (lf 1140924423) (lf 3162479) (lf 1140924423) (lf 1140924423)) (node (lf 64325255864357) (lf 11543756844) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 129754184507500) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873101) (lf 1062968273274765392) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1204243) (lf 918820090991370268) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 819754091852234792) (lf 4362543157) (lf 4362543157)) (node (lf 16443285653) (lf 1130538761970434152) (lf 16443285653) (lf 16443285653)) (lf 1990771)) (node (node (lf 1400995) (lf 918841537910636588) (lf 1400995) (lf 1400995)) (node (lf 8523341871) (lf 1130480481410842632) (lf 8523341871) (lf 8523341871)) (node (lf 1843421) (lf 7674674273965792755724) (lf 1843421) (lf 1843421)) (lf 14093884496544902529118))) (node (node (node (lf 1597579) (lf 3178821) (lf 1597579) (lf 1597579)) (node (lf 25841409253391) (lf 1080976068271767568) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906183) (lf 1130537656955863062) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798663) (lf 1107986675215024184) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 6936804533563976614036) (lf 123157382692916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999913480043151502) (lf 1130533261190987832) (lf 999913480043151502) (lf 999913480043151502)) (lf 8855504637150434525356)) (node (node (lf 12147990677) (lf 13087703092) (lf 12147990677) (lf 12147990677)) (node (lf 516147) (lf 963880277192015912) (lf 516147) (lf 516147)) (node (lf 135804653084887) (lf 7674521149379438624776) (lf 135804653084887) (lf 135804653084887)) (lf 16980549861)) (node (node (lf 30239724216359) (lf 900825483422752832) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581245) (lf 1130512367248523272) (lf 1581245) (lf 1581245)) (node (lf 1827031) (lf 7674521155976508391444) (lf 1827031) (lf 1827031)) (lf 3195139))) (node (node (node (lf 11074084997) (lf 3457357) (lf 11074084997) (lf 11074084997)) (node (lf 105015105872015) (lf 10470015004) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262138234951729288) (lf 1130533259848810532) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584161865) (lf 1108015262517346412) (lf 7584161865) (lf 7584161865))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93696104730989123407757334) (lf 112163608428616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12396644407632368042000) (lf 1130538759554515012) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16175194287)) (node (node (lf 1543675913) (lf 16107044931) (lf 1543675913) (lf 1543675913)) (node (lf 1466523) (lf 783720901618548780) (lf 1466523) (lf 1466523)) (node (lf 15101272265) (lf 118759068073992) (lf 15101272265) (lf 15101272265)) (lf 135805189939383)) (node (node (lf 22542605918217) (lf 963882483530252364) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953832472922519257092) (lf 138000521592844) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 843877) (lf 1107982275423682582) (lf 843877) (lf 843877)) (lf 3244301))) (node (node (node (lf 4764852231) (lf 3473761) (lf 4764852231) (lf 4764852231)) (node (lf 1080969475564880044) (lf 13690830888) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100344237589254090412032012) (lf 1130533259983028262) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 7674737355146901635140) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 112163272884240) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 138553498501216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 1130533262801600592) (lf 16309215443) (lf 16309215443)) (lf 132507192074449)) (node (node (lf 10478164998020038606860) (lf 112163272884264) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559221) (lf 918839885556187200) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 972891877848776712) (lf 1827019) (lf 1827019)) (lf 2056315)) (node (node (lf 11611234443) (lf 900805692213133328) (lf 11611234443) (lf 11611234443)) (node (lf 12027736550504384708614) (lf 1130517865209397262) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990851) (lf 118759068303396) (lf 1990851) (lf 1990851)) (lf 3326245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 131948911853584) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101532530700077023300) (lf 96767426347030) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906676901) (lf 1098975077242667046) (lf 15906676901) (lf 15906676901))) (node (node (lf 2751602697) (lf 3342703) (lf 2751602697) (lf 2751602697)) (node (lf 101716973740197) (lf 109962840309806) (lf 101716973740197) (lf 101716973740197)) (node (lf 14966988999) (lf 134152231018612) (lf 14966988999) (lf 14966988999)) (node (lf 130307900154029) (lf 9003074071839315427408) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 1135014318951071772) (lf 12013723795) (lf 12013723795)) (node (lf 532537) (lf 1008905279020367912) (lf 532537) (lf 532537)) (node (lf 1098997070428668052) (lf 1108015261108060268) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 16577880243)) (node (node (lf 88255274378863047984037892) (lf 107213927465004) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 1130485978969063432) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 972891878117212172) (lf 1810637) (lf 1810637)) (lf 16980517089))) (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594852390) (lf 131949851967504) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107132035269) (lf 138000521789476) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 936857585956028486) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857884217955877012) (lf 109963377180726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1071978770662473870) (lf 891820488761327684) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1957999)) (node (node (lf 5838659603) (lf 13422362691) (lf 5838659603) (lf 5838659603)) (node (lf 417819) (lf 109959619084328) (lf 417819) (lf 417819)) (node (lf 135804250415255) (lf 6789140484234552836104) (lf 135804250415255) (lf 135804250415255)) (lf 1135041812513980596)) (node (node (lf 88859811084653856798556166) (lf 1080971125838446656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581233) (lf 138003205914632) (lf 1581233) (lf 1581233)) (node (lf 193520556818524) (lf 828759098391986196) (lf 193520556818524) (lf 193520556818524)) (lf 3326211))) (node (node (node (lf 13221601413) (lf 3244369) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959783715651750) (lf 7379472334386467536924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7181279307) (lf 96768164585510) (lf 7181279307) (lf 7181279307)) (node (lf 132506789388489) (lf 8560172056890246201400) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112710479093899) (lf 1335312) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015777091751) (lf 138551887888456) (lf 105015777091751) (lf 105015777091751)) (node (lf 16174948557) (lf 1044943975603830854) (lf 16174948557) (lf 16174948557)) (lf 1974385)) (node (node (lf 153933104447496) (lf 16913031292) (lf 153933104447496) (lf 153933104447496)) (node (lf 2056347) (lf 8265105209906579554348) (lf 2056347) (lf 2056347)) (node (lf 761931) (lf 7305739390291907379208) (lf 761931) (lf 761931)) (lf 1112522164304265398)) (node (node (lf 57727112241161) (lf 1135019264605519939) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758963909) (lf 1130517865075179532) (lf 13758963909) (lf 13758963909)) (node (lf 1892581) (lf 7674728322658879438870) (lf 1892581) (lf 1892581)) (lf 3522833))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (node (lf 7717969971) (lf 16912449576) (lf 7717969971) (lf 7717969971)) (node (lf 114912724082885) (lf 101166882185272) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 8560226106682844512324) (lf 1941613) (lf 1941613))) (node (node (lf 9961448974183116652550) (lf 138546787147792) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651826838) (lf 16912466044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443449555) (lf 127557845606504) (lf 16443449555) (lf 16443449555)) (lf 132507191877809)) (node (node (lf 8117414155484147122316) (lf 131954482479144) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 9298077857433082495048) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 9076861008551869251592) (lf 2056403) (lf 2056403)) (lf 2072827)) (node (node (lf 8633859947400709554314) (lf 11543085072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023060679) (lf 1130493676355878932) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315726437) (lf 972878685588095012) (lf 7315726437) (lf 7315726437)) (lf 3260711)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 900814488306286608) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101532530700077006856) (lf 1130511268676403222) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9003074085041038983332) (lf 1044953871946678310) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9195012228) (lf 3457393) (lf 9195012228) (lf 9195012228)) (node (lf 134702322573461) (lf 131953073193006) (lf 134702322573461) (lf 134702322573461)) (node (lf 14966988943) (lf 1130511270958104632) (lf 14966988943) (lf 14966988943)) (node (lf 139104396091565) (lf 1108015265201700972) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1220629) (lf 1597480) (lf 1220629) (lf 1220629)) (node (lf 105565532897460) (lf 900819985864507432) (lf 105565532897460) (lf 105565532897460)) (node (lf 65426780905495) (lf 1130538762775740532) (lf 65426780905495) (lf 65426780905495)) (lf 8389566579)) (node (node (lf 125906229502117) (lf 1135002774548742190) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028284) (lf 1130494775062216712) (lf 175926223028284) (lf 175926223028284)) (node (lf 14832738461) (lf 9076861010750892507148) (lf 14832738461) (lf 14832738461)) (lf 16913400032))) (node (node (node (lf 4630585349) (lf 3293511) (lf 4630585349) (lf 4630585349)) (node (lf 105015240155303) (lf 100066027552796) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595131529) (lf 1130512369127571492) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 1062963873080770640) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957888523) (lf 3473789) (lf 24740957888523) (lf 24740957888523)) (node (lf 65424767508519) (lf 131953610063926) (lf 65424767508519) (lf 65424767508519)) (node (lf 44535388905489) (lf 118760410406980) (lf 44535388905489) (lf 44535388905489)) (lf 69826438324271)) (node (node (lf 118209782145171) (lf 13691805772) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 1135019264605519912) (lf 1548459) (lf 1548459)) (node (lf 8191327264458147414166) (lf 792724803009429512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8523800631)) (node (node (lf 127005875364007) (lf 918844286085726280) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 1130533257969762312) (lf 614467) (lf 614467)) (node (lf 15101321425) (lf 972878684514353172) (lf 15101321425) (lf 15101321425)) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781505959233624260750) (lf 7527172387765978988572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1925323) (lf 1130511269750145062) (lf 1925323) (lf 1925323)) (node (lf 128108541542600) (lf 972891881070002232) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552835717) (lf 107213926793232) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802102669479) (lf 131955086458956) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556937) (lf 1130534361642156102) (lf 123709085556937) (lf 123709085556937)) (lf 62129722695761)) (node (node (lf 1269787) (lf 94568939094056) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 7527172400960118521908) (lf 4362575901) (lf 4362575901)) (node (lf 778267) (lf 9076626821371245559816) (lf 778267) (lf 778267)) (lf 7986913337)) (node (node (lf 57728185999369) (lf 1080981571400237142) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490495621) (lf 1062934733606715404) (lf 13490495621) (lf 13490495621)) (node (lf 1876131) (lf 9076861016248450646038) (lf 1876131) (lf 1876131)) (lf 3391773))) (node (node (node (lf 10134610055) (lf 3342691) (lf 10134610055) (lf 10134610055)) (node (lf 16308936883) (lf 100067101294636) (lf 16308936883) (lf 16308936883)) (node (lf 114912724033677) (lf 108863463579718) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478765) (lf 1062968272469459012) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9346855575561) (lf 10469531676) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655861) (lf 94566456066088) (lf 3825655861) (lf 3825655861)) (node (lf 14832836805) (lf 130856380489838) (lf 14832836805) (lf 14832836805)) (lf 16175177937)) (node (node (lf 15033958556) (lf 783720904101576748) (lf 15033958556) (lf 15033958556)) (node (lf 16980091053) (lf 9298122895628379537484) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956932425629850) (lf 792723703766220812) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14020088513050675347548)) (node (node (lf 11068532865973856059428) (lf 12885426192) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8486466154191170060422) (lf 1130504671472320532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852630117) (lf 972891879727824932) (lf 7852630117) (lf 7852630117)) (lf 3424553)))) (node (node (node (node (lf 1335431) (lf 3473729) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486540) (lf 1008911876090232848) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 110514274869385) (lf 1130531059885998102) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 1044936280431722552) (lf 7047274535) (lf 7047274535))) (node (node (lf 13422895238) (lf 3252619) (lf 13422895238) (lf 13422895238)) (node (lf 134702591025317) (lf 105565196386356) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040681615) (lf 138003206307896) (lf 16040681615) (lf 16040681615)) (node (lf 130307497500845) (lf 9076897092324469669996) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10537312403) (lf 11678277678) (lf 10537312403) (lf 10537312403)) (node (lf 516157) (lf 1135007169977434152) (lf 516157) (lf 516157)) (node (lf 12618104422856248573974) (lf 6789041405042750504968) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 13724936101522781798452)) (node (node (lf 1026915284114751620) (lf 1080971125033140276) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575609) (lf 1130504670667014152) (lf 12953575609) (lf 12953575609)) (node (lf 8523620447) (lf 118759068123150) (lf 8523620447) (lf 8523620447)) (lf 16107962560))) (node (node (node (lf 4630683653) (lf 3457353) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221903) (lf 117658213859356) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668906121) (lf 138003206144036) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 129756869034092) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143965709) (lf 3383707) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633159703) (lf 112163071557696) (lf 65424633159703) (lf 65424633159703)) (node (lf 62128917192777) (lf 1062957274601717828) (lf 62128917192777) (lf 62128917192777)) (lf 16175194347)) (node (node (lf 117659959222418) (lf 15033172035) (lf 117659959222418) (lf 117659959222418)) (node (lf 1564843) (lf 117656200593448) (lf 1564843) (lf 1564843)) (node (lf 9076798001593970114710) (lf 828759097586679816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 65428660084791)) (node (node (lf 1035923583015338118) (lf 1080973874818842696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663171) (lf 1130484879725854732) (lf 1663171) (lf 1663171)) (node (lf 15101272273) (lf 7674584207470803320854) (lf 15101272273) (lf 15101272273)) (lf 3211529))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 132504104607917) (lf 12080021544) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535388872717) (lf 138003206160422) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 1071975470918910008) (lf 7449960491) (lf 7449960491))) (node (node (lf 918828891447050372) (lf 105557613084688) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418967) (lf 131955757547606) (lf 135801968418967) (lf 135801968418967)) (node (lf 1080987069898653896) (lf 138003206504528) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1657386792527921232)) (node (node (lf 1269899) (lf 109955994943523) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 7896071254737473241142) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 8560172030501967134728) (lf 1810635) (lf 1810635)) (lf 1693418338862825528)) (node (node (lf 1400875) (lf 138549404876924) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 1130494775464869902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 972868789983297572) (lf 1892515) (lf 1892515)) (lf 3178789))) (node (node (node (lf 13355901063) (lf 3342697) (lf 13355901063) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 117659287601196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 14496956571) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792429613) (lf 8707800060372300988486) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1224988445433233416) (lf 810737553593761820) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3825655849) (lf 918829986595848232) (lf 3825655849) (lf 3825655849)) (node (lf 14564237461) (lf 1062977065811017832) (lf 14564237461) (lf 14564237461)) (lf 16175145137)) (node (node (lf 319523) (lf 878301994438541356) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 8855446079352376918102) (lf 4362592303) (lf 4362592303)) (node (lf 6510321693) (lf 936845488912203788) (lf 6510321693) (lf 6510321693)) (lf 114852565098911132447113276)) (node (node (lf 97318390292645) (lf 15033171984) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 1130517865612050452) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 9002947946860493013028) (lf 7852564517) (lf 7852564517)) (lf 3440941))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 90117) (lf 90117)) (node (lf 103915728511141) (lf 109955994943504) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120437257) (lf 1130533258775068692) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 936845490657034278) (lf 15638241445) (lf 15638241445))) (node (node (lf 2751537159) (lf 3211631) (lf 2751537159) (lf 2751537159)) (node (lf 64325255864341) (lf 98967723868206) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027415751) (lf 138004548419692) (lf 14027415751) (lf 14027415751)) (node (lf 132507057873069) (lf 1098997070293794896) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1543675923) (lf 918841536836894748) (lf 1543675923) (lf 1543675923)) (node (lf 3825639465) (lf 864790088797028392) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269854691524) (lf 1071986464089030764) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 7986913395)) (node (node (lf 1466531) (lf 963877534184423468) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 1130481580922486792) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 972878683977482252) (lf 15101305037) (lf 15101305037)) (lf 14093884496544902529086))) (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 61026049810471) (lf 1135019264605519888) (lf 61026049810471) (lf 61026049810471)) (node (lf 119310502125705) (lf 747687708499165220) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798631) (lf 891820490170613828) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 3506553) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759972) (lf 131953475846196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071971074081079438) (lf 1130534360702631992) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 9298240007368015970476)) (node (node (lf 12147925125) (lf 12215148598) (lf 12147925125) (lf 12147925125)) (node (lf 516139) (lf 1008916274136809512) (lf 516139) (lf 516139)) (node (lf 122610110881943) (lf 972859992011096072) (lf 122610110881943) (lf 122610110881943)) (lf 139104664461493)) (node (node (lf 30239724199943) (lf 900827140743299136) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953526449) (lf 936833943771676680) (lf 12953526449) (lf 12953526449)) (node (lf 1843297) (lf 972859992816402452) (lf 1843297) (lf 1843297)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 3490125) (lf 13221568645) (lf 13221568645)) (node (lf 131403384938639) (lf 900805692213231644) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443769480) (lf 1130534359360454692) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7584161833) (lf 7305793459875714990136) (lf 7584161833) (lf 7584161833))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107957927) (lf 117661166649416) (lf 101717107957927) (lf 101717107957927)) (node (lf 12396716465226405969936) (lf 1130517868967493702) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 16040943791)) (node (node (lf 3825393685) (lf 16107724912) (lf 3825393685) (lf 3825393685)) (node (lf 2056371) (lf 7527082324569524437036) (lf 2056371) (lf 2056371)) (node (lf 123159866687688) (lf 1044931879700856840) (lf 123159866687688) (lf 123159866687688)) (lf 135805928259798)) (node (node (lf 57727112241189) (lf 1008918479804039244) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 1130504670935449612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 7674674279463350894614) (lf 876645) (lf 876645)) (lf 3162383))) (node (node (node (lf 2617434119) (lf 3490145) (lf 2617434119) (lf 2617434119)) (node (lf 131954281685166) (lf 14362001448) (lf 131954281685166) (lf 131954281685166)) (node (lf 100344827885064449117683724) (lf 1130534359494672422) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943819) (lf 972886384317087812) (lf 16040943819) (lf 16040943819))) (node (node (lf 25839664226311) (lf 123158389325840) (lf 25839664226311) (lf 25839664226311)) (node (lf 9076653869361651925158) (lf 15033417824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 1130534362313244752) (lf 14430134419) (lf 14430134419)) (lf 132507192074417)) (node (node (lf 10537312397) (lf 117660831105064) (lf 10537312397) (lf 10537312397)) (node (lf 12953559213) (lf 963875881829974080) (lf 12953559213) (lf 12953559213)) (node (lf 2056415) (lf 8560226073697495678984) (lf 2056415) (lf 2056415)) (lf 1024123)) (node (node (lf 15772000427) (lf 1008892084880637968) (lf 15772000427) (lf 15772000427)) (node (lf 14430052551) (lf 1130531059349127182) (lf 14430052551) (lf 14430052551)) (node (lf 1990819) (lf 1044931881579905060) (lf 1990819) (lf 1990819)) (lf 3162407)))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 130304007577741) (lf 8456044560) (lf 130304007577741) (lf 130304007577741)) (node (lf 12101424440460528091144) (lf 138000521674774) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16443547845) (lf 8560118003799113007142) (lf 16443547845) (lf 16443547845))) (node (node (lf 4899086345) (lf 3375473) (lf 4899086345) (lf 4899086345)) (node (lf 101716973740181) (lf 112161863598126) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040730823) (lf 138005085290612) (lf 16040730823) (lf 16040730823)) (node (lf 132507057823949) (lf 9076861048134287851600) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161207443) (lf 107212853723164) (lf 14161207443) (lf 14161207443)) (node (lf 466985) (lf 1135006070465789992) (lf 466985) (lf 466985)) (node (lf 1098999269451923604) (lf 1130538762238869612) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 16309182643)) (node (node (lf 88255274414891845003001860) (lf 864786796906020910) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 738675560167014408) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2072797) (lf 8560226075896518934540) (lf 2072797) (lf 2072797)) (lf 16980517057))) (node (node (node (lf 872488965) (lf 3162439) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852366) (lf 138546921832464) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455598217) (lf 828752501791981604) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 118760544796742) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424645268) (lf 112162400469046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712209) (lf 1130512371275055172) (lf 1712209) (lf 1712209)) (lf 62129856929839)) (node (node (lf 5838659591) (lf 13423370312) (lf 5838659591) (lf 5838659591)) (node (lf 94905178124558540946620442) (lf 963882476215304232) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 118211661586583) (lf 7674584199774221926408) (lf 118211661586583) (lf 118211661586583)) (lf 2023543)) (node (node (lf 88859811120682653817520134) (lf 1135014321366990912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 1044920334828765192) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 118759068172308) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 8781442908838841073806) (lf 7527046286976412385308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679563) (lf 138000521805862) (lf 1679563) (lf 1679563)) (node (lf 1080992019110461640) (lf 8707746009480191049784) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552835723) (lf 548880) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015777091735) (lf 13422805064) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101206729) (lf 1130531063107223622) (lf 15101206729) (lf 15101206729)) (lf 62129856946281)) (node (node (lf 153935386165268) (lf 1335422) (lf 153935386165268) (lf 153935386165268)) (node (lf 9224227824150015983770) (lf 9298239972726016966702) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761883) (lf 7674674271766769500168) (lf 761883) (lf 761883)) (lf 135805122822326)) (node (node (lf 31338833158153) (lf 1135019269370642508) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907840344261) (lf 118757658820620) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 972891878788300822) (lf 1925349) (lf 1925349)) (lf 3424537))) (node (node (node (lf 10134560903) (lf 3195235) (lf 10134560903) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 1032232) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 112713566560397) (lf 138001058758712) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930667) (lf 8707800059272789360708) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222795) (lf 138551552344080) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 783720896249823272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564352149) (lf 138004280311912) (lf 14564352149) (lf 14564352149)) (lf 16175177961)) (node (node (lf 15101075613) (lf 138549404860456) (lf 15101075613) (lf 15101075613)) (node (lf 12685058205) (lf 8855401035659521736776) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 792711609138135052) (lf 1728667) (lf 1728667)) (lf 2056435)) (node (node (lf 1417261) (lf 11677319184) (lf 1417261) (lf 1417261)) (node (lf 15503909063) (lf 1130494775867523092) (lf 15503909063) (lf 15503909063)) (node (lf 7852597349) (lf 8560118002699601379364) (lf 7852597349) (lf 7852597349)) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 6936768500368374268044) (lf 94566456066064) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614661) (lf 1130517865746268182) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 9076861025044543668262) (lf 1892455) (lf 1892455))) (node (node (lf 109960357789828) (lf 3482023) (lf 109960357789828) (lf 109960357789828)) (node (lf 103916265447589) (lf 138550143057966) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040730767) (lf 1130512370469748792) (lf 16040730767) (lf 16040730767)) (node (lf 132507057627309) (lf 1108019663248212084) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1946329107) (lf 11544059948) (lf 1946329107) (lf 1946329107)) (node (lf 12416630964) (lf 963870381587218472) (lf 12416630964) (lf 12416630964)) (node (lf 12618104422856248672326) (lf 792710509358055432) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 68727329415221)) (node (node (lf 125906229436549) (lf 95668451393582) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223028280) (lf 96767426232328) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980353181) (lf 7674584203072756809742) (lf 16980353181) (lf 16980353181)) (lf 16913400000))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 97318524477583) (lf 105563585773596) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668971721) (lf 936838892849070116) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 1071971072335528016) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932939) (lf 3506557) (lf 42333143932939) (lf 42333143932939)) (node (lf 65424767508503) (lf 138550679928886) (lf 65424767508503) (lf 65424767508503)) (node (lf 62128917192781) (lf 138003206406212) (lf 62128917192781) (lf 62128917192781)) (lf 69826438291503)) (node (node (lf 118209782145159) (lf 14362632278) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548443) (lf 112158642372648) (lf 1548443) (lf 1548443)) (node (lf 9076798002144061571222) (lf 6789149491433807593480) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7986667575)) (node (node (lf 127005338427527) (lf 918844280247222339) (lf 127005338427527) (lf 127005338427527)) (node (lf 680003) (lf 1130534357481406472) (lf 680003) (lf 680003)) (node (lf 1843423) (lf 9002893894868871446548) (lf 1843423) (lf 1843423)) (lf 3514795))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 106114751783085) (lf 963856090620674076) (lf 106114751783085) (lf 106114751783085)) (node (lf 1663115) (lf 1130512369261789222) (lf 1663115) (lf 1663115)) (node (lf 131957033582792) (lf 8560226100085774745656) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 112711552966797) (lf 98966985670672) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669463) (lf 138552156323916) (lf 135802102669463) (lf 135802102669463)) (node (lf 132505178579145) (lf 1130537660177088582) (lf 132505178579145) (lf 132505178579145)) (lf 1657386792662171752)) (node (node (lf 237595) (lf 107213926793256) (lf 237595) (lf 237595)) (node (lf 8389140541) (lf 8265042163909842763828) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 7305793433487435923464) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 7986815033)) (node (node (lf 10920724715757726105608) (lf 117660831432790) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15369609413) (lf 1130533258238197772) (lf 15369609413) (lf 15369609413)) (node (lf 1925351) (lf 792724804888477732) (lf 1925351) (lf 1925351)) (lf 3473693))) (node (node (node (lf 11208351879) (lf 3178857) (lf 11208351879) (lf 11208351879)) (node (lf 12282388627) (lf 105564659515436) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323533) (lf 138001998282822) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930637) (lf 9076861041537218084932) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44531361898509) (lf 13087506460) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825655861) (lf 810743593928343592) (lf 3825655861) (lf 3825655861)) (node (lf 16443482329) (lf 138004682965102) (lf 16443482329) (lf 16443482329)) (lf 16175177905)) (node (node (lf 1835200) (lf 878297596391964716) (lf 1835200) (lf 1835200)) (node (lf 16980091037) (lf 963882478899740748) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 7674584201973245181964) (lf 1810525) (lf 1810525)) (lf 14020088513050675347516)) (node (node (lf 11068532857727317475340) (lf 13422362640) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1646665) (lf 882790749048438804) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 8560226089090658467876) (lf 7315693637) (lf 7315693637)) (lf 3457321)))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 1597575) (lf 1597575)) (node (lf 8707709974640019669132) (lf 918844280247222288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013063) (lf 1062934734277804054) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986864231) (lf 1062950678941237304) (lf 7986864231) (lf 7986864231))) (node (node (lf 13422895236) (lf 3309943) (lf 13422895236) (lf 13422895236)) (node (lf 134702591025301) (lf 109963242962996) (lf 134702591025301) (lf 134702591025301)) (node (lf 14966907023) (lf 1044936279022436408) (lf 14966907023) (lf 14966907023)) (lf 139104127393965)) (node (node (lf 12147925139) (lf 13087653934) (lf 12147925139) (lf 12147925139)) (node (lf 499763) (lf 100064014286888) (lf 499763) (lf 499763)) (node (lf 119311441748167) (lf 7674512142180183867400) (lf 119311441748167) (lf 119311441748167)) (lf 16980549875)) (node (node (lf 1026919682161262724) (lf 98966986276916) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575601) (lf 882790748243132424) (lf 12953575601) (lf 12953575601)) (node (lf 8523604055) (lf 7674674275065304383502) (lf 8523604055) (lf 8523604055)) (lf 138554573062336))) (node (node (node (lf 4630814725) (lf 3490121) (lf 4630814725) (lf 4630814725)) (node (lf 96218744414351) (lf 123155772080156) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769540) (lf 1044925283906158628) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 130856380661870) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217707533) (lf 3408255) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407855654) (lf 117660629778496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750363153) (lf 1130533261996294212) (lf 53331750363153) (lf 53331750363153)) (lf 132507192090799)) (node (node (lf 963870385950048390) (lf 15033983072) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564827) (lf 138546921832488) (lf 1564827) (lf 1564827)) (node (lf 15101272279) (lf 882802293115224072) (lf 15101272279) (lf 15101272279)) (lf 69826975031351)) (node (node (lf 1035927981061849222) (lf 1135017065582231619) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728707) (lf 738675560435449868) (lf 1728707) (lf 1728707)) (node (lf 15101272273) (lf 972867689532129302) (lf 15101272273) (lf 15101272273)) (lf 3293449))) (node (node (node (lf 4764803079) (lf 3375457) (lf 4764803079) (lf 4764803079)) (node (lf 105564995961004) (lf 12214255656) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928820162573) (lf 1044926383417786406) (lf 59928820162573) (lf 59928820162573)) (node (lf 109412288176133265261412394) (lf 1098997068683182136) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 918828892453707914) (lf 109955995164688) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105015642742935) (lf 138552827412566) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761491) (lf 1044949473161969744) (lf 1761491) (lf 1761491)) (lf 132507192107241)) (node (node (lf 1286173) (lf 109962102112296) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 864791192469504054) (lf 4094009373) (lf 4094009373)) (node (lf 2056413) (lf 7674737322161552801800) (lf 2056413) (lf 2056413)) (lf 206716105818168)) (node (node (lf 3154485291) (lf 138551552360572) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 96767426281486) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 8560036937906308562980) (lf 1990891) (lf 1990891)) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3359083) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 123156845821996) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 16846094512) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 1044953874094161990) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1225023080250851340) (lf 864780749122306076) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 3825655849) (lf 1008901980485435432) (lf 3825655849) (lf 3825655849)) (node (lf 16443449493) (lf 1130533264412213352) (lf 16443449493) (lf 16443449493)) (lf 132506789224625)) (node (node (lf 417827) (lf 864785697394393132) (lf 417827) (lf 417827)) (node (lf 8523358271) (lf 1080981566769725526) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 118759068106764) (lf 8389369933) (lf 8389369933)) (lf 16980549869)) (node (node (lf 97318390292621) (lf 16107044880) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874311) (lf 138003206012948) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 9076734923155465437220) (lf 6778560549) (lf 6778560549)) (lf 3457325))))) (node (node (node (node (node (lf 90119) (lf 3391797) (lf 90119) (lf 90119)) (node (lf 97318390243469) (lf 112155286634512) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259970569) (lf 1130537656821645332) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 118759068319782) (lf 16443613413) (lf 16443613413))) (node (node (lf 1140924421) (lf 3285391) (lf 1140924421) (lf 1140924421)) (node (lf 64324987297813) (lf 100067235512366) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040730827) (lf 130853696135278) (lf 16040730827) (lf 16040730827)) (node (lf 139104127639757) (lf 1108004269548552272) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10134659219) (lf 1080971123422527516) (lf 10134659219) (lf 10134659219)) (node (lf 466997) (lf 900818886352863272) (lf 466997) (lf 466997)) (node (lf 990910679371776148) (lf 1130534364192292972) (lf 990910679371776148) (lf 990910679371776148)) (lf 16577896691)) (node (node (lf 1351717) (lf 1080971124496269356) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 1130484879457419272) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 8707691942095406694412) (lf 16980386013) (lf 16980386013)) (lf 14093884496544902398014))) (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 112158642372624) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147913) (lf 1130494776941264932) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 936856486444400708) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759956) (lf 138550545711156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1071978771065159822) (lf 1130537659237564472) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 9298226494919463764140)) (node (node (lf 810733704834072708) (lf 12886237248) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516123) (lf 1080973869248479272) (lf 516123) (lf 516123)) (node (lf 135804250415303) (lf 6125057697579801018376) (lf 135804250415303) (lf 135804250415303)) (lf 16980549813)) (node (node (lf 56628540203047) (lf 918839882200670272) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953526449) (lf 1130517864806744072) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457348688) (lf 792723704303091732) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227907))) (node (node (node (lf 10000375941) (lf 3178833) (lf 10000375941) (lf 10000375941)) (node (lf 131404458745999) (lf 918820090991149084) (lf 131404458745999) (lf 131404458745999)) (node (lf 8560262142083443753096) (lf 1130537657895387172) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807456308923179341512744) (lf 7674728341350577111096) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81000834017453136196747268) (lf 112163272884259) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 101717107957911) (lf 123158724870216) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027432137) (lf 118760544624710) (lf 14027432137) (lf 14027432137)) (lf 16040911023)) (node (node (lf 3825393673) (lf 16912769148) (lf 3825393673) (lf 3825393673)) (node (lf 1400987) (lf 7896125292435443646508) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 1098975075229401096) (lf 778333) (lf 778333)) (lf 135805928259766)) (node (node (lf 31338833174537) (lf 1080976068271767587) (lf 31338833174537) (lf 31338833174537)) (node (lf 11953940559313576148996) (lf 1130511268005314572) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 827427) (lf 972878684648570902) (lf 827427) (lf 827427)) (lf 3244303))) (node (node (node (lf 4764917767) (lf 3514795) (lf 4764917767) (lf 4764917767)) (node (lf 131954281685164) (lf 15033172008) (lf 131954281685164) (lf 131954281685164)) (node (lf 100344827939109294114947084) (lf 1130537658029604902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 8560181070686570725444) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448974183116652550) (lf 131948912074768) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651925142) (lf 138554572243056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16309182611) (lf 1130537660848177232) (lf 16309182611) (lf 16309182611)) (lf 16175194321)) (node (node (lf 12684861589) (lf 123158389325864) (lf 12684861589) (lf 12684861589)) (node (lf 12953559197) (lf 8855446067257749012544) (lf 12953559197) (lf 12953559197)) (node (lf 1826971) (lf 8707800026287440527368) (lf 1826971) (lf 1826971)) (lf 1040507)) (node (node (lf 11745452171) (lf 85770362912784) (lf 11745452171) (lf 11745452171)) (node (lf 15503794375) (lf 1062934733740933134) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 1098975077108449316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211559)))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 103915460010125) (lf 783720896249823248) (lf 103915460010125) (lf 103915460010125)) (node (lf 99135754491495030974873608) (lf 1130504671606538262) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443547813) (lf 9076626837863919976486) (lf 16443547813) (lf 16443547813))) (node (node (lf 4899282953) (lf 3408241) (lf 4899282953) (lf 4899282953)) (node (lf 99517816152213) (lf 117659421818926) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027382927) (lf 135251742646390) (lf 14027382927) (lf 14027382927)) (node (lf 132507057823917) (lf 1099005866923688040) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161436819) (lf 1335336) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719541) (lf 98964502642728) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269854576788) (lf 1130537662861443182) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 9224480056519836713138)) (node (node (lf 88255274414894044026257412) (lf 878307492130979886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 1130493675550572552) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810589) (lf 8707800028486463782924) (lf 1810589) (lf 1810589)) (lf 16980385985))) (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (node (lf 97318524510375) (lf 10469310492) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107668906181) (lf 1130504672546062372) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 118761215885392) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559947) (lf 3416479) (lf 15944059559947) (lf 15944059559947)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 936856485035114564) (lf 53331750395977) (lf 53331750395977)) (lf 69826572574823)) (node (node (lf 5838921751) (lf 13691543628) (lf 5838921751) (lf 5838921751)) (node (lf 1564861) (lf 1008918473160097832) (lf 1564861) (lf 1564861)) (node (lf 135804116066455) (lf 972867688592605192) (lf 135804116066455) (lf 135804116066455)) (lf 8523800691)) (node (node (lf 88859811120685952352403462) (lf 105564056043584) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 1130531058946473992) (lf 565315) (lf 565315)) (node (lf 193520556818512) (lf 1062946279015677972) (lf 193520556818512) (lf 193520556818512)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715651726) (lf 774704906270769180) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772262603) (lf 828753601303609382) (lf 15772262603) (lf 15772262603)) (node (lf 131957033582820) (lf 7674737348549831868472) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 95118293049477) (lf 1597456) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802505339063) (lf 117661435084876) (lf 135802505339063) (lf 135802505339063)) (node (lf 16174948553) (lf 1062958374113345606) (lf 16174948553) (lf 16174948553)) (lf 62129856946257)) (node (node (lf 153935386165256) (lf 1032259) (lf 153935386165256) (lf 153935386165256)) (node (lf 4362575925) (lf 1135002772065714222) (lf 4362575925) (lf 4362575925)) (node (lf 778323) (lf 972878683709046792) (lf 778323) (lf 778323)) (lf 1112522164304265398)) (node (node (lf 57728185999397) (lf 112161125810252) (lf 57728185999397) (lf 57728185999397)) (node (lf 112713432342661) (lf 138003205947404) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 8707800033984021921814) (lf 1990885) (lf 1990885)) (lf 3490073))) (node (node (node (lf 11208302727) (lf 3260771) (lf 11208302727) (lf 11208302727)) (node (lf 12282405043) (lf 95669054717996) (lf 12282405043) (lf 12282405043)) (node (lf 121510062301381) (lf 107763951951940) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129722712141) (lf 9076734940747651481668) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11745222791) (lf 13087260688) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 810742494416699432) (lf 1515577) (lf 1515577)) (node (lf 16443400389) (lf 129756868862060) (lf 16443400389) (lf 16443400389)) (lf 132507057856721)) (node (node (lf 1573020) (lf 138551552344104) (lf 1573020) (lf 1573020)) (node (lf 16980091061) (lf 8265105227498765598796) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 6789041407241773760524) (lf 2056395) (lf 2056395)) (lf 2056427)) (node (node (lf 59926403915789) (lf 12080021520) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036103) (lf 96767426330644) (lf 14430036103) (lf 14430036103)) (node (lf 7047258181) (lf 7674728330355460833316) (lf 7047258181) (lf 7047258181)) (lf 3326247)))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486564) (lf 918829986595848208) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119310502125765) (lf 138003206029334) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944167) (lf 936849889374634040) (lf 7449944167) (lf 7449944167))) (node (node (lf 109960357789828) (lf 3178869) (lf 109960357789828) (lf 109960357789828)) (node (lf 103916265447573) (lf 11677974574) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040681671) (lf 1130517868027969592) (lf 16040681671) (lf 16040681671)) (node (lf 139104127590605) (lf 9076861061328427384936) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3557007381) (lf 11543273516) (lf 3557007381) (lf 3557007381)) (node (lf 12886417590) (lf 1008906378532012072) (lf 12886417590) (lf 12886417590)) (node (lf 12618104422856248672278) (lf 6789032397843495747592) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389566517)) (node (node (lf 810742502000967812) (lf 918841538447507508) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926223011896) (lf 138000521560072) (lf 175926223011896) (lf 175926223011896)) (node (lf 1826911) (lf 828759097989333006) (lf 1826911) (lf 1826911)) (lf 16913268928))) (node (node (node (lf 4630618117) (lf 3408201) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221927) (lf 109961632350236) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311039013001) (lf 1130517866685792292) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781959) (lf 1107999869354557520) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740152582149) (lf 3539325) (lf 24740152582149) (lf 24740152582149)) (node (lf 65424633258023) (lf 12214845494) (lf 65424633258023) (lf 65424633258023)) (node (lf 53331750395921) (lf 1044942876092203076) (lf 53331750395921) (lf 53331750395921)) (lf 110621361578709332567834670)) (node (node (lf 100065692762246) (lf 14362001475) (lf 100065692762246) (lf 100065692762246)) (node (lf 2056381) (lf 1008923970718318632) (lf 2056381) (lf 2056381)) (node (lf 9076770979996205891734) (lf 972868788104249352) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 69826975260759)) (node (node (lf 819750800901554310) (lf 918844288233209928) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1614019) (lf 1130537656016338952) (lf 1614019) (lf 1614019)) (node (lf 15101305049) (lf 972891878654083092) (lf 15101305049) (lf 15101305049)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 132503030849709) (lf 11543085096) (lf 132503030849709) (lf 132503030849709)) (node (lf 1679437) (lf 1130517866820010022) (lf 1679437) (lf 1679437)) (node (lf 131957033566408) (lf 8707800052675719594040) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 774704907278172292) (lf 107214463729680) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 100617327796375) (lf 13691240524) (lf 100617327796375) (lf 100617327796375)) (node (lf 132506252353741) (lf 1130538759688732742) (lf 132506252353741) (lf 132506252353741)) (lf 1657386792662171728)) (node (node (lf 1286299) (lf 98966985670696) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 7896125296833490157620) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 7674728314962298044424) (lf 1827037) (lf 1827037)) (lf 7852597305)) (node (node (lf 10920940896786378440712) (lf 1135039060579942512) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13758931077) (lf 1130537656284774412) (lf 13758931077) (lf 13758931077)) (node (lf 1990887) (lf 6789149506826970382372) (lf 1990887) (lf 1990887)) (lf 3490077))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 16308953267) (lf 109962706092076) (lf 16308953267) (lf 16308953267)) (node (lf 121509793800333) (lf 114361021718608) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 972891882009526342) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898505) (lf 89620666974236) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362543159) (lf 819750793317302312) (lf 4362543159) (lf 4362543159)) (node (lf 14832836757) (lf 138005085618292) (lf 14832836757) (lf 14832836757)) (lf 132507057660081)) (node (node (lf 15033958556) (lf 810742501865848876) (lf 15033958556) (lf 15033958556)) (node (lf 1564735) (lf 9298167931624653324364) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 792724803277864972) (lf 6510321741) (lf 6510321741)) (lf 14020088513050675216444)) (node (node (lf 11068532865973856059404) (lf 13690830864) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535120453701) (lf 1130511268542185492) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693605) (lf 8707800041680603316260) (lf 7315693605) (lf 7315693605)) (lf 3375405)))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488437388) (lf 1008916274136809488) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 1130533258909286422) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 1071957878195994680) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739467) (lf 3408249) (lf 1006739467) (lf 1006739467)) (node (lf 103915996881045) (lf 112162266251316) (lf 103915996881045) (lf 103915996881045)) (node (lf 16040648847) (lf 1130531062167699512) (lf 16040648847) (lf 16040648847)) (lf 9298240007368016167116)) (node (node (lf 99516339626117) (lf 12080930868) (lf 99516339626117) (lf 99516339626117)) (node (lf 499755) (lf 900825483422728232) (lf 499755) (lf 499755)) (node (lf 119311441748119) (lf 972858892499451912) (lf 119311441748119) (lf 119311441748119)) (lf 139104664576181)) (node (node (lf 8412526040113556504708) (lf 107214464335924) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581247) (lf 1130511267736879112) (lf 1581247) (lf 1581247)) (node (lf 15101321431) (lf 972878684111699982) (lf 15101321431) (lf 15101321431)) (lf 3162371))) (node (node (node (lf 9463472261) (lf 3391821) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971431) (lf 131951865233436) (lf 131403384971431) (lf 131403384971431)) (node (lf 7969930299079227113608) (lf 1130531060825522212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 135254427172982) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 3441023) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 131954281152576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62127843385361) (lf 1130534361507938372) (lf 62127843385361) (lf 62127843385361)) (lf 16175194343)) (node (node (lf 117659959222406) (lf 16107044899) (lf 117659959222406) (lf 117659959222406)) (node (lf 2056383) (lf 8855220876281263800364) (lf 2056383) (lf 2056383)) (node (lf 14564384969) (lf 891809492369981448) (lf 14564384969) (lf 14564384969)) (lf 113039213249465437307715638)) (node (node (lf 8486322024707295297670) (lf 1135017070347386952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 1130494775330652172) (lf 1613893) (lf 1613893)) (node (lf 1843417) (lf 828759098526203926) (lf 1843417) (lf 1843417)) (lf 3326217))) (node (node (node (lf 1543626759) (lf 3408225) (lf 1543626759) (lf 1543626759)) (node (lf 1080969475564880044) (lf 12885426216) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 59928551661581) (lf 1130531060959739942) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 1108004267937939512) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980775231620) (lf 109964249595920) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802505322663) (lf 14362329174) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990867) (lf 1130531063778312272) (lf 1990867) (lf 1990867)) (lf 16175194349)) (node (node (lf 10478020865789331144716) (lf 109964249595944) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107757) (lf 8855401025763917086774) (lf 8389107757) (lf 8389107757)) (node (lf 1810587) (lf 972886380290555912) (lf 1810587) (lf 1810587)) (lf 206716105719864)) (node (node (lf 7181033515) (lf 10469212176) (lf 7181033515) (lf 7181033515)) (node (lf 12027736542807803314182) (lf 138000521609230) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925315) (lf 828759099465728036) (lf 1925315) (lf 1925315)) (lf 3227941))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987412517) (lf 131952938975276) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132620) (lf 127555161251944) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630630988) (lf 9076861042636729712710) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1225023080250851336) (lf 900805692213452828) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 466999) (lf 1135002771930857512) (lf 466999) (lf 466999)) (node (lf 16443482309) (lf 1130534363923857512) (lf 16443482309) (lf 16443482309)) (lf 16174948529)) (node (node (lf 1351843) (lf 900827139401121836) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 137997836312584) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1062946278478807052) (lf 6241755165) (lf 6241755165)) (lf 16980549853)) (node (node (lf 95119232770189) (lf 16912449552) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453641) (lf 1044920335634071572) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 1044953871812460580) (lf 15906709733) (lf 15906709733)) (lf 3506477))))) (node (node (node (node (node (lf 548871) (lf 3359031) (lf 548871) (lf 548871)) (node (lf 130304007577765) (lf 123151745089552) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874249) (lf 1130538756333289492) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 1044931881714122790) (lf 15906676933) (lf 15906676933))) (node (node (lf 2751537157) (lf 3309935) (lf 2751537157) (lf 2751537157)) (node (lf 93091568025198314593337364) (lf 105564793733166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027415695) (lf 138004682637422) (lf 14027415695) (lf 14027415695)) (node (lf 139104127639725) (lf 8707908152260916215888) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161191059) (lf 1134992876326379548) (lf 14161191059) (lf 14161191059)) (node (lf 4362543145) (lf 918833285130780712) (lf 4362543145) (lf 4362543145)) (node (lf 1098999269854691476) (lf 1130537662727225452) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 16577880275)) (node (node (lf 29140078370853) (lf 1135014320024813612) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 698140414741495816) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 972885281047347212) (lf 15101304989) (lf 15101304989)) (lf 14093884496544365527102))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 1135030259721961488) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311039013061) (lf 96768030367780) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 118760410579012) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 9002839869819446395028) (lf 12080627764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1071978771065127054) (lf 1130538758749208632) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 9298240007367613317292)) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 1135017065582231592) (lf 417835) (lf 417835)) (node (lf 119311441649815) (lf 792723703497785352) (lf 119311441649815) (lf 119311441649815)) (lf 16443547829)) (node (node (lf 88859811120685952419553314) (lf 918841539252813888) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581241) (lf 118757658787848) (lf 1581241) (lf 1581241)) (node (lf 1585320401457348688) (lf 7674584206371291693076) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3211601) (lf 11074117765) (lf 11074117765)) (node (lf 7010555477762724118670) (lf 6420241642551826022428) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663051) (lf 1130538757407031332) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 972885284000137272) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95118293049483) (lf 85766403489808) (lf 95118293049483) (lf 95118293049483)) (node (lf 135802102669491) (lf 131954818023496) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101206733) (lf 138003206422598) (lf 15101206733) (lf 15101206733)) (lf 1080995317913796782)) (node (node (lf 3825377289) (lf 16912449603) (lf 3825377289) (lf 3825377289)) (node (lf 2056363) (lf 918828890439909420) (lf 2056363) (lf 2056363)) (node (lf 761939) (lf 7231952413996934955016) (lf 761939) (lf 761939)) (lf 135805928128694)) (node (node (lf 57728185999399) (lf 1080976073842098252) (lf 57728185999399) (lf 57728185999399)) (node (lf 11953940561512599404548) (lf 1130512367516958732) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 106994141370981130044981282) (lf 9076626829067826954262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457297))) (node (node (node (lf 4765048839) (lf 3539297) (lf 4765048839) (lf 4765048839)) (node (lf 3691421747) (lf 16107044904) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114897932) (lf 1130538757541249062) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 972891881875308612) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1215980696489771014) (lf 131954482479120) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 9076626847213796245654) (lf 16107159664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564352197) (lf 1130538760359821392) (lf 14564352197) (lf 14564352197)) (lf 16175194289)) (node (node (lf 14832345229) (lf 131952334995496) (lf 14832345229) (lf 14832345229)) (node (lf 16980123837) (lf 8855355999663247949896) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 1044953869933412360) (lf 1728715) (lf 1728715)) (lf 1007723)) (node (node (lf 15772016811) (lf 327696) (lf 15772016811) (lf 15772016811)) (node (lf 13490512007) (lf 1130533258372415502) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 7674674287159932289060) (lf 1876069) (lf 1876069)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1204357) (lf 1204357)) (node (lf 130304812884133) (lf 819749693805658128) (lf 130304812884133) (lf 130304812884133)) (node (lf 12101532530700077023240) (lf 882790749182656534) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15369543845) (lf 7674737338654227218470) (lf 15369543845) (lf 15369543845))) (node (node (lf 79791760605864921497911300) (lf 3441009) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134702322573477) (lf 123156980039726) (lf 134702322573477) (lf 134702322573477)) (node (lf 16040845521) (lf 138005219508342) (lf 16040845521) (lf 16040845521)) (node (lf 139104396091597) (lf 1108013066178445416) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7748434236364146507923) (lf 548904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565532897460) (lf 864791188308672552) (lf 105565532897460) (lf 105565532897460)) (node (lf 1761367) (lf 1130538762373087342) (lf 1761367) (lf 1761367)) (lf 2007157)) (node (node (lf 99517413499013) (lf 918829992434565166) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 747682759421771784) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353229) (lf 1062968268711362572) (lf 16980353229) (lf 16980353229)) (lf 16175079617))) (node (node (node (lf 2483101701) (lf 3227975) (lf 2483101701) (lf 2483101701)) (node (lf 97318524510351) (lf 95667980976156) (lf 97318524510351) (lf 97318524510351)) (node (lf 119310502109321) (lf 882795697320525860) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 1044949474571255888) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740152582155) (lf 3441021) (lf 24740152582155) (lf 24740152582155)) (node (lf 31339772698647) (lf 123157516910646) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843418185) (lf 1130517868833275972) (lf 62127843418185) (lf 62127843418185)) (lf 69826572574767)) (node (node (lf 47832446984211) (lf 13690830915) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548467) (lf 1080976068271767592) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061571270) (lf 8560027915313891016712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8523800663)) (node (node (lf 100617059360903) (lf 918844280247222307) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 1062934733338279944) (lf 581699) (lf 581699)) (node (lf 193520556802128) (lf 7674674278363839266836) (lf 193520556802128) (lf 193520556802128)) (lf 3449251))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715618958) (lf 7379508363183486566428) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980235) (lf 1130504672680280102) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110461640) (lf 972886383511781432) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112710479093893) (lf 10939072528) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107859607) (lf 123158993305676) (lf 101717107859607) (lf 101717107859607)) (node (lf 16175079633) (lf 1130533262130511942) (lf 16175079633) (lf 16175079633)) (lf 62129856913489)) (node (node (lf 153935386148872) (lf 1597566) (lf 153935386148872) (lf 153935386148872)) (node (lf 4362575917) (lf 7084369478396991160372) (lf 4362575917) (lf 4362575917)) (node (lf 778315) (lf 8560117987306438590472) (lf 778315) (lf 778315)) (lf 7986913385)) (node (node (lf 57727112224777) (lf 112163273293900) (lf 57727112224777) (lf 57727112224777)) (node (lf 15369576645) (lf 1130531059214909452) (lf 15369576645) (lf 15369576645)) (node (lf 1876163) (lf 1108004265656238102) (lf 1876163) (lf 1876163)) (lf 3375389))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (node (lf 12148170899) (lf 98967589650476) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323589) (lf 138001864065092) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478797) (lf 1044953873959944260) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95667109314694) (lf 10940022812) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737953558581) (lf 900814488306286632) (lf 35737953558581) (lf 35737953558581)) (node (lf 14161584277) (lf 138004548747372) (lf 14161584277) (lf 14161584277)) (lf 132507057856689)) (node (node (lf 1835164) (lf 13087260712) (lf 1835164) (lf 1835164)) (node (lf 12684992669) (lf 8855401037858544992332) (lf 12684992669) (lf 12684992669)) (node (lf 1663131) (lf 792714907673067532) (lf 1663131) (lf 1663131)) (lf 2072701)) (node (node (lf 11068316684945203691532) (lf 12214255632) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15503777927) (lf 138000521658388) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 7674737337554715590692) (lf 7047258149) (lf 7047258149)) (lf 3408169)))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 100064014286864) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147973) (lf 1044920335768289302) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 118759605272632) (lf 7047274567) (lf 7047274567))) (node (node (lf 109960357789828) (lf 3277173) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973625493) (lf 100067638165556) (lf 101716973625493) (lf 101716973625493)) (node (lf 13624729743) (lf 118759605100600) (lf 13624729743) (lf 13624729743)) (node (lf 139104127590573) (lf 9076870070726705397868) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626131) (lf 13087637548) (lf 99516339626131) (lf 99516339626131)) (node (lf 12886417588) (lf 1080963973643681832) (lf 12886417588) (lf 12886417588)) (node (lf 12618104419007622332438) (lf 792711608869699592) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 68727329300533)) (node (node (lf 1026919682631049378) (lf 1008913530995081268) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115691389105) (lf 828747552714588168) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338135) (lf 936845489046421518) (lf 6510338135) (lf 6510338135)) (lf 138554573062336))) (node (node (node (lf 2483200005) (lf 3424585) (lf 2483200005) (lf 2483200005)) (node (lf 105015240155279) (lf 112160655638556) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035209) (lf 118758262923300) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 127557845778536) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957921293) (lf 3359103) (lf 24740957921293) (lf 24740957921293)) (node (lf 65425170161703) (lf 109964048269376) (lf 65425170161703) (lf 65425170161703)) (node (lf 62127843418129) (lf 1130531062973005892) (lf 62127843418129) (lf 62127843418129)) (lf 13503521126143666995246)) (node (node (lf 117657878806662) (lf 15033720928) (lf 117657878806662) (lf 117657878806662)) (node (lf 1564851) (lf 1080981565829988392) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061472918) (lf 8560036922513145774088) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 69826975260727)) (node (node (lf 1035927981531652258) (lf 1080973869248479299) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630403) (lf 1130538755527983112) (lf 1630403) (lf 1630403)) (node (lf 1843421) (lf 9076861015148939018260) (lf 1843421) (lf 1843421)) (lf 3178761))) (node (node (node (lf 1543577607) (lf 3440987) (lf 1543577607) (lf 1543577607)) (node (lf 132504104607919) (lf 11677319208) (lf 132504104607919) (lf 132504104607919)) (node (lf 59928820162629) (lf 118758397141030) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 1044953873154637880) (lf 7449976939) (lf 7449976939))) (node (node (lf 918820095354028164) (lf 105564055535632) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135801968418983) (lf 123159664394326) (lf 135801968418983) (lf 135801968418983)) (node (lf 132506252353737) (lf 118761215713360) (lf 132506252353737) (lf 132506252353737)) (lf 1657386792662138960)) (node (node (lf 1269907) (lf 100066497314856) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 8265105214304626065460) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 972885280778911752) (lf 1810643) (lf 1810643)) (lf 206716105818216)) (node (node (lf 10920940896786378424328) (lf 131954482593904) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15369543813) (lf 1130538755796418572) (lf 15369543813) (lf 15369543813)) (node (lf 1892547) (lf 7674593222366639472676) (lf 1892547) (lf 1892547)) (lf 3522845))) (node (node (node (lf 11208417415) (lf 3309929) (lf 11208417415) (lf 11208417415)) (node (lf 16308920467) (lf 112161729380396) (lf 16308920467) (lf 16308920467)) (node (lf 130305886822541) (lf 138002669371472) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 8560226107782356140102) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361882121) (lf 878296495806578716) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362543159) (lf 900815587817930792) (lf 4362543159) (lf 4362543159)) (node (lf 16443449541) (lf 138005219836022) (lf 16443449541) (lf 16443449541)) (lf 16175145169)) (node (node (lf 303139) (lf 878300894926897196) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 1080976069211586636) (lf 4362592311) (lf 4362592311)) (node (lf 8389402717) (lf 828759097855115276) (lf 8389402717) (lf 8389402717)) (lf 14020088513050138345532)) (node (node (lf 11068532865973856010252) (lf 14362001424) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259987013) (lf 1130512368053829652) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 8781587017975575740452) (lf 7852564549) (lf 7852564549)) (lf 3391789)))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 1080973869248479248) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 1130534358420930582) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 1098979475960266808) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 117659824472116) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978771065159878) (lf 1062950677531951160) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 9298240007368016167084)) (node (node (lf 10537312389) (lf 12080144436) (lf 10537312389) (lf 10537312389)) (node (lf 499739) (lf 918844280247222312) (lf 499739) (lf 499739)) (node (lf 122610110881991) (lf 6789077433839769534472) (lf 122610110881991) (lf 122610110881991)) (lf 16443662517)) (node (node (lf 1368103) (lf 900819991971561526) (lf 1368103) (lf 1368103)) (node (lf 12953559217) (lf 891797947497889800) (lf 12953559217) (lf 12953559217)) (node (lf 1843423) (lf 9076861011850404134926) (lf 1843423) (lf 1843423)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 3440973) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971407) (lf 138548935098396) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560226109437932765320) (lf 1062939682415673380) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584161893) (lf 1099008063262589036) (lf 7584161893) (lf 7584161893))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 93696104703966975552176150) (lf 12885934144) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 62128917192721) (lf 1130537660042870852) (lf 62128917192721) (lf 62128917192721)) (lf 132507192058031)) (node (node (lf 963870385950048390) (lf 16107462768) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466539) (lf 9297942734051098345516) (lf 1466539) (lf 1466539)) (node (lf 123709622509769) (lf 936845488643768328) (lf 123709622509769) (lf 123709622509769)) (lf 135805995245751)) (node (node (lf 31338833174565) (lf 109964250038344) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940561512800755778) (lf 96767426265100) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1843409) (lf 118759068188694) (lf 1843409) (lf 1843409)) (lf 3195149))) (node (node (node (lf 2617368583) (lf 3440993) (lf 2617368583) (lf 2617368583)) (node (lf 131953275027628) (lf 13422362664) (lf 131953275027628) (lf 131953275027628)) (node (lf 100344827939109294114947140) (lf 1062940781927301158) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 9076861034940148318264) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828892453707908) (lf 112155286855696) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135801968320663) (lf 131956428636256) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728659) (lf 1062963871671484496) (lf 1728659) (lf 1728659)) (lf 16175194345)) (node (node (lf 10478164998020038606868) (lf 112155286634531) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107741) (lf 1080963974583681078) (lf 8389107741) (lf 8389107741)) (node (lf 1827027) (lf 8560181037701221892104) (lf 1827027) (lf 1827027)) (lf 206715971502136)) (node (node (lf 11745468587) (lf 783712100156669968) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 1130511268139532302) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 936845490522816548) (lf 1925283) (lf 1925283)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 31339638464533) (lf 138550008840236) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 138004279984232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 1044953874765250640) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1225023080250834952) (lf 900827138327379996) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362543157) (lf 95665967710248) (lf 4362543157) (lf 4362543157)) (node (lf 14832672917) (lf 1130537662458789992) (lf 14832672917) (lf 14832672917)) (lf 8892402629997261095088)) (node (node (lf 1368227) (lf 918828892922937388) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 129752774959212) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 7231952416195958210572) (lf 8389369885) (lf 8389369885)) (lf 9335178535360133824700)) (node (node (lf 130303739125925) (lf 1032208) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 1130531059751780372) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 9076861023945032040484) (lf 16443580645) (lf 16443580645)) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p31356 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21cc45287e310563ec409683de9fd736e40398fe99b2603c46ef8d73074605046f88da70b7a058c0ba4fe79dbe20b27f1c7551be237e4695814709f6369a7d0c1451b71383e6f68fa1007200d46d38d7300da01bc6f783f71c1e0eb4029800b002a058c06b84551fc60efa7f0c3a306293e866f6806f1bde01b46eb806b1b72383c6fa80531f42071c6f38fe11bbd3f9642c87ea9fc73e2c4104fe180de18f404c843b1fbf0e8c7eec5bd02e53e861fb8fa1112305e41fb83ad0c8a1b243658df711221f943f688a7102221ac411883307860f7c7e3866d0a1e37ec2e3862f0e021d0a448c17903563f340d482ad1bf6087c291c62f1122176c363451d8a4614742b84fdb91121ada7eccf6d1faf3d044394fd5875a17dc1e24537902220cc7b645358a6a157c29b4fd389b614ca7e8c7050c1617927e7c04502c63dea7e6c2b91f7d3f2e1d1816c9f9300bc0158d729f8f188428883de9f8b21643dd42e98c6a01bc1f842e785ce0cdc1744fc3807a3e027e0c5ff0ca100de0bb80369f7f05e47d84fbd80823eee03780969f731f9c3e2c8990f893ede29383f09f6b003c00581349f67002c09b4fb18c32018c0d542ab88720262153c2ab065e0a9a7d7c5a107c614ba76ec07b1db93eb621486010c9504f601e8091002a036209cc13d002e04e27d5c17d008e06527d4c44b09411a9e08281248d471a9c2e586a29f4f13442c184809f4b1d8c2bd80bb1e5e19ec0fa88b10ff7224c3fd4fa3894e127c05380ee9f4321cc7cfc8a51f3b20ac7b74f9b8c1e06727ccc4ef0ae13e5e04f80d49f2b1c1430587289b1b02ec6c64f938bc6009a7c4cf891cfd3e462e48f8f8b961b1a43cc81110f13e363038eca9f1722944158f6c9c1f185c30c8e0e831305dc01981ed03113e2674187551ca13e1e38288909f0b04841524f83813e03ba7c0c09f01b11d2e3b487948e8f1d1c2ea874a837b18dc0de4467870a119a404c8a110113dfe3a2874305be14c27bec2d30a613dee04f80d69ef305640aa80d69eef13743864f279e4e38da0f0c18103c2009a7bac05b1ead3dce15881aa9ee300642f24f6f8c4a3db61d783dc9d273a4c3aa8e5c9ed70ebc03383de912f221444b4f6984da0d2a7b3c7511cad3d960bf86330bc93d8e43487b69ec3167c2504f5f8c6601b40dc47db811e1f6c7aec8a70f713d6e43488729eb33d044224f57875e0f74047882b114a1eda7aac74f191d3d4e20383fb17413d460ef8246980b329413f8c049e9f17943b587070ae13d361d781790fc620ac0d5873307bd3d2e313864c9e930cac40988b910153d1e2a0879a91570de41c647ad91561eb444fc85d0b511ebe3d7889e9e8b0d4c3b947718aee1dc27a1c3ad07853d06452882a9e7f15742b7847a9e7b0ac45884f3b82ee06223b9c7630ee53ce603580928ee31d8c3b84f37875a17b420083c2806f09fc2f7803703153cd60ef80a501dd036e06d800d01bd1e8e3d185a89e6716241e4847a9e230de4788471b8e421c6c2f24f318eca1cbc3c04f2f86ba19ec3bb47a38722152643188651035119e0ef82530499118e231854908cd026e0be80410c1a0a640cd40998136002c04c47a180121e8c3d04f2d8b561e1c795cea310b53ca645087ca9e2b16ec2938f149e4f385c3a98e3c9e4b17bc0c44f2382fe3c8a3f0c3b70fc13c8e16781ba9e431bec20e86529e3f14941f84f1d89da13f42b84f1b82fe18b40dc4f0185be3c0278cc0a5047603ba78bc1730b0e05b278ac41b0a853c4e13a834a9e1b3c340774f1186a60e42787ce511cfe1d4c7424f0d803a04da77dc1551df504ee082813a9e170ea42df8172873f0e7c1a54f09876a05f40278026910316242b8452b914a2202244c483091214ac2b84f078c1e013c1ec482790b2209a782c135003a03ba781c8a70fb53c0638287489dff09ec18847e18a4e106c1f847ab8f561f82054c159015108b6118822d06953bf676783c49df715c419a81689df318c431c82489def160c22584c708f53bd6246848b04993bce1d38dbc9de318dc0dd4eef82fe06f2776c10902693bae08281349dd3047c08c80269dcf077c1264ee58b121412771ced70b553b860bf863903791f0644c87c090ff226443f4edf914e208a76ec63903753b6e43f88991049212e45c884a9db31f4442e47f7915a1fda76bcea510b9214643288509dab209c42c87de9da7163c23f4ed186c63b12767c823114e21d2766c71506b21dd2765c65d0d3d222e44586d49d93077c12446558b921d12329c6530b92195245bc5af116522463178744911722dc45c888a8f631ec44484eb986b63ae2760c3571d813b1e0c0818306953b160ef82189d871da41b8869b0efd3aae3b18eaa9d831d8c2bf87150ee93ab61bb8eac9d7f20543e8c8ad0fa1201645688049d7b0ee41dd85709d7719d40fa4eb98afe19d43bb4eb784da3ad60ef836906953ace0a9857f02bd3ac63b183010e2a0e343b98eaf9d4a2052756c26705793aae2bf877491871f64434c8a50fc52076461838d0f6b1ed440e479f8f3e21a42e34801912620023ffc8b90ffd3aa608280269d4f136c2834ea5915a22aa751c8b9116d3a861b482148fab22dc45c88128f670d440a98391016e206c0b085af8f661f521cac39506320e4a2d6c5af0a8a16b274fc2f506ee0e4a74ec667068a15c274dc451093d) (ReplayFast.packedGroup 6 0xaa203ecd2b1b723e740a08da7047a01f46f78dd70c4a05e41d780531bbe0e8c18b831505160ab411783df106221643f581ad043e4072117cf9d07460c5418b8def186a30cc2888dfb059a4074117816d06d60d2a7fdc7050e8508f6695823d1be13e8681583dc847b01dc6dc8f9d0c5a37bc02980191fe205046d3823d075e0b446fd8fa11f8d08f61d78c3518660c4c18a81b705160a541c2834b047a37dc1ee8fa19ffa20b27ced02f1bde34ac6f88de700a63e8403b8dd71fe20ebc0a38da71f3a22944108ffa9ffb229c4118ffb9ff63ff281dc5c11ed940e61579002810b0214695902f1be540de0bf8edca06b00fc04950339f7203a2818c4250131143627d8df88a1314242ab850ca05f026421c8df0a05b00fc048502b81d21f1441750298c5219327fac5670ac214ba7cfc823114e019c7cf45f1807a0242163c62500ce14da043c03d012502166f98087058e18ac04285e70be2377a2e2c5c50b823f6e15781aa9ae7159c29745c3876a01247fa42c79bde37c48148de71bbe022402d80850b82170c1d18315055a3f6c6b982c71bae14dc8014fdb87460c5c18a826d055a016c61a8c331f6e369c0a08db9059e0b2c6eb82092006096c13287ed043e1b2437188111fb637da814c085028e369c7fdc4f909f63fec6f65027852a0c5a812c21f0d6d408e22584a49ee705e47b950218cae19fa80fc16301ad407637c8262a037143c3a34085811202146f790179bbe37c47f2c4211f931be43294fb782c63f2a7a3c16302d937d631583b708423eda163c0f11bbe364c06fc2331e35021604282c7005200c40168fc91bda369c6ef847702c6082c06f48878bae176401342c7910e02142fe862d1e8e377a042c0851bea0b1c443c8871bad3d361d782b91f8e400c44dcfe51061221e6ef805b1f3a22944108df100b60ebc80b8de707460c541568f4d20050b1e1638dfb0c42016c1ed807f0c5a377c78d8891043e226c6fb88310cae221a163cddf0c520b1c80cc5fd1e8d403e1db85fd0092105c7fac47707b10b1e1638ff51bdd11d623a846b0ae13fd678f8df09fe7180480742c7858e37c27f0c5a10ae10b1e7fa8dd71bea377c3148ff31bce0b1c7f04ff39fea375c7f883af00b2406480182ad055e3fca80cc7e5114e208c80bc147202d3d367a687eca00b0eb41e24f1f876e18a42108f1e9f433e846f3489b912237dc1eec61d1ed9021e6f983dd010d17c60fd864d1bda1bbc2f98df487bb226c8028dd71be2377c0e28de70be21bbc329842d1bda17dc1ee8df88a6f14dc3f643dd874a0f72802c5e70c5a193432890051bda17cc3758df4a00b10b46f84ffb8bee37e27d8c77b0f25226e2f8901511353d1e377864c85bb0b5c16e834a913717046f78ffb1be1186e2e08f748be337d42f98ded0be237e427b8df0810f37cc30d8087200e18b46eb8df11bbe07146f386ef1e8d21ae453886b0b8d1cf631083af1f8e1444418873d10b2226a7a3c3a50b7a1e621eec77b1e8d021e0438df083f718ac20b8f5c810f021c21086530df2377a043cdef00b637d41ee8de72032375c0fd80871be237d43138df70cae18a46fd862502f20ebc7b7882d114e21ac41185c71ff21c0c7d841fb9bbe37c47f890191bae016c80286011bda07ec1d783c49f3f20b47b742c79fe2016c1d78c3518660b4c16382cd1b7205046d383a3062e0a541a580a11ae640143008ded08ba0f0c0fdcf9f104102860228163014207ec06a501980b60ebc0bf862d1e4606ec6dc82d11bf63f1c41688a7104637c41d78ff10282405e7fe8da687bb37bc02d83af00fe07146eb8ddf02fe18b40dc8891043e37dc32b861d07ba20c4443c859110e1adc364864d0ca6180421e85bd1fd70ea40b9461b9be6186c7f590158dd618ac809c5fd0c9940460bc80591ee7188c7b9500f882e192a806c2d10375402e2fe9008a00f17f480350098dd6192a803c6eb0c993fce0a38db91b4e14a409d461b9be637d47f5861b1be13d7630086508f773d74411461b8c560edc21083f10a4e14946dc8dfb00ae3fcc3de87bb1022216444487eb0c36375c0bc8623057206aa30dc62b076e10841f885251bf605fc0dc8653043e1b243608df70cae186c35b4feb9bde37c47f58df2a00b1be4326500382f218940d550018c5a3c8a7f5cff11fd637ec7ffc6211ee93ff627c8ff9878a37b27f5cfeb1bae3fd67fa8db91ff20b440a28de69ff73fc47ba4ff98c5a3fde0bf81ba9feb18b40bf82df03753fae02d8ff11fd6023a7f8c031005a3fc27f9c08f028200c47f8cda709f237b27f7c02d1ee91d261d781790c4a06ac1ef82ad0a1e1d227f6c8311fca06a27f5c7bd1e9b20444198f6e912308d478d47e38fc622447a68d2a9fd30fcc04c4fe389b614e27a6cdf1085e0262448c7e3112237c427c8da7028236e46ef8f4d1bf61d3c7d8c4f71bf13d361d18e0f85a60c52448c7e31bce051c6f884f91b4d1f8e7078fe31bce34ac3f1807900ea3fa46dc47e39c1e3f8c6f38d2b186a30cc3f181c91bbe375c1d180731b2603c418a8d73035e0b24161825b041308240fd834a8fc737bc30b863d1c1e10fc6f68d2b080a00c41d680530fc601dc6eb8df1112237ec7a688a510420f12448c529105716f42a147e39bde185c7078df51fc6379c6f68d2b080a00c41d680531b723fac6eb81791122)) (q (ReplayFast.packedGroup 6 0x168c0b950758c4e17f436d864ca0e701bc048507188ae3cda837c4591f3e0f027accee11eb21302836c6e31e9541ae2258478a0d3168c0b75067874a1b9c131506580d60242831c0631f391c1e3838ffca0c31604282505f874e05d27ebcf6d0d9e3f5a82ec87320b73d04770505988963cca82bc11b021d3dbe01a8f6ea0ab2b0c0968aa8913706ac44d83de8013002407450538086414630083d8a09f18a4328504d80863eea825c0391fa93dfe1578f7ea0931b7c325504780da0252822c6291ff53c367868ddc80131f14004503f8a0a159c23d503b889611ea81cc06d1e09400e3039016889f113c054500188b23d0a7eed03b1e853f6e7678fa49fa33e942f6803910ea3f1e76f90049f73114c2524fa58bda19127cdc63107e13dfe7708f7791363c8a7b7c4591e6d3c967928ee09ecf181c1ec4f4d8e1a1792798c55f0ace1282797c0e91f7206a2792c8330fda06a2786cde3038e374a782c2351d9b18cc0dc4e9d8aaa3a7275dc59f1f513ae631c83f09d5b18ac1f84e9d8ab212823a4c0670e9137e631b8f7e8f9701143e543c3875a0f0a45cc61d1bf11cf6032873c915b0d747d248a780e23c12452c0711e1922863b68e9c91330d7475d429b876a0a6a449c06901211f0e31387c28b8b018c2e24885876a3f4243dc0671e9921c61d78fc690df019c81c486d8e9e3d9a432c1771e49218e3b18f2e90b3166c798415f82a6057a3bcc7630ef106360bb818c831705dc0c5416182a605820aec15302b90efe1d683be87830eb41e043c7875a0f1a42ac2ef1d5906b60bc81ac87bf0ebc1ef41a982f206a20d3c179034d1e0e3b287828f0b1d943c247818eca1e02429c7631d71207e3b18ecc8eeb1d8c3ba43e1875e0f823bbc7630eed1e1e3b287868faf207c3eb47c9903e1f22421c86510c520ee43288429023219441d47cd90ca1f323d4c8110f511ef640887bc8f4f21643d3483190b220c2420c893108120e644988388fe7224c3f947c791261f1a41bc8a1106d1fc645087f0900722b440147a5915a1e9241ec8ad1079196e45c865a8aa722e42a948079172201a135c88504d5212644c88488f7f229c3df479d914a1e7232dc87b0cb5171e43885c6901f21bc2e3480d90da171a2a9c8530aa5200e42a85528657203c19547a5901a0caa135c80304d500263d280088f3b1e7400447a78f4e00223d4c7a900110f7603083dc9ebf01ac2f84f2380ce400a78cc17d1f353c1e0bf8f5e9de31dac7bb41898bea0622770c0671edd00de0e680369d8701dc79147e180f21f82755c0731e31043e0ab810e8e1b1dac38641e9830207a20dcc17f037106de0bf81b682d305540b4419d82fa06720cdc17d0335065e0be8196833305f40cc41b582fe06d2333c76d0ccd0fc61db83f084f3060c13c419582fa06523bfc7690efd37ee1af8eaa87b30ed41ec4df180ee3bc2447c635111d37b603b900081bf01cc06f4db980f63b82695c3b51e0d30ce2c78ec2853711c41ec407d9a560a6c035809100fa30cc6dc8ded1a5618f4021853d087537b6695829b1bbf01ac6ef80909bcf136c2974ddf801e04da6dccd2b053637c42118fda843b01b40bf82330371085e10b83310439369e2ac84a4986b1b0437f4c33813234aa50cc0430832025a3f1c09d01d11f2e0b18125003a0352286c42301310ba621183b70a4a0ba2166c65d0d390a6e6dc829b1b4e050c6f38ddf07463f746f8429b9be214346f3829b1bf6377c6958de71bda00fc088807f00fa30d461983a3029e024418a83170f9609b416688a1207e205c42f85ad072a16f437987e31431410e0368090a083010c21d45c38c0e170a81fc2631d6a099275bc3871d6d40f602180909bdb37b403e502f80da37ca3f6c8110fd940ae1d283169f3b071c7ce43c3806a02ec1e1501d874e05ca80bc44b08f9403603480929ffb18bc3a14f5b9eb619127fcc65d1d353bc60bf82df1de13fc67ec86449faf3f5c3224fed8ace14e27efc44b093d06ee0bf81bb03720b0c1164df382fe37ca7edc52710550f161d685ed078934ae6958df09f330ea40ba44ff89fe3e620d5c17903553e760bc86191fb537b62f58dec9a5734ac7ef8dde9e5b0b3c18a4df982f20f741138fec9a57379c69581470a1a369a6f6cdf90bda13dc6f64efd81e2023a0dec07702fe0b7c0de4edd8c2e3db26fac17f1be9215e0758026909b144c2a9884d1142215a14dc07d0e9e37e414d8df7874e0c5a6fac2cf1db9143603e87550a1937ce31b900c9bdf197c2b84dd7875a00c477e48798f7a21e4322407d9be601f41f986531bbe1be46f94d9380f237d2275c4eb0ae12d9624d8570911f0edc03c852d07e1208e2c485069017166479647c38dc6193a2b0c15b094f0e240b644a3894615842534481914a1f0a1c9c04301250bb645c880b06550a2e2c4848080fb37cc80b807c847b0e8c132414b8c563fca03ecdf3205e01f46f840858ba6193203ecdf31a563fc40428f9d047a375c6f7862500fa377c0388d93024e05e417683af00a60e8c18b831504da0ab4145811102961f2c450888f102e217c1c981ad1ffa1f921c9cddf1be608941138df70dc616f436b83930b5a2d92145c62502f20ebc14581ad0fca1fb44538811104620cc1ee8df70c4e1b8c32685e70c023fe2145c21f044e37dc31386e30c9a09742ff822f86d2) (ReplayFast.packedGroup 6 0x3f9613682e49f6f17dc8514295a1ca39f2074c0371ad2016402a8e1301be367a001d0eb1d1600dc6b48fb71cbe000c70980df1b3e03d40748e91006e35a406f8d9f00aa02fc74b82951ce600c404787b71e820f747f28e7c852b00dc6b484f9028e36da074c0371ad2100c1fe8e7303f639f2001ce5f017e3a5c01b8d6900b2187c14a8d9f01ea089c0d487e70f8a03a40018f210806051c73990d11d210a5674b861f1cbe02fc04f8295217e436c73e84211d21436e74b861f006e35a402c80bf1eda3dfc4198dd10fda01c40d4821f01dd42fe04f80371ad2016486d90bf00e203bc73e821f1e49436e0cf8e5f1ba20b9c86cc2af16210a5601b8d6907fa0a5473e4fb787463edc86d8e129f6f00dc6b48e8b1bda43641028dff005e02fc74b8d0b1a123c846cf809f1f6e37440388315062e03bc16582c51d6943be01b8d69005200bc0cc8dfea1bb18047394f218c3e016407a81bb844e023c7b181a8817f3a5c01b8d69017e3c8474a90ef037636440238dff0382072c86e50ef9bda39020ddc1bb1c8141be86b8dd083773c8474a8029001600dc6b481bb1c2607046ff804f009639cc6db8fa11cfa43ac8378e8aa1db3b7c1e050eb8df63a44874c4330ca514de29b81aca1cf20c47b650e5891a367a813c62b084219427d0c0371ad2050485f8dd0837700dc6b480df1e36367c10f8055013a03c47d08e7d0c5a00dc6b48d0b1a1242fc6e881450282397c6db81bb0746409a85fcd931d213c8600580371ad207240e881cf1c26397c7208dff009e012c0238e731b6e36442028f211cfa016c85f8dd1059e06d410f82331b3e02740788fa0a17f00dc0a08d689e4300dc6b481d11cbe07247098df5072f05046e840bf9d2e42fc6c88397017d37b61f980371ad2194c14a86fb1cfa0ff47454397806e02346b44295806e35a40fd8f211ce6100c74540e7806e35a41fe83f91d1639cc37d8fac817f00dc6b48d0b1a12020c04480bf1d2a0e5c6ff81c10396384c7208e5f0c5a037c6f68d9f1ba202740a08db707460c5c14a81bb00f639f41ee882f0f8a039a1cbc0371ad2342c6848603033606641b4822d1ba2439470981c51cbe39040fc8396a1cb01dc85c4397845a37446858d0905120d2c1cb82cb062908b601b8d69028a050472f82971b6d02fe01b8d69011200ac6858d09039207440e78e131cbe39046ff822d002e01ec03b80731cfa37446cf8141013a0f746db882d052e1efc0ca812503d6056c05f422d840606ec2e4819b03320a240fc822d06960b240da420384060a4c0ca50e3882e0f62870c6390371437e0cd8199052607e41a550bf806e35a485f8dff039e07040e58e9521bb384c7208e5f21b737b46e88fb7806e35a40a08fb71b6d436637c8264a17f00dc6b490db1cbe42fc70981c921b1436e01b8d6903a243667208e95040a432285fcd0b1a1239042e5d0bf040a06647d585c90b960a240dd822d002a06dc0f482c90695435e0a08db6a17f0a4c85f4fe788aa3db47f38f429d9f3d0c7678644a0b7416c70950d5807209fc0c550d38bd639cc27b8e98a1a313e46db50cf8c1a066a866c5c90331432e1b48ec4a193180c0cc50c78bee00e48514fe189b63f82862c589202d430e41487ab031500de01b8e40a18309fc72f505da0ba191285fc20d032941263139048a17b010404950bb8082085a85cc62d0c0642d67fb81b903363adc0cc50b18c1e066a7cec339043100de7f48f9d1c2640e474b806d006e367c8588e7d00c20f74416882f1dbe1f1485a8d91013a42e474580f301d2087c78d8e951ede39cc0219042a1733a4485bc435013142d67ce8e1300da00f404a90b5086a3a4285acf9d1c2600dc81c90b1094542ce3078198a16302642118e90a15f08140cc4f9d9f3a3a42856c3a304b53e767f48f9d1b6e02642178423087239cc73e8e95007217b485150ab831637fa854c1eb040a37fc0e18864a14f01040ca50a18b42408a7cecf9d1cfa01bc748842320693e7601f90431c260264748842f1ce610e474a84351d1600dc6cf80610c2e0fcc7b6882d1dbe3dbc6c888330fda00fc816806b1ba23e7472f90a1038637fc10282970329428603086171eda20cc3f681a91172087c8338e96a13f1684297421d884a025201bc069213e01a4048821d1c2602641f98037005201046ff85fb0386428474a50a39f3e401210ed0a31cbe02641f9806901be08741198e950c2618e40da90951cfa0b3c6c88dd100ca3db441683a31dbe098c7b784cd1d15428e01b90a31bfe4296034908ea14707340df8e9501be384a01bc0691d2200dc7398043085e025201bce91112602641f98423087210d473e8e951d16185c01b50a1884a40147cf8e7ca13f40f4739509d874a07ac132509b80d240f284cc23301dd425e23884d8a12b01a42f84037808200fc01e8dff1b6e36447b78f0110521b3c3d58e971c8200dc11c90671cbd424e22c8a04a12300ec802508f80820242846c619039206a27eec6930dfd3f6e81d844b0aaa127a766c2431d993c067ed8f6e89d713d427548478c6e3c02422c03508b22112401c5a910062172422c4c3108e211476f8f411fb9422e13682a0a11318dc0dc508791761e1a842c1e70bc9420e2af8567094942061c48172a03f112c229901ea0ff0b3c09c507d8aca15bc250507b8ba61a7283cc3a720ef))) (q (q (ReplayFast.packedGroup 6 0xdc11e8d688407023c7e387b883f317bc27340a1800618cc01b8d691a16342411a80a1037206dc00a800b04ba1b8c74a81d1039e397c6ff82c90586080c1a581f9053b19940f4425d800608d43198f8f000608d431981b9001606dc01b8d691a16342405f8e9503a2073c72f8dff05920b0c86f40bf9e96000a050c003046a18cc6cf80bf1d2a2244371807b1cfa0a5405087b91e063d2c00186e3006e35a42f386030bfe37fc74c802f1e76062c14081eb1cbe0e9412e4295806e35a41f983f921ba193a05fc0031b3e00dc6b480bf0142101c1ff82099d16122c73e40a1800608d431980371ad201546858d090a3a364414a8dff005e023c07a8e8b0dd243346e880771d863bbc72f82db05aa051c1048db704c202841cf4295800608d431980371ad2342c68480470372172c03b8e5f028a374211ec40709163a2a05fc0371ad2367c02a80371ad21edc7a08003046a18cc0dc807b1cfa0ffc76e400380063bf472040039d2e02fc0018e95053a11a46ff823d0bde185432286cf1d1600dc6b4805500b60a5211ec51f1ba20a7411e8d911d2e000c74a8615017e00dc6b488771f8a14746cf807110f2016402d90331c2521e601b8d69017e08f46c8829d10ee3f1428e8d9f10e63a5c0018e9508d237fc2f784f110f23a2a77ec0371ad23a5c05f80031d2a08f46c8829d08d237fc2f784f121f5147601580551df911a614e80371ad208f46c8802b00063a5478a87b91dbe11a41e2c3c51ce511b60a38e5e88d33a5c0018e951e161b3c7458e910b72147c6e88d0b1a12109c695846d08d214742a14f0b9d223c547e288771e1541be1d482629e2b147c6e8829d047a364474b80031d2a185405f80371ad23c54029805900aa016c7098d9f206739f42468e8b0d9e3c047398e910a4e105475c4f15853a00dc6b4823d1b2200ac05f808f01ee43f228fc0371ad2147c6ff8145045a3c52815c29903353c2e14e8e9700063a5430a80bf0c8a3e9486948799e820a7474b80031d2a18542468f6d1cf9147e0018e951d2e02fc14e85ef006e35a411e8d9100ae13c487e451b9e163902278c02b0c2a03dc36784e790f2023a14ec29d09ce374214ec23d1b22000c74a80371ad2101c74583ff1cfa3a4414e8e970fc218e42468e131b3e0164113809d20663fc2273c0031d2a00dc6b48e91080a39cc0a090d087bb147c28d8570853b00dc6b480f121c908f60018e95006e35a411e840707fe10147458e7d1d2239cc27385c909f21f84837423d80063a5414e8dff0bde13c405f83dd047a1ee4781818b04f60c1478ace412056397a1eec0371ad2014c02c80551c26367c7c182331c8108f627880bf006e35a40478e4100063a5414e8dff0bde13c411e8e7d1d2e185405f80371ad23c5474586cf01ea19146cf887510e601d4781886910ca062c0f5827b0f9636dc0a081471ba2397c7c18df507b93c5611e8e7d219a374478a8e90a18701140b186a704f6430c80250cd806e35a40a081451b6e3a4472f8163213b16ec1d18174853b13c411e8e7d017e00dc6b48047053a36dc86a8d9f00aa427404781411d2203d46e88e8b1c821f8410290cca13b43546cf909d1c814356023823d1cfa0edc0be8075013e009c14e8db7006e35a46858d091c8208147c08f970b222d940858396853b39046858d09040a058c05087cb053a0a341a5839b02d9427601b8d6900aa011c0018e951d2e1edc43490ff1c263fc6113908c89e300dc6b4802f006237fc739860f1c82081487744e788260a6a11ec0371ad2016c74b80031d2a185405f823d0052012402380451ce637fc6db85ed1fe23a5c0018e95006e35a402d861521ce000c74a8e410d9217b405f87df21aa219484e8e5e87bb087c8468e12847b00dc6b4805b1d2e000c74a8615017e139c6cf88b907ba384c41688311e0621dc2788e4121fe37fc2f78865031619140f583050d9208f472f50ff80063a546858d09040a06642e5860d1cbe3f663aa8e9889e30f6c25180371ad200bc0188dff1ce6183c14d84271d21139e6858d091fb239cc2788e8b09ce3a42278c0371ad2016c74b80031d2a02fc7eb85e70bde37fc8578e4089cf13c42738487092215c27ebc6151fad3f660018e950bda00dc6b4805b1d2e185405f8fd90c8a1b3c87ece4121f73c2c74550f99bfe17ec80240038006390287bc5fb1e863cec22a81eb1f013e2e7c587d8a1eb1804214829aa1d70d940b4429b80920a6a5b2c49716c942fe0b18f969f93180c6f6c29703350f0e14083c28377187c01580f103750f0e2fc818a8007000c7e440e987f23db2001cded1bfe000c1e18e8a80070fcc01b8d690006364401580e9017e3a5c07b808f0f723b7c85190f51ce5428e2fd900087870fcc6f68dff006e35a40018d91005603a405f8e97085210747398e7d0bf6187487b8f8b0fb220841e18f3a9bdb00dc6b480031b2202fc6f690a30c2618ac73e90bf21d63a2a851c60321463a2c37d864ca1ef3a5c30e80371ad2000c6c8802b017e3dd2851d0a31ce600dc6b480031b2202fc25590f181ee11641458a04a14737b430180031b2202fc74b80371ad2428c8788e8b01ee280c87ac4171cfa43ce30e90bea1e31bec86dc4290c9d428e6f680031b2202fc01b8d690c2618ac73e90bf1d1610a485150bf805603dc7ba50a38df6194a226c44d0ccd) (ReplayFast.packedGroup 6 0xcae195845e9d2b190c3ae4e918c6606da745cea30f0d39f613984df021d39ce0e08e069cbf1cbc3c24e418426384e304819a9bff190c36c4dd189b614c2527c81f149d36de1f585e49b3f1c3c1524d9183420aea6b4c2fb1c31342e0398026915f1abc448489b90861692448c88b0f0d21461c08a88907704540af47cb85521efe19f82148dd30ce410a46a78eb619963d788bc89d313a42b845cb8e761e122e2c12d0579146e1bf84e78e621e12234c46908c111b63d788ae88d321043e9439790a22302195c83b11650c4e3068196858f22c44208464852b141c281825f809a3d9a122c04b032908b630181968457180c0208198841317fc16540bf80e23aa2050c625035100de2f7802f0f721edc781886910ca062c846835503b6186402c908d017e06aa001c0a10006127401b40bf84ce0df41158801065500de01b8d69041237fc0178003014202fc73e8245045a0a543ec8f3b031607ac13d825f1d1603dc6c88e410f9608e46db90ad2181097e73e8245006e35a41048dff005e02fc14a87d91e7607ac00180a1058e097a14ac2951cf908b61168e7c848b09141048dff0bf617bc7398e95085a3a42116c2091bfe000c05080c11c26189411680371ad200bc02c80bf1ead0b2e31386df0c99091600182451d2a1b7c1228e950a363a2c0018627014203047098625045a00dc6b482091bfe00bc05f864f164a179c3008e731eea12dc44842c780061ba47204245841237fc2f780371ad200bc05f80a10006091414a87d91e7607ac12fce410472097a14ac22d058d09161048dff0bde000c05080c11c26189411680bf0d924172116c0a1000600dc6b4849d1cfa0ffc74a80030c4e00dc6b483fd09ce0a52104c0a1000600dc6b4820907e6127473e83ff07fa3a5474586270c060896370864e8413000c0508209093a39f2104c209000602840608e13006e35a46858d09045a3a5430182251b6e00b41898245072e3744234828905320a4c74c846d033217147ea8e73076a07841a582cb0269171601b8d690c4a016405f882110d23d0479183df055a143c09f446d806e35a4016804f1f6e39ca234c22d1d2a180c0cd804f008e364473980030c4e02fc01b8d690c9a1b848788e8a872f00dc6b4822521ad091618980371ad208946db822d1d2a180c0018627014208240be8d0b1a12003c0cd828905320a4c1cb8025003a042c38685e50cca0d2c12280ee862700dc6b4822508da36da112c22d1d2a000c10480a10182384c0258fc9044a041431280371ad2016405f81371dd6143c156889a858f000c05080c120b508b601b8d69045a397c0a38db704ba3f62116c003014203047098625006e35a402c80bf1bee08b46e882c71e4606a4156821f114d0b1e00180a101820b1c7094209806e35a4050807500e239f46e882091d2a0ffc112822d1bed0b2630784270535089600180a10182384c6e880bf1efe397a104c0a100e237440058603045a066a05fc0a1000600dc6b480c11c26070405f8dfe818301cc76640bf800600dc6b481c90b963a52050c0371ad2028470980bf0182070474b804b1bfd03060608209006e35a46cf8055044a39cc0188eff011e1edc43480a11c260b240d58e41055a0c4c74a85ed08d20e8c18844698182082401b8d691b3e01541128e7300623bfc04787b91e0602fc13d829721550c4e0508e13006e35a46cf80550412089473980311dfe023c3db8869059206ac15680c10f723c0c05f851f1bfe0c4c2fd827b03150b2610480371ad2367c02a82251ce600c477f808f0f723b7c2e090048183397c2348209006e35a46cf8055044a39cc0188eff011e1edc7a087b90f7e02fc0508e1302b6058c6c8809d01821164745800309160b22234c209006e35a46cf8055044a39cc0188eff011e1ee476f80bf08d2012c87c4469841200dc6b48d9f00aa089473980311dfe023c3dc8edf017e17142348dff200a0a7c2fb8e988b8b082401b8d691b3e01541128e7300623bfc04787b710d21ee476f80bf0142384c3538dd10b8a401277fce911b3e00dc6b480f11b2202fc0b180f51d163bf62dd816e841308947398003006e35a420183f90411089605f84f91d2108862f7802f0c3201543dc87b71e0621a4432818b211a06ac133835504420894777c2ed0fea07d274bc0bf0142384c01b8d69038207140e48dff1cbe3f2474a40bf806e35a46db80bf08d90f160238198817f36dc05f8e90847b3bfc0c540bf817e3a5472080371ad200b40508e131b3e0154001823d01e203d46c88e8b074616ec37483c51ce610142f68e97083639f4770882d10663c0c3f690a9211a087c1304e978006136424584551cfa22467cf8f42878b109c84b423d806e35a40a08d9f017e3a5401b8d69005a01540508e13039208f404786191fde39f400187b91dbe374403c85271f3610541e24879874616ec0b940bf817e3902073c6e11f5902fe01b8d691d223e8473e80a11c2621e46ff81c10006189c0168d9f00aa1b8c07380bf21d2023c07a8e8a89cf1b8474540bf80061b8c27380030dc61ee476f80be85933b8473e40bf806e35a401680bf0bce180416448798006172e301906d1c81147e0258fc889cf0fcc32944698bf642421cfc60f009e42d2164d0051ce508f601b8d6907fe08f473e425d8096183414f819a81430284720423d8006)) (q (ReplayFast.packedGroup 6 0x31b423d84011e021b24350488798ea020c63e8bbf0ade15741da83b718da11ec2008459136a0636048843e81072efc2b781570aba05640418887004e0ed41db8c6d18e2063463a847b08b20fd44da8c7908722e4c07b88e0831b020c3ef818d0009221e04187df000a31e43808c7906660d140be82130bbe00142fe8bbf0ade1574443847b0dd61a82443c17d184e0ccc0aa834109f22fb427b8c8905520a1447c8975016e234a422c64f0dda31d23efc15702b2221a041c08318f106363769012810706345c9808318da2efc002856f0aca065c63a80f708061f7c2108c7100b620c4313849e906317f442286c90c991f7e00281970bfa40242b785650c4e18ac24f41978dda43a20c6c00518f210e40c686ed0ca506360028083032e31e421c8c6d0082309c2fd803f06660d1410985fd177e31d479f8459031a061c8138c7107ea17f42ae856b16a2142c3928fc10f4f174c3524197832e31e21f0cc091f5a31221e3c55d0ad644420cbc08318da00a45df83450676065c30986270c5a18ac1248c71078e2e4c887843918ea3cfc22c83f5163d0f1e1e38972832f020c6368029000a2efc1a28333032e00fc0258b930426309c1f08c850f4e1f763808c748f4f03dc20190f3214631c44148d930f7a302402b808e8dc30fcc210843318e243cc63a43e18bfa15bc2ae86db0cba1b84350843308f5065e0418c6d005200145df81970dc20fcc2108433087231c463a8b9300b603dc22c808f21da1ee20cbcbed010631b40028bbf190a0f840208b930e0231d420190f3032e31c2380c5fd0dda10cc32543e1810600142fe80510872192c3758004810700142fe804f008601346138b93010631e421683e120111b862fe86db0c950f865f68b930c2618b43158c4918e201640a08c090186143c7da82ad1e461fac41883e0878f0564078895081cf0ac458040c382ae04da041c1c1189218b463c842d0ca10016370808318da013c0218c27172631e400281cf038231f46248601085a18b4328400586660d1410c86e119022efc0418c6d18f2013c61381ed009a2fb40218b93005206243ee87df0f823f140738c7d078e31d422d80f7080e030c002808e878f31f461381890fbe3f140f681771726055421383c70bea31c41d7805b07fe023c5248113015a1e9a2fac7e103250f1e63e8c2703121f6443481ed1726184c1e383ff18e218e431a8c49191a01640d5873115e10f1e61381ed15dd039e0278c2719022efc0c487d910d201345f680431726004400983c7032e039c638862d18923c8c0a082ad1f6a30221e3cbbf1902309c0f68bed06660d1410c856f0aba0d0423e8c7508b613dc64482a9050a2d0a073c601184e32040c487d90bea05dc5f6819718e2039c1d78c810ade15942ae856b114232142f286570c3a1c020cbcd93032705046044083977e32043708333068a08642b7855d077a17cc22e847f078e07b46138c7900960ef42ae856b0106065c058c60d0a15020e0208b930326020c20283f918fa409c638408380962fb40208b93075a00a40aa8f431042445c4d78b1f14a2020c058910aa22f012c5f680411726055c0aa8141028e30246348fb5026e0c3429f8170878f15742b783bd08fe2efc6408333068a086422e8a76831b309c0aa8a4b005200fc5f68115031a0f1c3ef5115a21e33b2889c043222300fc282510f82aa3bf2886c55d0ad61412885c1130f39442666283fd19ad1c06380879ea1b70b3c7da48278a4a0b921e3c827078d1b8688486e092ff0edc254497182b203ba370c6e106660d1410c856f02ae0cec2ae815919022efc6428c2712fe07b423f83b5004e05fc1248c4912e2089c4a8c0ef17b51b861998345043215bc0ab855d02b232045df9109184e07b44bf847d08fe0ed4013817f189217642e88951038631f437090da92ff309c0f6815702b225fc22d845d18ea31b41da802702fe174462483d908562e4c0e08950a2132efc6408333068a08642b7815702aa15740ac817d1e12009c23f8c6d08ba260448180b711c1441e7b1808e92ff055c0ac897f1302009a4b9c3f91ee925c60ab815912e625c4013439f8c7201ec1cf51058532065a881c0bd02c14406340868b0bc943fe30386050a0543f61c78809102d43ee3b686630ae143e62bc883aa1e3136c29e8504853f0a7c12750ef83ca0932873c3b5077211e2872c59909ce3cac2d450df811203fa273c37f09cd3b662bc90cd1db216a286ec579219a3b642d550d78b5a03ec3e4c7c910cd43560b4850105150c7632383e9087507de067816883e707dc18e81f2a1a703842544fed8b423fb425450d18992408a866c35b016e05826b1ce691ac60fe473b4d4987ea100c6a450c18b92174c35286fea16b0f7425050ad869e3c2a127c60d0339092e12783390495218e2ba8ee310c542ae34784788fab1f543c250a99c3e0c4c6ee419f8d52067c1c28248836f18dc0db50978aee207a82ec1db1159416e271810ea06701cc0da4fefa06e128a7ecc88f1d720b8a7eac45301513f2630481989f8f04446cf4fb78af61dda7d6c2cf00ee3baa7d0c6af0f053d5e05581f49e2b1834304877e89cf16642734f0b83b607d277fc57b10c5203e3d3880e8d071a3434185e49cbf166c72f4ecd86f61e1228ac3970a29228e42188a29d531abc3c34e998ce60e3474bceaf0eed) (q (ReplayFast.packedGroup 6 0x55403a8071199a306c1d786251e460f7c0978a61145a02cc3d0403781ca2ebc01580f700122dfc0a88c3f01be33e420381cf0bde0abc62f805909e200dc04742af80122f94055815900e64264002421d846601cc782910a81bf00245f280ab043a317c06f807300a1087661f821d19720abc1a280ab0666086c0728baf03820f1a157c601076a03945d784ab0ade1574055847d0aca0d042b583f307fa0abc1ec8ccd19da228400580110c563c7c27b8f4c878f03945d78059005603dc255856f0aba02ac23e8155011e1edc7a089e1082e3b84666421d81ca2ebc01580f700122f9420190a3190220a406f87bd18be01640e0808e81cb00245f284ab0ade1574055847d0aca01a488b8005047208cc6818c5f093e0edc0728cb9090230fc2e08cf90556087407283c68b83187c367840103863c02240c15702b22e6a004c009175e0384255856f0aba02ac23e834502ae0ccc2b28159094212941db806f000a039465c8459142212042e080270082086a508c4ab0ade1574055847d00122ebc2b280e10942039465c845900de0014079815507e6109467c8f6f104a212426085a31f311706255856f0aba02ac23e8009175e159407084a101ca32e422c806f000a0edc25280f302ae05542b581590902009c01f85c119f21f0c4d8c5ff0a15170620089e0890317444d887c3080233e2072c06f0086284420c85d107b1002607084ab0ade02ac2b2800901ca014403d84a081cb002407084ab0ade159425280e1095615bc2b28235204e1282004c02b00aa03cc04e84ab0ade1574055847d18be05e42e08c1b01ca071488c81c1193e320461f851f0c063004240810300120ebc1d68ccd20da32e2072cc5f00aa03cc04e80ab1e5e340c157851d1ec60392157c4ab0ade157423e83fd080e100c6668cf919721804871800b000a07e6371814a81cb0274079805518be3cbc68185c1183600ac28e87b90f6e3b7c7a080e51dc2333464081f91f7e342467c41f9843e00ac255856f0aba02ac23e82ad055e0ae464f80031a1233e47b78cb920da30fc0fc86c90a4541b62ae856b1a56013c3078415200340ac0cd82970a0d342631886e31fe6193465c85e72001170662f802b00aa41b488e851d0f721edc76f8f411dc233342e0886903560ab488d45c18b8218643118cf91a12223c20b9001197144761fe8407199a33e46c98ceca2371edc7a081571dc2333403c81349e5f089c30f8f2ea0db317c07084ab0ade159488c81c1190230fc301906d09491206113906d1a05039624080e483f30704203861903f1446662f81c919f1445e0ac806901dd44462f481c90c89442e2b78565204e127a876c56f0aca0264211849ea1c315fc1af8776a1b71014658502780f64382804c15502d93eb662481c918f93e4e03784a0981f0ff487948f991f22eaa5f9c15502dd2eee2fe864e92e701445df897317b603cc63a910f18f125ce0348b9312e631e25d1c3a702d92e7e1db849e9423055c0ac83b50086009a4f0ca1b13c202f45084b9b82fa01040134b43868a0cec0ac80ef093a09224a8c5fd0db6254230dc08f0f723b7c30d8f42960315bc2b29075093d05c60aa817095e30cec1a08f1f1b260b92528c4c702dd29262198502941b012c2854975918606a24adc02f00562eea14fc04b053d2546313864a87c3122c47c840507fe0f8247ccb9f07ee2e6a443c887080a101c6564887974610045cd45f5817a28322edcbf3027e0504607450d8bb61a921f0c48b19510ba602d83de832719747b2408398da31d402bc607110d01460418c7d177e31e4174805100ae31c430b81931726010c0208c6d184e0fdc0e681c3221e31a46248c75205e3dbc86d8c8d104230247a080650a220f7a0c9c1cf03a207246138c691892012c5f690db0325015e02882e9010631f41f08b93039e015c613804b17d90f862868c7880af07440e48c69189237d40c94051810631f4174805118f200141a2833300ae0f845c98405080e0ffc6368c7518e2013c026846f04262fb42fa85d30de21a821f0c04318da10048878c74827f055c293813680af020c63e82e905be00a463c8bbf0ade05542ae80570086010401f910f18da309c5f68c7508f63dbc22c88290f56062c08a8a4480af020c63e82e905be00a463c8bbf1726015c09f8973011d0b7e2f685ef18da013c613413f8f723c0c76f8029200a31b402788f9184d015e0ab805b00b2015c6388c491812149c09f82df059e32343a98c6880a30ba40148c79010631f45df80050bce181c304860518da309c644895b12a22e4c0288405200a20a43de87ab078631a44b9808f00b2015c1f0497382aa03dc77e8c7492a315742b5895092b7309c2ae856b039e2e4c4a8c03f0a150ba61748c7891a707440e78c691bda309a174d10f05d1233e0ab81590bc23e4a213c607084e221e23783d885d3020c63e8bbf000a0d140ab833302b231d4443802702fa05fc2e885df0426309c62480330bde18640e188d3119e0ba432288751e0623e60c584f909ee2fb41428c8885d3101c1fd8b9318e213dc1748c890e9e3232467c005010631f40ac8157110e009c2e885df06660d140be821302fe312430c8c270386234c3208c7518fa05f4613817f1892070c5df88f9172603dc46748f998fa05f4613817f1892070c217895a91a731d45df856f0aba) (ReplayFast.packedGroup 6 0x2e5c23b85c301ba10541088c36972f0aac61747ab8f56104a5c7c24301dd1eae3d58c7097171154239847718ea3cdc6364b7f810a00140f5821110ca309a469c15502b2234a3d5c05b000a05540ac88d3010a00140aa815916fe035c4b380d508aa11dc63a81eb042231b479b8c2710521eac4324b7f8c2e02140aa8047184e2dfc0248c6d05be185c7f34b7f81b607ac7c5886491a700a4469495b98e205fc0398f7502ae05640148031004e0ed463648d3806200bc6368c2708ee084406e4413882631c463e88d300562efa469c61707fe25cc0428f748fd717b47a1451d8cba1b7436344138a3a014403d88d300ea002c04280050916104c3f58c488827104c02b47eb990a256c028805312e628443f58fc5011e31f42028c6c9423187c0d48975844e2f6a469c05100ea01ec0298085000a147424588c3190a31b46248bdb18fa2efc20281ba9187104c06f451d8676014403a834500f6091c03c8019010a00146248bdb18fa2efc6048c750c3200ac2038f210a3a32143dc87b71f8a19743188edf10d221dc7b78fcd18da32344428c890bd6191436486c68f873b8c3bb41f99dae1dda06fc46f1a550216002808501be07e47d688c30556014403d80df03f2230c15580511f5a01cc3e148c398fa073c61347c383f215bc2b287c3095107e60fc8b928f87037c7d68633032e3b0c06f8c0918fa073c61386090556014400588d302822fb20cbcc7d03a231a206fc56f0aca401c315862701be065c24f40dfa00e18b406f85fd05560144005819b03f22e4c3e182990a3e15ac2ae85068f8731240e28c688557011c15540df83f2037c377c62d200d037e6248c2703822e4a042c005010a037a2e0c77b082f0e943c940858aca406431580850d5215bc24f8a11082e07e43778b7f0b7e0e943cc44178bfa081c0a8821d008e1bbc80c85d30d423cfc2628652810b41d40428cf0843b013c0a840df800a037c0fc8085174e33a40e88c96810b07e42b7855d221e037c3e1860902a2081c023804f08f60214450821d082d021637780850b8122864ba8bab171e071c5cb44178ade443c3e181510016159420b47c381be443c0fc856f0aca2dfc10e88a1172e230c3e18baa9143443c0fc80df16fe08742b7856511421f0c5d148a1a21e07e406f8b7f043a15bc2b288a10f871f0c21084a096ff2ebc5c58b8f037e2e5a580cb9b16022eaa4bac97516fd2ebe5d781cb038a308a5d7cc4d038230aa5d1cc9b039e30aa450c1d111412e6e5cd8c5b038230ea5cdc1c9039e308a5bfcc9b03923132580cb8f03862e2a4f0ccc907f232d24bac1d1038a316a461c1cd03a22e2a450cbab039630ea3e1c6ef0c5a2eea155c609042206620fcc1f900d605547af87c300a107e60fc82ab007e228404c8437084a2c023e1c3a902d90aae46182ab0f8610c488647c392ea0254034806f18f217f42b785650f8612a24bac1f912ea2dfc4f08c9696ff002c01e8051142318b480c49e1808230dc0df8c5692eb002c01e80510dde10e432948c383f2230c020897513c2326c61d81bf18b527864f081cd038e308a4f0cc2b038631324bac00b007a014481c89e1142225d464b4a11801600f40289039008207344ba8c3693c3305c5fe8143193525d688790ec918707e4450c8c3193631f44508c3b037e410c62d48c383f225d44618c49038e31a2461c06d118525d60fc88a112ea07340e19043189925d661581c72086308a4b3c4731ef1230e2f88050914301040a845c18dde17f435041f983f200f40059009074601420fcc1f90b8202423edc06920f917062b78565044112060aa8ba2878f15bc2b28051044301a47c941f98132024421a843700da315c0fc815118f107e661b81c319d105461038fc8825f1834815403791863cea002c005222a337a004c345066605540ac80d701b6011c10a40058ade1594255812f09420f1c0028bd10092002420c8fba801300145e883c700920ed40978be5006e30fc5bf8151175e00bc07a80551902170424087a118be00240478f210442340c0fc8cf88f43055c0ac817f00f6009a2e0c12f0aca15bc25584a0890304bc01b8c3f095615bc2b281c11902317c03d8416878f12ac2ae856f08f232e40978be5006e30fc0028bd1068a0ccc2b280b31ef207ac10a800b007a2ebc07a840300aa0f1c0e08c5f082f3c1425243c78bf600ec3ed8f3a825f00dc61f800517a212ac2b7855d02b2320405981eb078e01d409780ef197211e410f8239046600ec2fd8f791a06317c01e861f175e070402c89751e750f1e6408037187e12ac1578069175e01cc62f81c1199a12ac64082af00d22ebc1fe8071183605547bf8fcb193d0abe2b7856502b203bc11c849e825f00145e88049076a12ac64080b3006e30fc0ab815900ea03bc01387df047208cc12a8d0318be3fcc67c81c30d9e259a072c215016715bc0aa855d02b2036c06a804908f100de0028bd1008e05540ac8c81040a0352004cbaf0806447465c8ced183613e40a08c00800b12ac055800917ca00dc0598c5f00e608740024037806e03945d784ab0ade1574055847d07e6100c6958cb8816703945d780b3038a327c64080df87464022059c03701ca2ebc07b800917ca12ac2b7855d015611f40ab815901663c248498cb8816700ac02c808f0f6e3d0443487b902f215bc2ae80ab08fa))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc1c74c5786a63bfc45688b5064631363da8390989320544194c3f808e42ba61dc56708f130de1b4812101a605a2617c6731f6d30ae2bf90cc984f214c2bf88b72199308e18383949837085c10d81df04c5305e21a8d389813058c1504c018d721af42f24bfd8b4212925f6c36904aa06440ef82148d7f02ec86f46bb8d761afc2f24be58b224352457c381115d13c620384f090171d94405499f8b1a267a101c3fb0405170637985c0910f186488843e187c2221a5edc3fb1fad2f462008f00979b0e0475448cf8896233a074c05b01d120ee1ab883a9797011480f4bbf80e204da5ddc0591fe11d9e01990a28cb71d9c32d426b82f609aa5a1c35b1685172e1bf85ca92b7167c4ad470186be1c02377c5830ddd1476317851c8143019c0504baf8c1a4412423c529108d21c6032887097570d4c7584ba39d261d3c3a98e5a8643182419047a1876e1e825cdc04f21652e5e2189052971f01ec75c4b8b809e3c625bfc575096616aa5a1c57d220528462df84d8933f0aac304819b12eb047c0b4497186be15fc3e88ea502be3f1c6fd45cb8b36172a4b3c59b06f61cbc3ea883292b7112c26384a492a30d3c1c5461d8afa1872469c5990b51233e801847a917301a4125487b84de1eaa422c5970af216a2419c309072920c65e68bcb0ae10ad675187870f06154415a82ec905b112c619869b1da6085c305804f0e4a066a3eec5a91e561e123edc5470a8a0dec39785150f091eae124824d013e342a3a4c3690f7e0a8a380c57f02c11bbe22584c708f91b860b087d7116a1dda30dc61b0949188626490168c3b02e40b0461b9f0601d424f4321808e08440ce42c18c0a064a15fc2c106420afa2edc059211910762c4844b1fc1104e0ab81590f550f1e292874686771dec16fc5b90f21080e0338fd683773d6c0d44085898a3ea2041ccc519620fd466b402998f200a4041806f08460212041c0290106021488787da810b021c0284083805210bc21a8083001600f40284083810a00140aa815901060f1a042c3c707e6021209fc069094102166138c6d0076021206ec067117100a60148b92818714f47fe40838422035202bc01b1ee100a606e8005027e015c1018c8500520b7c0284029800a030c0dd8029027e31c404185c318da0216042800502aa056406b80d508aa07ac1088c270bf60cea101c0050376030c02b8c75005204fc638808300b602140aa81590c3a43cc7ba8f6d177e03d441685c301aa2f6c76f8f0318da084487b8c26837700ac4698bbe8187015c63a8005005204fc638808301ba02140dd842d18da00c4061862908261f7a061c057027e15bc2b280c3093e080c002433b9e863b5479d40c381ba06ec061833b085a31b40188057000a00a409f8c710106016c042856f0aca233c20e808f0f6e21a47a08749189212840148085027e0014638808300ae10742ed8c850c3a256a2edc159171d107663a8c7100b615bc2b280f517b63e0c24f821f0486107462440c380ae04fc2b78565093e021409f8c7100b6001401480830376015c63a80dd085a31b4018841301863234310833b1eea03d45ed82431f05030e646862102ae312443d8c090186143c1ef813510660ab43f68f228827323420980f517b601cc0388c4910f63022209cfff19190cee06e81bb085a31b402b8c75000a00a409f8c710106016c0428973177e1b846428627106106ee02b8c75000a00a409f8c710106037403f8085087a06ec0288bbf21e6321416fc627040715bc2b2851d01da12820ddc00500520b7a02bc0dd00ae10cc63c4057800a0374014805718da00c409f8c710106016c04281bb08aa11cc4b9861a8377001406e8c790dda176a02bc42900ad020e1f983f907fa020a09fcc7903760fcc09f807517b60edc01487a11892016406e8085000a25446428a11044e1f9c3e2820312e61f8c5df42038c56403c63684030fb906ee09f807517b60edc01487a11892016406e8085000a31e42108951190a06ec5df88d31e42080a09fc3b700521e8406e862b000a055c0ac8051004e403c636813f18f2312419d83411e3e364c2108c8d05d6302415c899e827f17f41f98403108900a606e8005001601440248c6d00520fe42018c7118ea31e431587008053037400286ef082631c4005802901ba0214002813f189231d44b38c851e422d0a4b3c62b068a0cec28e849d048d104e005800501ba021402d86ef1892104c313851d043e1072209cc49190a104c45c8bda8bb716ec26c441d8c4a3c92209c345067609244b8413f8c5617f4376841d0c95037603f8005082603741f985c3027e0ffc202888721b632a45bf800b008a176a09fc0dd082600141f985c3196a100c66d896719d20fe4664800b008a2ff40a0813f182d037606e8c7c8f5705f4023802685bf11dc7bc420392ce31d206ec0dd0f56080c16f80dd0f5602141a2833b0492312463a8c8518f2106c246897515ed2dfe4b3800485bf03743d58203068a0cec63a848d049a409a101c48b18e9037620987ab01ba2e5c0248b8b010a31b416f8b7f17b601541014b7f810a00140aa8b7e97170214002815501ea31b45ed8b7f893a321430a86cf1f4a21d476f8f0317162dfc06d4b4396862f6a5cbc41301ba2e5c002815502b203545bf8ed517152e5e7bc841281bb1eac209800502aa05640148031005e) (ReplayFast.packedGroup 6 0x380289ad1350541453605580bb02d21644567514b8c121a7a6dec1411b79452636186c50bc9451e26d853d0b120f2428151458ba61a7a8a1c33f049932d63b58cb4a21f011402382a6853b093412386331fed0296052829c9a2f443c68b80f101ea35e28a0c7110f3d3d6e2c8836b1eb544fe81685f102d1148e80e8522a19b1f4486645c58e66171289ec4db0a16141c29e85c2872f0e5c289513b89c615c2291c52302e544ae1a783908a472a3c895878b02de0ea489e913b155e2b8c3578522a27b44ac3c58adea27709b489cc7251da944ce2628b8e9b6f129425184511b6d44ae0b99133225544de1b58c8102de1f7c1b5826d225944d68948198a26709b40b7836b0fbe44c6640912f86d644b60b183c5a2520f14150512b95c20ea40b787df151e29ec0ed88ad159e16442258ae302aa2abc39882fd18d638847f08746a2530a8430682a4a24f11443525125854618247614fff86d63ffa891c08901f11f4e3e981f4856b0e043ff82b4a2430dec1c8511d875236a2881c30b0112053a111c37d1d46201c11182eca1ef01247cb50d59d5e37ea869c4bd01fd42b632086d8a0570c2c0a650038a8a1e1a7e3c6350e8934de31b87449a67073470347798fae1de2692cd331a4a073469b4fa18ad2156c2824d1981ee3462739c83d0f8e119407d844721a5374e7c1800b1ef5365e2f8803d205522864508de31ce6350a450c8a10392073c6e941b39faa1b1401381b304a135a6034806d048d326e19f828f04291f7e3ef817292e70df47d047df874e1f7a144c3690512365a450cd27038634c23efcfc70ed2326c5f98eb714ca326c1c282531f8e0da43c588a10ed21f7c13881831ec6077c0b785931ad225cc3198ff70036400c10a86970325400e138836903220a3c0c9877e9ad30da40c7900292e7094c0ef838508ce337c2eb88569143077c7648d6906d23d2c83a819104291f7e7b181df06d20d2c01489730cd2002410a80d102fa06443ef88a121aa2e4a450cec91e9622823efd0ad00da1f7c7fb50ad805219a42ae815903be3b24123849300d2439c0134b1585fa2c5264dcc9b14c9148e39882fd1c42148c70e4c9b8752326a7ebc6330d8d326e7e3839d0f16326c1368fd721aa2b7c321830b1c313f5e136911b1fae43da64dcaaf05f22a3c8568e011936440a86ac62d21a9426631490990e89436e1af861c9d670d7c7594fc79f8e05ca754c6831d5217927e3c39d02e60e9c7e3825321b644725c9c197172535a656f8aaf0c8635a288fc3f71ab544767e382531d921b043c8511b84da0b8288cc08b02993f1e0b983a71f8d424e05590928dc30d7c2bf86e08ef322d43bc4d9783fe0d2a6b5cea30b95345e68b8d6b01ee365a7e3cfeb1f8e436e86d90f714c9445e2aa85590951440e5329103155d435686a864ca22b1bdc36f84a2a1ab0da486a5111972a31ac0e88c7ea21f345c68980f31a7d443622584a8a2170d2c2b684a8a1b701b486d50e3811234e27e3d0e304da0b847eb8feb02de29947e3910b18d53f1e1b4826d1f8d442e62581c51729441679a8f830431440e04482f91a7143de044830b1a71438e7f58a8f14ca438c55750f387c643b62d0849ea1c7068417c8e00a1b70da481685f10122063c150833f042533b62d08ceca1ab06442ff82a2a18b18dc03981b89f8f3f1c64050c380d20244859c00d01dd42be25e86410dad42b60d08aaea1470e0472f50998b9a19327ebc36900d63f5c04850938b5e1c027ebc18f1fad41b61b4818f023a0a82755c0cd20d931a66348d951d560d2a846c0711e6942163168248a0db0da40b180c71d260a82829c71f0bc940ae00a80d6a03f00ec86150198e621e0a807c59b179930de2c88c3697db1a345f65003819a084a7ffc0ab1901313662688b4990316346404ff38af6116c3bb4ff180ee3fb27f3cf310a61316e1bb8c5a9faf00fc1504fc986a61dd27e3c1551f7f30241a54fa18e623e82111c2230f053e16856834f0fee3e127ddc3e508792db625b8b6c9f6f079c7544ced99da14c27d6c3e308793c26784861c9f331dec1534f9386a218727c5c3e3094521ee19b833f10f53e1640a83909eff060c7494f7188ba39127b6c5a121a10ad615a82289a13034c68443278afe1dda111c32704460aea42bc0ed10ad3d8e0ab826f1d691fee2bf835f0ff6057a7adc11d03ed1fee45b8dfa8fa71fec3e94f4d831e3dea79fcf8300163e02797c3c921e13c962c68ebc98130da40fe8c089e33086c37982128c2319240c886109db73b6c33f4117822e04740134f099d7e0e42780c58919113b561b58f84999b0da419f828d04250cc619f8331068a33324bfc3b912fd3b0e15182a51d73012c0cc47cd8f9a206a758c369024216340b48211054d3aa622886669d2709bc0134e5b86d23ad476382710bc9342e2c483c91876140a45cc06d117134262c881689a070aac1544cf9869607640fa4cf18b1211e2676c567093d337e1248cb9049902ce2ae856f016611f266dc0490889333676390850695332602390c8997301cc7fb4cb584e20d2a654c3b5076e10ea308c3cf0e4e184264fc58d02d12e7e1dc8b9e993701b40da4c97864e08a2644c3c908f13216144834a990304840b44c7d898a0a2a63ccdfb02221c3c2844c758fa21872638c4c51e6531b61b780d30431317e06990c498b7)) (q (ReplayFast.packedGroup 6 0x473a137c4df04dd382e1388e0a9bd710147334661888a37ac1e8876d0cc23a4a348c69122ad47ce8ab8794a3e3238425688dca3df0da407581df2196085402380d6a3cf0d440b04dcba3ce39bc1fc8e7a9b6b35846e581411b6947b60c08214a3d7479c6ab91e987ee35728f3c3ff080a398a890c353224147968878f80a3670dac08b8f7f236546d633480289bb337648da8a02a36f46dc4f44e039a7e071470151e38bfe180c15151e186f631328efced70ee91f762cc87dd07020dfc5424c9b86d2326a8eec3a70f2946f62aa91bca3b716643ee51d99bc238140e08d40a3af163c23c450d8b9a14328eac36b1efe0a94151817d022d474e2c884789ee33dc44f450579a560a9a7b8c9dd168627d274dc7a707e2127c74d85670ab21a94393850a84df09bc82b4ef19de21a9401387270236142a778c5d10bbe1a923d3c5c90f4d384639382a29c171c7c7784a238aee15d45114dfd824602426f5c44507920f3c3524ddb8c02140a279c00d001603ba274c4f309d137567b88e549a5f1f445a14d299cea39fc1ff8d608f970da43e54c8589060f741f6800900a10a4e1498c849a4b34bc6ea8d290386073c6924dd59a5e07440e38d249a5334a40e48dd49a5f34bc6ed81bf039634926edce0b0382353a697cdeb1bb607146974dd9897612b45024d359bfa37640e181cf1a69376669681c91bb137f66fe8d67038238428e8c6150c89381e8e88e011c0e074469851d1a3a2350c0e38d38a3a307240e28e18a39f17948988d90a39b077c5f691311d51446e03880732235472e2bb857515a5472620a84210a161bfc39386a4a387031c1b581551d8e470c0fe8eaaa38f159c225918f0a09471625d8b68a3870dac0aa8e939d8e3a4c1a551c1844e38ea8dfc6930992317a8dec559093d31361a98c4d1f9146ee6bd81ed1bc146e649889171dfe25228dbceff13f946d625a8b1ea36705a40138557021d46c62b384a8a35f385c6a081471b5546b66df8d41028236aa8d5c8430b5946a63d7875ca34f022c25d840a9147228c2d650ad895e42b28d2c4a50ae213748a4517986f6207472f4f8f9e96189c7c7432786be1f447528701064e02ac8bc4ecb8bfa3b2a8d1c66918bd468630687289b230bc46c885e4a16701a48598092a33f0b4c188410985b20422177c37705dd467601e8f7a802f007400b80ee9b23015c01080ee992f060c0118019026e0baa084c1090e1209e20d0c1a105f6325c6c8519b8b16140a332c6650eb934261b78d08a33316344bac36f019a25d28cbc0771dd9267e4cf8212a32b05a412e821299f302ac67c51858cea4612311c1550839187e30f86230f05464e1a68390a3230d4c3bb518f80923e02111cea30446154428d518d8b1a3f828c5d15b010d3d3e31a8f4ea31312c407f47a583b60d543d251878af6207a8c2c7150ee5460e3498c6c852316841488bfc91171abc4458972a30303340b4517f9d4a1dcc13ec7f70f4a07c613e81f0a2fb0dc41a54855821615c2177c2ef10a945ee304869c85e3007c00c80ee857b0bc415e51798cd2085a11fc23f0ae144e61af91388e171c2c27182789b4f15546d3517789ca1c328bac76b04ee0d2a8b7c34d22dd088e1338222a2e70f8c2214f0986a23c2270ec3a71c39088e3b28731044545c633486d4a2df0dec180838ea267112c11a910d226612928b6c6a904a145ae334870f0efd45a631585e4847f137c26e8278814b08fc05251678606429e0c390a6a2cb06bc123516385aa091a8b0c04722bf180c0cd50fd839e3862853cd39214e37726dec57f1b7a3b0242ad0fd10a945762bf883a997318b465c5139a1b622dc61751258b921ca2858c04f216144762ff8728a1ab02ac145438ba1aa0e2a6dec8b30b5e20ea6cdc00f002e02423bcc57f06be1de43804b15843208543efc047219d1c7602380450541047608e81728a4736046a580f11b350a4625483e309b104761d38291023a09b489c816e823b0ea41488523070a0db43b48bf31d8e1f7c58a816f0b2629ec38e877f224a0cfc138826f0e4605a46bb811d01762b3c34a915c8e47058c15582a68e3b1f7c1488b15075205bc53d85930a460e141b6876917e63b1c38e87230ef6457c0b1912d223a0cfc1378dbd1eb645768ae824d053a006c8a44dbd827a456c69c81351b79457e0b4829f1c35457649d8856a2b7005400580d8a2b3008400980d4a2af0db439291558b161dfa8a9c4cd0c8e0f9421f51518b1211fc2b3850aa29f1b048684291852205ca227c0bb01fd07960f280c9089d0a461d482909fdf180c2ff82a69fcf0f8c2d08fe6852305cc1d3829084973fbc125514d8a7a136c772c3c91dc944de302869e85230a440b9513583ca3f52898c18102fe0922761c26d11590a460b7913715c20a443c84e2188a23f8258ac30b1629386e70d8ddd03da35da456c36b22610a46291816f05221b0429183851c420cfc1248a6519be0c2c3168637115938861b582a5023a0a8c3ef8ec314ca43242e685c906161d14456ce1f1c421d3c70c42918a461b040b7836b0fbe29ec2918385115a0cfc148828f229a0934124807314ca337c185862d1aee377470c85f118d3073c69c48ad82de1f7c1b58a7b0a460e140aa8a65061631ac1a581d9115a2b3c7ad913502c60a7c6bb8ddd03da386c37886eb1c2a386407981c318d2) (ReplayFast.packedGroup 6 0x33da8fdcccb196e0fe45d651f78bda17ac65f51f58c16234a8f9c4b30ce61f0a8f7c2971f5506ee30c81baa2c70cfc8b1475186f615dc3a851ed8d5e202a8f4c35d0cea1f0a440c44b1101479601885f32009475621a80868fbf0a643ef51cf807e3ce28e3c2ad1e45470615688691e4545e61028b9aa2ef012c2844f6b8c4a3daa3eac37b0b361f54890481d903a3b328bac5810a0544d60c383031bb93f262b385590a053a9e0928508943f3a9c50f84ad14413a9e25d84b516cd286e25c84bf143537be2c3816891a7160429d8ea690f743fc34e876d1bdd1d461a988d323b621744338ea50f6a3f243a8838e84e309c48a4887a9e571b543d888608d0b3cac2d64301869a0c048bc444d8d0a113234ac6950e421dfa898c5970b513c6e0398f1aa10b421425151298702476a885c1630a150cee378833aa1f30d5c87c50b581d644d27dbc27722ed1b0e3618fb6a0f30d140148669066608623d5d1310f5540762d090b48f8715dc3e14fd980f23f62154c36b022e3dfc1544fef87a209bc0134fbf82ae45d2778c94f1ae63ac61c0891a9ae716646b985a89d17149c8e34e059b9634a46dbcd570802359a64dcd992382381262fc35d0ee930262bb857912111f2e1ad8160878b166453540a58b4605cc1d485a302e641a41e286b90d7a1b0437286df0dba41e405285a30f161f2c2258f5b23a6317c09084f707a64074456c199054d1f2e1d3836b02aa0e743e5826d1902048476a88ad22521c7c7558c090bca0d2c1dc83b7190b158c25047cb9d22381c758472789f233c2391c4f7054919862cc89fe86d31f4438080ab06d2086419f8970878b168c0b9839d0f1605bc1b58bf320f2407474580a50e46132426686f10a8632042c684db024216847df897f0e4e1c7c1e28eab03c6326c1f58c0922150f162d185430b420f148ad833f068609b4776824d190a06d47f18e070e5619843e547238b4605cc1ce878b02de0dac5f99079203a3a2c05284a30dfe47341db8ec719020484155872305421c3c302871f067e09b41268db91c0e3bc46db85429de319a41db83e50d06440477886610b2a16a442e8ea50ee229a2745d079014a4454210862b076e1bdc2d1901d239a420c6d3854302de05cc5f98bfd083a0dac090839d08a23fbc7458fbea39b158c2b684a4a39321742d551b18b4214c26dbc5a11b6d157e2af91b0a38f01e41f851c38c7217928a9c5070a0a1c9c85cc04907b141e62d1816f024247cc83c91aea10b2ff41f84ea99be214ba0f1c5e503c63aa282bcdcb20a7355c8f48d669f7f415c2854f4d8ace15642834ef1899a25fc86884a50946159c2ac845108a610841f3841523921bfc0918ef09d173b1c829489b913623026b9ce8b10b51d262cc8ecc85e335cc254401d803a003c06c40a58b460bc436e86c10d7a1ae437380a51f7e41e43a481911b2209c476a816e9d5705f48f64ca986d208547a6821889d3164c3bf40a599520bc435c86bd0d821b9436e9157014a12642d1879506c20e747df84e9016633c41e98eaa9f7f1c9c38f8d909e7f1d5464a4eab996a364274dc43f076a0f2c2f24ca985e21b742d1915723b90a4e450829318fe2e540e48c4a89370dec40542f1a0f2126c17884c90dfa124437886f7195203b486591ef001216340ef869106d2168c3ca8385196a3a6c8888eab1d63198452d90e514d53aae76481b11222473274dc0cd1d7a470a654c49b05e21bf483c86f70de213243488369220a01cc70386610b461e541b49105073a446c53587cb0fbb1cc452d47cb8fba29aa178d0790b46126c348879505e20964076838502de44c40ef824917da0da40aa81211902466465a87cb04223aac15085d719bd1f2e37f82150c5a42e47548681876e1a2a178c5a302de168c24d86910f2a0e7412c90790d021bac349866905e232047588f830e1e1c7c00d807100ea01cc88d86831c0e18ec3a38ced0a7a37642d6885b10ba3a8c75287711632139c59d46818936168c348879504b20da483c86ff220a01d48de868b0d02317c834468f9552439456546818b461a443ca825906d24414038801b05e213cc0b7839d04b20da40aa8c810d02326c7df468b8ac615b424f468182423fbc64087cb1daa07f41388ea90c8e0f64284850b0abe47da24dd079093612ac37885a302de455c0708c811d8602ac86b91f48cc315dc2ba8b3089d347946409068893741e42d190851e7e05bc8f986ff1902126c392868f23c9126e640836b01d603b48f986ff0cd200a43ca839d22621984654844b0d161a048e78f5b08960f2421f9153076e126c88091d50ed613a2654c7a71f02337c38e466199021634090836b238e19842e18fa10a0a3f841dd855f09be009c7ad8e9a8cc332a43304f3f8b4642140b791f30dfe04842c68c811e7e11dc7c1844b00ea186c21f855f0b42150c28250858b4647cc83c86eb210a112c2c4862119e2439c04f83d507923e5c09091fb01da3dfc45651fb8c363e0c2d08071105646b28fad1f50aee27f2842c5a30dd6455c3ca839d06c247cc83c91fb1f6e05bc898812119023fbc8f28f810e3e004c38e85e5067e421266fc33f04da337a8fdc5a31e7e47e60b78c8186d632028f9c6f3075247ca8fbc82b0ca2413c3158fe28f7f035c0c787bf0e3947d64f790e513fd473e2a185a1083a2e7c24f876b07d6))) (q (q (ReplayFast.packedGroup 6 0x2a61f980a91fd20b2428f8d2b242e230c37d8a0d07fa0fe46574a0d974a0fd45ce48c39fd20fcc28f8d2b01520b2490b8ba11956100c66186fb8b721bea112c62704491bee3b488c28ddb15b42ad86fa8a3f15b42ad86ed0a3e1bee23d82ab08f1147e7f480a90dda485c37d82c90096457c1a1851f04ba3b5477e48c38dee1e42376c6fb05923fa405483f309f2230c23886ed0ca5230e4618cc68df70b241f983350ab61da41a185690ca61bb46649161040a1bec87a8a0d0a0e0a942de91dc941b3fa405484f718e6230e5d483fd19b11bee16483f30ca61bb4155856d0ab61bdc23c46ed8ada156c37d8b9b08f61bb423f46fb868e15b419a855b0d2611f437d82188593230c7f480a907e60cd41a191fb175a332c5cd90b11a560ff461b921b19ba0b2427b84f9213a0a92461c0a91fd227141f98d2b10f2230c50685bb175128361ff85bb198d271690f8ba107ee2e72461c0a91fd221e419a8343138a2e841fb8ba911862e724e2c0a91fd221e419a8343080a0ffc6558cc711872e6c85882c9186e13dc27c817507460a9243ccf53174a0ffc661480f90f234aa164c2c917351f9e6658cb707ea33720d4ccb3198e0fd466c40a987e602a47de81a8815302a409d83f30fce32dc6958889101e21e2444c13b18fd21e62b6855b043a45e423e480f8fce04ec67587e7027602a465b860f07e60a6c4618b9b068e0cd410c87ed8ed248ca3f3c0a9080e1da43e28b9b0fda1d4c3a792030bb633943f38cf48fdb158c1db817d0ab61db42b683490c1e3d3c5cd876919ee339c3f3d23305911f8e37e87908f8b1dac65986b7248e330235bc7530e9e32442ed8cbe8573195c365867e835b32cc8fb833b197506a60be80a9173a183c2b183b70ab61db42b683491e9e2edc09d8bad175213dc078c74f176902a60be876b0eda0edc05485e50c62184c2b1855b0ada0d247a791c301e2100420285ed075a0fcc7de8ba517222edc5d9848d1706089c02f8b9502f248948a58bb10cae1adc441888910d61fb438181a9176a071c2ed8b98815303c4200840507e6014c7de8ba480a7183430485ed075a1234054805300f201ec0378b8917222ea45d88bb5170618642458bb30cae089c080924d176d04060bc87030572171c3f681ac815318341de855b0ad228342e483f10916123430686090bda0ef41db83470ada0cd42ad817d012e2ea45d88bb517062ecc74585250d96185432b8b89176e017438187c5015211fc08084cf02e605bc8d9819504b208623e2c60d05be133c2ad8569221605ba16fc76905bd04065c183ad068e15b45c080a9006a117404e8027138a040440740f1827603c45d683f31f7904ee0be860322d103c620183bd07e63374675923f01e204ec60c924d1a0240dc62e82b9068e0cf4245848d19fa09445f18227011a2bd209dd24d068e0cf41a182eb204e21e477a40f1a49a34042ed8cff0e0617dc1d683bd00f21f842938df51f36184c2468c5d19fa2f8c0bc8059044e04ec15681ad0fca1f9c43587c50cae33ec1558bcf01e21f8a09dc55b0ad204ec285523f80fe0fcc1a3833d0686327492e923f00f21f842938d011f3618e47ec848d19fa31741288be3038a0ac41138af4a4431dac31a9220904f40dc4138b8ea4bb488c64e525b993a32445f886d11fa149660189070a3871db43b583b723851c8e27c8722a4af13e467552558d9e321a929c52924a31dac927c6370e85319e62c85db18ca49343a78c66a49b1dac923524b8ac60ed40be860f0ab61db42b683491e9e319c2ed874f18c93f1e3b58fc6a493176c5da52478c6a14943a152458e9e000a921c5eb191546862028cae9f9b1d3c68742c9809e0d1c19a82c89baf186402c81ab055a1dac63785db1916375c3a78c8f18f61d141e38fcd18e5375e2f68dd68bb71dac3b491a085d30ba4902861900b231cc7e685db19153f363b485eb0e9e19146478c7b0d9218bc643879117b616e463b45db89ee31ea174d20500b221cc7a082e9190e18c476e8c7285d32eec5ee88731e82183c1da861900b206ac15685db043e1db42b683490ac6156c0be88a718163f340968c8f05d23d3c639501b8f6e3d0480d8f6aa4831dac3b48cd50e9e334c8d0c2992341109e1d3874a85930b242138218a47f0fcc44791faa47b3b7c8f24f778ed61d0c3a2850f055a3dda91dc14717fd3dde7bb8f6aa2d31db43b583b722d148e602382051f01452e37a914aa46f1db42b683490ac6156c6608cab076e3d3a91ac5bd0e9548ce37e82dea463051c5fd522f805600b45dc520d8ea6000a901c74f24064832916c02b01ee023a915c76905be4832914c45d1e85489e3738c62a2971db43b4914aa42718c49029212a44b1db43b486c90d962ec48a5c207229534462458bb28e9b0edc3b6876b02fa179430692231a221d3429292249a231d5468852258ed6158c2b487450a65488e0a28c18a44314943a6521f87fe1014655521d828a2eb290dcceb07fe2ea290cc7690b7a1e4290bcba9198e0fe465952158a621d1a44bcc6b17de050c60547e9912e1fa2909c48b195d484690883fb080232aa908ccc307ee32ba8fed1fd1931483e6498067189d48363a98c98a41731ac3a98c8ea413321c3678c76a40f18c464352058eda1dac0be83b50c1e1792901c4f7194948063a98d0ea3ff16fc3c851fd8ea6) (ReplayFast.packedGroup 6 0xf7a06ec0650dda0ebc054876d0ed61da40be80dd007204f42f982c90c0614a422b8b1f166225844af8b331e86179441086130c4e18a43238b2f0d9a19ac687872d0f3d14a61648603027a17cc06e80390222019405485291f4240142ed8821192a3d040a38ba5008210e479c904f182621c4673452982224892164c0dd0222156c2b480b1027a17cc06e803900ca1bb41d780a90eda1dac3b4817d059214a466e8457166225844af8b331e862cbc33585e510421b34309886919fa1e7c7b2862f18ba340439b8f228a530b2409e80650dda14a422b86d1165d14a630b813d0be6037401c80650dda0ebc054876d0ed61da40be85f7187e14a45e486cb08ba0cec6718b3112c2257c59988210cd617943cf862f0e5a339a2fbc06518ed0b2606e80a90d920b24364813d0be6037401c80650dda0f6c054876b02fa337422b8b1f12c23d0c21f8825008221fc0cc81eb2042300467e45298be6185c32288751dbe41c419d8bc8827b037403286ed01521db43b4813d19c2182434e86c90dd63374164c6171fa104f606e81111f42037408880650dda02a42ad85690a16183409e817d0ac61dac2b6876d01520f6c30682c90a7a14ec4ae8b1f164617942598b250d7a127a164c5db0c1a0f6c3b6856d0ed6158c19e834305921cac294896316721cc458982e31eca127a294c72b0eda1dac19e83430e5e1ccc4b78b1b05c60f067b2868a877f2ccc3978b2a859318343b6876905921a941038c8f208a31fa164ccfb208a000a09ec76d0ed2185c7e886c90d3a320c082c3a90f25037603286ed0152156c2b480dd04ba140c1648105006a116458f896116660f0429e854110423b7c5958b2d10d221d439783bf0a5204f430b8bd1097e2812294c76d0ed61da40be86030bca18a4323869d00050efe054886f0a5204f668092510e8e471c62e41058592037412e85690ab6140c03286ed07b602a43b58769020a17dc423866908ae2c7c59983bf087e14f42a08edf165621d4397886f179e340409e87911ffa1bfa437c6170da23e92423c8471bda0a5c304824517a60814641484784ba1d5c082884705562f0c3aa8bce908f32843aa8cfa8eaf341c1558bd48bef17b42fb8cfe820b012c2948603020a0aac61f8c828a53180c054876d0ed61da40be84570a510b2606e825d0ad2156c28180650dda02a40be82c919ba180c2368ce10eae11745e48c3f18ed1d5e3b6876b0ed214a658f89610a8217941efc6470f210b2606e825d00ca33942b4855b0a061bb405482c919c231dc2948bc9027a0f7a294c45d163e15043a58755074a3252236c6030eda1da4375869c87bf019437683db01521da461f82050c0610fc5938b1f0cf62bba09ec20502790cee01a92288593012c0a88c76835b1a7436d868a820b2f4c0a88bc081d30f6c34540dd80ca2fe408286ed0152156c2b4850b1f42183407480dd17fd041622b845918060aac5dc40e9963e2ccc29e8b2b208a1cbc60340dd8eda1da430b80dd17722f4436486d10d3a300a06ecc3f17dd01967be806501ba03a43aa8c9881d31da403280dd0b723df43aa92030f21037684e82c91a0233ac7be876b067a0d0c06e85c90e861d142948c1905c203a48088bac81d3051464e40dda13a0b246808f7d193a33ac032876d0ed603a402580dd0c6e494c02b8c191fd2487206ecc9d0152317406e90b7175903760e28f770c5e33f406e8be3028a30642948105177d03a6387922480cb3df484e82c901520cf41a18065196e33ac64e8cff1a0209745ff8039067633ec2f9900510423d0407481ad18ba07147b58bad0a1e49820d6c147248d03a603282c919d633fc3b4860d213a0cec67d825d196e15b419a855b18fe30fc5e7847f02d211745988a450eae11b46fd406580ca17b42f481ac80cb3df41ef887510e63b7c4348f41118601946528cbf246603a45da90f5184221bc90d40e98c2e03a2032cf411efa4274054817d0c1a09740328847198232445fa8c0d086a051c5ce4c0d9e821db43b5895d0bca18dc7708c50908f02a480280011db9147e2b685630ab615a48a5851e87bf230c30b8f7d015248fc863806584ba185c7be909d0152497c6538c9117e200e480288211e82483c4239251181a143c03283dea41f185c1ed80a9067a0d0c9078c4f07be07242878b9924c31d1c87a82e0a4bf07440e39247216e2e42923c25d20222edc5c2884702862e2291fc0a9194a431c919c1d1038e2ed490dd01118c9431e32286c905bd3df68638f7ca42f1dac31b82d10e89431e2dc84269efb42741ed80a90ed6158c2b48cb319ee176c67a90c717f637b42e487431efa1d12863c3db0ed615a42b18df9218e316284ed09d242e176c164923324360a5c122831704b231fa919d2170bb648962ad85690a15486e3a786fd1915147e6778c3f0a3d485e90b921b2139487e39b886aa4370b2437e8c7ea42f42743a992038dfa31aa8eec769074e16fc3cb50e98e9e0b7c87451b398ba1cac19e8343193a0b8c0e282b1162d08d63b682351fad442e5d8914b172943d602084351e7137b60258deca1d3176c67a48c3918633d284ec76923fd411e65081d1176140460208435208d3fa621a80969dfb0ea43cb4cc9918629262b4855b0a0528360e29010918709747d0451f88ba20c2164c55b0ad21bdc1648a490ca50b2612e90e91f41)) (q (ReplayFast.packedGroup 6 0x2a40be8c9903a2191443988690a3e32fc30691c3246e2834628451f815200c43f58cf50c1a147a04ec09d0fda030a294c0350bd202a419a8343192200c419d87eb0a522f0a06ec6150d96195c2f480a910ea220c322888703a21cdc6274053806a17a40548b9900a621d432287550ea62ed492f8ba880a72e7401a85e901523b7c19d8b8100a630fa062c66b083e185401a86cb0cae17a4054866f10ea21cc76f88690a5603742ed8737018a2e745da833b20962e0435b8b848e6f409481340c58bb63b7c01a85e9015203145dd8c5118ca0cec8258bbd17d61ade10291ee818b185406281c900b206ac1568edf006a02a435b8fc723ca330206ec0a9172a037462581c91bad19be01a80a90cde2e5406e86e3910e312a337c3b7006a02a43b6856d0692158c2ad817d0d6e19bc7a7924d242e316444380530f891ade37e90e88cdf1fb467b466b883e00d436585e900c202a46558c73174219ac3378edf10ea221c6299217248119be054833b178e08143ef8fab19a60a5c8258bf68cd700c430a86cb0bd202a419a8343192607447d288751dbe0cec3f58bc70a53115410280db225a3eaa20fc061040e0efc21a8cc6877f0104354856d0ac6403425440539752106c02942b9a47a21d2062c48d17b100d60308035199e452c6394035827600d467d914b18fd00d6245803522961fb46774035868e0cf401a80c5189607248858207883e3ef201ac03500c205f465d8609035b1adc91b4035806a0edc054876d0ada0d242b1855b02fa321c64186150c123e947a786c9191e43a49154035815221d476f8c8305562f0401a87eb08aa1bc40a840dd868e0cf4062cef5204d030e0308cc3027633740328061198604ec66e83b70eda15b41a485630ab605f43068f4f0bb602c66738753192902763878a4880cb33943a78ce7249a3362030c0650dda02c403080c301ba33741ed81ad19ca031404e9225048a0a5c79f40c581d231da04ec1eb00c2019406180dd19ba17b40548ce1013a338c32b86cb018a2f2422e8edb067503160618065018902760618065013a2f24062c20518ed0276061806519c207ac03080dd19ba17b405883db01520d1c2b683350ac602ac01a845d0676086441285f70f8231540e481c7174a32548528be1013a03140ad8fca835b17b4054856d0ac6183463b80e9187e33845e4845d0676209443f820703d60ae467185f718aa07240e381ac840f18340cc8baf008232540e88ba4835b2e9404d8c9481bb01941ed868b018601941ed86df0eda189c2b685630d8e128411c8c768187018403286ed07b61db42b6876b0ac605f410380c30c06189c2f280dd0dbe1b1c25082391906115c49840dd8eda1da436d869c81870184061845708b2037467d82ab179d03760d6820700c2030c22b84590dce019437683db0ada158c0a88cfb17a614a433540c3840e018403286ed0cde037463f815119f617cc054823518ba030c91c83bf179d037633780650dda0f6c05486e316ce10fc020889301b91b8e103866f035a08d403286ed02a202c41ed856d0ac61b4463081c91762429425041ad80ca06b4103466f840e1b9c63f82070dce19ae03281ad87b615b42b184a10182312c05881c9035914a602382051f0212821dfcf9f067506b68528b9482a31db43b4917a80c3019437683db0eda1da40308cb70c0605440d68cba82a3018465b8065195e0f6c3b6856d0ac6054436486cd197a31bc31382c98d8e08e4250415182a2081e1ed80650d1505463348061196e180c0328caf0dda1db41a3876b066a05f431385e5002606640a88bc50432116c37189c682a3018465b8603077d037603280c387b615b4642406180ca32bc37680a901862f7c030882f109231bc0748cbb0da204f45e28c3f0c1a32fc3aa80dd192104f622d80f3098503a63b687690c12081c35240dd99660e9491a40c3816201941ed90a5173a072462880c10d1502c603286ed0152037465780b117ea09740618cb70c2e47dc0748bc5055632ec368864510e63d040308fcf17bd01860308edc81d303740618cb701622fd40258065195e1bb41ed8c6f02a232ec22d86d1165e1b9c34540c381ba0194376876d0ed2180c09e8cbb05921a72058c06501ba1bb43b68769016232ec304869d0dba03a2058c11100ca037465786ed01521db43b5876902fa19a409e8cb70c2e17a4368864510e6030c4ae8b27163e2c9433d845b15de2f1410286ff016230347b28cc10a523142058c55b0ad202c2061c0dd027a32dc30b80a900ca32bc1ed843b087e030c2e4866b198219bc7bb8c508cdf0444817925324b6050c608466b81ba04f465b85e90c2e02a40328caf0da2191443986ed07b615b42b187690a5203a462885f781821282061c13d01ba32dc06186b7198114a67a08869075e05e47918f6b0e721cec3cf8b3b0cde2cca061c0dd027a32dc2f48065195e1db43b5817d0186179431b862f18a2080c65e40c387b6019409e843b01ba32dc65786d10cd21bb43b5896112d2116c5e28c3f01861bfa09ec0dd00ca1bb4054876d0ed61da40be86030a520b2409e8cc10c5217944b689610ce625a2294c3db0eda1dac4ae85e507bf189c345413d82fa019406e8603195e1bb41ed813d08b62f141dfcc3f18dd0b261ed86df0d1504f6395876d0ed6158c3b4856912c20efc2f2852f0a7e) (q (ReplayFast.packedGroup 6 0x481430783b50ed605f4600863a80c300c4255880f006a105420c8ba8806b19a42558031240a01fc01a8061013a203c3238224835b2f3c5eb8753178502762558031240a027409d86310dfd027601884ab240a0f7c01884ab0c1e0ed43b5817d18021bfa030c03500fe19a42558031240a08b404e88890526018422181ac85271b3463f8627190d027601a807f095600c4902880f05261b3414b84430c62027214bc62719e50a4e01a8031095604f4407822d240a183c1da817d052604ec030c62700c10a4e03f876d0ada0d242b1855b0886470c7a791b31a0108b601a807f0cd212ac01892050c7a1b440d6822587ca110a0d6c0310c1e02a42b6855b0ad234ac4078b2508fa44443ef8ded104504f6018860f009e156c2b4900081d337b428340c580fe0d1c1a4833d0526444201ac0350a8200c48588335068613dc27c84270549027636886cd19f900d601a882a80c312ac3454035806200d45cd856d0ab619a4255847d09ee1c9c469804181a605ba01ac53d1a5500c601a84ab013a00c4813807b044a027409d8c7f02fa027401891c30c1a40dc030813b008201fc01a84ab0dda02a407484571916031488882d11ea9031658f874f088a49346474031806231bc01a80610152010404e813b006231fc36892591dbe21d4371403180c2027409d8041006a02a40628cb718ba00c42f9845700b23d0c412882910921ef409e808f038a32743b484c10986168c36483a50f2d04f604e813b008200d425586ed01ea03dc5f19239179d031606280e98f8a0272062c03500c21b4404e80410152496476f8875110e03140e88c67189d0316054804100c200d436892591dbe21d4443845709561bb45978fa50c2a489a030c09d02760edc020803509561bb4054876d0ed605f40628061197633ec018845917a6011c0748d050c6217943068d07027a31840e48059190648e41028be7032a03d404787b91dbe412c3aa8c03052e328209ec061013a03a4682807b1e0a320a074c0611906018401a809d01d2318481386a90956081a074c061006a031465d845917a6027409d8cfb008200c425586ed015207247908be72472320a030c0c5006a12ac37682ab01d2018422c8bc080c305f404e8609027601840d68cb6818b00d425586ed018a32ec0748c6e818b027409d803509561bb41598041006201fc04e813b006a12ac09e84450dda02a42f68f3710423b7c4348875018a2ccc116815105721b248e8422d818a0274020822d18c2186402c81ab055a1cc49108002845b02740be91c30c1a08b2062c09d008200d425586ed018a07440748ca10bb608b692692451a0d04f604e813b008200d425586ed015215b458f80c501d233ec0e48c61204e18e403d8f0504664212062c09d027601040be8c7f1906072430491c31895027601a84ab0dda018404e8ccf01d231ca04ec0611956027466585ed006a12ac020807f087e0eb437680a90ada158c3b4845724b22da44d78b1f104207440e48c9318a6176c2fb8cd319a2195c30a9140813b01040308cab006200d425586ed015205f4301809d199e17cc22b8f43104a21fc06281eb045a334409e86c91e9508b63669020818b01846558035013a333c22b8041006202a42f98f43104221a430183ad0eda1dac0be822d2192004c2f286290c5a031466a8c5319a6283414c8c92827b1db43b586270bca1b7c4e3409d806a12ac376846c8083018404e813b00810276030809d00832e840208091006a12ac2b68563027d027601a84ab0dda027409e8bb101d22e5209ec13d19910ae61db803509561bb43b6876b02fa182407492070bc904f6037804102790ace67d80e918fd0276029809c844b3c14103c233239904f62118096813b02741db876d0ed605f45d68bb30c62179430680dd976a030e3a78bb7249a2ea204ec0350152195c3668053175a2e742f4861508ae2e5404e8b8117a23dbc410882510fe212433e80c3170603745c88233204d03765ce83ad02f2071c3cf8b990e224922061c6cd0279027601a86a909561bb491c91cc80a70104839403580c2030c01a8053013a332c1038bac813b180c09d8ba1086e08941df8cd080a700d4061806100a6027466540c58c26189c314862d19a2335462986570e0605e43cf409d80c21bec6634053806a030c09d80c500a632740e28c5d0c720272029c05301861bf48ee40c580a600d406180c50bb61fb452440c5827633ac09d80a9067a0d0c20d925d1652149c4478b211fb2340439d8b10813b33ac3f0925c80a704ec63f803580c2014c01a8cab242632f201ac053018600d4030809d174242dc663409d840e344201ac0530186018401a8cd1013a03742ed80c5149103760308cd100fe18f40548c9303a2037422086e51649037666880c58dca0b7a04ec0610d920b7c663403580a6030c01a80a9013a176c2458d0d018a1b248ee40c5818a318c15c8886818b40dc1688fcc813b014c06180c50916106c31e80a9067a0d0c65181d1013a1f8441382e1183e2c44159874c818b014c061848b19e5027631a920080a7030c01a85e90c7a02a432b8615083e19ac062805318de2e546359111075a03740a28c0b18f6106c2938b2912b2223c590886b0e6a323a029c0c3018a19ac20f8615006a1b2c054805301ba3b7c04e851f083614a40e886fd1649147e01a85e900c2) (ReplayFast.packedGroup 6 0xba401c83f30fa206b405290f9027506b600d8013012504ee46a90db132904ae12a90ca822715fc19590e0807324ac14c803901d336f414b404f84ce0af201cc0e90b5a013c01c892b076a21743e88ea50e024384055866918f9013e09d804f10ba02b63e88ea50e021174870404f81d216b201cc0e90b5a04ec49583b510ba217c3e88ea51e523acc38090e10072013c0d688210a7a27044708eb302261c0446283ab015a1e74040812b2056258209ec0b908d104ee07482b905660cec05580e9073e0ae4159892b078204ec05e813d05a237ea09ec0e905720acc09d83bf073e03a415c82b30afe0edc1b48b9f237a165409e91c886d31c5407483b5073e0ae4159892b0bc216b4733885d0a7a0da47fe86df1cda1d3c734413b876e03a41da839f1cc20ae4159892b004a17842d6813b10b6217474e91bd1d463a940d686a91bf614f43888bbf13823ff46e488591cda04b439e43c187723cca1b4cea521c219a43b7879b130a26641d483a706d10e7e1cf80e905720acc19dc33b0e010e7e07482b9056624ac1cf84c511c20efc26688e6877f0d7c2bf91f3185e19cc2a7832a873f02e449584c501d20ae4159892b02b60ed42d6885d035a10d44b080890616417c6a3413b82760444759833b8fa20ba642e85ac827704ec168d1ab116504ee1da83bb027637ea15cc5bf076a32bc656822485670acc2bf876f0b9e17841da88e3052e047440f8729116614242d781111d650ace3b785cf0bc216f44718297023a1c54394815b004a004c1da8115024a36ca09fc5d70bc21d0a074c92b05320acc09f84ab01d104fe09f82b306be150415c88b30b5e187447142b98afe207c14b42b3827e15fc15c822105650ae609f857f05720ace42e82b2857304fc255857f076e0ed43e88ea50e024384055866905160acc42d853d027a3a8c4e091bd0d5221644e742b38a7a08b214cc541027d03a64e1858901d108b611685a8838b0dec1c7413f838a0ed40ad876f0b9e009400985e1027e238c08e87291d4d0a5e471811d132d08962d985b71d7907161da8293038a0892149c599129d08b62cc859713a508962bf85a884430d7c3e88ea51fe61c0210ec8cd096a24c20e2c85d035b1f447528c791d65054645b90e0827f0ed41dd8581027e141438781110ff504fe1da83bb22e904f61da83bb0fa23a947598dfb022204ee387850a825f19a48a840e987720ed4873847b0cd2037e05586e0818b00f466d40c39c7a14446df40a98bde191204dc35d0cea15dc3bb408fa1d605ca027c5f3067500c623784fd09da1bc43bd887b0b621362016c04f00561e841cf402b805a00ac0188cd880a7047450340318b7e00c45cd809b00a60974016803121620a6464c808f1a55026e1a3833508e211bc10c87690fc5023e21592311751014e018802d00a6183c6f6855b0ad2141a029c02d193200c40298429005a01840168cea80c31d5467a405380620cd43078b9b068e037c14d82190ed200d637e91fe805b041401890b1066a0d0c391402b8062013c2b68563095600ac016842f0442025a016c031240a00b431a84ab0c5e1a2a016c02d23fa00ac018860f0ab615a404d80e8805b00ac018802d086200d467d821d18fd00b625580310056014c027856d0ac604fc04b402b806a00c4015802d00c204ec444821d19f501860308030805b00c40158035005a0186667821d18e500b603084ab006200b44078415027900b60be80310c1e470c030924b0062481431892552162030c0be860f238618f406282250ac60ed42ad876d0ada0d247a78061053200d430980a900b200b40478fc510ee490c32240c3806242c4030829900562e845da813b01862eb2030c061005604bc4448c72825f01840158c730062183c1da876d0ada0d242b1855b02fa3d3c9054061805600d4018860f076a1db42b683490ac6156c0be821d199e328409d8f4f025d00ae01a8031240a01848bc821d17622f4c0158ca102a234146079047038a33ec3168c6082a33284313862f025f483467d402b806a00c48bc821d17a603dc01584ab101e481430980a9027a10b467d812f1a0a18cc63081c91ee904be018821d006a12ac407813d085a33ec3078ded1806013c0978151039205046308c1d07463cb20a8c05b006a303c5ed85eb0ead01861ed84ab0eda00c41da876b0c1e0f0403041058b7a109a030cb95044a018436480350152320c0a8845518961b243b48f5901e3168c3c8406180624814054806101e2089463f8c4b1dc220bc42484c318f611542168d2a81e30f6c25583df175901860308b950c7a0f6c01892050c7600d485880a900b603140788105044a023c01581ac844b00d407b81ad99060aac5e041058f6e470480d40f1806a318463182ab181e2ef2030c061189600c4858863d018a016c902862f07b600d4054802d19060aac5e080f7220e0ba2016c63d0062183c01680f10556000c60187531bda3282078c0310c1e00ac9178ded0359018601892050c5e42c45db875317320a640784035806a01845ca84ab00a600c4027856d0ac6224c2504061895600c4902806102760f7a030c061013b1da40824061806242c48bc84ab1902203c5cd825900c215040ba406180620184255880f009e110c82184ab0062203c0308443027a013c04e8563067a0d0c2b4906505c2485204ec03100c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x109e1cf807f0d5216641bd86850f0d0f8644d8eb10f0d0e7e056821c867747c425a84bb13690ba60d684d680ff023417480ad139e1b7c37386dd076e0ed41cf89bf087e0cec03f83b51c6238942d6845d10c21f1c07f88ec873f0edc1da84ad1c5e38941fb8e28812f025c26b433b896a23b214cc08d0d52216c751829885d31b9404642b38b321e020b0c6c1011902b604683b9076a02b419d86dd23a502b604680ad0dca0ba2056c2b30d520ee41da839f0b320cec1f08579101616ac18c885d0fa2058405580ac87c30cec1cf859905661aa41dc83b5121215dc40585ab0632217475287770cd233c219dc4c901190ace1dc83b5095633c404686930cd212ac17486a90566276c2bb86c11de10ace4a482b311763a942bb877706ba245a159c599011a1aa43c383810d82246a14cc78706f60e04360898c847317742e785ed0d41063615989d5130e19dc4e5417592a62584431896c82cf175c2e783b70036004c1da818c811b250c0ba85d70bba1b1c0b385cf076e0ee414c859f0b0602342508669047200a475e87690d3e183c2364299919a05d40b386a907720ed449d84bf06760a648e9866906d33cac2d6433b897e16641b483b50772164423d80ab23a619a4307833b122e22343fb889106460c640fa436987720ed42fb860d08d90cee1dc83b522e2474a14cc3b9076a17dc306839e82eb0a642de8174857300ac10a41758f2205d42cf85a102ce0a642eb85cf076e006c00983b50a860636326818c82eb175c2ee86c702ce0ee41db84a10ed208e419d86d082cf0a642dd848f0572059c1f981ad09b205d4237846c82eb0fcc2eb85cf076e0ed42c78ebd0c960f844f088f882cf24ac15c85dd0bae123c36386a9098a05d4262893b095617742e785ad10b621747518ea5084e1a7424d815506ca3af433e816706d1126e1cf86e30b321e1c482890312120c64617442797e61b420bac93b091e12ac35485ad10b621844338ea30f621ed424d842702e9126e49d82bd0956126c29485990f0e448418c89a923e6269a294c9d7139e19cc36a42b9891e175c2ee86c705321aa43b48797076e0ed437d82b908d30fcc0d68428857324ec3b4846909b219ac15c4469895613143b485dd0b9e1a7435b4429938a47ea15ec5290ed211f214cc299057a0d5e09784c512550a6636682bd0956020c49d86a908d2176c37186ed0b56216c42e8ea30fa20a640af811108510a6618c83570f0e267439282988ddb020c149893a8dc700e423484ab073e272c2cc880b0b560c644758c7510b9176e36682bd0d52176c48546d18b163af22edc083127612ac2ed439f873e276a366c2bd02aa123c792808312760af424784270d5204bc2ee85d70d8e19ac2e7869d09561adc3cb449b9356126c4ed46b788fa19bc33e82930b5519f642e8ea5237119be0158347066a094c10a466b884e12ac262846f137226f44df8335068e00ac2bb8599101647a41bd897d1346187612980d304250af62eb85cf076e0ed415e864d0875183e1dc83b50b22034c23d422184a60882306c69b23ad17de2ee85cf07720ed48ac847b051617b62c7869e8bb711a42cc880b0b560c6442e88cd11e631d449845b1828e368a2a4c353185d14a62b9846902aa3af2290c52111ce12ec4dc4521897e12e446e451f943e12cc50d44d7876e0ed426b8d6307ee13f61ff8d5489af0edc1da8e6101d239da261c5a710822182260c549071d122e697885c88db11b4479447d8aee15d44e5446f82aa164475e43bb876a0eec2c4850a88db00e44a444698af215d448144378f1605ca174c58f05d110be0a78f29102e0e3a1dfc3b9076a1a4c1df442d86e605a220fc361083d10a61da83bb0b161412213c76902aa164c75e44239d7e057a20fc26d061a0a9220dc35318b50f7e136830d07060b821edc3811ae50f061bd91da877f1644069847e875712d42d5436984a63b12041c369057a135c04142e987720ed4855408386d20ba436f8082873f00e448543698bae0ba42e7864c8677006c0098f7900a10cae1298ed085d30edc1da82bd099610ea15ec12f12550ae64de803911fd0ace15989c70cf62612159c6730cea2602061c0c31c550a5e2ce853084430e147a8412f80260fcc00d809304420ed41db82971b961bdc1da83b7052e04bc6e5429784420a5c37b83b7076a414a14cc3b50776466a14bc5cf0bae0fcc1da83b723d6192c6b3422591ce23ac33a88d084430edc1da82211aae35741fa8d6084430edc1da822107fa100c7314221876e0ed473383f91ce906a66cf8c5e811b160c87340838b3e2e7a01cc039011a16f41db83b5035208942df808283530edc1da85bf03510546290813e825f0fcc2eb85cf0c9503a6202911e815b162423d408d80720fcc00d8013012e03a401c808d07e6175c2e783b7076a02b46aa8d5b07ee04ba056c3f30bae173c1db80ad07ea10043288d5e815b0fcc2eb85cf076e0ed46a983fb0ca23562046c0e900720fcc2eb85cf076e0ed40a8808d10ba16b420183fd080e1944732408d80720ed43e88ea5015a1c0487080ab0cd20a2c046896082a300e40468964815b00e41f985d70b9e0edc1da8221015a39841ff812f8ca2358a074c12f01d104ee0a88eb2825f12ac1da813b0b5a21743e88ea51d661c046fd90e1022202ac387812e827700e41f984d90956) (ReplayFast.packedGroup 6 0x1940828cea80cb0fcc04c806509ee03742038401173903768d08ba480cb21e406e840700c90fce04c83be87770eec3b483a50dce1e4a1f0c02b0bde17ac62243bf9752101c66c43ab80de40f211ac3ab07761b9c11a43bb820a31ea1d5c68b00f62e3c2b185691bea37cc1d543b9a4221f9a1dbc87919ba2eb41fe8cca840f081c81343b598fe31dc1fd8c7287570414299433b80560d1c19a82130b860ae216fc33b0c56156c2b4810505bd0e7e0158c4b185207045ca433b8ed20e7c36f833a873f158c2b6849f0dee47721abc6530dbe1bdc345433b874e1e4a174c0431e710b7e0fd8fc10a050af619e83430e560b8c79e429389b614ec281423982d2141428380490c1611ac1ec422d89fe40ea112c003070e077c1368eb71ec6056483c871d004e446c8b241f387d63fb20e2c6a30c0e11ea097c18703e502b618283091605020e0018609032501fe001841300a100e60078fb28043008401c8d8908ae361a01cc45b08ba399a010ce811b1e11647384003815a168c0018172803712fc2d6401386a20712001c8cd05be000c041893b07720ed400985730aee15d400d85a11262034c30784c508fe150c34d812f1379006e2b9815500060d8c041893b00fe0edc00d83b9004212a475e82bd01de3cd4015861c8027004c0018083127601fc01c846701c20a4c11288610f8e250c25f8911011203f2112c0830b5224ea01cc083127601fc2ee85d70b9e0edc1dc85e11b2212a42ca85a1045a216c7518013129e00e448d40258706009210ec599179907e625f81ad870247b20c6c38504a63b22009c08312761e2c0c682930b522174752801b0026252440f8921012202920c6c003010624ec23e83bf181104fe2cc83aa8077226c27340038106000c0b74025861a3f92001c18d004a055401d858d1d7a020c001893b08fa1654255867d0b5500960c681550076163475e83650bba173c1db80250036004c010878b0d421dfc06c83a902d2168409b84fb027e030c2ee85cf0d4227444e089830cee38e20c6c1550076163475e8003010606342d0854306ad0636262800282eb15dc62f416787520e9c6f18d430396386204ad0cd10b90236786808d037e34ca01ccbcd12850016771881e800700140b38003012a020c49d83b9076a1e2c4c389890aee166401c88f723a619a42d490e510ba25e4752881f0ee225dc0a8c70f012f09b41868ed4812b01fc1db91bd076a000c8358669077200148798095010624ec4a1878b129215dc1ae81f90459025603f83b70772127c00186c9012a0ed41dc855508f217dc0b185dd0b9e1a7c3bd83ba800b000c041893b000a0254055809711ba14840a880830b5a24ea0a8c8610f8e437c4ae4097812e0014041893b0bae173c290864b09ad025e0018005012a006c043409587720ed423d823905150016002800300fe0edc00983b5004203547ed4005800600ec237859507720ed48e98669000a1e2c041893b012e12ec0d68094812f23441f088ea812b1bac26b4005810624ec001878b07720ed44be89bf137a16642bb835d007223fc8e986690745000e041893b00060cec00183b70036004c1da800502a239e473580951aca0fe404b41518bba173c35086eb0bba173c0a886a50f161a820a8c00500060edc1da8e791cd63a1c1fb8097936a25f4009802101b2363446e40058006054404b878b05d2001204bc1510006006c00980970935054600185d70b9e1942002c97d136a19dc4dc40038b9e004c10e8003033201f2001c3b5044a08740098021000600147348175130211740a84175802600840f6815181b2362a002c21d00fe00141d48e32800b000c1db83b5044a10fc0ba821d00fe1b2c4c281ed075235e47e184a280070ed42ee85cf02ea1a8410e82251d0e0edc002818d087600ec1cf8e890efa3af41d38e550ea60544001418d876a0edc112843b0bba173c0ba86a1043a0fcc012801b031a39e473585fb0a7a424409f8821026e000c7a088711b990e7e3aa8e55074a38c2112c5cf02ea175c3264175810624ec10e85cf076e004c1da878b044a10fc0cc807d02ea1be469f81cb074e38520bac1750b3225ba10ec083043a24ea16fc08302dd089600d8013012100ee03f83b70d161da40418791099a132401d812f0ed226f44be85dd0b9e1a944da867b08d900ee1cf86fb05be0e7c3b485dd0b9e00ec264869e8077089416f839f0ab60edc1dc83b508fe320c2348455076a31bc1db8c7f18e617cc015807f0036185c6148c8700761b2c76781cf23aa2e52112c2df084e03841cf84ab0ab61da4041893b076e0ee41da82250a52176c23f8ccf197633ec05583f70959176e2ee85cf0dea1a7a294c39f098a0b7a112c427073e0b7c07084ab0ab61da4041893b07720ed4334847f015614a426990d7044914a60d683b9076a0b7c2ad866908fe02ac213839f01c212ac041893b076e10a4256d0d711b90b7e213839f0ed217742e783b700260ed435282df08da1bdc266900d0852126e4da897d0cf626f2236c6fd1905109e2b1807f12fd0f862bb835d07471eb43bb439f80fe1a0215cc34705710a661fd84071aa505861d18d2480ff01fc056c93b010716f4041408d9c02070c70c407f80fe02b40468575084e269a046c29900ff0e7c03f8599015a023435481610f1611f41f04299873e01fc2cc82990b55)) (q (ReplayFast.packedGroup 6 0xcc00380dd013a02645ca840701610276000803300c2027404c81050ea62e641ff848d19250416019809900c22edc1ff848d19a9027600380dd00c200d4003803300020d1c19e82472432482c04e8c4b0c7a1dac5ee8227190e1b947fe8525076902763958001006600d4073800700560cd43b4834315fe2bf4082809d05462bcc38a818a820b0004019803501ce1da457e8aff0e56018400381050eaa062e0bc85bd15f505e62bb859923b616a418c91de820b32442028099173101860008033006a039c0038105000200cc01a80e716521da4593833d068615dc030872b05c643945884061800200cc01a80e7165216643b48b270aee16a442d8ea300c20d1c19e91290f0245b457b4061800200cc01a80e70ed22c9c594806102f22c8c3a883a9163905e62de800680c30004019803501ce00ac5948769164e001c1a3833500c2084c577805f06ba19a403281058b7a2c8a032c5770b320e8a030c061000200cc01a80e700562ca43b48b27000e16f40b180631646290c19385770b32227a031c045217d01860198035000200ac07080e7000e0d1c3b583350ed20d0c1508b0500c61ca4302821515de017c0558061095616e459190d7140501860008033006a00ac0738343066a0a845828063000e1da43b587290c0a13dc2b6855b08f231dc2de8dd9164500d601a80330c7a000403081052222297a030c06d006a0004019800700c240d444b4061a4a6482a01ac001000e1da4030856d0ac600d403286e7093d04160008033000e01843b48105013200d443c4105800200cc003856d0ac6156c2b4818b00da05e4082418b800200cc00380610c7a444443c8f530852062619d80070b72000401583350ed20d0c90c84f70de20a8c27c806316162c345768b0900be16642388863160d05e62dc8087206a3bec0b7410580da018431e8393077103762de83a90e9501962de8efc80c30d0c19e86391d16209a018d08905ca06d2003c0310066000464c806123fa223c60a81451752001c63d40618ed6158c2b48df923f9001e3b48035000d00c6019800101ce062403083bf18b232640328ba900560d1c2b68349066a158c2ad83430ad2101461c8cf51966182c280803105360a845fd8cef043620c413f81ed15d901965d4802b06860cd438782a301ce0ffc61c8cc7005e03741e180650fb2223c4349063182901860308c7a813b14041508f9480c300cc00080e7020a027437986fd193233bc2b6855b00c2140466c8cb308f205e2082c033000200ac073833506860a84582810500c5039e015818b01ce30b20c5c02b039a071c61241898066000419e834303120b848fe85630ad23f1c90a41898ab615a48e782e90a0904163b5855b0ed215a4394860b0a09039e0e681c3189d037664c828119e901961a1833d05c6326462c8cf7037e039a019c03300ca1be404e4065806600043b587690132041488e80dd0df601920bcc457163d01960158c6b185201945ca8c7703962c1420183fd18de07ec63940dd8ed21dac0008105223a156c2b48ddb01b9041619a834323c6037606e916906ad03762ec8650815317f434e4065805631ac61482811915018e0158063185a31141418be880c73014140828517e1017e0158c29178207b4641405b8b7e05ba019cc7f000600ac61e8001193a1db41a3876b067a0d0c04c8bad039600bc0198c5d00b2016c02f80631a020b8c1588f7312ae2c6c3f28f03078633fc03285e50c6233f40548cdd0dfa46cc3578af5091a0942054c40319d613dc65b40658ed22c640158c3d005e179c30586051e7632dc67d84030cea337437e8b1680c73274447922280b7000404c803318ba00ac64e8c3d175a072c19e8343057a340402d888f18320b8486c405b8002327404c803318ba00ac61e8bad03960af46808769006a1db42b685630d161b9c31782c880672eb492e8033171e149c6754033993a2eb402d803280bf1da401a83b680b7495c91d8c9c80672eb4665805b005630f40e58cb7085217ec0a38bff0066407c5e74033805630f40e58769006600d466e40338ece1eec9164007a072081a000c001074e16fc3a540018056037400085ef0bd20f8461485c11881000600082350776019406e805f000e00cc156802b00c602a443a88731e063d041d38179020a311a0bcc02b1f8e1d1c2878f6b18620416017823c815318643b486450d921e4c1d2920880fb3d241c64063846a019406e800100be001c3988b2880bf00ac0e481cf1849001e00080dd00ca08d41dd802b0ed2001c6438c4318c60e9430c8059035621a43c988730d9202a2003c00101ba019401587690c2a017c02c81ab000e21a4614807d10e60e9436788870f261bcc620405f846a00ce0828c58800f18540d5886910e61da405486c90d9e105c63b4001813203740328235077600ac3b08b95174a2e445d98b8d16fa186436785ef038602a4101887510e62e8478188690a56017c5c18075006602ac0dd800100c6062c4328b89111e2edc0038189034d001e1aa800702f2068c15b8267038a487c35a41c58cb2195c77741bb80562e340e18619015221d4781803300ea17bc0dd8189843e3e0a019c02b171a1db42b6855b0ed22e04019818910ca2ec40f586f3038a1a7a02fc22700be06ea06ec2df01ba02645d640dd85be08d40158c3d18ba070452f806585be) (ReplayFast.packedGroup 6 0x9f21bec2f30d4d06861be81a0836717640d942b58eca0ad21dac36f23290e961bc8f8483c707140f143a386aa4612177c34d05dd0e7e119913287370bf42e2428980560a220d1c34703450e4e1e4903a86eb09d43864357897612fc592434989b60d0e29e82b686831da4311433d86e630cc34d80d31a12097460d433b8aee29a2193c1df23050b2e26085a8855305fc64b41a78ed245f20b8c5d90ba21932091c1a703c1008e011876902460dc41548ec702e20ea40d342a9873a0aa2091c011003e0b2c06a812305520e6c0f042f1814a0472165c2a900460b2c1cd812302dd0b8643085ac855305cc011c78905e20b840918327070e008c4a5873112450a961f182a88047252c1c38309072a204c7518023003204d42f185d90e8a0dd41528ecd0b2a0cc62de8fd2864f0bc41c482630bbe176436385bd1232252c49f86af1c750bc63c6892485d30dec1bc899285c31e340b6405382fe060402942cb830205f41b3821303c105860bf817d02c10ac638b87130b8d0a763e8885d108908be387829c8307060c0be822e838302dc0e042a78e5e1f52152ce5f12650a8e76b913085431ccc3ad429d8222234a146c36b1bdd09c6000841c849b36946b781ed1b5908d62c9842c83c30e740f0422589a632220f0c235044a078438a891c83c308942e885e303c21da43948c8a846b07843b48944844b078419a8769074e08940bf82b1073d08964b5818302fa0a8c150870f022204843fd88f4838705fc0be8c7f1852070c6254211885610d428441e1874207820e0c17f02fa35d468981c11ae107860c0818303c20d2a104cde51c1207046a242039bba34e40e08e0083c3004400c801f02aa035402841a78302060c1b18eab236a0d2a0cbc48905e1063e40a818b8fa23a94138418982b605b20b3c0011101051e1bd894a824705543b483731d8d04164aa871512d5020e19682e080a70e1c1284045870e077c126815506de0d2c13982750106031c0668006806b02ec05c8a4c802b011483c8035070a3d8c0ef836106821c740c98015054a0a84104818b1ad204140be82251f0e32345c9805300bf1f7458d87331671014e2b2856b0a5e16f45f94045806a0e140ef83611d8e3ad4022805300bd032e0658d211b86051c6d040cb8196346c0a28dae8197050c0a08d4a80a70e1400a804503be00d402985a301963d8c0c980cd20d1032e10882a70c0a1dec32e86dd00821a72029c045002a014c06582111f31032e8ab8053808a0e1401a8eb506c23b1c0ef805300bf3a840c880470469014e022838503be0d8465a8035002a3d8c10882a70c0a017c06580d108ee11cc34481e10326069c6b481050312189c21f808d00a6297c2de8e0480bf00540228211054e181402f8385006a3ad434e85d30cba337a02fc04501560e140ef8361196a00d47638f630f161e3c5f680dd023a119c0c980cd01a2443c6548a2713c61c3c3348778808b00d475b83851d6a077c1b08213031e011410180eb0539016e08e8a1c808b0d840ef8213070a00d48658609196a3b1c0e3846700e6063200ac1df006a0d841c28015199a41e41a54015806a0e147b181df008a064c00a8ea103220b2c1c281df002a3a841b08035051a0d2c0c5810502c6016c02f410580ea01ec123405f83be00547508361070a00d4146834b0316157402f856f08f213e46b48eab044a110c0829109174d04161c281df1ad2159452f8e07032e01dc5c38dd120a9017e1c281df002a3a841b08035051a0d2c0ac81630f7d005601a866900523adc1c2816303be017c2e486991f9e091c00a8ff680c7059c03181cd18d1018e69381d11bb9017e1c280350cd200a475a83611d8e011411a403586c20d0c01582a1070a0d1c01a821302c61c7415182b90c0a044438780010eda1dac3b484fb0a02046c0c982e90f2216fc02f88ef0ff6251202fc0270502189c21d403586c20d0c01582a102220a8c387876d068e15b43b58769070a00d40b585bd0b7e1e3c89b83310246140408d8cf1064e017c03180211495018e3fd8a7e806b0d841a1802b05420a8c3b683470ada1dac2ad8769070a47e40b1806301b609341238035020a182c23c86e50f210cc61b0834300563842193c063032600d412342e980560d1c15c82130dba064a00ac0150016035a042c5a107c602120f3c1e708990b8e25d85ac85bf1f2407e42c981a64162160c3531d2e0e4215ec3730b26047c0fb42b787c646c2041c1df048e3b140418212841f077c06380eb1fa906ae288840e80b30d442118012806f19a4032402f805e070402c8037035507fe0ff820f06950ac6008801901210aa67988fae8537027c022800285071c9489e915685031974318802684e31c0487080ab0cd21bba11eceaf083502fe2ce8de68007000c05f4235800609c2113c0031fdd081e00182a883c7000c0f1420380063dfa0f0c0031d25045e00181168393000c8d241c7800645220d9c003036507160018c008377000c42b41a78006396a0d1c0030661064e00187aa8317000c20941898006064a082c0030581039e001868281bb000c35d40b18006440204ec0031dd1018600181e0806b000c7b2403380061c6a013c0030bc9001e00180268003001c06e8343067a00040038035013a02c4030803301ce026443c8f5303122712058c88f05c20f1a04ec0610002))) (q (q (ReplayFast.packedGroup 6 0x14ec089813d02b2269409e80591342057425888d882bb04f446c813d00b22684045840c822705ac214815d0812016411781130856109c3c689ba88571e3447444278afa0eb41d880b908561182117c15d0812016447e88c7084e08bc1d683b10af6117c215c83f106e102a0aec40900b2057421584b10f1e26da215c40900b205743c788e488131024214c78f12811026204815980b200040ac440982d61e3402c83ad075e26cc4e489010c82078c46f8835097a1022213c673045f1e3448341e39d4a1f44759822f1bf504f609e81e3125d05660ac841c83c7016400085b70712109c49a81e312990cc62ce8330884f112c8048fe082b3055c0ac83ad075e331465883ed07aa001a211c725186510362df83ad075e1032207c0010ae110366b08e75209a399a1c7c3d9052504f609e89410f12253402c8929128e0dec1a98309071e206441c88cb0962102e1d683af0116102a1cbc6690e1e08321c5c30910661f3488c415d895e12dc46d413d80b224a425783ad075e232c045864110661034408881a82270eb41d8811280b3132c02c8541128e04f4465892f129a103c1c483af0b3e1e244a08309096e259c49a83e31c9a374470780be827b04f43b48583081e23c44a681550896259c7f08934827b01644658947129a04f4497840f06f616141a883911026205475187d11cbe057449a413d881e04f425b878912810af61e890f082bb0f24797914702221dec86a815c83c70dec1d983af0b361cbc1cb8e5e80b3150402c894c81bf0f240f1870f1a163f2433480df1e65016602c82a7081d016649a840f06f60d4c02c857f0af60c241c788151d4a136c207835311e224bc15e8ee480b3103c1bd835300b20c241c788151d4a1dd438788d3103e23c4090891e80b30c241bd835300b208bc1c5440f9196103c493894707320eb42a083a90f1e2504211892f0792389a211c3ad076212dc089440f8f1a249a1ccc16b11e104f61d683b11f2615f409e42e98cd20832009c30900250b0e7fa90f2857b0f24149870f02c61dcc3348fa6855319a478041138ce6044a14dc0890606053a140c3611ed109c6387875e84c316b43e490de846f455c3928d0280fb0dec3b281db069e01f2113c1df065e09cc10a82c3008e001a10dc58d004e142a0f3d1c516e902b618580ac83cb112c1b98335057a05542c587690ae20ee407381e709be006406a81e5221a0fbc003413f8af604fa103c4c71d7507b62a385450e5e144a0f1c5890ff637ec08888b3212640fa0eac0751d5904062c2877e80bb190c044830b1bfe1b5c0a680fd03ae07543af875d0cae1ab402e85f9020107863d887f30f8e190c04490df061637fc0f681d6839315d409f41c784a60e9c00a405b80b62d4a0e2c04b22bd014e33980528387167c2638fde80cf019c29b41c1897e43720ddc6050cbe0062008c011053506060088280808b004402240038022000a0bfc01122d105f6008822682e3004410341618022078a0a3c0111d35045e0088116824700440e440e78022071a06ec0110389035600881ba81630044073409d80220372019c0110161009e008809c80470044442401f802200ca00cc011004d001e0038011921a05f40bf80230022006404888a102e207043c480d5121a048c0be817f0046004400c809111420c5c2ec85d10ca2401c0b88161003e070c0b18146803f176448680d502fa05fc01180110032024445090070302048c18b8ea1094e007a0e1c0d50246320418b41c181aa048c0b9416181aa048c2de879481ab24341858011003224340118091081d007e008801f01aa2434011897b11ae070447d414782fa008c0c08ea10022007c640814701b1048e48680230bb207841b181231d56401c0e1412380460e640914147844a159c772410586de05b2029c57b0581008e082816104ae24940828161004609540a380531295051e1a9814707222054752892d1dfe244a029c0232242204c7518161020a1b0426484a700a608dc10d89330faa172c39582a91245086e0aa844b21e609c2029c44b12b6014c5fe8937124624cc39d87488047008c4a241838b32104a0b0c3a900461e4a082c5d90ba2004400c81050306024432681611219060e0118793020b098412c8023020a26b44c989d905d23c4440a8ea5094e109c4e6857b189a0b0438786690436058c0c1881f133504161308259124a008c4a2802304c2096417480110032129c2138091125a15ec8f082c10e1e19a410d81630306041418b8422884f034c349821a884705fc0be841b8df23492130c3a920ee23241308011003e1b9c489841b01b224dc2f185d10bbe17646c8895a8837098437e86f30dce008c7f5841b0bc617442ef85d91b22161c2d984231316264462b9023131d108e4a2905d0c4224b220dc4a71249105e38a8c4c882712fc8f4421b830205f41b7821a881f05fc0be820287ff2e6c8bb43f3a06e3aa21f0c58f0efd0f1e39786651cbd0f0e63686690f850b6e16d82d506950efe139905a877710745c743b989ba2202161c2551d8908361b984e883fb08340fe82dc821f0b3c161810e853b0a7487c41419b6205046a643b78b464202112c589044907fe01581fe8507162c14140e9880203a219bc33722c50ce636d8eca817f14ec05f42938b020a4a19ac58f0d29068e19c81a285730cd415c427d86aa) (ReplayFast.packedGroup 6 0xdec081407d93ee01740b98abb058201f41bd80fc80fb01f452942c1959a0dcc2c284b707722b0c2658541077a0c241ca8819102e1f1c3d887af14c612dc04482c1072e0c5c6a58e450e5610c478743bda2ae1c946408121106619a40558509102a0ef441e846287730c241ca88190f8e20e43d883b8875f455c3928c81024216f41d743b9896e1904856808b0856117420843b388a2007a1d8d0b5000d03360668006874b0ec456e43978c8637fc8b587588717137c1cb41f5817619dc0fa42f78d2e1a1c00c42c1811237fc22e80fe856b2d8c3988b5884d72dec3988b5c831f0bdc455417187fe2b7209fc4bf16d903e6246844080fb063c7c9405d95b627dc06f80f914f201f489588150fa230ac51c813f0b3e037c02e80f904d629e403e912b102a3a9415a8ad9229e1b04160866902e10b060e181550896131c2c186ef1e02033c000840d16c905c60e180eb01da055426385831e8a2eac3878a9f1eb605c4206802b16c90ad61c486c90f2509ae4fb80df01f229e462b8acc831f1f4462440f9827e037c02e80f9031e129a114c76b1e25063e06981550b06167c263818f119e039c0f7c76b0771063e684820f12b603b401341778096066a07cc0df027e01741c4818f01f205b2081cacd01fb3c2451c40f993ee2b3436084cf00fa0d4c1c888190fe60dbc12a81df0af60b0433482150dfe061431e830914c602240eb407d86f62b7202ec0df027e03e4234805d151a13541c48a7901fa01f40b640fd8896416405583b3074901f60ed89f71e2220543fb88130ffe3a8c225859f06f213541a980fd0156186c1d281ef0d5219c433c817704522b7456187870f060ad430f808b07160c242a285510e5a10b4217810300fa105c13540fd83b63c4440a83790b061884640866907862a7a02ec46901f2037c09f8a8d00ba2b6451c842714f23c4440a87f703b619d444c83c301f911a607c80df08d20e248df816c88d3037c0c7c3890f2501760c78f10806f00dc02e42b1806e0ac2226c0370f5110b601b880c881300dc3cf40f9827e037c2168389031203e207ec0ab19022a7a07cca8d084e2b344fb8a391e2220643e388151d4a15ec626870f099e0d4c2c38417153e320409080ab14c610d40448ac301f2150407085090a0e0f3c26e840881f303f47f980f8885b037c56c842706a60e4440a8ea5185e2b32213c3791519037e213842d027e1e3c51c844d01bd1186320875c889b2b644fb8c27089a071c53c444d9b7a2a7a06fc13f147211344fb818b111a037c22fca8d15b22b7456186af215d113609f878f13ee28e456c9139159910d60459188885b109c0b6442b8116434a06fc4d10a82037a214c4cb0889109e09f816b1575103684184df01a9031606280d91f023ee2204c0dd21050f0e752876323223d142a5827c864f0954193439381a60d02181c3c90a863d32164c4bf096a2dba09fc17315ba2b5c181816f13ee0e4c1648adb03be094c2cc8ad9027e12fc42d885d1d463a941e1831906b21e1454f8015061a0ffa1e1cc2f07862b32164cadb0aee0ec209fc5770b3204fc2d584ab097e12ec5b782c916d50ec654681f915b10e4e181816f13ee0964204832715b61664566813f10b63a8c1c9851b15590e4e12c8393076110260b783030b3227dc5468381237e2b340e4885b1d461e1439583ff13ee0ec4186826d05e200948369064860727dc204811d07520c0a205cb5716922cd4044916686072d5c5a48b3501120c0c1d390a685c30784170440982de166456d8a79076215dc2d490e510ba2ab4752830d04da3b54387817487ff1cc455643b38cd208921d8cadb153e15dc1d643af8b861422113c0b1044d0eb63d6881e8733164c34d8c330896034c684850108fd0c4e0b58790832b065418983fe872f0464772405989162dfa01bc03702b601640b74393861a00521a0c44b18e10ca61f1844b098a43b2051c0a3000d0c96055811104690c7e11c8570810b1314780401189b602142258ee500223cca161c3e30f0e1e14354872b05850a1e3148153827a1932064c0c9019e001a09ec5ff0bfa083201bc037129a054c09e89350aee16643b283b30762200c19291db0e5615dc2d4886110720a1a0acc58d09b60562143c3ad075e232c8d389290507136c141413d806e24d44a681530b321d94478894702ba247c1828341125e0c7c09e8111050d0c7e25a88ca850f15d41d683b30762169442d885d0aa6201441e831f0652117c1cb8286863b107422584c90ed6000411280330a7a0f2418e42a396ca14e2141c53d1f5d08be11a8593227a08320aec121050608d20acc53d0a0d04f62ba83ad076204f411a4037806e23c2089c5770546207a01bc153006e01640b940378b2e0d94465858d006e32040b4891f0222044c497857502ba16a2089c58d06ca00dc0b481111902247c089815d0b59044e25584bb072624a201bc3890b2e02ac089892f01a6245411784ab02b212ec4a3892906ba112c7808037129908be130890e82bb217c794829b121d044e1d683b10aea12d40894159924e1e2c46584bf1281054e02c8938827b02ac089c4c308c101664a6813d124e0e6409e8927022601640a9872f0b360ecc1d78513109e20e44a388cb0f16250449484bd0815054e0a9857f02b1044e089893482b31d941d983af0762166c397884c8227)) (q (ReplayFast.packedGroup 6 0x1cac35482b28197010401884c5099a12ac065849a84130fa4314853483fb381c8138442828f1a6c619825d042d032e2ba8a608063010483b83630b460ea40a38209019601a42f8908f00620d1c10940cb8196051c02083e3222a14f40fe40cb8412051c83b80410b46032c3c88769006301a41ce83a707520d8c5f985f10586423c11684390426023419f80308413051c8618208858701a41ce83a907c62fcc11685f1211e11cc29a851d042d08260a39077075201041f185a109463cc435480cb0f161b7419d82090a720f1439585a910b63a8c24542099ebe42ec83241fd9fce134c15240cb819601020a3d077073a0ea402083e30b4607f40a3835705e20b0c36f90f30ade0b6c104907685870e9c1d4843f2162018a0a3d077075201041f185a10b460d5c3c582f108be12d4161869306520ae435c86df0d7a10fc0a390b109c2085c5f9847485872cc45838af91666425c2cc838111523a8c161445f8b460bc43c581d086af07f483b839d075201042d1879120ee1da42d18bf3041308b41a441fd80820f8c06591150a7a110a065c3e30a7a1282020d0770082026424480010b46168406584ab090e08243c5865309b20e64416858f013e0344231800700e60e9c70381fc8413010406584ab20ee026424483630b460e9c3c882f10de244140e8807308bd032e2d090770132122400082090f16194c065851f06ae112c34d8c330b1e41ac78e84811725032e020907704121e2c24483a7073a032a0fec52d0935032e83b80990b4207f426a800106c6168c5f980cb045b13cc1b188a7211a01c414091051f063902065c653000216b442d8ea3045a022c0658d6109ea13ec3bf8fe11866097c24b8410845b2c9457b821d1651082610485a30f2212ec25a85a30a4a2b02104c5a320ee010404c879105e2168424483a703a213540fed027018201cc7d141e7a04e43147f141b58b9a1952020c099091241dc2d183a700821e2c17881b509561bdc37281d108be018c81391170abe16b442f8f292162168c0b79199219e142c088910283a30cec1e285ab10ba3a9452c909714d106d62d1804105e241dc3c584890002345c05581d1096a12ec11681b50dbe445431591611eda409c32881e716a217fc38a8208836b0e9c2d08b931c0e018c81381b51e62135c0fe8538845b16840008dd906762bdc5938b29045a3db41c084fd0b321aa484341d1808241dc1d384891c2a12b426a81d1204e445471744ad8912345c02084ad0dbe44543158da717fa420c0fd8651179626c2256d07700821e2c19d8489074e38542d18e2f078a16ac3a9885b1c5a3a8c24586a9094605bc29384ac808312242d1879109862844020882c8987194c83b83a70b421224261852a8a5b15e4516452b8912194c7179077074e38540e885a31a2e2fcc0b781630b461e442c98653000238b480e822f08a213dc00f83eb0822297a261c51f06ae130c7d441d183a234fa294cfb702c114968df816e8127136c889851b012514867b385010efd146e035806f1ba1135e09984d68a272a4c84b8a8286eb13841ba44fd9d4a1f443808a4e89d30f8c74e44d782de04c6066816302620efa250c5a1094612847fa845109ad0dd639f837489af18bc363446b865611ac10a44d59c063852269d0650a5a4102261d0271c0d06de2e4907a836b36e48198e91036a06dc7f844c19b56385c0a18dbe895b345c0b180ca895343ec363449b94d6295c0d68a6689170f143c08a6a89130ea483b421984321824109447d88fe16847d7847d00020d2a23fc5690e160d2a16dc56d21e60002030c13100c20b6a23ec70b0a5e14cc1f68eec88f712cc0d644798aae30ea239c3e319d907e65688a8b03f22b52237c3d501a20a2a236c44b0992127a235c0471ef511a61e8843a8087010c7b3446382ae44ea116c22d1a11117e37e86f71c0d08b60aa859101a6112c116443185ee3b12215c30905fa10aa216c1330262001a215c305169d109e17e8b0e84f3175413c42eb84da0baa20bc6990d12006202bc7410e7e015a16fc2df0b5910466b180e909fa3982205c03f04690ffe17b820c877b157c8d8433d864e0cf2066c0c701990ee613981a6858714f416143b583be095410941a18e6206821d2c4cd05850e5e2d1813e85c3087425f86848593385c70a8089182e150a0ccc07d00ba1e3409fc16f019f0174067878b00f9033e164805d05c208d403e816b06ce27dc1d38397027e034c0678199023a102a0ccc13f097e0e9459b80890616385c69c85f100da10e419a819901190e5e03e816b15ae0174170823513ee02ac1308a6285c301f41cb816302d601742c989f707520e9c1dc877b076a0ef464082e108150ee603e839700ba27dc0b1816b15ae0ee41d483a7041a0f0c0b582e115ad0f0e0b1836703be00544cf43bd8956405c09f43b9827e0d041d243b584a6077c1da42e195b229e41708a62872f058c03e816b13ee0e5c56b8341074a16b443087b108bd0e9625f84bb16d50e5e03e816b13ee2b5c566857507490b261d4807c827f04fc1648b7880fb01740b9878900f90b0687b906a820713441e48541087901f603e816c81fb0dcc61980d30d3616fc5f2407d957605cc03e805d0896131c2cf89f7106620643d881e508be0f242a08f331e021dec0b1850880fb2b6402e8173157627dc160807d16e6) (q (ReplayFast.packedGroup 6 0x198425a85ac83a304242d6859909662b9a0ddca7110c62aca0d6c271041905d60158060821315d42d440bd861a005201dca670d7e29f201ac035151600d401d8ad513ea0b84568403ba0ee00ec3c591ca807700d401d8ad4817312fc168809a807700ec01a83811ae607e4084403ba0ee00d4834803b0f162b4a01dcad5007616642d4885d1d4a025e0ba80478e1e439484b8aab012e2a7201dc03114ed00d601d84b513fe011c01d84b5006a0f144fe4047807612d401889e8807700d401d80b9017a011c05d81ad169619dc5a585750b4616b486b885d06d2038441e86a908ca111c14841ad8aea0b1a05ec0b9007600c401a8b3d167e19cc2d688610f6237fc57540b9806a00ec05e80b9035a417457441ad817200c454040bd817202f451582d11dfd02f60188a12817300c42ba8599035a16ac42e8ea5017900ee01d8031006a06ec16880b8837700d4018803b0b3229b44318a92807741a401d8031006a15d42d6885b10ba21847518ea50f8e011c0ce8599070244a41d281bb20ba02ec21a8ac883771cac53f909714de136c2c68c8102423ebc8a94047806200d433089e910c627f201dc5ad10ba3a9401880350aea06741c0880b0d5215d401a80310b5a2174752825d033a44a4395906910c21f1c023853d044e0f0c01d8a70808f41dc1c1836502aa168401884db0b1a14f419d80010816114c0f4828104520d2c13980470546114c0aa858d0676136c7f681f307da120c00c800707ae086c0dd911d07521bfa023c2730b1a136c83b8365006204cc16a82c5000e009c0b4918b008e012410d911d03a1097683485ad10ba3a9483b8031006a15d422791290e6209744fe8eff141d113e5158eff142509760aa85ad10ba3a94018858d0a7a0cec000840b08a607a414083be833b2ba477f8a80817b2b9477f8a7c81732d3477f8b4080b32ba440f8aa6806b41dc3c580b900b2147c2d69077017a0ea401a40bd8b4200c4117819c806b02e402c851f0b461364018803501b635e205cc0590a3e16b443087c7017200c42ba8ac7065229f4045844e8173016428f85a309b200c42ba9077035a02f41d480b8817b15d40d68031045e02f4194422f8ed2102c229858b02aa0cec1f583ed003e08ba05cc0db017235e20cbcf912091016683b878b00b212cc25a89fa80b315d41f1825d065200c402c8a91017b15d42cc85ab0b4202f453640598aea09742cc85ab10c21f1c42d8ea300620f8c3b48381035a44a4405872b0d520ca402c8a7d02aa164c05d80fb01c23e2c29e819684bb097425a82c2817b19dc05d80bd06d109762d6803107c616840cec57510c21ec44ff8ae71502097433b80bb017b1aa40ce40598aea16642d5885d0fa202f40d68a6d00b228ba05eca7d168628f205cc0bd017202ec52340bd8bea277a01ac03513ca02f450942bd8b160af21b6c04d0a41004629e8010846f0db411b4063874e018a11cc567047110e63468610881705548c640df8ede037a033c62500cd0a061c1828085ab0b548cb42f180620e5a00ac2530029018e1d480628473156411c41b381aa06ca150c2fd05410a967c582f10c5e0a92174c70f05d209f2165c57706a60b2a1e2c35d0cf60192117c027045d0b1e4318eff0cf6153c16343c3817610d212ec6770da9079e88a84688077166401d419d90ba39cc43041978b42065c12e4109944228943578a148097067402580470469032e01e840a80c3077c0844031a0ee018401840a58052032c83c40318062136c83b81e704b20d8c2d080a5013214f41a484cd07c63ebc28d8fa30dba1b7c35e86b90c22441421d801909d2008c39f8eeb0a0d00c601881e720ee1e2c1e19069237e288a1e1c03103ce41dc3c586610b52217475283bf93da425c4fe43bda1ca27ba1a3cba31d190a1e28d913e845b146c11641e7a0ee168c0f38286845b444c04841e789b62fcc1ce83a90f221da42c5841d06763f5c0f383490a7a37c47d741e78b42409c5f984d9094608b40f342878b462fcc83b83a7075200c42d087910ed210741de82871c0e023404c8347211d0a1e5f987910ed20e741d486531f1e0d24116828702dd0ef65048a01140a282c1abc57508f50d1e29e851a867f1abc1ed433b8eda3882194c9fb13d606b44ff42f187c616842748f8b1e6241f425442d9827a192a161ca2909662892159cd9901ea3502143cf8b0b261da41f185a108660a1c0cb83bc8413082432641d19a4a0742110c383045104260d7810900fe0d2a022c253044206bc0224227a3961a3a0dec25303be0d8c23540cb8cd20022018d077006201862d18253074e00545f9838503be0d8c0b7820f00c206f43c881a709b614f41a48faf05b2032a0dec3e30b420e1412981df06c6133436091bd21e6119c0c682db0ace03b41a581091dda06f438482a280c3083c12983a7002a16841c281df06c600041a580610f221b04233818d01da042423f918d2332125c06a8fbf0379042613a81b1044d01861b1838503be00041a5820f0b42164c26d918d2332114408480ed16ca035424c80271f7e06340de8061077d06f67768d370a71042612984670d8a007c10683c3045d032e2d0847d08fe1c24084874507d614c2020c7690b163f82018c5a3006201042668791019641dc1d383a909b614f41a48faf037a05bc8cc828720ca381a12ec535077a) (ReplayFast.packedGroup 6 0x6c21182c506010c0e558803715cd0c0617e8037067e15e451842fd85ea2ad217dcc3702dd0be655982f5825a0bf41d48ef285a3025c574403588aa00d2018c031072d0b260198620806341a4163803083af0ea470a41a98aee15e451f41478c86075a05cca8320ee02e42d1801b02de1e2c5498147237e29b20a3c57706c22a542cc90e50b522a1442e826d061a3a9409081a88173006c8348147186e02e2163c15503a902e654989eb152202e453641478b4605bc1628d0901a60ea40a342c59eb60d84392833502420e9c45642c38baa4492042c44b01090ad62b382b4857f0bec74a42b58b120c0c28542a38e5e0ad2148c733142d075620e800100231314008834881bb132422580dd044a434423681d50dfd037635e844b03de037401983d319e109be8df801a84bb1cbc8ed403d807a3e5a12cc3590ec645fa0dcd027037201cc25142379b6e3582110c04d07b1074653d81d115410876317801884371a5c390820c8413102444a871881070cbc04141e98fd21c6209ec13d1e9507761be878483a3061c532404b86e6164c78a804a83931cbc35390a2822f1abc08b8972834308243294179809a000a0afc4490d5619b40ee865a822f22fc40088bd10120682084c5810a0d03ee25284a308a60f9c08b40c7899614fc7d640bd83be0e1c1dc4047a332009c73e8006803700d400d8ad4806f16641bf873b018e151c8ed401b803600dc2d18798803700d4018801b159a00d42cc80470a8e031c5554047a2620a44555401b808e00dc05e803515a200d407d801b13e903ee01a89f5097e074205ec047006e00d407d8ad1017a15e451b40bd946e44c442d885d1d461f4410e8109151602f40af40fb806a00c45664047a396011a01bc03515aa41a407d8037006200d4067878b157205e403087db037704b4555417986022a7207dc035006e15dc56940c78b9604b40634037806200d401b8b732262219c3da80fb10662d8207dc78b02f100de0bc81bb006e05e40e481bb006a00c407d834f0d222d120e4c1bb006a00c401b8b55069a03ea0ddc0350f162ae20bcc03515aa011e0238035006200dc3a88b70808f011c01a8ad4808f41a401a8031019e44c442e8ea515722b4c397804702f1067608b816883270bd415f4151861a422a030c26d024208dc6404059825a27ba01dc267073500de39783c0806b41dc01b8575006241a40678597007612d42d388610f8e00d453586bf150100ee01a8a13006241a406785970aea00ec1618a290b4a19dc43087b1033900ee01a803120d2033c2cb85750b522174752878b089d00d6535803520d227fc25a85750062033c2cb85a910c21f1c7ff90de806b00c483480cf13fe00d42ba85970b5212d4535885d1d4a01640d68ae6806b12d42ba8a6b00c209642cb85a910be3ca42d18035156a0c3401d4035825a00d2030c78b0b2e16a442e8ea500b100ee18582c8806f41a40c98151006e00c406781c910b63a8c8518e5f06320c8c0e4885f0f5e3ca443087b10fe61f1c42e87f7096a00ec0fa825c806f064c018815100c2033c0e4885b1d46172c42f87af1e5221843d887f30f8e12d42ba90a303762ac401b8a5a83771da4067836502aa0e0c0dd81df04a601140d3822104e62164354818d00e606c406684308377428c54880370935064e3c5806082a315d403081510b3216a43c588610f62086a0a8c031019e16642ba85a910b63a8c2e5878b0ed205542ba89fb13de12cc1c1832903be01140d3827323320352063c73b0a2901862ba8031019e16642d4885b1d46172c15184b500c206ec43087c710ba3a940f4406181e200c412c80cf0aea16642d4885b1d46172c0a8838503be018455981390226216454b86a919024664137819280c3077c1c2825910b63a8c1b2815504422164354818d036202c4195866f042a031c03041518aea166406785a910ba3a9442d8ea304e21cbc8518a930a2605440bc42a38aea16642d4885d1d4a46dc01882a2857b02f44f642a3819e15d42cc85a910b63a8c2e589ef0aea16642d4885d1d4a216c75183bf214602f44f542919ad6216a138c5cb21462a12113c73315690536096872f1569025e39791288063168c0188172806b022417c814c8063089c04b803516ee09c425f85ad10c200c401a8b4703c22cca138c0351449089e0188097006a16648348ad114ee27d420984bf15a616b40e8c1ad14c1057e53b835b02be0444392841e812f025c01a8ad4812f1e2c8e5859920d2025c2d44109946e20ec54e4095812a16b204bc85d1d4a00d4018878b14ee025c56940fb8b320dec3d140358212074408480310aea168c42e8861107a1f1c3d88227096a00d454080fb15cd00d611384b510c21ec43e3885d107a04242ba85a304e203ec1388035006221843e387f30f62217c79487af044e12d4140c21f04b909c6018810910c21f1c11384b50075097601b8a54844f21843d881090062086e4fd89e9096619dc6ff89e681f702ec33b846501f61b5422380e10d520a420d6c85f0f5e21843d88dff0c860c2c33481ac833b37fc50541098212168c0b9885d1d4a00c40ce84b50f1646da0ced06910c21f1c42e8ea50f1606720fcc235057a03620cec0310aea06748db859903d243940dd41e983d207ce1868ec283d316642ba81e910c61afc53441e994fe207c53741098212))))) (q (q (q (ReplayFast.packedGroup 6 0x1456741c1800a2aba0d6c005154106ae0028ade835300144fc4183800a29ea0bac005161105260028a64825f00145704129800a2b8a08ec5410a11044e63f81cf172903c6189879281c717f416640df8ed61db400c40d3865a3e7205cc49707b902d61a3870f10da2e8c74740b1846e02c473f84031cdd02c62038dea815f34e470a80f71aed026e00281d080cf095404086c1099e03b412540658b3e15c201bc005023900c6179822280371cbc1484005a0d2168c0b9803103522a9c2cc80670f162a942bb85a910c21f1c002801b064e29bc1ae80650cd200dc2c884c9010a405c54d80ab14b212ec86f40678b46420403380310352006c0028037015e166404d40af80620df204dcaa31532104c0578a6e80cf00c40d48037154a06a40188aa3097e16b40d68a58806f07cc018c3b7006241dc002803704ae1e2c00d83270b2206a453f8365048a29a41d39134806b05543608034806f00dc018c031013500de04d801b02aa02d403380371561019e00d815503aa001400d9077016a06a406780af15ca026c1828005003629f415680b1043e02e425d8ac7010a0d0433480ab14ce02240c3812f0fea1fe43fe884b0fe2210c0e9913100ce07b205cc0b914cd02d600d815503aa001400d9077016212fc2d6885f0f5e3ca443087b10fe61f1c04d81a9015e0a0405a81e114d102d6002809b20ee12fc2d6885b1d4621843e387f310721ec442f8f290f5e006c06781a9015e0a0442e87f7016a02e62d6885f1e520984192829a816b0d54182872f1cbe06ac42c875d0646297c3658f57068102c6058809b003605540ea80cf13f627a4182872f016a27cc25c88a308c102d6182801b010a0d0433480ab13ce04bc32191a90ff102c683b81a9003602bc0024037806e0c0204dc0b10136006c0aa80b5063a037a05ac1130161026e83b80b10036055405a85770ede06a400d8005226202bc42e8ea501362a0205ac1d501bd02c605890770f162ba2058c9ff016212fc57340b181e22b9c16f85ac815f0dbc0ef8d0901a6094c109821902ed0256069833d0d360caa040c36f02aa083c360825503be0e1c114833f036205d40588214806b16847b680ed08da13242c8844b05b6118c1f58571019213841644011860a0722002c005152a004454980310171001683481550036001418040318aee16641d64005800a02041c0857704b900160aa801b0602001401a8081003609bc01890770f162a9453f81db07021d94168854b21460c1445d88c10392210c13e82e30cd20214564408182aa00c4553801b00222ba40898300806b055400d8301006227b41ad8011844a00160f88005006a02545728081147a00c4551829d05e22b6453e80110606060a040c5770b1211545738a910702166449e815503aa00c456c8aa322620d64165885d10c2217c1ed91db00ca2af475287c71e521acc35887350cd20d943ba80850e2e0ac456384090976022c43e80ff0cfe02ac05a80af02d20204088844d0252052204ac00515ce07c4548803508960e042cc8095147a15e40718a7d03b6437418180b705fa12ac1548ac681c72b9c12e82f0812b1da40028ae7152200d4225839906d200c453e8aa303b60e043b290a3060a097445d81c90a960ba201ac035000b02542cc800505e207c407182e1038229b2071c00501c5025600282f1003607c456e8a81058e12fc5208579012900160f884bf06ae0b8405c8397000a2a4a1cbc0b9097e16b414e8a2f035a295a1abc35706fb06a4553435783e212fc1ab800515d10d5e25f85ad053a290416fc1ad14d507c60f881f3835227b20f8c66113f627ac4ff8bcd11761f441ab89f503e227dc87c82c713b907c61ad866113f627ac4ff8bcd1182210c45d87f706ae27d41c08765053a44c44ee85ad0a9612ac25c844b073227cc4f48f01060a0d540ed87a50cd207c40e440e383e6006a002c5770009020604080e305bd06ae04591190c8206ac23043698816033a1adc11313f909167d5824502d10d3e0358136867f095476442ff8e5e1ccc5ad4035806a2b42165c2ff06f20b2a197c501046900162cb800486530d4c74c40bd82ae02f2018c27b006107064f581c1145d0c0e51e89fb15ce12ec2cc90dc83072b245658183158d0bee8dd8e3885eb1bac8b942b581920ec204dcae701362ba2145cf3305161dec7e442278e5e089a0d1c1a30ccd071e7fa863321d906a62d18173035209ec0e38030835306a400d42258b4610da0d4c1a920ed07ce16380ce835341a40f981a920d22ad416380cf02720bd20d4c1a90aee16642d4885d1d4a216c751906905f60ef40908c810b46139c538835d18be01943878669058e1d1c06782b50e5e08945548543097614242388e848603075406741a985f61e2c18089fd03e62ba40d48ab309ce23040908843229a0b8c564430195d229fc51f85991db227f20d4c1a915b50bee17d801a85fb0d6c3e987ca85f7168c0b7817306c20e9c3c88f5b02421c9419a88ac85f31cbc58d42c587fa39ea159c2b31c5909c623488928237046c00340978b62348a018c03120ee025c05c41a9956600dc57440978036168c17d8271061a09b4162878b06c207cc0d4913105a221744b88097148109c62878139058a1e2c17c85772262216c751827105f90b1616285a30f2201840b742c58b460c0c3c8850f0272) (ReplayFast.packedGroup 6 0x3ebc16982b68307088c3ae40e18e2a072205dc43702e602de05b83a90356051c0d48053035902de0b981ed041a077c0a383a905bd0056398871506b20052029c3a70306061c097867500a61c5471f405385e2060c0c3812f0cea02ec13d8d7d016e074c1b280e100a5061e05d818306ce0f840c3827b08963b4c2808b8b049a386c13f82cc8177060c0e880bb0cee35f4178c3a9030f060c13d81491f56061a176c5bf0309055e0ab8854816746d405942e98ef611e2171ce371c4e091c7154187830e0b3206ec03301b90b860b1807e84af0ed4196825685bf0dc43bd8b1485a31ccc3978b5e859f01bc2f842cd9bc20b2e2de814702ea37dc6ee42c98d5e1b4a163cdc51c9e144472e42c58f1e06a20cfc19f01610b0633b814504461b6215dc18509ee03a2158c60120910abe83082af02110876382821c855f18bc01142a7844627ea14fc37105ee306a14ec57b065100162028004851312c4002426f897a0012133c40300090976200800484b30ff4002424f87f60012125c3f90009091e1fb8004847b0fd40024235880e0012111c64100090866157805a81c71b6c0714215875e051a0b3c04d07b213bc0b341438a760612018c6031d71005600a85450aa21dd401888a88283077c1b183850695022e045800480ff05040a1807e817302e41f840f58a4603d468c8d6c829b053468f418b800a02b418b8099031507de0cb8eb7015905060a0807e83c7097405841e18c7218b407441dda0520b9a058c0b1088a00120a2c4af0009050e0a181451a39067622d8dd482033d9c08083d8832f0c2c11140f581ea03cc68a418b84de35246a383fd1c850616221824b000905461128d7f08ae3602074c43f01d200120a7d0570009051e01b81a8822f08f42a440578a32153428b4047843646642c68155019e0da426d822f06761684229842d0a72015c02340ff86d60672047c027011d03f61ce83a10695014e0c181ad060a386a00ac37f03b900160298acb03c200143c78ac6800b03fc56480fd000a28d48ae8a9b06c21c04055811715120e144f98c2714ea094c00a81df065641e41448212822f27cc0a38aa9022e297a0a3c0ff1592001451a80fd22ba2a6c1b08eb3022209b4186815112e2297c0c287ef061602240a340ff8f1a078207ec1e10f1a03fc3eb88b50f9e3a8c0f08ac90b02001451a90e10cd20d7c6fd80010f1e2a6c56380fd10a616fc53a846f089641ac377814f06c20e140ef8f6304a6035410a8247005a081a0a7c59f0f1e2b1c5658a8910a2186c85186af12e6065c5618783155214ec186886c81ff1f5c45a81e1000a28d43c68ec1159103f65638ac1185e2b22070c591049e0a7c0fb4005800a2adc0b581e080a7001455b401389b621ea002cacb000a004c4f98c571582112c0298a3500020a9c1b44005800a29d2029c005002627cc1bd857f0f6629d2009c0e1159100160708ac900a62a6c0098a35054e0012009c37b21020e240098813102a3a8c0f1405381c22b241bd8561146a464c40a8ea500a62b1c8df91871581038602990810f122b1a029c9f300a642040708a3501fa2b2410c814f155103f607e805281c303fc1bd8351072220543e888131d46014c840818b23ce400c52f837b06a20e44840805301fe062c263859f10321f1c354902301c2448a0c5c0ab016e1bbc34d8a7481ff0dec1a88391102a014c840818b1591014e1bd89f300a628d47848ac080a72b0452f89f32102308c40c87b10f8e022404c85870d920dec25b805301fe0dcc0558653046a190c6ff836d08ba356207ed08101fa29d41bd912b10263a8c84080010b3e112c0f28a89201e0da210cd12110263a8c1c485cb058e01f2002c27b000a161c1b5815500020e2403e859d024214ec26d831e83c7078c72f807c80a72b240298ac083b7166c10c414f80020d4c4f98833102a1f443fb8ea5029e29d46158675146a076c544838704b20e8c54d425982aa09b41b58cf91901076e75286752322152c3fb835306f2076c78582590156320454d414f9066205475285491582205c79487d1029e2a241338c37031628d2133c37915360a745d582b11469053e4f980010712297c183808920123adc54d915d146a3424088814e83b347d41ec41c7859e01dc7fb907f0c7218dc0e3419f81220264037843a80631cc41bf876505e6099c751880700620bb43c182bb03da0ea40ec819e83af0e9c0eb415186c20542158c4c723450aa60b981ab0f1604ba05dc0bb03a1095e12a8ee6849734a412582571ab90a8e1618ffa82eb0c141858174853b36f454d40658b06112c03242918c56430200fc01f05210a6e148838e853314ec8d842918526013446942818b023f8213ecdbb1bd20514696426f9c8a39341fc8d4a84c30dbc8c0425d8c9a3eec329425787f6359a125c4070589088e184842681d3088c20880e90531042e0858136848b2aec1e38abe846f1ccc17c42259c96395422c8d84837706ec56641018c160402111c4110446100c1fa8d5e844735641fe8e6484330c24397837b103907ce15182ff16c507c63298d6681cb131c2c182c10ddd025e2e4914480ff025c6e2400982ae0ea400480d480a304b45584009805219a40aa800b00a2016c528800880b7014403f8345066600a433480e4800b001402d41ed800a2a3a0f0c0051589074e0028a3a83a3)) (q (ReplayFast.packedGroup 6 0xdbc0238005005600bc89f80731bde342413080cd00ee0e1c139834b0ad2043c05680110b7a326203bc0111fee0c3c09c85c905c216ec0f0854107b101ce017820f004d00be0088073008e00140d7842b061e01ec015805f09f215040174073802200140368077008e06bc187836f1bde16f4038402b80220014023836f0b0e00ac6f78d0904c2410c0398095035e01dc18780710a7e16ec0ec818a812b004403980cd0262138c7fb81d30c5a16ec0a14073a06e01ec098402b80220014015807b00ee136c14c402b82320014023836f02aa033403982310022025401582d5066101ce1b7811f00e500ae0ef81a700560d2a04ac1df0c6e3fdc1c382dd05ae069c015c02b076a1e4a038cf4700fd019e2658010800b01c4023831101c202540ef800504aa02dc8d7801100e2019c77540b786de01fc04d80171e8e3c62002c047000a1e4a04dc5bf002102560088005008e0dbc2c3913f00ce1e4a002c00500e2026c04a40a78a76004204dc0110b3a032c04c80910a7e146a04ac0110196011c188842b01320244037854100bd001600885bd000900be2dd818a800b00140388047062210ac04a802f00bf01f409c8747058d00be0088789005e426405f402f8022029c0c284cb013500160088071008e0c443c481eb000a02dc0a58415079e42c4692822f062210ac03e81390e8e017c0178e570c32383205bc011000a01c40238311085607ac05b86130b9218ac31a83e900fa04e42a0802f80fe05dc72b8d2504fa08dc2f78dc71aa23834096802e816f00443c48153016d006e00d80591b8d02de00880b70852001205bc0110a8200160088071008e0c4421580950f12026c05b82d9000a16ec72b82a70116353205bc01101360c44215862b0b7e001204dc01106de466408040798d8a18ea038c011016e02f41c3815503be069c3c4836f0b0e026c0738def04c20334832807900e20cdc128820b027a08342df82ba81cf02dc02380bd02aa077c1c3836f0452466410d819b00221e240ef8f4701cd026e008858712ea004405b8789008e0dbc05e815503be0e1c114821b0336026c073c1b3053d026e04d8011016e011c18b82e7017a05540ef838706de08a46f780cd01ce224c12885b30b7a146c7fe40e780220dbc6f785bd05c102de1c380b701e103862de801081770a5c0a289f4816f1b0419f40a78882053a04dc0471e8d023e77b801080a700442de805280e7077c7208ec480a70bb4008404b82060042023c16b002300440d44037859a080c0df81cb1a61005e85881c5016100460b78011006e05cc1d48175002d01068138f1b094500460b983a70021005629e84db030d00460b9804b07520d8c00a803702ea05bc0208011010207b48df8047035a04a40e8812f01c2075c69c80cf0512430c2d084e90a7a0a1a00ac04b0d920aa40b98037035a070400a8128809705bc0b980110f21011e0b580890291011607b8d7a808305241d4817500220e9c8718099099a1e4200bc011035a04bc04d8715074e42a2008c76902aa1e340a380110752005c10f838501761dec02086970282077c07680eb008a0c84066827707fe039c124862d212a03e2022c593011d01063c681470096005c10f80bb0ef60ea400883a7035a05d41668e1f050a36a408f811901a9005e3c6878b0356051c00b877b00a61e343c581ab00220e640a381d1096e0ea400b877b016e05d40eb84931c3a1abc09440178b260d943bf878d028e056c008801702ea010402280a700e604fc03883a70d2e0ea43c681470f161da40aa80470ca6068407e8433040202ba09fc4f3027d029e3b480ef014e102a09fce1301f3018c0a4404582b601043c681470f1605d41d3869700220e6400b83a90b261da41b28155177e01140b48f830642080403980fd008e22840a4404782a6077413c4045802e2efc0cc876902aa058c0578491090e123427f84eb01f240a41634041a18600461d4878d0f16011405b8147035a06ac10f81ff041a1c3c09480110732074425b86af060a387409f81290b261da40aa8f9100820cec0238485043a07043988e3483ff1e343c580450356051c029c1ad0752014a022c15b0f1a0e64334878b0356051c3b481750252074425b8045115e222c2cd8047038101163c681470b261da40aa81ed03ae119c0a08045090a123c11f415b87521e340a3804b01360b320a2c14504d504ee17d802114ed04561128ba6815702ac16289fa81570d7c4fa8673185e22cc2d780ab027604544fa835f0ce630bc45887b113ce190c164413b93ea0d7c61788a91d4627bc1bf9018815727d41af8c2f11523a8c15e80ab13ee172c4f740ab8d5e1aa44fa835f185e22cc2d786730afa056c0d4813b0dc23dc44f5811101560d8c233832b03be094c1c2883b0012084c4f688d3051e07fa15ec6af13ea0d7c61788b30b5e19cc08ac9eb02b604ec7b88115057900ee1bb803a85bf476450042d3869e030a168ce271c6e0b8c12e848d1c5903e605880f909b10ade6bb8e1501e6365214bc26f05122b4213dc27b1c4909fe19686e88497399c6b0824b1ce909ee69f824b1c5109ae568828913f5093624e80e8844b335c11a8ce8800b0014112826704ba353a002ce451a96001472942259a8e08d472441d38b3a40dc1f98296833b0b441354151844a06740a841c99c4e38b41338d40830f) (ReplayFast.packedGroup 6 0x320406f9127062e13fc01b84c080d3096c04a80e7016607540f780dc80cb327c098831701050046070810100220eac04c83e70be240b40738425033e430c032816d1e2e0984098825b015a0c5c15b4065813200441d583e70be2023c073902d218601946d390830a0901964fa80e70dba0082008d0c301ce02640348065020601746cd814509463cc488a86631e0e10ec08086e702da01d4008812113ce0c5c858808c80230044061407581ce128c37381011e620194081815b013a3ff47a380ee80d3366c04c80e700d60d3c04883e3021e079a032c10f1fcd018e6958d34809315b42b7856708ea007402480a28083029c0458223012607c201ec76b09ca019201bc137017a055a014c22b1736039200cc0e10309003601e80370c5a018c020801900f640dc1c38029016e108478f8d9315e20004172800d228500a60318037007a010400c9037070e01d40fd807b02021bac014816d010201a203ac0eb21dd01a603b8069015a09b489780fe80d3053c05c83e301b200e41704019806e00f403180410dd61b0c080862d094603b465c82410476086407080e502da180400c822902ca46ba031c037007a030436090272229016e18b915f006d012e0a68d50805b0e1c009402b817e012c02d83ab03f601a403a83e7025201fc016802b005f0384031402d8c0e0602015c05b009601a41f7802d00ea04a40fd83ab005202fc017901722f22c04692802b20cd01fe05f809503de038408a40698096016c0fd83c90002012c02d83ab017e00bc03480e1022a01940ea83d509be3e6c0038129081a027c83786f3202d01a607080bf0096016c1d58063829238da02dc04b017e00bc81d82cf00b602fc086405b80a64054025c13f0096014c83a805a8097038409e909b017e04fc0c286df0c02189c025864e80b704f405f802f207642540744029817e01a403d807f00b601a431c80a9005200b606f83cb000100a6034802d00f602a450c83cd012e00a403280bf00fe01a4813807b02da0ad40838152805b0eec034402980d201ec0548a19005200b4031409780d201ec0548a19005200b403f9027089600bc20a809707ba04ba054c069005e02fc03d8029207603842f880b0812f044c165402d80d200b40a3403d807a0b340e581cd1a8501fe034902700f602fc04a839f1e0a08cc850403d807a0b32034c13d018204fa01ed0fd1a71002604f8047007a467406b8049021a00f4023919d0202374c06d80f9013e035c02481bd012e01a40c6800903be3f3c2fe817f074e038407e82d500fd025e04a8ff9015203a2034c0e3049900f602380d5012e0504034803d1f061b140684141812e127406a847702770384072c43d0275025e06a844b012a04fc30d810101ca025c80980d508ee04fc02380950896186c072803d021b0384058409781f2025a072c38500ea08041058ef901a103562258047012a014c072804901aa186c02380e500a6012406a8f8300d212740708185010a0ac206ac0090cde03540a0810d00c903461c2836301a23cd420b8fbf01a9056e84f82d300b9054e8d681c7235d05266a082351c59051e02982ab011d04be5c7813d048604fa08dcf0f05463e2205cc2171c3602e2084c0950ae103ce3d3850d0e8502767168d7b01e63662019c033013903be26e8705021101460288ad8815702ac13d40b982a229da055c0ab047a099c69e40ab9a760964711408793fe27f405589dc80a700bc05f906a8087026c74240298c5602fc225900703f633c2009c31705d60c52007c3750031003603a80b88017002c02986eb0ca5002e04a80bd01360384334800102a600343bd8013001601bc02183f11f3606dc37982c30052021c16890828017004c5c7800d0ef618140a98095017a026c0708001022a02c46958f670b8613b478e800b10f62d9424a86f3001e345c12b8c9b05bd004e006877b0c0a054c05e809b01c2024c08a80b104be3d9c009833b02021a9405dc26102d9024e04a80bd01c2024a043c57122260524229811a801b054c04d80e1001a172430380b100de04bc1f8400f8f4e1a9432f9084801b003c37986dd0206054c05e809b01c2003403780bb217a021a05dc147171d021e070809b017a054c00781030dba1bcc0068043028e026c070806f020602f41f88291010e420c2814087a166021c05d400d816234ac7b385c3052a051c006800b21062e3c1f8829101de02ee1da832d067d003e0a980950136038404c80b104be3d9c0a38f4d001e002c7cd84a501762efc6da41538c56402a029c09b01c2052c02180528277092c09d8d57047a357209dc24b04b2099c731409d803202740d14123842e04ea009c1230025053e7288e4704ce3532009c0bd0025052e0a58e671cc6093c737414b829639d41238e7e829708f412e8e7a80230abc0084149a0c20042084c1090021007e00f8010828f0a6c00841459ec200420a1c28100210196032801081cb0394008411d823a0042063c0c7002104fe0e18010827b081c0084131851a0042097c293002104a64ad80108247167400841198a820042087c53f0021040e3c4801082031e3c00840f98f1a0042078c4d10021039e2678010817f131c00840bd8b6e004205bc5b5002102562d9801080ef161c00840738b0a0042017c583002100ae008844b0b3e160c1e98122800b00442c3815503be))) (q (q (ReplayFast.packedGroup 6 0x9bc00740578116003a02ac2b3001d00be000802e80a703d4007404b83ea003a024c09503c900f625b800e80730004558403780022b9a01ac001157900ce0008aa28063000451e402b82aa00c2007c02b001e27c2015c02b008e03e404340319d6e0012007c0e1001e27dc4b389fe801f025401884db001e0fac297874113dd003e0078389003700043c9400f871205b404a838900661da426d80bd02aa0dcc2b8800f07664552007c00109b6197c00d8fb1001d00ce4f78031871200cc03e8035006e0ab418484a70002136c05389fb02ba0c4400280310686229c0174037800227a44fd802b13ea0ddc184895110321ec41608389006601f401a82ad094e0574188809500021da403984db02aa15c41b9802b13ea019c011845305060d0c0da8fb50d4203648aa832f02a100d6000802b13f627d408b89fc806700d4000837713f600dc01c8733005604b4177830913ea0e6c0c9831b02f609a40d2818f1026205c0af87af054200cc3ae4039800200ac18489fb053a27d201bc001005604b43998377061227ec4fa82ef053a0004096873306ee0c244fd8037071a204c40b880710961ebc1cd819300ae0a8415f875d04d2028431f81e8806f0ddc18d839b006b202440b8e9e806718fc104402980020ce47c68028805700ac4f340318002088c3298e56805f019c152402d8002078a014c43b0295008e05e833a804304641c5401d82323b9200dc0bd21fd00660008264802f01dc13040138002194a008c00104c5003604d8e7e8017025420740078332001c07c8047025a28c402c8ab300160404028400ba27206ec0158a5a800f0ea409c87471b8100060708101001a1b040008255000e22e484785f1020a0ed2003c0010026039c003801105ea002a008c007001a000412a8101002e025407386c10d8630d40089115093e039467680eb1fea05b47ae817900460562008c101001a095400980a50d82039c16d81f7002e07ec1f18651029e2fb418b40078022000400386eb020200340408005062a04e4038812a800f003412a81010d82039c00c8fdd0dfe02c400583e702da02041078005027205f2000c101002e025400680e70036006400e80b10002453c22580eb01da05b4804803507e20f341e58007007a00ca000c0e7003600740588019002e003436080950042036c062915b00920554000814307e1008600690b5003a006c00c810100420f8c1f68029005a05b2014c0e7062e02b472b8d4d046a3942010c00d216a039c00d801d01622e6c0808103004203b40b6802d015a00a2016c07701fd00a607383170236395c6a68de91b06073c07b89e68043039c00d801d01622e6c0808103001a1b040b68c81062e02b46ce80e7062e046c72b8d4d1bd239646c185ef039e0154278401d8132006c00c841900de17c4047810107c601f40738103003a1bcc0798e3d1af638b4713872f08b22b5200ec08f01ce008455c896715a9006600686c101ce006200dc101012a039c00686c10dd61be400d9115237a11b401480eb01da05b400e80e5231e01fa00ec0e7212a2e5c07f8317015a02e200dd03103f61be407381c90dd607ec02986f902020f8c03d80e70246432401880392359005e2e4800d0d8202540738101002e1bac32386f90c56026423680e500d242e403f816c802f003436080e7002e18d400cc185094609c404c401782020034360809501ce005c03c849f03623fd418a819700bd005e080809501ce0034360863907ca0fac1f78099000202c408a8017092e00dc78e80b5005a0c5200bc09501ce04542e480b102ce040c81190831b4e42e40b6850719020b0a00ac0bd09b608b2006c015001a004e8df8011820205b2006c10101c2003407380110dbe061424a9027002a1b9c36e82b901620294081801302860174031802e802700340738011012a1b7c0c28495204e005437386dd0572029400e810322e60f9c02e802f03fa0c5c78b816d0ae21c1c00b810b0025005e13f80d30fbe064429480cc801b040c00880190202038403a805d005e003418a81970e8e04e4025808900350036008801500320404073801d0372038404a810300ea0174017816d001a016c1f38f1700ca420c07d850708721c7c0b0400d86de039c18b800d0106005c64f4083840a4584703400d81ce106c0064065802a05b41b780e700223cd44528f831e320194090801680b7039c251818509e6192437c805b02c204840778e0a80eb025407383e308e63e2c7d18133114d00be52e896714d5006607080e70032007400a80950ca23d7437c800b0c0617fc10b8fc90c35006600880e7003203848138101002a00440738115016234ac00080690c1602f40b6836f005e3d1c09084ef062e02b45b280f51a4a279a017c0951e9a186c64f401d802a004407385c90d7a00bc00e810101c202c4034c0bd07b2088405d402f8022039c32383e50031007631584a309e6414409d40158206004407380150d7a040412d801d0f4e0a4437f84a30c8e13cc82880aa803b0054080825b0d7a004404a80e708da18ac1f2802e802b0404081801104b601a405e80e102da01d403f915b003a3d1c03d91ad235e136c09a801522a60c5a03fc0e101ce320418b8195015a386c05789e880f7456c00e8f47026e46b203ac0e7012a03840b6900900161bac36e9173030a02c406283e70c0e) (ReplayFast.packedGroup 4 0x4400ac0170029004603e800b12ce006c1848395102e1ebc006801f041a1c3c1508ab501361da408c8010803f01f400d830900160e5440c87b1001a0464334877b0db2007c3a7802300c21d1c021402380160c241ca800d0232006c4b387691026201c553803b156a026c008401f81363a0a005c1890062055418480bd00360dcc0138033069a007c02b803706f6076c21780cf0222029c26d82390015007e00d802700660d340c48031006e0dec8b781db1026033c40383490506049c3b481890062055405e84db0212009c019872b009e00e401184530e82007c2164027831200c410a815d00c2046409c874700b601446e74011802238b200ec0f102320f2400e82e90a1100863a381f301c23a1200bc0f1021e005a00cc3c901e20464145401787920cd4007802c80270e4c04283410792004c3bd816302390056023801b0612000e00180150196005c02680c6802b011c00d8019021e102c1a4815d08a6001421680148007011c00c806708160d241418453000607e2009c067010a00841a0811901920f9c014813e801b004c02c822301c20032001cf470242047c0138003233e01ac02940198ed2006a00ac8a7005d0046008802b0031003e04a80148003003c000804080a30004028405d813a003a022c045001d016e000819c80b3)) (q (ReplayFast.packedGroup 3 0x3e41728275223a3c9a002c2830131000e003822702e100060c4800b146600d400d8003157e00140008223042a2a641828245070201245434005803a058c00c400380162ae4006801b031228cc002815d15320c140014005801600d455c803d00360624519800500c2026c010400580162ae401a80050c862972002c00b15320c1403e8abf0e5e00d40c48a33048a1d74191831907020012006c01b001600d40c48a330002088c10a807d15320c1455f82450e5e0c8c18c838103060016543889d000a1fdc0258a72801705b4005800d002200f400d801500fa259c0098ad4802b0dcc00a800c8023002c006801b06e6) (q (ReplayFast.packedGroup 2 0x1404c8d9b0232003c6ef8003000e00fc0238124800f026408c80050002011c08e821107920f446cb889307520172001c003000e0f7c0368dfc800f107c0014005800a0264087800e800b001400382a301f20002003c001000a1d1c382924f1bbe0f7a002c001000a000c6ef8025013204641c183a70752) (ReplayFast.packedGroup 0 0x10752026c07080031a82000c00080550012011471640038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31356 : (runProg 6 (evenMask 217) (s31356,get4 s31356 0) p31356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h15 h24 h44 h60 h64 h72 h76 h79 h80 h84 h103 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31356 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1131,(R (R Z4785 u72 72) u84 84),Z1131,Z1131⟩,⟨Z1830,Z6214,Z1830,Z1830⟩,⟨(R u113 Z2551 113),(R Z7567 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u12 Z146 12),Z3818,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1322,(R (R (R Z5221 u15 15) u79 79) u127 127),Z1322,Z1322⟩,⟨Z1976,(R Z6474 u24 24),Z1976,Z1976⟩,⟨Z2763,(R Z7798 u44 44),Z2763,Z2763⟩⟩,⟨⟨Z406,Z4155,Z406,Z406⟩,⟨(R u60 Z1426 60),(R Z5340 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2182 106),Z6668,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z2893⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4336,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),Z5956,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6984,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1160,(R Z4872 u72 72),Z1160,Z1160⟩,⟨Z1852,Z6284,Z1852,Z1852⟩,⟨(R u49 Z2589 49),(R Z7641 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1354,(R (R Z5242 u15 15) u79 79),Z1354,Z1354⟩,⟨(R u103 Z2025 103),Z6516,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2783⟩,⟨⟨(R u106 Z504 106),(R (R Z4204 u15 15) u79 79),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1473 29),(R Z5376 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2221,Z6771,Z2221,Z2221⟩,(R u106 Z2989 106)⟩,⟨⟨Z941,Z4515,Z941,Z941⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5996,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7180,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1191,(R (R (R Z5072 u15 15) u79 79) u127 127),Z1191,Z1191⟩,⟨Z1868,Z6384,Z1868,Z1868⟩,⟨(R u60 Z2645 60),(R Z7680 u24 24),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z269,Z3885,Z269,Z269⟩,⟨Z1385,(R (R Z5268 u15 15) u79 79),Z1385,Z1385⟩,⟨(R Z2052 u39 39),Z6564,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u103 Z2823 103)⟩,⟨⟨(R u12 Z567 12),(R (R Z4239 u15 15) u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1494 93),(R Z5430 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u106 Z2279 106),(R (R Z6822 u24 24) u44 44),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3045⟩,⟨⟨Z992,Z4600,Z992,Z992⟩,⟨(R Z1734 u42 42),(R Z6056 u24 24),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2490 49),(R Z7341 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3761,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1251 u72 72),(R (R (R Z5199 u15 15) u79 79) u84 84),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1946,Z6432,Z1946,Z1946⟩,⟨(R u113 Z2714 113),Z7733,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,(R Z4016 u72 72),Z300,Z300⟩,⟨Z1407,(R (R Z5305 u15 15) u79 79),Z1407,Z1407⟩,⟨(R u109 Z2121 109),Z6612,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2872⟩,⟨⟨(R Z695 u16 16),(R Z4280 u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5724 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),(R Z6856 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3105⟩,⟨⟨(R u93 Z1076 93),(R Z4758 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1791 u39 39),Z6140,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2518 113),(R (R Z7505 u24 24) u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1135,(R (R Z4795 u72 72) u84 84),Z1135,Z1135⟩,⟨(R Z1839 u44 44),(R Z6246 u24 24),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2555 113),(R Z7575 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u12 Z158 12),Z3825,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1335,(R (R Z5225 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u103 Z2008 103),(R Z6482 u24 24),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2770,Z7809,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),Z4184,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5347 u84 84),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u106 Z2186 106),Z6682,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u113 Z2934 113)⟩,⟨⟨Z906,(R Z4368 u127 127),Z906,Z906⟩,⟨Z1606,Z5968,Z1606,Z1606⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7009 u44 44),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨Z35,Z3641,Z35,Z35⟩,⟨(R Z1170 u24 24),(R (R Z4900 u72 72) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1856,(R Z6356 u24 24),Z1856,Z1856⟩,⟨(R u113 Z2603 113),(R Z7652 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,Z3873,Z244,Z244⟩,⟨Z1358,(R (R Z5248 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u103 Z2029 103),Z6534,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2787⟩,⟨⟨(R u12 Z516 12),(R (R Z4215 u15 15) u79 79),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1478 29),(R (R Z5381 u84 84) u127 127),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2225,Z6795,Z2225,Z2225⟩,(R Z2994 u124 124)⟩,⟨⟨Z959,Z4540,Z959,Z959⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z6004 u44 44),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7227 u24 24),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1196,Z5092,Z1196,Z1196⟩,⟨(R u45 Z1879 45),(R Z6402 u24 24),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2666,Z7691,Z2666,Z2666⟩⟩,⟨⟨Z282,(R (R (R Z3982 u15 15) u72 72) u79 79),Z282,Z282⟩,⟨Z1391,(R (R Z5275 u15 15) u79 79),Z1391,Z1391⟩,⟨(R u103 Z2059 103),Z6578,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2840⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4248 u15 15) u79 79),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1498 93),Z5494,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2299 45),Z6830,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3049 u124 124)⟩,⟨⟨Z999,Z4615,Z999,Z999⟩,⟨(R u106 Z1749 106),Z6072,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2506 113),Z7354,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1267 29),(R (R (R Z5206 u15 15) u79 79) u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1951,(R Z6450 u24 24),Z1951,Z1951⟩,⟨Z2734,Z7742,Z2734,Z2734⟩⟩,⟨⟨(R Z323 u39 39),(R Z4043 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1411,(R (R (R Z5312 u15 15) u79 79) u127 127),Z1411,Z1411⟩,⟨(R u106 Z2165 106),(R Z6630 u44 44),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z2876⟩,⟨⟨Z722,(R Z4300 u84 84),Z722,Z722⟩,⟨(R u93 Z1531 93),Z5759,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),Z6876,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z1091,(R (R (R Z4769 u15 15) u72 72) u79 79),Z1091,Z1091⟩,⟨Z1799,Z6180,Z1799,Z1799⟩,⟨(R u49 Z2523 49),(R Z7515 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1140,(R Z4803 u72 72),Z1140,Z1140⟩,⟨(R Z1844 u44 44),Z6256,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2574,(R Z7612 u44 44),Z2574,Z2574⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3829,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1343,(R (R Z5231 u15 15) u79 79),Z1343,Z1343⟩,⟨(R u103 Z2012 103),Z6496,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2775,(R Z7825 u44 44),Z2775,Z2775⟩⟩,⟨⟨Z459,(R (R (R Z4192 u15 15) u79 79) u84 84),Z459,Z459⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5353 u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2209,Z6704,Z2209,Z2209⟩,(R u60 Z2947 60)⟩,⟨⟨Z927,Z4414,Z927,Z927⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5980,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2364 109),Z7029,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1179,(R (R Z5061 u15 15) u79 79),Z1179,Z1179⟩,⟨Z1860,Z6368,Z1860,Z1860⟩,⟨(R u113 Z2613 113),(R Z7662 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z255,Z3877,Z255,Z255⟩,⟨Z1369,(R (R Z5254 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2043,(R Z6542 u44 44),Z2043,Z2043⟩,Z2802⟩,⟨⟨Z554,(R (R Z4220 u15 15) u79 79),Z554,Z554⟩,⟨(R u93 Z1486 93),(R Z5388 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2237,(R Z6806 u24 24),Z2237,Z2237⟩,(R u60 Z3006 60)⟩,⟨⟨Z980,Z4554,Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6012,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u128 Z2469 128),(R Z7241 u44 44),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3335⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,⟨Z1200,Z5148,Z1200,Z1200⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6412,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7705 u44 44),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z292,(R Z3992 u72 72),Z292,Z292⟩,⟨Z1395,(R (R Z5281 u15 15) u79 79),Z1395,Z1395⟩,⟨Z2067,Z6588,Z2067,Z2067⟩,Z2852⟩,⟨⟨Z618,(R Z4254 u84 84),Z618,Z618⟩,⟨(R u29 Z1503 29),Z5608,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2305 45),Z6837,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u60 Z3056 60)⟩,⟨⟨Z1009,Z4680,Z1009,Z1009⟩,⟨(R u106 Z1753 106),Z6082,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2510 113),Z7390,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),(R (R Z5210 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1963,(R Z6458 u24 24),Z1963,Z1963⟩,⟨Z2743,(R Z7749 u44 44),Z2743,Z2743⟩⟩,⟨⟨Z354,(R (R Z4123 u15 15) u79 79),Z354,Z354⟩,⟨(R u12 Z1416 12),(R (R Z5326 u84 84) u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u106 Z2173 106),(R Z6638 u44 44),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u128 Z2880 128)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4314,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1535 93),Z5805,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2328 109),(R Z6947 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z1117 u24 24),(R (R (R Z4773 u15 15) u72 72) u79 79),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1815,Z6192,Z1815,Z1815⟩,⟨(R u49 Z2527 49),(R Z7539 u44 44),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3617,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1145,(R Z4854 u72 72),Z1145,Z1145⟩,⟨Z1848,Z6272,Z1848,Z1848⟩,⟨(R u49 Z2579 49),(R Z7637 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3854,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1348,(R (R Z5236 u15 15) u79 79),Z1348,Z1348⟩,⟨(R u103 Z2019 103),(R Z6508 u44 44),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2779,Z7846,Z2779,Z2779⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4198 u15 15) u79 79),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1468 29),(R Z5361 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2214 u44 44),Z6737,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R Z2971 u42 42)⟩,⟨⟨(R Z932 u84 84),Z4456,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u128 Z1639 128),Z5988,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u45 Z2385 45),(R (R Z7111 u24 24) u44 44),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1184,(R (R Z5067 u15 15) u79 79),Z1184,Z1184⟩,⟨Z1864,(R Z6376 u44 44),Z1864,Z1864⟩,⟨(R u113 Z2617 113),(R (R Z7668 u24 24) u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z262,Z3881,Z262,Z262⟩,⟨Z1380,(R (R Z5259 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2047,Z6550,Z2047,Z2047⟩,(R u103 Z2816 103)⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4235 u15 15) u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1490 93),(R (R Z5407 u84 84) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2241,(R Z6818 u24 24),Z2241,Z2241⟩,Z3015⟩,⟨⟨(R Z985 u84 84),Z4576,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6036,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u128 Z2478 128),Z7312,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1242,(R (R (R Z5195 u15 15) u79 79) u84 84),Z1242,Z1242⟩,⟨Z1937,(R Z6424 u44 44),Z1937,Z1937⟩,⟨(R u49 Z2694 49),(R Z7714 u44 44),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4007 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1402,(R (R Z5299 u15 15) u79 79),Z1402,Z1402⟩,⟨(R Z2082 u72 72),(R Z6604 u44 44),(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4273 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),Z5657,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),Z6842,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z1042,(R Z4730 u127 127),Z1042,Z1042⟩,⟨Z1761,Z6120,Z1761,Z1761⟩,⟨(R u113 Z2514 113),(R Z7494 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1304,(R (R Z5216 u15 15) u79 79),Z1304,Z1304⟩,⟨Z1971,(R (R Z6466 u24 24) u44 44),Z1971,Z1971⟩,⟨Z2752,Z7771,Z2752,Z2752⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4138,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u12 Z1421 12),(R Z5331 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u106 Z2177 106),Z6654,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u128 Z2884 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4324,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5853,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2333 45),(R Z6974 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3183⟩,⟨⟨Z1122,(R (R (R Z4779 u15 15) u72 72) u79 79),Z1122,Z1122⟩,⟨Z1822,Z6204,Z1822,Z1822⟩,⟨(R u49 Z2531 49),Z7543,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1132,(R (R Z4789 u72 72) u84 84),Z1132,Z1132⟩,⟨Z1831,Z6216,Z1831,Z1831⟩,⟨(R u113 Z2552 113),(R Z7570 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u12 Z149 12),Z3820,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1323,(R (R Z5222 u15 15) u79 79),Z1323,Z1323⟩,⟨(R u103 Z2004 103),(R Z6476 u24 24),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2764,(R Z7800 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z408 1),Z4156,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u12 Z1427 12),(R Z5341 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u106 Z2183 106),Z6674,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4348,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z5960,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),(R Z6985 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1161,(R Z4874 u72 72),Z1161,Z1161⟩,⟨Z1853,Z6350,Z1853,Z1853⟩,⟨(R u49 Z2590 49),(R Z7643 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3863,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1355,(R (R Z5243 u15 15) u79 79),Z1355,Z1355⟩,⟨(R u103 Z2026 103),Z6520,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2784⟩,⟨⟨(R u106 Z505 106),(R (R Z4206 u15 15) u79 79),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1474 29),(R Z5377 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2222,(R Z6772 u44 44),Z2222,Z2222⟩,Z2990⟩,⟨⟨Z953,Z4516,Z953,Z953⟩,⟨(R u80 Z1649 80),Z5998,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2435,(R Z7181 u44 44),Z2435,Z2435⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1193,(R Z5078 u84 84),Z1193,Z1193⟩,⟨Z1869,Z6388,Z1869,Z1869⟩,⟨(R u60 Z2646 60),Z7688,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z270,Z3886,Z270,Z270⟩,⟨Z1388,(R (R Z5271 u15 15) u79 79),Z1388,Z1388⟩,⟨(R Z2053 u39 39),Z6572,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u12 Z568 12),(R (R Z4240 u15 15) u79 79),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1495 93),Z5434,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6823 u24 24),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z993,Z4604,Z993,Z993⟩,⟨Z1735,Z6060,Z1735,Z1735⟩,⟨(R u49 Z2491 49),Z7345,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R (R Z5202 u15 15) u79 79) u84 84),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1947,Z6436,Z1947,Z1947⟩,⟨(R u113 Z2719 113),(R Z7734 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z306,(R Z4032 u72 72),Z306,Z306⟩,⟨Z1408,(R (R (R Z5306 u15 15) u79 79) u127 127),Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z6616,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2873⟩,⟨⟨(R u80 Z708 80),(R Z4292 u84 84),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1528 93),(R Z5742 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2320 109),Z6857,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u93 Z1077 93),(R Z4763 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1796 103),Z6148,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2519 113),(R Z7506 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1137,(R (R (R Z4798 u72 72) u84 84) u127 127),Z1137,Z1137⟩,⟨(R Z1840 u44 44),(R Z6248 u24 24),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2556 113),Z7582,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3826,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1336,(R (R Z5226 u15 15) u79 79),Z1336,Z1336⟩,⟨(R u103 Z2009 103),(R Z6484 u24 24),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2772,Z7810,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z447 65),(R Z4188 u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5350 u84 84),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u106 Z2187 106),Z6684,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u113 Z2939 113)⟩,⟨⟨Z907,Z4378,Z907,Z907⟩,⟨(R (R Z1627 u16 16) u24 24),Z5974,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7010,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1172 u24 24),(R (R Z4903 u72 72) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1857,Z6358,Z1857,Z1857⟩,⟨(R u113 Z2604 113),(R (R Z7653 u24 24) u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1359,(R (R Z5249 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2030,Z6536,Z2030,Z2030⟩,Z2791⟩,⟨⟨(R u12 Z521 12),(R (R Z4216 u15 15) u79 79),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1483 29),(R Z5384 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2230,Z6798,Z2230,Z2230⟩,Z2999⟩,⟨⟨Z960,Z4548,Z960,Z960⟩,⟨Z1659,Z6006,Z1659,Z1659⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7231 u24 24) u44 44),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1197,Z5093,Z1197,Z1197⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6404 u24 24),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2675 u124 124),Z7692,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z283,(R (R (R Z3983 u15 15) u72 72) u79 79),Z283,Z283⟩,⟨Z1392,(R (R (R Z5276 u15 15) u79 79) u127 127),Z1392,Z1392⟩,⟨(R u103 Z2061 103),Z6580,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z2841⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R Z4250 u15 15) u79 79) u127 127),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1499 93),Z5582,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2301 45),Z6831,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z1003,Z4616,Z1003,Z1003⟩,⟨Z1750,(R Z6074 u44 44),Z1750,Z1750⟩,⟨(R u113 Z2507 113),(R Z7370 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1278,(R (R (R (R Z5207 u15 15) u79 79) u84 84) u127 127),Z1278,Z1278⟩,⟨Z1957,(R Z6452 u24 24),Z1957,Z1957⟩,⟨Z2736,Z7743,Z2736,Z2736⟩⟩,⟨⟨(R u103 Z342 103),(R Z4044 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1412,(R Z5313 u84 84),Z1412,Z1412⟩,⟨(R u106 Z2166 106),(R Z6632 u44 44),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u128 Z2877 128)⟩,⟨⟨(R u80 Z819 80),(R Z4306 u84 84),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1532 93),Z5775,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),(R Z6889 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z1095,(R (R (R Z4770 u15 15) u72 72) u79 79),Z1095,Z1095⟩,⟨(R u103 Z1808 103),Z6184,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2524 49),Z7516,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1142,(R (R Z4812 u72 72) u127 127),Z1142,Z1142⟩,⟨Z1845,Z6264,Z1845,Z1845⟩,⟨Z2575,Z7625,Z2575,Z2575⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3830,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1344,(R (R Z5233 u15 15) u79 79),Z1344,Z1344⟩,⟨(R u103 Z2013 103),Z6500,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2776,(R Z7830 u44 44),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4194 u15 15) u79 79),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5357 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R Z2210 u44 44),(R Z6719 u24 24),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z2953⟩,⟨⟨Z929,(R Z4418 u127 127),Z929,Z929⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5982 u24 24),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2365 109),Z7087,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1180,(R (R Z5062 u15 15) u79 79),Z1180,Z1180⟩,⟨Z1861,Z6370,Z1861,Z1861⟩,⟨(R u113 Z2614 113),(R Z7663 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z256,Z3878,Z256,Z256⟩,⟨Z1370,(R (R Z5256 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2044,(R Z6544 u44 44),Z2044,Z2044⟩,Z2805⟩,⟨⟨Z558,(R (R Z4230 u15 15) u79 79),Z558,Z558⟩,⟨(R u93 Z1487 93),(R (R Z5389 u84 84) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2238,Z6807,Z2238,Z2238⟩,(R u60 Z3009 60)⟩,⟨⟨Z981,Z4555,Z981,Z981⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6016,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7254,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3337⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z1229,(R Z5182 u127 127),Z1229,Z1229⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6416,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7706,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z293,(R Z3998 u72 72),Z293,Z293⟩,⟨Z1396,(R (R Z5283 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2068,Z6592,Z2068,Z2068⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4256 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1504 29),Z5612,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2312 45),Z6839,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z1010 u24 24),(R Z4692 u127 127),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u106 Z1755 106),Z6084,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2511 113),(R Z7489 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),(R (R Z5211 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1966,(R Z6460 u24 24),Z1966,Z1966⟩,⟨Z2748,Z7761,Z2748,Z2748⟩⟩,⟨⟨Z357,(R (R Z4124 u15 15) u79 79),Z357,Z357⟩,⟨(R u60 Z1417 60),(R Z5327 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2174 106),(R Z6640 u44 44),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u128 Z2881 128)⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4316,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1536 93),(R Z5806 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2329,Z6951,Z2329,Z2329⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z1118 u24 24),(R (R (R Z4774 u15 15) u72 72) u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1818,Z6194,Z1818,Z1818⟩,⟨(R u49 Z2528 49),Z7540,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1146,(R Z4859 u72 72),Z1146,Z1146⟩,⟨Z1849,Z6274,Z1849,Z1849⟩,⟨(R u49 Z2586 49),(R Z7638 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3856,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1349,(R (R Z5237 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u103 Z2021 103),Z6510,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2780⟩,⟨⟨(R u106 Z495 106),(R (R Z4200 u15 15) u79 79),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1469 29),(R (R Z5362 u84 84) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2217,Z6756,Z2217,Z2217⟩,(R u106 Z2978 106)⟩,⟨⟨(R Z933 u84 84),(R Z4466 u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u80 Z1640 80),Z5990,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2394 45),Z7120,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3658,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1186,(R (R Z5068 u15 15) u79 79),Z1186,Z1186⟩,⟨Z1865,Z6378,Z1865,Z1865⟩,⟨Z2626,(R (R Z7669 u24 24) u44 44),Z2626,Z2626⟩⟩,⟨⟨Z263,Z3882,Z263,Z263⟩,⟨Z1382,(R (R Z5262 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2048,Z6552,Z2048,Z2048⟩,Z2817⟩,⟨⟨(R Z562 u76 76),(R (R Z4236 u15 15) u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z5417 u84 84) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u106 Z2269 106),(R Z6819 u24 24),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3018⟩,⟨⟨(R Z986 u84 84),Z4583,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6046,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2479 80),(R Z7313 u44 44),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z5196 u15 15) u79 79) u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1940,Z6426,Z1940,Z1940⟩,⟨Z2705,(R Z7715 u44 44),Z2705,Z2705⟩⟩,⟨⟨(R Z297 u72 72),(R Z4011 u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1403,(R (R Z5301 u15 15) u79 79),Z1403,Z1403⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6606,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z2867⟩,⟨⟨Z671,(R Z4274 u84 84),Z671,Z671⟩,⟨(R u29 Z1508 29),(R Z5662 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2316 109),Z6848,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R u29 Z1044 29),(R Z4732 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,(R Z6122 u24 24),Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z7495,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3801,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,(R (R Z5217 u15 15) u79 79),Z1307,Z1307⟩,⟨Z1972,(R (R Z6468 u24 24) u44 44),Z1972,Z1972⟩,⟨Z2754,(R Z7776 u44 44),Z2754,Z2754⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4146,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u60 Z1422 60),(R Z5335 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2178 106),Z6656,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z2885⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4326,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),(R Z5859 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2337 45),(R (R Z6975 u24 24) u44 44),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3195 128)⟩,⟨⟨Z1124,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1124,Z1124⟩,⟨Z1824,(R Z6208 u44 44),Z1824,Z1824⟩,⟨(R u49 Z2532 49),Z7544,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3564,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1133,(R (R Z4790 u72 72) u84 84),Z1133,Z1133⟩,⟨Z1834,Z6224,Z1834,Z1834⟩,⟨(R u113 Z2553 113),(R (R Z7571 u24 24) u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u12 Z152 12),Z3823,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1327,(R (R Z5223 u15 15) u79 79),Z1327,Z1327⟩,⟨(R u103 Z2006 103),(R Z6478 u24 24),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2768,(R Z7801 u44 44),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),Z4176,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5342 u84 84),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u106 Z2184 106),Z6676,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u113 Z2921 113)⟩,⟨⟨Z883,Z4356,Z883,Z883⟩,⟨(R u93 Z1581 93),Z5964,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),Z6987,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1165,(R (R Z4875 u72 72) u127 127),Z1165,Z1165⟩,⟨Z1854,Z6352,Z1854,Z1854⟩,⟨(R u49 Z2591 49),(R Z7644 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1356,(R (R Z5245 u15 15) u79 79),Z1356,Z1356⟩,⟨(R u103 Z2027 103),Z6524,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2785⟩,⟨⟨(R Z506 u76 76),(R (R Z4210 u15 15) u79 79),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1475 29),(R Z5378 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2223,Z6793,Z2223,Z2223⟩,(R u106 Z2991 106)⟩,⟨⟨Z954,Z4519,Z954,Z954⟩,⟨(R u128 Z1650 128),Z6000,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7203 u24 24),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1194,(R Z5079 u84 84),Z1194,Z1194⟩,⟨Z1870,Z6392,Z1870,Z1870⟩,⟨Z2651,Z7689,Z2651,Z2651⟩⟩,⟨⟨Z272,Z3938,Z272,Z272⟩,⟨Z1389,(R (R Z5272 u15 15) u79 79),Z1389,Z1389⟩,⟨(R u103 Z2057 103),(R Z6574 u44 44),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u103 Z2832 103)⟩,⟨⟨(R u12 Z573 12),(R (R Z4246 u15 15) u79 79),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1496 93),Z5475,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),(R Z6826 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z997,Z4605,Z997,Z997⟩,⟨(R Z1736 u42 42),Z6064,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2494 49),(R Z7346 u44 44),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z5203 u15 15) u79 79) u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1948,Z6440,Z1948,Z1948⟩,⟨(R u113 Z2720 113),Z7735,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z321 u15 15),(R Z4035 u72 72),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1409,(R (R Z5308 u15 15) u79 79),Z1409,Z1409⟩,⟨(R u109 Z2128 109),Z6620,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u128 Z2874 128)⟩,⟨⟨(R u80 Z709 80),(R Z4296 u84 84),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1529 93),Z5743,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2321 109),Z6858,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u93 Z1082 93),(R (R Z4767 u72 72) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1797 103),Z6150,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2521 113),(R Z7509 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1138,(R Z4799 u72 72),Z1138,Z1138⟩,⟨Z1841,Z6252,Z1841,Z1841⟩,⟨(R u113 Z2557 113),Z7586,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3827,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1341,(R (R Z5229 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u103 Z2010 103),(R Z6486 u24 24),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2773,(R Z7820 u44 44),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4190 u15 15) u79 79) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1440,(R (R Z5351 u84 84) u127 127),Z1440,Z1440⟩,⟨(R u106 Z2188 106),Z6692,(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z2942⟩,⟨⟨Z908,Z4380,Z908,Z908⟩,⟨(R (R Z1628 u24 24) u64 64),Z5976,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7011,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1175,(R (R (R Z5057 u15 15) u79 79) u84 84),Z1175,Z1175⟩,⟨Z1858,Z6360,Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R (R Z7660 u24 24) u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z249,Z3875,Z249,Z249⟩,⟨Z1360,(R (R Z5252 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2041,Z6538,Z2041,Z2041⟩,Z2792⟩,⟨⟨(R u12 Z522 12),(R (R Z4218 u15 15) u79 79),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1484 93),(R Z5385 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2235,(R Z6799 u44 44),Z2235,Z2235⟩,(R u60 Z3000 60)⟩,⟨⟨Z962,(R Z4550 u127 127),Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6008,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7233 u24 24),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1198,(R Z5101 u127 127),Z1198,Z1198⟩,⟨(R u109 Z1905 109),Z6406,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7697,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z290,(R (R (R Z3984 u15 15) u72 72) u79 79),Z290,Z290⟩,⟨Z1393,(R (R Z5279 u15 15) u79 79),Z1393,Z1393⟩,⟨(R u103 Z2062 103),Z6582,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2843⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R Z4251 u15 15) u79 79) u127 127),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1501 29),(R Z5586 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2302 45),(R Z6832 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3051 u127 127)⟩,⟨⟨Z1004,(R Z4618 u127 127),Z1004,Z1004⟩,⟨Z1751,(R Z6076 u44 44),Z1751,Z1751⟩,⟨(R u113 Z2508 113),Z7372,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3771,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),(R (R Z5208 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1961,(R Z6454 u24 24),Z1961,Z1961⟩,⟨Z2737,Z7746,Z2737,Z2737⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4048 u72 72) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1413,(R Z5314 u84 84),Z1413,Z1413⟩,⟨(R u106 Z2170 106),(R Z6634 u44 44),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z2878⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4308 u84 84),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1533 93),Z5802,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),Z6890,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z1114,(R (R (R Z4771 u15 15) u72 72) u79 79),Z1114,Z1114⟩,⟨(R u103 Z1809 103),(R Z6186 u24 24),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2525 49),Z7523,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1143,(R Z4817 u72 72),Z1143,Z1143⟩,⟨Z1846,(R Z6268 u44 44),Z1846,Z1846⟩,⟨(R u49 Z2576 49),(R Z7635 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3842,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1345,(R (R (R Z5234 u15 15) u79 79) u127 127),Z1345,Z1345⟩,⟨(R u103 Z2015 103),Z6504,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2777,Z7835,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4195 u15 15) u79 79),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5358 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R Z2212 u44 44),Z6720,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z930 u84 84),Z4436,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5984 u24 24),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2382,(R Z7107 u24 24),Z2382,Z2382⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3653,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1181,(R (R Z5063 u15 15) u79 79),Z1181,Z1181⟩,⟨Z1862,Z6372,Z1862,Z1862⟩,⟨(R u113 Z2615 113),(R Z7665 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z259,Z3879,Z259,Z259⟩,⟨Z1375,(R (R (R Z5257 u15 15) u79 79) u127 127),Z1375,Z1375⟩,⟨Z2045,Z6546,Z2045,Z2045⟩,Z2809⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4231 u15 15) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1488 93),(R Z5403 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2239,(R Z6811 u44 44),Z2239,Z2239⟩,Z3011⟩,⟨⟨(R Z983 u84 84),Z4556,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6020,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u128 Z2473 128),(R Z7265 u44 44),(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1231,(R (R (R Z5193 u15 15) u79 79) u84 84),Z1231,Z1231⟩,⟨Z1924,Z6420,Z1924,Z1924⟩,⟨(R (R Z2680 u84 84) u124 124),Z7707,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4000 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1400,(R (R (R Z5284 u15 15) u79 79) u127 127),Z1400,Z1400⟩,⟨Z2070,Z6596,Z2070,Z2070⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4262 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),Z5619,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),Z6840,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z1014 u24 24),Z4716,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u106 Z1756 106),Z6092,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2512 113),Z7490,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),(R (R Z5212 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1968,(R Z6462 u24 24),Z1968,Z1968⟩,⟨Z2749,(R Z7769 u44 44),Z2749,Z2749⟩⟩,⟨⟨Z360,(R Z4126 u84 84),Z360,Z360⟩,⟨(R u12 Z1419 12),(R Z5328 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u106 Z2175 106),(R Z6644 u44 44),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z2882⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4318,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1553,Z5809,Z1553,Z1553⟩,⟨(R u45 Z2331 45),(R Z6959 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z1119 u24 24),(R (R (R Z4775 u15 15) u72 72) u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1819,Z6196,Z1819,Z1819⟩,⟨(R u49 Z2529 49),Z7541,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1147,(R Z4863 u72 72),Z1147,Z1147⟩,⟨Z1850,Z6276,Z1850,Z1850⟩,⟨(R u49 Z2587 49),(R Z7639 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3859,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1350,(R (R Z5238 u15 15) u79 79),Z1350,Z1350⟩,⟨(R u103 Z2022 103),Z6512,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2781⟩,⟨⟨Z502,(R (R Z4202 u15 15) u79 79),Z502,Z502⟩,⟨(R u29 Z1470 29),(R Z5363 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2219,(R Z6757 u44 44),Z2219,Z2219⟩,Z2979⟩,⟨⟨Z934,(R Z4468 u127 127),Z934,Z934⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5992,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2409 109),(R Z7121 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1187,(R (R Z5069 u15 15) u79 79),Z1187,Z1187⟩,⟨Z1866,Z6380,Z1866,Z1866⟩,⟨Z2628,(R (R Z7671 u24 24) u44 44),Z2628,Z2628⟩⟩,⟨⟨Z267,Z3883,Z267,Z267⟩,⟨Z1383,(R (R Z5264 u15 15) u79 79),Z1383,Z1383⟩,⟨Z2049,Z6556,Z2049,Z2049⟩,(R u103 Z2819 103)⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4237 u15 15) u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1492 93),Z5427,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u106 Z2270 106),(R Z6820 u24 24),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3025⟩,⟨⟨Z988,Z4584,Z988,Z988⟩,⟨Z1712,Z6052,Z1712,Z1712⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z7332 u24 24),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1249 u84 84),(R (R (R Z5197 u15 15) u79 79) u84 84),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1943,Z6428,Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R Z7716 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z298,(R Z4012 u72 72),Z298,Z298⟩,⟨Z1404,(R (R (R Z5302 u15 15) u79 79) u127 127),Z1404,Z1404⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6608,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u128 Z2868 128)⟩,⟨⟨(R Z692 u16 16),(R Z4276 u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1509 29),Z5694,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2317 109),(R Z6849 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R u29 Z1057 29),(R (R (R Z4751 u15 15) u72 72) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1788 u39 39),(R Z6124 u24 24),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2516 113),(R Z7501 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3491⟩⟩,⟨⟨⟨Z139,Z3810,Z139,Z139⟩,⟨Z1316,(R (R Z5218 u15 15) u79 79),Z1316,Z1316⟩,⟨Z1974,(R Z6470 u24 24),Z1974,Z1974⟩,⟨Z2755,Z7789,Z2755,Z2755⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4151,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5338 u84 84),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u106 Z2179 106),Z6660,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u128 Z2886 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4332,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5874,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),(R Z6977 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 Z3196 128)⟩,⟨⟨Z1127,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1127,Z1127⟩,⟨Z1825,Z6210,Z1825,Z1825⟩,⟨(R u113 Z2549 113),(R Z7546 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1134,(R (R Z4794 u72 72) u84 84),Z1134,Z1134⟩,⟨Z1837,Z6228,Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R Z7572 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u12 Z155 12),Z3824,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1330,(R (R Z5224 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u103 Z2007 103),(R Z6480 u24 24),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2769,Z7803,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z441 65),Z4183,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1430 12),(R Z5343 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u106 Z2185 106),Z6680,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u113 Z2933 113)⟩,⟨⟨Z894,Z4364,Z894,Z894⟩,⟨(R u93 Z1590 93),Z5966,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),(R Z6994 u44 44),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R Z4896 u72 72),Z1167,Z1167⟩,⟨Z1855,(R Z6354 u24 24),Z1855,Z1855⟩,⟨(R u113 Z2602 113),(R (R Z7645 u24 24) u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1357,(R (R (R Z5246 u15 15) u79 79) u127 127),Z1357,Z1357⟩,⟨(R u103 Z2028 103),Z6528,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2786⟩,⟨⟨Z512,(R (R Z4211 u15 15) u79 79),Z512,Z512⟩,⟨(R u29 Z1477 29),(R Z5380 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2224,(R Z6794 u24 24),Z2224,Z2224⟩,(R u106 Z2992 106)⟩,⟨⟨Z958,Z4520,Z958,Z958⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z6002 u44 44),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7207,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1195,Z5088,Z1195,Z1195⟩,⟨Z1871,Z6396,Z1871,Z1871⟩,⟨Z2660,(R Z7690 u44 44),Z2660,Z2660⟩⟩,⟨⟨Z281,(R Z3979 u72 72),Z281,Z281⟩,⟨Z1390,(R (R Z5273 u15 15) u79 79),Z1390,Z1390⟩,⟨(R u103 Z2058 103),(R Z6576 u44 44),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R Z2835 u127 127)⟩,⟨⟨(R u12 Z579 12),(R (R Z4247 u15 15) u79 79),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1497 93),(R Z5480 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2298 45),Z6829,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z998,Z4608,Z998,Z998⟩,⟨(R Z1737 u42 42),Z6068,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2505 49),Z7351,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z5204 u15 15) u79 79) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1950,Z6444,Z1950,Z1950⟩,⟨Z2731,(R Z7741 u44 44),Z2731,Z2731⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R Z4036 u72 72),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1410,(R (R (R Z5309 u15 15) u79 79) u127 127),Z1410,Z1410⟩,⟨(R u106 Z2164 106),Z6624,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u128 Z2875 128)⟩,⟨⟨(R u80 Z712 80),(R Z4298 u84 84),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1530 93),Z5757,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2322 109),(R Z6863 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u93 Z1083 93),(R (R (R (R Z4768 u15 15) u72 72) u79 79) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1798 103),Z6152,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2522,Z7514,Z2522,Z2522⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1139,(R Z4801 u72 72),Z1139,Z1139⟩,⟨(R Z1843 u44 44),Z6254,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2558 113),Z7597,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z164,Z3828,Z164,Z164⟩,⟨Z1342,(R (R Z5230 u15 15) u79 79),Z1342,Z1342⟩,⟨(R u103 Z2011 103),(R Z6488 u24 24),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2774,(R Z7821 u44 44),Z2774,Z2774⟩⟩,⟨⟨Z455,(R (R (R Z4191 u15 15) u79 79) u84 84),Z455,Z455⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5352 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2189,Z6696,Z2189,Z2189⟩,Z2946⟩,⟨⟨Z926,Z4386,Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),Z5978,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),(R Z7017 u44 44),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1177,(R (R Z5059 u15 15) u79 79),Z1177,Z1177⟩,⟨Z1859,Z6362,Z1859,Z1859⟩,⟨(R u113 Z2612 113),(R Z7661 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z250,Z3876,Z250,Z250⟩,⟨Z1368,(R (R Z5253 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2042,Z6540,Z2042,Z2042⟩,Z2796⟩,⟨⟨Z528,(R (R Z4219 u15 15) u79 79),Z528,Z528⟩,⟨(R u93 Z1485 93),(R Z5386 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2236,Z6800,Z2236,Z2236⟩,(R u60 Z3005 60)⟩,⟨⟨Z979,Z4553,Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6010,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7240,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1199,Z5117,Z1199,Z1199⟩,⟨(R u109 Z1906 109),Z6408,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2677 u84 84),(R Z7698 u44 44),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z291,(R (R Z3986 u72 72) u84 84),Z291,Z291⟩,⟨Z1394,(R (R Z5280 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u103 Z2064 103),Z6584,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2846⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R Z4252 u15 15) u79 79) u127 127),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1502 29),Z5587,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2303 45),Z6833,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u60 Z3054 60)⟩,⟨⟨Z1005,(R Z4620 u127 127),Z1005,Z1005⟩,⟨(R u106 Z1752 106),Z6080,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2509 113),(R Z7381 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),(R (R Z5209 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1962,(R Z6456 u24 24),Z1962,Z1962⟩,⟨Z2742,(R Z7748 u44 44),Z2742,Z2742⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4122 u15 15) u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1414,(R Z5317 u84 84),Z1414,Z1414⟩,⟨(R u106 Z2171 106),(R Z6636 u44 44),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z2879⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z4312 u84 84) u127 127),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1534 93),Z5803,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2326 109),(R Z6905 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3158⟩,⟨⟨(R Z1116 u24 24),(R (R (R Z4772 u15 15) u72 72) u79 79),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1810 103),(R Z6188 u24 24),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2526 49),Z7531,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1144,(R (R Z4848 u72 72) u127 127),Z1144,Z1144⟩,⟨Z1847,Z6270,Z1847,Z1847⟩,⟨(R u49 Z2578 49),(R (R Z7636 u24 24) u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3847,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1347,(R (R Z5235 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u103 Z2016 103),(R Z6506 u44 44),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2778,Z7844,Z2778,Z2778⟩⟩,⟨⟨Z491,(R (R Z4196 u15 15) u79 79),Z491,Z491⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5359 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R Z2213 u44 44),(R Z6736 u24 24),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z2964⟩,⟨⟨(R Z931 u84 84),Z4452,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1637,Z5986,Z1637,Z1637⟩,⟨(R u45 Z2383 45),(R Z7110 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 (R Z3314 u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1182,(R (R Z5064 u15 15) u79 79),Z1182,Z1182⟩,⟨Z1863,(R Z6374 u44 44),Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R (R Z7667 u24 24) u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z261,Z3880,Z261,Z261⟩,⟨Z1378,(R (R Z5258 u15 15) u79 79),Z1378,Z1378⟩,⟨Z2046,Z6548,Z2046,Z2046⟩,(R Z2810 u39 39)⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4234 u15 15) u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1489 93),(R Z5404 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2240,Z6812,Z2240,Z2240⟩,Z3012⟩,⟨⟨(R Z984 u84 84),Z4575,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6024,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7285,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1236,(R (R (R Z5194 u15 15) u79 79) u84 84),Z1236,Z1236⟩,⟨Z1936,(R Z6422 u44 44),Z1936,Z1936⟩,⟨(R u49 Z2682 49),(R Z7712 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4006 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1401,(R (R Z5298 u15 15) u79 79),Z1401,Z1401⟩,⟨Z2073,(R Z6602 u44 44),Z2073,Z2073⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4266 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z5638,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),(R Z6841 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨(R Z1015 u24 24),(R Z4720 u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u106 Z1758 106),Z6096,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2513 113),Z7493,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1299 93),(R (R Z5213 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1969,(R Z6464 u24 24),Z1969,Z1969⟩,⟨Z2750,Z7770,Z2750,Z2750⟩⟩,⟨⟨Z366,Z4132,Z366,Z366⟩,⟨(R u60 Z1420 60),(R Z5330 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2176 106),(R Z6648 u44 44),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u128 Z2883 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4320,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5813 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2332 45),(R Z6971 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z1121 u24 24),(R (R (R Z4778 u15 15) u72 72) u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1821,Z6200,Z1821,Z1821⟩,⟨(R u49 Z2530 49),Z7542,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,(R Z4864 u72 72),Z1148,Z1148⟩,⟨Z1851,Z6280,Z1851,Z1851⟩,⟨(R u49 Z2588 49),(R Z7640 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,(R (R Z5241 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u103 Z2024 103),Z6514,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2782⟩,⟨⟨(R u106 Z503 106),(R (R Z4203 u15 15) u79 79),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1471 29),(R Z5373 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2220,Z6768,Z2220,Z2220⟩,(R u106 Z2982 106)⟩,⟨⟨Z936,Z4474,Z936,Z936⟩,⟨(R u80 Z1646 80),Z5994,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7165,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3674,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1190,(R (R Z5071 u15 15) u79 79),Z1190,Z1190⟩,⟨Z1867,Z6382,Z1867,Z1867⟩,⟨(R u60 Z2639 60),(R Z7679 u24 24),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z268,Z3884,Z268,Z268⟩,⟨Z1384,(R (R (R Z5267 u15 15) u79 79) u127 127),Z1384,Z1384⟩,⟨Z2050,Z6560,Z2050,Z2050⟩,Z2820⟩,⟨⟨(R Z564 u79 79),(R (R Z4238 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1493 93),Z5429,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2273,(R Z6821 u24 24),Z2273,Z2273⟩,Z3041⟩,⟨⟨Z991,(R Z4588 u127 127),Z991,Z991⟩,⟨(R Z1733 u42 42),(R Z6054 u24 24),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z7336 u24 24) u44 44),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R Z5198 u15 15) u79 79) u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1945,Z6430,Z1945,Z1945⟩,⟨(R u113 Z2713 113),Z7725,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4015 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1406,(R (R Z5303 u15 15) u79 79),Z1406,Z1406⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6610,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u128 Z2871 128)⟩,⟨⟨(R Z694 u16 16),(R Z4277 u84 84),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5704 u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2318 109),Z6850,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R u93 Z1070 93),(R Z4754 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1789,Z6132,Z1789,Z1789⟩,⟨(R u113 Z2517 113),(R Z7504 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨Z1321,(R (R Z5220 u15 15) u79 79),Z1321,Z1321⟩,⟨Z1975,(R Z6472 u24 24),Z1975,Z1975⟩,⟨Z2757,(R Z7797 u44 44),Z2757,Z2757⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4152,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u12 Z1425 12),(R (R Z5339 u84 84) u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u106 Z2180 106),Z6664,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z2889⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4334,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),Z5935,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2339 45),Z6982,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3209⟩,⟨⟨Z1128,(R (R (R (R Z4783 u15 15) u72 72) u79 79) u127 127),Z1128,Z1128⟩,⟨Z1828,Z6212,Z1828,Z1828⟩,⟨(R u113 Z2550 113),Z7559,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31356 ok31356)
