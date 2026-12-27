import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s32880 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 1153012774138593302) (lf 57349)) (node (lf 819750800901554310) (lf 83565568262160) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1153027620096901296) (lf 138546787221544) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047274567) (lf 1130534360165761072) (lf 7047274567) (lf 7047274567))) (node (node (lf 79791760605864921497911300) (lf 3309943) (lf 2097184) (lf 79791760605864921497911300)) (node (lf 97318524477583) (lf 139646433067024) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044949476249747592) (lf 1144024264971223112) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449944113) (lf 2097403) (lf 7449944113) (lf 7449944113))) (node (node (lf 82209907429036952849055752) (lf 878307490923020316) (lf 8560118009296671146032) (lf 82209907429036952849055752)) (node (lf 31339772698647) (lf 139648446742556) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 698139315632504846) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896681) (lf 1153022668803866632) (lf 16577896681) (lf 16577896681))) (node (node (lf 10330428900450345598984) (lf 1144021519413788718) (lf 9003056051943247773766) (lf 10330428900450345598984)) (node (lf 1564861) (lf 123157516910646) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 138002668584992) (lf 8523620447) (lf 8523620447)) (node (lf 3219847) (lf 6494001589552452780046) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3359055) (lf 747687700647411744) (lf 1597587)) (node (lf 26940786647049) (lf 1144000075715018768) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681079912863791333380) (lf 9371954891426951331886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 1130512371275055172) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3506559) (lf 9002803831672416895012) (lf 13624270987)) (node (lf 35737416622097) (lf 98966247473176) (lf 35737416622097) (lf 35737416622097)) (node (lf 7449747471) (lf 698136016694919176) (lf 7449747471) (lf 7449747471)) (node (lf 16443662515) (lf 8707493781512778776584) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 12080930868) (lf 135251742343216) (lf 46732801187861)) (node (lf 135802102669479) (lf 7379562406379015110684) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 1130517865209397262) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1024123) (lf 1153052355618258952) (lf 1024123) (lf 1024123))) (node (node (lf 1269907) (lf 1008913531129298998) (lf 134155988795496) (lf 1269907)) (node (lf 1548349) (lf 14227767372) (lf 1548349) (lf 1548349)) (node (lf 141302345474257) (lf 828752501791981604) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195149) (lf 135249460641806) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3473755) (lf 828759092217905184) (lf 11074117765)) (node (lf 11745452171) (lf 116553870016528) (lf 11745452171) (lf 11745452171)) (node (lf 127007083520135) (lf 9371909858729212428340) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943787) (lf 1044943975603830854) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 5100822544) (lf 8707908128071660404772) (lf 3154255887)) (node (lf 8929043885775664726162) (lf 1143997876691861528) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223377) (lf 16845438984) (lf 6510223377) (lf 6510223377)) (node (lf 139104664576181) (lf 747672307484590088) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6641530511650192507012) (lf 14362001443) (lf 8781587028970692018232) (lf 6641530511650192507012)) (node (lf 35737953558569) (lf 12885426216) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056413) (lf 1130512368053829652) (lf 2056413) (lf 2056413)) (node (lf 139104664527037) (lf 6789149493632830849036) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 53328528777241) (lf 1135014321366990912) (lf 53328528777241) (lf 53328528777241)) (node (lf 16980091037) (lf 900815587817930792) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 828753601303609382) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 90169885884436) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 1044942872669356064) (lf 10134560903)) (node (lf 1062946280492531852) (lf 864791188308672528) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 57729259970569) (lf 7896107289032050409536) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735087) (lf 1071971070926241872) (lf 8523735087) (lf 8523735087))) (node (node (lf 44532435656719) (lf 89620398538776) (lf 8781478932684030279718) (lf 44532435656719)) (node (lf 103916265447573) (lf 1134990677303197720) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 1130500272888872972) (lf 14430150867) (lf 14430150867)) (node (lf 17114783987) (lf 6494001586253917896712) (lf 17114783987) (lf 17114783987))) (node (node (lf 963853893275631750) (lf 107214463729704) (lf 9002902928456405270596) (lf 963853893275631750)) (node (lf 12416639129) (lf 138550143057966) (lf 12416639129) (lf 12416639129)) (node (lf 6510321693) (lf 10403102742) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099733975230) (lf 6789077437138304417806) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10773348927599102173218) (lf 1008922871206674499) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 35737953509409) (lf 100060658843688) (lf 35737953509409) (lf 35737953509409)) (node (lf 7852564549) (lf 140748629696550) (lf 7852564549) (lf 7852564549)) (node (lf 3522863) (lf 129752305074196) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 8781478923887937257494) (lf 1138821)) (node (lf 8486322024707295297670) (lf 83567984181264) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 1008923970718318632) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 891813891691561016) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370119) (lf 3375485) (lf 140753461166112) (lf 110511187370119)) (node (lf 131403384938639) (lf 1135030259721961488) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 1008922871206674508) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315529777) (lf 1130537662458789992) (lf 7315529777) (lf 7315529777))) (node (node (lf 12013707411) (lf 963877533110681628) (lf 8707746005082144538672) (lf 12013707411)) (node (lf 65424633159703) (lf 864776894657396764) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 738675560569667598) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577798329) (lf 8560226073697495678984) (lf 16577798329) (lf 16577798329))) (node (node (lf 101715094462601) (lf 107214463926324) (lf 129756331606096) (lf 101715094462601)) (node (lf 2056381) (lf 12885524544) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 127553751547936) (lf 15101321431) (lf 15101321431)) (node (lf 3326211) (lf 96766553096206) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3539279) (lf 1044925280483049504) (lf 2483101701)) (node (lf 57727112224777) (lf 12214255632) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026937276696404162) (lf 8264961099116549947444) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047028777) (lf 13154607172) (lf 7047028777) (lf 7047028777))) (node (node (lf 15944059559947) (lf 83567380201488) (lf 8560118002699601379364) (lf 15944059559947)) (node (lf 4362477609) (lf 10201169944) (lf 4362477609) (lf 4362477609)) (node (lf 7449665551) (lf 747682759421771784) (lf 7449665551) (lf 7449665551)) (node (lf 9224480056519836713138) (lf 6493893499862860808200) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626131) (lf 12214362166) (lf 9003056039848619868208) (lf 99516339626131)) (node (lf 105015642742935) (lf 8265006121918684200988) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553853078) (lf 1130531059349127182) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072827) (lf 8781289767206029213708) (lf 2072827) (lf 2072827))) (node (node (lf 85837127537679366701088780) (lf 105558217089088) (lf 17181802604) (lf 85837127537679366701088780)) (node (lf 4094074909) (lf 17046683724) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668560) (lf 1130512369127571492) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408145) (lf 1153051256509267982) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 1062946276330831904) (lf 13221798021)) (node (lf 15906250923) (lf 95662612267024) (lf 15906250923) (lf 15906250923)) (node (lf 1035937878814244998) (lf 8265006136212335362102) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389501035) (lf 1130534361642156102) (lf 8389501035) (lf 8389501035))) (node (node (lf 95667109314694) (lf 117653516083216) (lf 6789194543922755797030) (lf 95667109314694)) (node (lf 64325255864357) (lf 7896017195049270280216) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 1071941932593037320) (lf 6510223437) (lf 6510223437)) (node (lf 16443547861) (lf 9127067656) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957683957892) (lf 15033720928) (lf 130854232637496) (lf 7822230220957683957892)) (node (lf 35737953542169) (lf 14362001448) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056415) (lf 1044920335634071572) (lf 2056415) (lf 2056415)) (node (lf 9445872513899808129212) (lf 8781478918390379118604) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 35736342700049) (lf 1135017070347386952) (lf 35736342700049) (lf 35736342700049)) (node (lf 8523358271) (lf 1135002771930857512) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 891803996086911014) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 8560036929110215540756) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 1071965570347876384) (lf 11208351879)) (node (lf 1433647) (lf 1135007169977434128) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 963875879145537600) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773485231) (lf 1130537660848177232) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361882121) (lf 89620398833688) (lf 8781541983078813581350) (lf 44531361882121)) (node (lf 134702591025301) (lf 9371909843336049639448) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 1130512367516958732) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 8560036922513145774088) (lf 17114783959) (lf 17114783959))) (node (node (lf 963870385950048390) (lf 10939367464) (lf 129755526299716) (lf 963870385950048390)) (node (lf 12953526425) (lf 109963242962996) (lf 12953526425) (lf 12953526425)) (node (lf 8389369933) (lf 1071941933532561430) (lf 8389369933) (lf 8389369933)) (node (lf 141304359002337) (lf 792711602964267022) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12148056197) (lf 1144030864524427348) (lf 12148056197) (lf 12148056197)) (node (lf 11806208975238779502624) (lf 900825483422728232) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16443580645) (lf 882802294390292528) (lf 16443580645) (lf 16443580645)) (node (lf 3424567) (lf 9076843000750429503508) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 8560226081394077073430) (lf 1138823)) (node (lf 57727112241189) (lf 85764591550480) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 7896026214343152943150) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 16845832248) (lf 16040927463) (lf 16040927463))) (node (node (lf 109960357789828) (lf 3473789) (lf 91270471270436) (lf 109960357789828)) (node (lf 8781442908838841073806) (lf 702645107438092312) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 1144037459110920268) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577299093589848621104) (lf 1130537662727225452) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1220629) (lf 1135014318951071772) (lf 114361021104176) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 1008892084880736284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003847) (lf 1130500273023090702) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248886969) (lf 134149546344456) (lf 17248886969) (lf 17248886969))) (node (node (lf 101165338640532) (lf 1008913530995081268) (lf 8707908152260916215888) (lf 101165338640532)) (node (lf 2056383) (lf 138551351017536) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 138004682096672) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 101164599672846) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 828753594659684384) (lf 2483200005)) (node (lf 57728185999369) (lf 14227767312) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026937276495052932) (lf 7896071253637961613364) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108541542600) (lf 1130533261996294212) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9887797105876965343236) (lf 548880) (lf 108862657576996) (lf 9887797105876965343236)) (node (lf 12886352046) (lf 138548666662936) (lf 12886352046) (lf 12886352046)) (node (lf 1712209) (lf 828747552714588168) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 8781289765007005958152) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339658901) (lf 13087801408) (lf 9076870037741356564528) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 954848888547278876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 1130538755930636302) (lf 761931) (lf 761931)) (node (lf 2072701) (lf 792710503452639244) (lf 2072701) (lf 2072701))) (node (node (lf 121506572181645) (lf 954870336271843392) (lf 8781713156148537688168) (lf 121506572181645)) (node (lf 1581245) (lf 123159664394326) (lf 1581245) (lf 1581245)) (node (lf 843843) (lf 1130531060825522212) (lf 843843) (lf 843843)) (node (lf 3293463) (lf 82473304375316) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 140749299908640) (lf 2617319431)) (node (lf 11879620749) (lf 1144009971319816208) (lf 11879620749) (lf 11879620749)) (node (lf 44535120453701) (lf 8265042165009354391606) (lf 44535120453701) (lf 44535120453701)) (node (lf 8389501005) (lf 140750777180230) (lf 8389501005) (lf 8389501005))) (node (node (lf 9346855575561) (lf 123158389325840) (lf 8707655927592038826022) (lf 9346855575561)) (node (lf 93091568025198314593337380) (lf 7379562404179991855128) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223377) (lf 698136016963354636) (lf 6510223377) (lf 6510223377)) (node (lf 139104664330421) (lf 6125057697579801018376) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256632912558071889926) (lf 16912449603) (lf 8781695115361749106744) (lf 10256632912558071889926)) (node (lf 11511025036863824265240) (lf 98967723868206) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1728667) (lf 137998775877654) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529086) (lf 114358605185036) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 303139) (lf 117660831105100) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 900818886352863272) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 16845684774) (lf 1990819) (lf 1990819)) (node (lf 3424553) (lf 101165002326036) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 1062963868517138464) (lf 13356032135)) (node (lf 61026049777679) (lf 954868679756480528) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035269) (lf 7896161332227578953792) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407344877742) (lf 15838961772) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 26940249612297) (lf 1135014318682636312) (lf 17181229094) (lf 26940249612297)) (node (lf 134702322458773) (lf 100066027552796) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509879364) (lf 10403020812) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577650871) (lf 6789194527430081380360) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759301653) (lf 123158389325864) (lf 8707908145663846449220) (lf 31337759301653)) (node (lf 499739) (lf 123157382692916) (lf 499739) (lf 499739)) (node (lf 16980386013) (lf 91269867290656) (lf 16980386013) (lf 16980386013)) (node (lf 141304358772929) (lf 9529720846) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 30239724216359) (lf 1144031966183538774) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197744825) (lf 1144019866924613672) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676933) (lf 936845489918836784) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 1044917583901622294) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 134150485868566) (lf 1204363)) (node (lf 31338833174537) (lf 864776894657298448) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336097181701) (lf 8265006131814288850990) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577847527) (lf 1071957876786708536) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 3383707) (lf 1153012775078117412) (lf 1006739467)) (node (lf 1450033) (lf 8264843990133075312664) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 96767426125872) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986913395) (lf 140754334695542) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004497941) (lf 1597480) (lf 1153035865627951152) (lf 29139004497941)) (node (lf 105015777091751) (lf 7896017197248293535772) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248672278) (lf 1130511268139532302) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 135256306679992) (lf 9003056017858387312648) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1269787) (lf 107214598144054) (lf 1153051260938453072) (lf 1269787)) (node (lf 1400987) (lf 117661166649416) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600452128) (lf 747687708499165220) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211529) (lf 8560226076996030562318) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 1062940778772611104) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 17046683664) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 56630687899719) (lf 9298059832039456702516) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040960235) (lf 1130517868967493702) (lf 16040960235) (lf 16040960235))) (node (node (lf 85771370446980) (lf 98960543219728) (lf 127554355527716) (lf 85771370446980)) (node (lf 12148170899) (lf 83567984312344) (lf 12148170899) (lf 12148170899)) (node (lf 5436448785) (lf 1130512367248523272) (lf 5436448785) (lf 5436448785)) (node (lf 13724936101521842143284) (lf 6789077433839769534472) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 117110136316053) (lf 622659) (lf 108863999754296) (lf 117110136316053)) (node (lf 1515577) (lf 9371954881531346681884) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 747682760227078164) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050138345532) (lf 1062926485121400844) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 990895282651873420) (lf 1008911880586788928) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 139653010145376) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 140748495478820) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 9932374036) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617434119) (lf 3195235) (lf 1071957873766367264) (lf 2617434119)) (node (lf 15906349221) (lf 954862082686615568) (lf 15906349221) (lf 15906349221)) (node (lf 44535120453641) (lf 9371900852629469298742) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 16846028880) (lf 1957999) (lf 1957999))) (node (node (lf 18143082831881) (lf 734172511369134104) (lf 7674674288259443916838) (lf 18143082831881)) (node (lf 99517816152213) (lf 8265042148516679974936) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034097864) (lf 85221546655756) (lf 15034097864) (lf 15034097864)) (node (lf 69826975031351) (lf 8560027915313891016712) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118207768879239) (lf 17047249022) (lf 1153052358839484472) (lf 118207768879239)) (node (lf 101717107974297) (lf 11677564974) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 828747553654112278) (lf 1810525) (lf 1810525)) (node (lf 141304358953199) (lf 17181016076) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1368227) (lf 138551552344140) (lf 1368227) (lf 1368227)) (node (lf 17114325175) (lf 1135006070465789992) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 1071947981182058534) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 8560172037099036901396) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666230281) (lf 3342709) (lf 15838576672) (lf 22541666230281)) (node (lf 91277957943850287122137102) (lf 1144024264971190288) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044949476249747652) (lf 9371909865326282195008) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976937) (lf 16375832692) (lf 7449976937) (lf 7449976937))) (node (node (lf 82208726765350394861289480) (lf 13087506460) (lf 9003074048749571244070) (lf 82208726765350394861289480)) (node (lf 9002839869819446395028) (lf 116558702215196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 1071941932861472780) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310323383) (lf 7674674271766769500168) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 18143619751945) (lf 139651063988264) (lf 130855172161606) (lf 18143619751945)) (node (lf 516123) (lf 109963377180726) (lf 516123) (lf 516123)) (node (lf 16980353181) (lf 138001057775648) (lf 16980353181) (lf 16980353181)) (node (lf 17248821441) (lf 140747018076174) (lf 17248821441) (lf 17248821441))) (node (node (lf 88859811120682653817520134) (lf 1144052854756982908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9445602264933595545776) (lf 1135017065582231592) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369543845) (lf 1044931880975925296) (lf 15369543845) (lf 15369543845)) (node (lf 3440961) (lf 7305649325995941199894) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548871) (lf 3178821) (lf 96767089967126) (lf 548871)) (node (lf 1035927981531652258) (lf 783709901133381648) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1597507) (lf 139646433067048) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 1107982275759226928) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 1071984262045827104) (lf 79791760605869319544422404)) (node (lf 131403519221927) (lf 1008922871206674448) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249731208) (lf 8265105225299742343240) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449747505) (lf 1130533264412213352) (lf 7449747505) (lf 7449747505))) (node (node (lf 1543675923) (lf 107212853313564) (lf 8781478938181588418608) (lf 1543675923)) (node (lf 65424767508519) (lf 783712100156768284) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364932) (lf 698140415144149006) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896633) (lf 107761266884616) (lf 16577896633) (lf 16577896633))) (node (node (lf 10330428900450345582600) (lf 864790095440904244) (lf 8781713137456840015942) (lf 10330428900450345582600)) (node (lf 1548467) (lf 138550679928886) (lf 1548467) (lf 1548467)) (node (lf 778327) (lf 262171) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 7674593210272011567118) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 792723697592205344) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 327696) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115941660810297348) (lf 7084369478396991160372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 936856485035114564) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3539327) (lf 9076590807967389319204) (lf 13624500363)) (node (lf 4362477615) (lf 100065759117336) (lf 4362477615) (lf 4362477615)) (node (lf 7449698375) (lf 85221278220296) (lf 7449698375) (lf 7449698375)) (node (lf 16577880275) (lf 8781280757807751200776) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657363) (lf 12080144436) (lf 17181311024) (lf 86321931657363)) (node (lf 135802102669463) (lf 864776895462899740) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917328870719638) (lf 10403037198) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1040507) (lf 639588115048153100) (lf 1040507) (lf 1040507))) (node (node (lf 1269899) (lf 1144014371850010678) (lf 135255500439656) (lf 1269899)) (node (lf 4362575925) (lf 14362001484) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942032) (lf 1130504672546062372) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244301) (lf 17181032462) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 936845484885409824) (lf 13221601413)) (node (lf 15772016811) (lf 138546786926608) (lf 15772016811) (lf 15772016811)) (node (lf 127008023044231) (lf 7379562420672666271798) (lf 127008023044231) (lf 127008023044231)) (node (lf 15772246187) (lf 1130531063107223622) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961448974183116652550) (lf 13086851088) (lf 9003056033251550101540) (lf 9961448974183116652550)) (node (lf 1482805) (lf 7895990173451506008088) (lf 1482805) (lf 1482805)) (node (lf 663569) (lf 1044920334828765192) (lf 663569) (lf 663569)) (node (lf 16980549861) (lf 792708304429383688) (lf 16980549861) (lf 16980549861))) (node (node (lf 7822122132367603810436) (lf 14362632278) (lf 1153035866164822072) (lf 7822122132367603810436)) (node (lf 35737953558553) (lf 13422362664) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 936833944576983060) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131228) (lf 7674638245168773726220) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 35736342732817) (lf 1144019869408149568) (lf 35736342732817) (lf 35736342732817)) (node (lf 1564735) (lf 95662612267048) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1130504672680280102) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 9076536755975767752724) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3260777) (lf 1062957271447273504) (lf 11208302727)) (node (lf 1062952877965000844) (lf 100060658843664) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 57729796874249) (lf 9298059838636526469184) (lf 57729796874249) (lf 57729796874249)) (node (lf 909359) (lf 1130534362313244752) (lf 909359) (lf 909359))) (node (node (lf 44533509398543) (lf 810737553325326360) (lf 1153022670817132582) (lf 44533509398543)) (node (lf 134702859493557) (lf 7896161310237346398232) (lf 134702859493557) (lf 134702859493557)) (node (lf 14295916691) (lf 1130504670935449612) (lf 14295916691) (lf 14295916691)) (node (lf 16577880279) (lf 6789149491433807593480) (lf 16577880279) (lf 16577880279))) (node (node (lf 963870386017198226) (lf 105564055535656) (lf 114362363281476) (lf 963870386017198226)) (node (lf 106115288703129) (lf 139649654702126) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241820749) (lf 16845553686) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099197104318) (lf 82472901722126) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10773348921001831055364) (lf 1008922877850550356) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 96716463925156082222497824) (lf 963870381587218472) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852564517) (lf 140754334040102) (lf 7852564517) (lf 7852564517)) (node (lf 3391797) (lf 130851816718356) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 107762206408726) (lf 1204357)) (node (lf 26940786663461) (lf 954846689523597328) (lf 26940786663461) (lf 26940786663461)) (node (lf 680003) (lf 1144052852273938472) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 1130512370469748792) (lf 7986798663) (lf 7986798663))) (node (node (lf 110511187370117) (lf 3391869) (lf 6494001601647080685604) (lf 110511187370117)) (node (lf 131404458745999) (lf 1144037459110920208) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162629) (lf 1135023662652096588) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047094321) (lf 1108013062084804712) (lf 7047094321) (lf 7047094321))) (node (node (lf 14161191059) (lf 1008895937198424092) (lf 8781532981377116962864) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 900805692213231644) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 747682759824424974) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248985321) (lf 127552476479496) (lf 17248985321) (lf 17248985321))) (node (node (lf 101715094446217) (lf 954862087988478004) (lf 134154378182736) (lf 101715094446217)) (node (lf 1564851) (lf 116561118134336) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 138004279394336) (lf 17114603743) (lf 17114603743)) (node (lf 3350935) (lf 8560081961807954444302) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 1098968476816801824) (lf 4630585349)) (node (lf 31339370061833) (lf 12885426192) (lf 31339370061833) (lf 31339370061833)) (node (lf 954873085387358340) (lf 9371765743541136310324) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282128667113555558440) (lf 16845930564) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42333143932939) (lf 107212584452112) (lf 8707691955289546227748) (lf 42333143932939)) (node (lf 3288670225) (lf 116558433779736) (lf 3288670225) (lf 3288670225)) (node (lf 12322920488879407054918) (lf 1130494775062216712) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2007157) (lf 78074452492296) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670547) (lf 13087719478) (lf 1153049059767681072) (lf 117108525670547)) (node (lf 135801968320663) (lf 9371810766343270563868) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1130533258372415502) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 81373255860236) (lf 2089211) (lf 2089211))) (node (node (lf 85837127663781805736280084) (lf 107215269232704) (lf 17181818990) (lf 85837127663781805736280084)) (node (lf 8389107765) (lf 123159530176596) (lf 8389107765) (lf 8389107765)) (node (lf 140752589652176) (lf 11007123492) (lf 140752589652176) (lf 140752589652176)) (node (lf 3457297) (lf 1153052356020912142) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3408225) (lf 1071953475719790624) (lf 1105927)) (node (lf 11476967565) (lf 954858784151683088) (lf 11476967565) (lf 11476967565)) (node (lf 8486466154191170060422) (lf 9371810780636921724982) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742797) (lf 1130537660177088582) (lf 7315742797) (lf 7315742797))) (node (node (lf 11678113930) (lf 117660831105040) (lf 7674638259462424887334) (lf 11678113930)) (node (lf 64325255864341) (lf 7084369463003828371480) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 1130534357481406472) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443547829) (lf 1044909887320227848) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957885309060) (lf 15033172035) (lf 135252279214136) (lf 7822230220957885309060)) (node (lf 31339638497305) (lf 15033172008) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826971) (lf 1071941933398343700) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 107761535320076) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 53328528744465) (lf 1144024269602144328) (lf 53328528744465) (lf 53328528744465)) (node (lf 4228309039) (lf 1144009971319816232) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 1130512369261789222) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 9076545763175022510100) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 140750776483872) (lf 13355835527)) (node (lf 26941189316623) (lf 1144014369366392848) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035271) (lf 1008911876090331200) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773452463) (lf 15570108443) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 26940249612301) (lf 954852741401444376) (lf 8560226090190170095654) (lf 26940249612301)) (node (lf 103915996881045) (lf 10469310492) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158341) (lf 936833944040112140) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114783927) (lf 8707610875103090622472) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253401) (lf 13086851112) (lf 134153572876356) (lf 1253401)) (node (lf 864792845495992472) (lf 12080218164) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6241755165) (lf 1130534358420930582) (lf 6241755165) (lf 6241755165)) (node (lf 141304359002305) (lf 828740400520101902) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15369412773) (lf 1008923977362178134) (lf 15369412773) (lf 15369412773)) (node (lf 11806208975238511067168) (lf 105558217064488) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15638241477) (lf 1130511270421233712) (lf 15638241477) (lf 15638241477)) (node (lf 3178809) (lf 828744798566613014) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 127553416003606) (lf 1204359)) (node (lf 31339370061863) (lf 783712100156669968) (lf 31339370061863) (lf 31339370061863)) (node (lf 1728707) (lf 8264961095818015064110) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1044936279022436408) (lf 16577798375) (lf 16577798375))) (node (node (lf 900803497552822404) (lf 3506557) (lf 8560036937906308562980) (lf 900803497552822404)) (node (lf 8781505959783715651726) (lf 6420169582758764707864) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947140) (lf 9371954912317672259668) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1657385143260282928) (lf 1108016360619688046) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 15944596496403) (lf 1144021518205829148) (lf 8560226095687728234544) (lf 15944596496403)) (node (lf 101717107957927) (lf 1134992876326158364) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 828747553117241358) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999134952) (lf 135249057988616) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 828746454143238280) (lf 1135006073083625524) (lf 8781695128555888640080) (lf 828746454143238280)) (node (lf 1466539) (lf 139650862661696) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 17180131355) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3514795) (lf 1153022669206519822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 936839987327189024) (lf 4630683653)) (node (lf 89462576903014139050622984) (lf 14362001424) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 1071964473856475204) (lf 1925227) (lf 1925227))) (node (node (lf 9887797112474236461060) (lf 1597456) (lf 8560181053094384680996) (lf 9887797112474236461060)) (node (lf 1466419) (lf 139648178307096) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 1130504670667014152) (lf 5436448841) (lf 5436448841)) (node (lf 13724936101522781798484) (lf 1152999579059339272) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117108525703317) (lf 13423108168) (lf 1153052358302613552) (lf 117108525703317)) (node (lf 9076626847213796245654) (lf 963856087936237596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 140747891392526) (lf 778323) (lf 778323)) (node (lf 14020088513050675347548) (lf 828739301008474124) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 846763051944411276) (lf 963875879145439267) (lf 1153051262549065832) (lf 846763051944411276)) (node (lf 12953559197) (lf 138552827412566) (lf 12953559197) (lf 12953559197)) (node (lf 942147) (lf 1071946881670430756) (lf 942147) (lf 942147)) (node (lf 3424537) (lf 9002686729286012026900) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 936849882931986464) (lf 4764803079)) (node (lf 15906250917) (lf 819754091852234768) (lf 15906250917) (lf 15906250917)) (node (lf 57729259987013) (lf 9298059833138968330294) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484331) (lf 140754334302278) (lf 16980484331) (lf 16980484331))) (node (node (lf 18143082831885) (lf 138551552344080) (lf 8781442903887011250214) (lf 18143082831885)) (node (lf 93091568025198314593337364) (lf 7822284261949826400280) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15034097864) (lf 1130481581190922252) (lf 15034097864) (lf 15034097864)) (node (lf 9298262528114529304756) (lf 6493992579054663139336) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100615582834835) (lf 16913031292) (lf 1153049060304551992) (lf 100615582834835)) (node (lf 11511056563710617518104) (lf 100067235512366) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2056395) (lf 738675561106538518) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902398014) (lf 8560226075896518934540) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 319523) (lf 123156241842252) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 98961147199528) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 1044926383417786406) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457321) (lf 8781478922788425629716) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 1071971067906097184) (lf 7305658333200028598407)) (node (lf 91277957943850287122169894) (lf 1008911876090232848) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455598217) (lf 8265096213702441074752) (lf 114912455598217) (lf 114912455598217)) (node (lf 139654017663150) (lf 16846258284) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 44532435656713) (lf 1144003925751349272) (lf 8707908129171172032550) (lf 44532435656713)) (node (lf 6936804533563976614036) (lf 105563585773596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544200348022960848916) (lf 16845471756) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204310421719) (lf 7674638242969750470664) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 18143619768329) (lf 138549404860456) (lf 114362497499206) (lf 18143619768329)) (node (lf 1007677) (lf 138550545711156) (lf 1007677) (lf 1007677)) (node (lf 15101304989) (lf 137999849668640) (lf 15101304989) (lf 15101304989)) (node (lf 17249050849) (lf 1044913185855111182) (lf 17249050849) (lf 17249050849))) (node (node (lf 30239321546759) (lf 1144037461594194016) (lf 30239321546759) (lf 30239321546759)) (node (lf 141300197744817) (lf 109956263641128) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676901) (lf 1130517867491098672) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 1098960780235374614) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3440973) (lf 135249997512726) (lf 1335435)) (node (lf 57728185999399) (lf 85767007469584) (lf 57728185999399) (lf 57728185999399)) (node (lf 55531042086981) (lf 9371810776238875213870) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911047) (lf 1130534360702631992) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885804043) (lf 3408255) (lf 6789194542823244169252) (lf 2885804043)) (node (lf 35737416622121) (lf 9371648634557661675544) (lf 35737416622121) (lf 35737416622121)) (node (lf 100344827939109294114897932) (lf 2056219) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986896979) (lf 630578716770140168) (lf 7986896979) (lf 7986896979))) (node (node (lf 46731190542357) (lf 11678277678) (lf 127555160834096) (lf 46731190542357)) (node (lf 105015777091735) (lf 8264952078723155656732) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 891797947900542990) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999036600) (lf 8781713103371979554824) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 237595) (lf 954870335600754742) (lf 1153052360450097232) (lf 237595)) (node (lf 2056363) (lf 123158724870216) (lf 2056363) (lf 2056363)) (node (lf 1585320401457250336) (lf 1130494776941264932) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260681) (lf 8781587005880947834894) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 1071947978161569824) (lf 11074084997)) (node (lf 1433771) (lf 98959536488464) (lf 1433771) (lf 1433771)) (node (lf 98531217821732469624815622) (lf 9371846808334429126708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 13288128539) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 107214463729680) (lf 130852890460196) (lf 1171471)) (node (lf 16308936883) (lf 963853888912687128) (lf 16308936883) (lf 16308936883)) (node (lf 663625) (lf 9127026696) (lf 663625) (lf 663625)) (node (lf 16980549875) (lf 82472499068936) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516339626117) (lf 1597516) (lf 1153030368606601272) (lf 99516339626117)) (node (lf 35737953558581) (lf 11677319208) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 792718756500865044) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 140746883858444) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117414155484147122316) (lf 1008911876090257472) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091061) (lf 139654889193596) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 140754334023716) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 1098959680723746836) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764917767) (lf 3260771) (lf 1098979471933243424) (lf 4764917767)) (node (lf 15906152589) (lf 1008905279020367888) (lf 15906152589) (lf 15906152589)) (node (lf 57729259986953) (lf 9371909859828724056118) (lf 57729259986953) (lf 57729259986953)) (node (lf 909419) (lf 1044949473161969744) (lf 909419) (lf 909419))) (node (node (lf 26939175854089) (lf 10939990040) (lf 101166210285606) (lf 26939175854089)) (node (lf 134702322573477) (lf 954846689524023320) (lf 134702322573477) (lf 134702322573477)) (node (lf 15034097864) (lf 747682759690207244) (lf 15034097864) (lf 15034097864)) (node (lf 13798732086116386390102) (lf 8707601867903835865096) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118209782161559) (lf 107214061027368) (lf 1153055657374416952) (lf 118209782161559)) (node (lf 12416639157) (lf 116559910174766) (lf 12416639157) (lf 12416639157)) (node (lf 6510321749) (lf 891797948437413910) (lf 6510321749) (lf 6510321749)) (node (lf 140204310388927) (lf 1153051256375050252) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1400995) (lf 139651063988300) (lf 1400995) (lf 1400995)) (node (lf 17114325167) (lf 1144013269854748712) (lf 17114325167) (lf 17114325167)) (node (lf 7047258181) (lf 1130534359494672422) (lf 7047258181) (lf 7047258181)) (node (lf 3408175) (lf 108861583835156) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40133852274697) (lf 3211639) (lf 15972810784) (lf 40133852274697)) (node (lf 97318524510375) (lf 116553870311440) (lf 97318524510375) (lf 97318524510375)) (node (lf 936859236700815496) (lf 9298167925027583557696) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976913) (lf 16846323828) (lf 7449976913) (lf 7449976913))) (node (node (lf 82209907429028706310520840) (lf 107212853018652) (lf 1153052357631524902) (lf 82209907429028706310520840)) (node (lf 9002857884217955877012) (lf 117658213859356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319253) (lf 1130534357749841932) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204310192311) (lf 101164197019656) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31338296188949) (lf 864786796906020910) (lf 134153707094086) (lf 31338296188949)) (node (lf 1007679) (lf 12214435894) (lf 1007679) (lf 1007679)) (node (lf 1826911) (lf 107762541953056) (lf 1826911) (lf 1826911)) (node (lf 1157564759124213952) (lf 90169483231246) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 88859811120685952352403462) (lf 1144052856904466556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151800) (lf 1144024264971190312) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 1130531061630828592) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 90170020102166) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 7305739397988488773654) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 810731499300257808) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 565315) (lf 1135023662652096552) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 140749300785200) (lf 7986864231) (lf 7986864231))) (node (node (lf 79791760605869320014209030) (lf 3187075) (lf 140753058463776) (lf 79791760605869320014209030)) (node (lf 131404458762415) (lf 1135023662652096528) (lf 131404458762415) (lf 131404458762415)) (node (lf 630859) (lf 9371909869724328706120) (lf 630859) (lf 630859)) (node (lf 7315726417) (lf 1071984265065775208) (lf 7315726417) (lf 7315726417))) (node (node (lf 82814444134824463330082835) (lf 954852741669879836) (lf 1153022671488221232) (lf 82814444134824463330082835)) (node (lf 65424767508503) (lf 810733698323644444) (lf 65424767508503) (lf 65424767508503)) (node (lf 990909030104334484) (lf 1130485979371716622) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249001705) (lf 108860778528776) (lf 17249001705) (lf 17249001705))) (node (node (lf 84122774184073) (lf 98966985867316) (lf 1153051260267364422) (lf 84122774184073)) (node (lf 1548459) (lf 139650191573046) (lf 1548459) (lf 1548459)) (node (lf 8523604055) (lf 1269792) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 8781397854696597929998) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3457359) (lf 828752495148040224) (lf 1089541)) (node (lf 31338833158153) (lf 11677319184) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 7379517383576880857140) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 1130517868833275972) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7453250302387237781643) (lf 117660831105059) (lf 7305739405685070168100) (lf 7453250302387237781643)) (node (lf 3288719377) (lf 105563317338136) (lf 3288719377) (lf 3288719377)) (node (lf 7449698319) (lf 738675560167014408) (lf 7449698319) (lf 7449698319)) (node (lf 16577880243) (lf 639585916024897544) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190675) (lf 13087703092) (lf 8707908134668730171440) (lf 99516071190675)) (node (lf 100617327796375) (lf 7822284264148849655836) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 16845488142) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007731) (lf 78074720927756) (lf 1007731) (lf 1007731))) (node (node (lf 1286173) (lf 1144021519950659638) (lf 17181769832) (lf 1286173)) (node (lf 4362575901) (lf 15033172044) (lf 4362575901) (lf 4362575901)) (node (lf 123709958095056) (lf 882795697320525860) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162383) (lf 1153049057485979662) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 11811553312) (lf 11074183301)) (node (lf 11879669925) (lf 139646432772112) (lf 11879669925) (lf 11879669925)) (node (lf 1035945575462789314) (lf 864791189114060854) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9224444023324234301610) (lf 1130533262130511942) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95667109314694) (lf 116553870237712) (lf 1153049058962374692) (lf 95667109314694)) (node (lf 64324987412501) (lf 9371729699350954491928) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395977) (lf 1130531058946473992) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549845) (lf 828737101985218568) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822230220957885309074) (lf 14362001475) (lf 127555697705016) (lf 7822230220957885309074)) (node (lf 31339772715033) (lf 622632) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827027) (lf 10403086356) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131196) (lf 101164465455116) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 53328528777233) (lf 1144021520621748288) (lf 53328528777233) (lf 53328528777233)) (node (lf 4362592311) (lf 954858784151683112) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 882796796832153638) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 6494001592850987663380) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 140750642249760) (lf 13355786375)) (node (lf 1062952877562298508) (lf 954863182198259728) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 114912455614661) (lf 9371846814931498893376) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523735143) (lf 1098992666072973339) (lf 8523735143) (lf 8523735143))) (node (node (lf 18143082815497) (lf 819744752580083736) (lf 107763280150566) (lf 18143082815497)) (node (lf 101716973625493) (lf 8265096191712208519192) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 882790748511567884) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 7674593206973476683784) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026202252887867526) (lf 107215269134376) (lf 8560226106682844512324) (lf 7896026202252887867526)) (node (lf 12953526453) (lf 100067638165556) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 1044920335768289302) (lf 8389369941) (lf 8389369941)) (node (lf 9408965512754617893054) (lf 738668406630514702) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414891845003001860) (lf 1135023665269669972) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11806208975238779568176) (lf 1008906378532012072) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 828759098861748272) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 135249863294996) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 108861718052886) (lf 1335429)) (node (lf 31338833174565) (lf 1143997876691730448) (lf 31338833174565) (lf 31338833174565)) (node (lf 1614019) (lf 8264952088618760306734) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 936849887965347896) (lf 7986798631) (lf 7986798631))) (node (node (lf 83572078723204) (lf 3416479) (lf 6789149506826970382372) (lf 83572078723204)) (node (lf 7010555477762724118670) (lf 1144052852273938448) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388872717) (lf 1008923970718318668) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657385143260479568) (lf 1130538761970434152) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14161436819) (lf 1008913529384468508) (lf 1153029268558086192) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 85767007567900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653250196) (lf 1130494775464869902) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248985273) (lf 129751499767816) (lf 17248985273) (lf 17248985273))) (node (node (lf 828746454143238280) (lf 963877534721294388) (lf 135253889826896) (lf 828746454143238280)) (node (lf 1564843) (lf 117660629778496) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 138004547862560) (lf 17114587351) (lf 17114587351)) (node (lf 3416479) (lf 8781442890692871716878) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 140748494503968) (lf 2483134469)) (node (lf 57728186064937) (lf 13422362640) (lf 57728186064937) (lf 57728186064937)) (node (lf 1026930679425286276) (lf 864790089602433076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257865) (lf 1044942876092203076) (lf 15638257865) (lf 15638257865))) (node (node (lf 15944059559941) (lf 107212852920336) (lf 8781478931584518651940) (lf 15944059559941)) (node (lf 4362477585) (lf 117657945423896) (lf 4362477585) (lf 4362477585)) (node (lf 12322920481182422974478) (lf 792718755695558664) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 68727329415253) (lf 8559928836122088685576) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117110136283283) (lf 12886237248) (lf 8781713125362212110384) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 900805692481929244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 1071941932995690510) (lf 778333) (lf 778333)) (node (lf 2056435) (lf 8707529812508821061644) (lf 2056435) (lf 2056435))) (node (node (lf 85837127663781805736280076) (lf 954868685058244672) (lf 135256305746036) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 138552693194836) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 16845668388) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 675621310113693716) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 1098975073886666784) (lf 1006706695)) (node (lf 15906201765) (lf 1008901980485435408) (lf 15906201765) (lf 15906201765)) (node (lf 1035945575395639430) (lf 900819986133090358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389501029) (lf 1107994370387132486) (lf 8389501029) (lf 8389501029))) (node (node (lf 11678113926) (lf 123156241842192) (lf 96768163708966) (lf 11678113926)) (node (lf 64324987297813) (lf 7379517368183718068248) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448785) (lf 140747891343368) (lf 5436448785) (lf 5436448785)) (node (lf 16443416757) (lf 1062924286098145288) (lf 16443416757) (lf 16443416757))) (node (node (lf 1237015) (lf 15033983072) (lf 17181376568) (lf 1237015)) (node (lf 35737953443865) (lf 16912449576) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728715) (lf 1130537656821645332) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 8560172032700990390284) (lf 2089087) (lf 2089087))) (node (node (lf 53330676293657) (lf 116553870311491) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341879) (lf 819754091852234792) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 936839992360697894) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 8560081965106489327636) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 13959299104) (lf 11208417415)) (node (lf 61026184060967) (lf 900825483422728208) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455614601) (lf 1135012667535753280) (lf 114912455614601) (lf 114912455614601)) (node (lf 139654017663206) (lf 15570526312) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 44532435656717) (lf 963853888912908312) (lf 127554489745446) (lf 44532435656717)) (node (lf 134702859460773) (lf 95667980976156) (lf 134702859460773) (lf 134702859460773)) (node (lf 46734814781461) (lf 936825696562053132) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 9002758780282980319240) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619768341) (lf 116561319460904) (lf 135253084520516) (lf 18143619768341)) (node (lf 516157) (lf 116560312827956) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 140747891458070) (lf 8389369885) (lf 8389369885)) (node (lf 17249067233) (lf 891790796242812942) (lf 17249067233) (lf 17249067233))) (node (node (lf 1026919682161262724) (lf 1135024762163740739) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11806208974138999439392) (lf 1008911876090232872) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15638241445) (lf 891809493645049904) (lf 15638241445) (lf 15638241445)) (node (lf 3211577) (lf 936831191234117654) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 129752439291926) (lf 1335431)) (node (lf 26940786663433) (lf 810733698323546128) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613893) (lf 9371765740242601426990) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1130531062167699512) (lf 15638257863) (lf 15638257863))) (node (node (lf 109961364447366) (lf 3539325) (lf 8707610890496253411364) (lf 109961364447366)) (node (lf 8781505959783715618958) (lf 7084252369413516525592) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344237589254090412032012) (lf 9372081019704308629600) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1657385142991847472) (lf 1130538762373087342) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 29139004465171) (lf 1335336) (lf 8707800048277673082928) (lf 29139004465171)) (node (lf 101717107957911) (lf 9371729701549977747484) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248672326) (lf 1130504671069667342) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153056760913526968) (lf 17180983304) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 101165338640520) (lf 1144013272338382900) (lf 1153049061915164752) (lf 101165338640520)) (node (lf 1466523) (lf 13422395464) (lf 1466523) (lf 1466523)) (node (lf 12986944728738600452128) (lf 17181138976) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3547567) (lf 107761669537806) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 11140382752) (lf 4630814725)) (node (lf 89464347826477860678582280) (lf 15033171984) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5839069255) (lf 900818886621462580) (lf 5839069255) (lf 5839069255)) (node (lf 7315742795) (lf 1130534361507938372) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537246859) (lf 13086556176) (lf 8707755005684329529380) (lf 10537246859)) (node (lf 3691421747) (lf 819738698689347608) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 882790748243132424) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101522781667380) (lf 6789068426640514777096) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 99516071190661) (lf 13423370312) (lf 107764488110136) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 1134992876326453276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 738675560972320788) (lf 778315) (lf 778315)) (node (lf 14020088513050675347516) (lf 882782497342226444) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 990878240020267148) (lf 963875879145463872) (lf 1153052362060709992) (lf 990878240020267148)) (node (lf 16980123837) (lf 139652339056726) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 1130534359360454692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 738671705165398036) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 12348489760) (lf 2617368583)) (node (lf 12685025421) (lf 864790088797028368) (lf 12685025421) (lf 12685025421)) (node (lf 40136939708425) (lf 9371846809433940754486) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980484325) (lf 13959299099) (lf 16980484325) (lf 16980484325))) (node (node (lf 26939175854093) (lf 139648916504592) (lf 9002803832771928522790) (lf 26939175854093)) (node (lf 101716973740197) (lf 7896071238244798824472) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712328) (lf 698140415009931276) (lf 1712328) (lf 1712328)) (node (lf 2023543) (lf 6789140484234552836104) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879251) (lf 17046986878) (lf 8781713129760258621496) (lf 118207768879251)) (node (lf 11511056563710483300376) (lf 105564793733166) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1663131) (lf 747682760361295894) (lf 1663131) (lf 1663131)) (node (lf 14093884496544365527102) (lf 127552744914956) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 352291) (lf 123151745384515) (lf 352291) (lf 352291)) (node (lf 17114341567) (lf 954862082686615592) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 1130531060959739942) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 1153022669609173012) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3277173) (lf 140751447654432) (lf 1122313)) (node (lf 91277957880799342247591950) (lf 1135012667535654928) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128106595131529) (lf 9298113881832055013440) (lf 128106595131529) (lf 128106595131529)) (node (lf 139654017630382) (lf 15973179502) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 44533509398537) (lf 10940022812) (lf 9003056034351061729318) (lf 44533509398537)) (node (lf 9002857885867424759972) (lf 109961632350236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879316) (lf 1044920335097200652) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204310421687) (lf 96766150443016) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 31338296188951) (lf 138551552344104) (lf 127556637229126) (lf 31338296188951)) (node (lf 516147) (lf 139650057355316) (lf 516147) (lf 516147)) (node (lf 16980353237) (lf 96767425511456) (lf 16980353237) (lf 16980353237)) (node (lf 17249050817) (lf 1062927584633028622) (lf 17249050817) (lf 17249050817))) (node (node (lf 56628540153895) (lf 1144037459110920259) (lf 56628540153895) (lf 56628540153895)) (node (lf 141300197695665) (lf 954873077803057192) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443547845) (lf 11812429872) (lf 16443547845) (lf 16443547845)) (node (lf 3375425) (lf 140747554947094) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 17181098006) (lf 1597579)) (node (lf 57727112241161) (lf 954848888546885648) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412128261) (lf 1144009971320061998) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911015) (lf 1130537659237564472) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3441023) (lf 96768029491236) (lf 9597722763)) (node (lf 26941189333009) (lf 10200875032) (lf 26941189333009) (lf 26941189333009)) (node (lf 7449747527) (lf 698134917183275016) (lf 7449747527) (lf 7449747527)) (node (lf 16577896691) (lf 6493884492663606050824) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801155093) (lf 11677491246) (lf 129754184122416) (lf 46732801155093)) (node (lf 135802505339063) (lf 7379517370382741323804) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164759) (lf 1130512367651176462) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753864818872) (lf 9003074032256896827400) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 221203) (lf 963877534855512118) (lf 129757942218856) (lf 221203)) (node (lf 2056347) (lf 138551887888456) (lf 2056347) (lf 2056347)) (node (lf 1585320401323032608) (lf 792723704772952100) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3293449) (lf 1153035863346249742) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 1098969576328445984) (lf 13221568645)) (node (lf 1400971) (lf 100059182333968) (lf 1400971) (lf 1400971)) (node (lf 127008023060679) (lf 963869282075770932) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 13288824902) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973579) (lf 105564055535632) (lf 135250937036836) (lf 1140973579)) (node (lf 12282388627) (lf 1008889885857480728) (lf 12282388627) (lf 12282388627)) (node (lf 5436416017) (lf 10402988040) (lf 5436416017) (lf 5436416017)) (node (lf 16443662549) (lf 1153003977105915912) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108525670533) (lf 14228414548) (lf 114361557975096) (lf 117108525670533)) (node (lf 31339772813353) (lf 12080021544) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810643) (lf 828747553519894548) (lf 1810643) (lf 1810643)) (node (lf 141304224719085) (lf 90169349013516) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 18143888220177) (lf 1008913531800387648) (lf 18143888220177) (lf 18143888220177)) (node (lf 1548445) (lf 810743593928343592) (lf 1548445) (lf 1548445)) (node (lf 1876163) (lf 792724804284579878) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 140747420729364) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 140749836845088) (lf 4765048839)) (node (lf 846773498378748044) (lf 1135006070465789968) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 57729796874309) (lf 9371954895824997842998) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523735143) (lf 1130531063778312272) (lf 8523735143) (lf 8523735143))) (node (node (lf 44531361898505) (lf 10201096216) (lf 8560118003799113007142) (lf 44531361898505)) (node (lf 134702322573461) (lf 963853888912982040) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 1130494775330652172) (lf 1728595) (lf 1728595)) (node (lf 13798732086116386390070) (lf 9002749773083725561864) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 118209782145159) (lf 98966985670696) (lf 108864805060676) (lf 118209782145159)) (node (lf 106115288719513) (lf 117659421818926) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 1130512368188047382) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106334) (lf 1153052355886694412) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1466531) (lf 963886874261880899) (lf 1466531) (lf 1466531)) (node (lf 1144019871287656622) (lf 864791188308672552) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7047258149) (lf 1107976778201088038) (lf 7047258149) (lf 7047258149)) (node (lf 3440943) (lf 114359142055956) (lf 3440943) (lf 3440943)))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 16375513120) (lf 40134926016521)) (node (lf 97318524510351) (lf 123151745384464) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560226109437932765320) (lf 9371954901322555981888) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976881) (lf 16510050422) (lf 7449976881) (lf 7449976881))) (node (node (lf 82209907429036952849072140) (lf 810737553593761820) (lf 7674674293757002055728) (lf 82209907429036952849072140)) (node (lf 9002857885867424645268) (lf 123155772080156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206597) (lf 1107970729880502284) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372058511608756486326) (lf 8560117987306438590472) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 31337759285257) (lf 900815593925050414) (lf 135253218738246) (lf 31337759285257)) (node (lf 417835) (lf 116560447045686) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 108862053597216) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 8560027918612425900046) (lf 3187075) (lf 3187075))) (node (node (lf 100617059360903) (lf 702645106632753168) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151792) (lf 116553870311464) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449944167) (lf 1130533260654116912) (lf 7449944167) (lf 7449944167)) (node (lf 3506497) (lf 6789149499130388987926) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 1106053) (lf 3227973) (lf 101165136543766) (lf 1106053)) (node (lf 1035927981061849222) (lf 819738698689216528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 581699) (lf 1144030862041055272) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 882806692436803640) (lf 7449927751) (lf 7449927751))) (node (node (lf 79791760605869320014209028) (lf 3219847) (lf 140753326932000) (lf 79791760605869320014209028)) (node (lf 131403519221903) (lf 1144030862041055248) (lf 131403519221903) (lf 131403519221903)) (node (lf 128656485138570) (lf 9371954905720602493000) (lf 128656485138570) (lf 128656485138570)) (node (lf 7315726385) (lf 1130534363923857512) (lf 7315726385) (lf 7315726385))) (node (node (lf 10134659219) (lf 954870333855924252) (lf 107763951239216) (lf 10134659219)) (node (lf 65424633258023) (lf 819740897712603164) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653364884) (lf 85221680873486) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249001657) (lf 114358336749576) (lf 17249001657) (lf 17249001657))) (node (node (lf 101715094462613) (lf 98961147322420) (lf 127557308317776) (lf 101715094462613)) (node (lf 1548443) (lf 109964048269376) (lf 1548443) (lf 1548443)) (node (lf 1040479) (lf 2056224) (lf 1040479) (lf 1040479)) (node (lf 3318163) (lf 6789194530728616263694) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3490127) (lf 11006148640) (lf 872488965)) (node (lf 57728185999397) (lf 12080021520) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377215173) (lf 819754093328646196) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 13153894427) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 139651063988259) (lf 101166076067876) (lf 1155085)) (node (lf 35737416572945) (lf 109961363914776) (lf 35737416572945) (lf 35737416572945)) (node (lf 7449862215) (lf 1130493675550572552) (lf 7449862215) (lf 7449862215)) (node (lf 16309182643) (lf 6051171642093026263048) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108257235091) (lf 12215148598) (lf 8781695110963702595632) (lf 117108257235091)) (node (lf 135801968418967) (lf 7896071240443822080028) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108003719927611542) (lf 1044920335231418382) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007723) (lf 8707502790911056789516) (lf 1007723) (lf 1007723))) (node (node (lf 18143888187405) (lf 105564055633984) (lf 130857722298476) (lf 18143888187405)) (node (lf 8389140541) (lf 16912449612) (lf 8389140541) (lf 8389140541)) (node (lf 140752589668572) (lf 891802896575283236) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244303) (lf 8781713106670514438158) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 1044931877552914464) (lf 13221666949)) (node (lf 11879669901) (lf 864786790262095888) (lf 11879669901) (lf 11879669901)) (node (lf 963880284776317062) (lf 7822284278442500816950) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941613) (lf 1071965573368102982) (lf 1941613) (lf 1941613))) (node (node (lf 9597698182) (lf 116561319460880) (lf 9003074047650059616292) (lf 9597698182)) (node (lf 31339638464533) (lf 7084360455804573614104) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 1130533257969762312) (lf 5436448841) (lf 5436448841)) (node (lf 16980549813) (lf 936823494652723208) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230218758660702340) (lf 14362894422) (lf 129754720993336) (lf 7822230218758660702340)) (node (lf 35737953542185) (lf 14227767336) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827019) (lf 16845537300) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345000124) (lf 8707691942095406694412) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 53330676293661) (lf 109964249628744) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592303) (lf 1008901980485435432) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1130511269750145062) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 91269397528596) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134610055) (lf 3342697) (lf 13288128544) (lf 10134610055)) (node (lf 1062952877964951692) (lf 1008906378532012048) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 128106595147973) (lf 954868679756578880) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523735087) (lf 1098992668690514000) (lf 8523735087) (lf 8523735087))) (node (node (lf 26939175837705) (lf 864780748853870616) (lf 108862791794726) (lf 26939175837705)) (node (lf 134702591025317) (lf 8265105198911463276568) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 891797947766325260) (lf 14430134419) (lf 14430134419)) (node (lf 17114783975) (lf 91268592222216) (lf 17114783975) (lf 17114783975))) (node (node (lf 963870386017198214) (lf 5100601379) (lf 127556503011396) (lf 963870386017198214)) (node (lf 12416622745) (lf 105565196386356) (lf 12416622745) (lf 12416622745)) (node (lf 6241820701) (lf 1130531059885998102) (lf 6241820701) (lf 6241820701)) (node (lf 17249067261) (lf 747675606019473422) (lf 17249067261) (lf 17249067261))) (node (node (lf 10773348927598900822020) (lf 1135023667417153620) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11806208975238779568160) (lf 1135007169977434152) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906709733) (lf 1130504673351368752) (lf 15906709733) (lf 15906709733)) (node (lf 3522869) (lf 17181081620) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 114359276273686) (lf 1597573)) (node (lf 22542605918217) (lf 10469212176) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 7084369475098456277038) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 12349300792) (lf 6912794663) (lf 6912794663))) (node (node (lf 900803497552822404) (lf 3441021) (lf 7305658340891777351716) (lf 900803497552822404)) (node (lf 8781505959783715651750) (lf 85772107743256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 1144031961552699468) (lf 59928820162573) (lf 59928820162573)) (node (lf 1657385143260479536) (lf 1130534364192292972) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 7748434236364146507923) (lf 1134996726765027356) (lf 108863462883376) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 954848888546983964) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 792718756098211854) (lf 1761367) (lf 1761367)) (node (lf 16443580601) (lf 130851011411976) (lf 16443580601) (lf 16443580601))) (node (node (lf 84122707067016) (lf 1008905279020490804) (lf 17181573200) (lf 84122707067016)) (node (lf 1564827) (lf 123158187999296) (lf 1564827) (lf 1564827)) (node (lf 139653010940118) (lf 130852286480416) (lf 139653010940118) (lf 139653010940118)) (node (lf 3449251) (lf 1153018271159943182) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 792724797103849504) (lf 4630618117)) (node (lf 57727649128457) (lf 622608) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 7822284277342989189172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241481) (lf 1130531062973005892) (lf 15638241481) (lf 15638241481))) (node (node (lf 42333143965709) (lf 1335312) (lf 1153022670682914852) (lf 42333143965709)) (node (lf 12953460911) (lf 123155503644696) (lf 12953460911) (lf 12953460911)) (node (lf 12322920488879407054862) (lf 1130500272620437512) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 68727329415221) (lf 8707502788712033533960) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 86321931657349) (lf 12885450816) (lf 1153051258790969392) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 9298059818845317169180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 1130534357884059662) (lf 761939) (lf 761939)) (node (lf 2056427) (lf 82472767504396) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663780156267462668) (lf 954868679756505152) (lf 17181868148) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 139652204838996) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 1044925283906158628) (lf 942181) (lf 942181)) (node (lf 3358995) (lf 6789077440436839301140) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 1107982273275625504) (lf 1543577607)) (node (lf 12685025445) (lf 1135002771930857488) (lf 12685025445) (lf 12685025445)) (node (lf 1646665) (lf 7896107283534492270646) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 1130538759688732742) (lf 7315693645) (lf 7315693645))) (node (node (lf 95667109314694) (lf 123151745310736) (lf 8560081975002093977638) (lf 95667109314694)) (node (lf 93089501971846011145191444) (lf 8264961083723387158552) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436416017) (lf 140754333794312) (lf 5436416017) (lf 5436416017)) (node (lf 139104664461493) (lf 140746615422984) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447000599) (lf 16912769148) (lf 8707908139066776682552) (lf 47832447000599)) (node (lf 11511056563710617616424) (lf 17046683688) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2056403) (lf 82471626735638) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902529118) (lf 108861046964236) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 53330676293649) (lf 116561319460940) (lf 53330676293649) (lf 53330676293649)) (node (lf 8523341871) (lf 864790088797028392) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 11141341222) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 8781442893991406600212) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 1044949469739221024) (lf 13355901063)) (node (lf 61026184060943) (lf 105558217064464) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147913) (lf 1144019866924712000) (lf 128106595147913) (lf 128106595147913)) (node (lf 1144045712696983726) (lf 16846225512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44533509398541) (lf 1134996726496591896) (lf 135251071254566) (lf 44533509398541)) (node (lf 134702859460757) (lf 98966515908636) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 1130517865075179532) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 1153012773199069192) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 117660831105064) (lf 17181474884) (lf 13745439023113)) (node (lf 499755) (lf 117659824472116) (lf 499755) (lf 499755)) (node (lf 15101305045) (lf 90170355646496) (lf 15101305045) (lf 15101305045)) (node (lf 17249067201) (lf 936826793187606542) (lf 17249067201) (lf 17249067201))) (node (node (lf 1368103) (lf 1135024766928781398) (lf 1368103) (lf 1368103)) (node (lf 106115691389105) (lf 1135012667535654952) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443613413) (lf 1130512369932877872) (lf 16443613413) (lf 16443613413)) (node (lf 3277113) (lf 10066591766) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 130851950936086) (lf 1597575)) (node (lf 57727649128487) (lf 819740897712504848) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734412161093) (lf 7896071250339426730030) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 1130533261190987832) (lf 15638257831) (lf 15638257831))) (node (node (lf 109961364447364) (lf 3359103) (lf 9002758795676143108132) (lf 109961364447364)) (node (lf 8781505959233624260750) (lf 7895909108658213191704) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827885064449117683724) (lf 90170356359204) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1657384043480219696) (lf 140753998405750) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 15944596496389) (lf 548904) (lf 8781587024572645507120) (lf 15944596496389)) (node (lf 135802102669491) (lf 7084360458003596869660) (lf 135802102669491) (lf 135802102669491)) (node (lf 12617996332616565440534) (lf 882790748645785614) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140753999134904) (lf 8707908112678497615880) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 101165338624136) (lf 864791194952532022) (lf 8781713142954398154832) (lf 101165338624136)) (node (lf 2056371) (lf 116561655005256) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348640) (lf 17181925408) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3178761) (lf 108861181181966) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 1044926379994693664) (lf 9463472261)) (node (lf 1400875) (lf 16912449552) (lf 1400875) (lf 1400875)) (node (lf 6912811079) (lf 7896107282434980642868) (lf 6912811079) (lf 6912811079)) (node (lf 7315742763) (lf 936857584546742342) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537246853) (lf 95668450738192) (lf 114360215797796) (lf 10537246853)) (node (lf 12282405043) (lf 900803493189976088) (lf 12282405043) (lf 12282405043)) (node (lf 663629) (lf 891797947497889800) (lf 663629) (lf 663629)) (node (lf 13724904574675183108148) (lf 81372987424776) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108257235077) (lf 1335372) (lf 1153029269094957112) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 8265096193911231774748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 1130493676355878932) (lf 680011) (lf 680011)) (node (lf 14020088513050675216444) (lf 936825693675978764) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 990895282651873428) (lf 963877535526600768) (lf 1153052362329145452) (lf 990895282651873428)) (node (lf 1548469) (lf 138553498501216) (lf 1548469) (lf 1548469)) (node (lf 1892581) (lf 1130537657895387172) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 828743699054985236) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3162467) (lf 1044936275599491104) (lf 4764852231)) (node (lf 15906250893) (lf 98961147199504) (lf 15906250893) (lf 15906250893)) (node (lf 57729796874311) (lf 954863182198439990) (lf 57729796874311) (lf 57729796874311)) (node (lf 138554371817700) (lf 13959913552) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 44531361898509) (lf 139651063988240) (lf 1153018272770555942) (lf 44531361898509)) (node (lf 101716973740181) (lf 8265006119719660945432) (lf 101716973740181) (lf 101716973740181)) (node (lf 1835217) (lf 1130485979237498892) (lf 1835217) (lf 1835217)) (node (lf 69826975260727) (lf 90169080578056) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 100615582834823) (lf 17046683715) (lf 1153051259327840312) (lf 100615582834823)) (node (lf 106115288719541) (lf 109962840309806) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956932425629850) (lf 792718756635082774) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457101795695841518534718) (lf 135249326424076) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351843) (lf 123158389325900) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 1008905279020367912) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1130533259983028262) (lf 7315726437) (lf 7315726437)) (node (lf 3326251) (lf 107762072190996) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13745036271621) (lf 3309941) (lf 15570108448) (lf 13745036271621)) (node (lf 91277957943850287122169870) (lf 1144019866924613648) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035209) (lf 8265105220901695832128) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144045712696983726) (lf 16846274670) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44533509529617) (lf 10469531676) (lf 1153049059096592422) (lf 44533509529617)) (node (lf 9002857885867424759956) (lf 10469605404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 1130531059214909452) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310323415) (lf 8560081958509419560968) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 31337759301641) (lf 139648916504616) (lf 129755660517446) (lf 31337759301641)) (node (lf 516139) (lf 105565330604086) (lf 516139) (lf 516139)) (node (lf 14832803997) (lf 101165472088096) (lf 14832803997) (lf 14832803997)) (node (lf 141304224555201) (lf 1071934784021987342) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 88859811084653856798556166) (lf 1144037463741677664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 869299194305118384) (lf 963880277192015912) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547813) (lf 16845766704) (lf 16443547813) (lf 16443547813)) (node (lf 3408193) (lf 6493992586751244533782) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335443) (lf 3490125) (lf 8707908120375079010326) (lf 1335443)) (node (lf 31339370061861) (lf 1134992876326060048) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926090784102505085681668) (lf 9371909855430677545006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781959) (lf 891820488761327684) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 3473791) (lf 8560081973902582349860) (lf 13624254603)) (node (lf 3288719401) (lf 95667712540696) (lf 3288719401) (lf 3288719401)) (node (lf 5436399631) (lf 1130480481410842632) (lf 5436399631) (lf 5436399631)) (node (lf 16443662547) (lf 7674476113383164837896) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465157) (lf 13087653934) (lf 130853695766576) (lf 29139004465157)) (node (lf 101717107859607) (lf 819740899189112860) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 936833944174329870) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 1153051256106614792) (lf 2056315) (lf 2056315))) (node (node (lf 1286299) (lf 1008906378532118582) (lf 130857453863016) (lf 1286299)) (node (lf 9224227824150015983770) (lf 139651399532616) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345490641) (lf 1130500274499485732) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326217) (lf 130851414065166) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 140748628738080) (lf 10000375941)) (node (lf 1925291) (lf 105557411561488) (lf 1925291) (lf 1925291)) (node (lf 118210990497927) (lf 8265105214304626065460) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 16845946950) (lf 16040943819) (lf 16040943819))) (node (node (lf 25839664226311) (lf 107215269134352) (lf 17181212708) (lf 25839664226311)) (node (lf 16308953267) (lf 1134990677302902808) (lf 16308953267) (lf 16308953267)) (node (lf 794705) (lf 9127813128) (lf 794705) (lf 794705)) (node (lf 16443662517) (lf 738665108095631368) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136348821) (lf 14227767363) (lf 8560226100085774745656) (lf 117110136348821)) (node (lf 31339772813337) (lf 12214255656) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810635) (lf 1130504671472320532) (lf 1810635) (lf 1810635)) (node (lf 139104664527069) (lf 6494001588452941152268) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 35736342732825) (lf 1135012670153392192) (lf 35736342732825) (lf 35736342732825)) (node (lf 2072765) (lf 819750793317302312) (lf 2072765) (lf 2072765)) (node (lf 1876131) (lf 1130500274633703462) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 6493992585651732906004) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 13153894432) (lf 9597689991)) (node (lf 1062952877965000868) (lf 1144013269854748688) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 44535120437257) (lf 7822320312737077985344) (lf 44535120437257) (lf 44535120437257)) (node (lf 1040495) (lf 1062963868517138459) (lf 1040495) (lf 1040495))) (node (node (lf 26940249612303) (lf 13087473688) (lf 8707691956389057855526) (lf 26940249612303)) (node (lf 103916265447589) (lf 1008889885857775640) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 792718755963994124) (lf 5839167571) (lf 5839167571)) (node (lf 13798700558169410289718) (lf 1153011673687425032) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 819738705199775878) (lf 98960543219752) (lf 8560181070686570725444) (lf 819738705199775878)) (node (lf 12953526455) (lf 123156980039726) (lf 12953526455) (lf 12953526455)) (node (lf 8389402717) (lf 10066550806) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099734106302) (lf 8781316789903305113614) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1351717) (lf 963886881576763476) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 900819985864507432) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 1130538757541249062) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 8560226080294565445652) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760533807327459983364) (lf 3277175) (lf 16509747232) (lf 79791760533807327459983364)) (node (lf 105015240155303) (lf 138546787221520) (lf 105015240155303) (lf 105015240155303)) (node (lf 1044945627757707400) (lf 9372081002112122585152) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449944145) (lf 16846340214) (lf 7449944145) (lf 7449944145))) (node (node (lf 82209907429036952849072136) (lf 864780749122306076) (lf 101166881374256) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 138548935098396) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 140747891376140) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001717) (lf 8707691939896383438856) (lf 17249001717) (lf 17249001717))) (node (node (lf 31338296188937) (lf 1008913530592428078) (lf 17181491270) (lf 31338296188937)) (node (lf 94905178124558540946620442) (lf 117659958689846) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 794719) (lf 114359611818016) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 8781388847497343172622) (lf 3195139) (lf 3195139))) (node (node (lf 127005875364007) (lf 10200743952) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231119024) (lf 123151745384488) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7986815079) (lf 1071953478740197424) (lf 7986815079) (lf 7986815079)) (node (lf 3522881) (lf 91269531746326) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p32880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc5e18e8317073d4c4646d81c91259475639191d4a61f3e44070913ca3ab197c8ea530d954a2a8419d8aa2a6170f5c1965309820e05827cdc4c31f354c1e40c888d10454c1654f81cb16bd3e6e06086631f35479613b872323c9219e3f9886683c7074401681e2a607041c0a35301827e0bda88bd217073e1a941605115a22a445c33c9112a5ef04ac97b52ff8ef216a224dc3d309354be639084b90cce0a9494f4749881a15bc21845ab8e924be22d4c5ab0a7616a2186c30d25fb22743f4c8830fd14bee20685f5086215dc28083eca5f32abc0de8afca5ef15dc1f652f5a5ea4bdc0e78aa4a5ef2abc97ac1cb03922e3a0dcc19f03714bce1e9866ea5e34bc40e481c3151d4bc655281bd15e510063a48400a5df027405c52ed8346067c05c52eb813a031a974c7590cd94b9e0ed823d00454b9618181f8a5c70f4c1fb52e1802a174a96fc2830ce14b76203805d087521d63e2886910e94b6e15b839e9d5b038475652d9870e0e6412e52d7808e050a96ac1d90c3a174a969c6750f2d4b4604087c38f864b3e44387989c3b19d442f4d4d9c3a0b1c6a652cd89e2223c417c883105d4b2e01e842e8d47174c39686a30aad4b260e8923b03cd222e1e383e48f1b222c3c6884b0b2d4b1e2af87328843101421052c5910a2032961d2c3258a40dc1059028a58b088c10b9020a587408c8238211205d4b061818bdea57f07440f147358e421cd295ec061011d3d0e07280f301e23d0a95dc17902e605fc7d747338e421cca95ccd891a9205e40b68cc300c2359234fc72d0d3d4ade20285db08ba108295ac249073d1a7e34f855680630b1c2ee803103c91fae1a887cb110a1faa959c6d10e8d4ac60838142a55f12142ae8494a54f4a9c2cb52ad8e56163437d8760a4f30f1c93c52ab874e157c2be81cf25531664953c3e9254b214442987fca53b162c94e449b84760abc1494497892e14c424d52a38ab6164a950c7290aea1b143a5529f8ad219448ea529d8e561dc41ea87628e93072c0e28a8e8803100454c81c315ad10060de81c91651052e39487470e921a742f785d2828b0514005814a87ff075c01d85f705ce07b204bc40107020ffa04ac097000e025294dc04708551e0600c8013018d1dfe00287810efd4a6631f8486a52301bc94852978e561b843b085450d514a562cc87552527473c424521d855e48723d9c8830f654a46207851f0c3e1132947c3db0ec94a362f58428a51717b431852898bba078a943c1d925114a160ec862304090336072804d250a012c0668f70a50b4a140728051009a4a1c81a5289863e081a943c2811ee14a1607380e520894a0e1ec875ea503076430b8204a4ff0afc1cf527d8d9a1c6293dc2b7065d49e61d383e88fdb499c3f65277910a217a3b2c72b0ec91fbe43487ee84030764100527588ca4982939c40d03ae012401152718be210c243bd26d0c551e1e3c38876a4df34bc6968556a4db499c430526b8bf201242165269908e2022933c8870f85499623592638c2a49823e4c109073d1e2e3c587c8814b068c052427f84fe09ec1cf40a18142031a898c5fd0bfe44c2223c40f088d49862078448a4bb103c92e51e385b617dc35086d2904b478c412525f8c7219b292ec6230891496e3108206a4b3041c0af51c18ae6470292bc3bd036d495609e812b004506de2bb81b6a4a7187c928c40f089948fe91f8598a49f103c311844c841307643118208a49b0ec41fd47a390fa1e8a925c3b507f948f61b48ac09043067c91e47e7913220823cac7950fcd49263948748a48f221c40252458c46081a921c8491067226441952418f6e212a3c8c791104948fe8e8884a9073214c41c478f8f1e20da91ac19f246948f61d981b8a477202442387c6a4730ec490a52358af248d23afc72b0ebd48de0d180c6a46b0f040dc5233912e1a4a918c7e51106223a917c23b051d48b62e185c90cd948ae2db85b90cd948a63de8892a44f029c3239214a44b197c90f92238d2a225e44b889910d521be3c8886ea443473c444521f8e46161c32f874ea43b0ec41fb51cb86c6472a90dc33724330e4c14b521783b607741cf52158476098a8e3c7230cbe471a909c7cb110a200a8f6c72123d9484602f80910012031a8f7c3c523dd483e8fd83e6a41b1fdc3dbc88d0f6d482e8fd83e48f5b1ff407e87938f261eb23f1c88d0fc5482620884130aad481e26f84f4a40b137c28c51d3a3a61a5a901c2ad07d1480615b91fe965f0e9c1d28b2ea3ff08ec1db839ea3fb066c2b681aaa3f747443fb51f995ea2a9c5b491f7877247d609883eca3e7070c51651f1837206d41dc8146a3df0ad418651ed8ada1cda8f5c139032d47a62fa842ea3cf1f0433ac8850f9519ce33985c10ce9032e06580110199215e45183e50fff1e543ff47e18f2a1f823bec77d10ae16d28f2d1df0ea9478e438889ea3c3055c0ca51df913e1f7e43887dea3bb04e40c851db84ee21ac3ecc8990fb147660838022a3af138428351d58d261ce48e9c86d23a3223444551cf9132225a8e6c0a704c5472e1d783f6a3930edc12f51c78792161c3aa91c587d2470e44b88990fe947061de81b88f7b1e4c3de51bf8f6e22343d451bd897e46ee2bf8598836f067c09981b687db067c0db43eb87da0db41f5459d833615841d281c70355166e2ce852d0b3546e61a183c507d5) (ReplayFast.packedGroup 6 0x186c85d53bd8fae1ed29ddc61b24a14ee62b78504a76f04b408753b58bb218aa9d9c49f216d4ec62f08422a75f00f49d6c5eb08594eae1d983eca53f144c85e509ba53e42a4846821721354ea62a385a4a74f018c94453a59ef64e749d1d0b7093e42c29d0c06301214e7e28091e8a73b0194223539b80ca22626d4cda71b52155a90dc3d724354e662468420a6fb179c318537580c2058202ac05504d6180c0fb469d8e3a1a7438d53678be210b299fc3d7065d4cc63bc8096a6531db42d450b58d0a42d2959c57303694abe2a28506a53f4a7c84f821321254a7e10d822d21154a2614191f18c3a08128f7c6230895226630a844a8e8317bc3a0488d8ac2165a3cec45b0f39221e390929e9107067c8f8487f8c064df23f8c0510fe121f610d932890e300dc046486980be023242ec04d26e9216e028933e902701744094853880e4cc2428c05d26cd211e0e8928882cf05fc0b348458e524aca421c4b5255d06ae0cd81aa8e771c8439d41e183a207820f3c1d103cd07960e881e4835b066c0d641af833606ba0d4c19b0351107e202841e884b10142124801867647ba0fdc1d303f510ee203843a83ef074c0fb47518e461d423abc7230ead1d4e39187528e9f1c8c3a747378e421cda39cc7210e711d5639187548f7f20043df47d590a61f52413c85310a1207e42988268fe7214c40f47838fe61e0a3c4c7f30f111e7e3f9879e8f0b211c3c247b1908e1ec240ec87110391f4e43887d28f5721c43d547e591061f923e8c8830fa11ebe44687ae9033223440c47d791321f5a082c89902092106434887e847321f411c47a1910e1e822dac85d0b6920f642d85b48a73211429c483b908214e23ebc83b0a711f5642185388f5f20f429c42398faa08e23c1c7d7047104163d78104800b1e0c00247858f0a00123c4c78900094d6e0cf935aa68701749a15327881e4c9a94cc411253100c61138030a537103494d521d87a64872938c40d24e14a36206928ca50f01b494353978c2e4a2a8e0c19f2381043e0d0810e8d531cb4354475d8e561d723b0c72b0ec11d8e3958762840b0764102420383b2080a243c411090d06ce0cf81b2836b067c0da41bb833e06ea0f6c1d703d910ae206842a8863103421846458e5e19123a3c7290e8d1d1639487448e871ca43a1444b881e112a160c1dd05811d2e394874aa3db0eb48f6442d881a10b2214c40d0851496e036925aa6db187c9b6534180da4d029a9c06926a54ab61ec92ac841301c4104526b881a49aa9cac393071a0cba9c9c0230b8a081270ec4e10a4107e630181d31c3a07e29c8c2dd073d099e03181d905020812130c261070a099a9c7c06524a14e3630f9260889b103c226538b80ca4e2630d9260a4ef18e432b47cb8c021f2c93b9316a70f17c41705385a3fe0ac2900c3d724014e0e30e866ca703018c9a5535584364d52406c53d0a411f2e0e984070f9620340fc843b05fe143c0b2431386260e7a9bfc58d251d4a562c09294906f14e441b8518a6fb086c0438e1d9c3a18aa92dc1d90656496a190c1d906421884101534b83b24d2a9bdc84b105b22344165379a41a0f8a989c071249d042e085855689ff13fc9894423880a108a9bbc1d303f14d560e9860326a94b2e0688080a48b0764922483f83a64b2a41bc837110620fa922c31f24894dd6301933ea6e713cc416888d1096164a9a5c62126954ba631c92e8a6e318ec2ab486790ce1e7a9b7c615089e49829b6c40f00de147c225536b8c2a1126207806508912216308863086a70f841a946b78bc213bc35b47f184320c0c3f580868f4b22143d2437f91321fc41bf533f83a6085499f53698b9219c29b3c30126854d96207861508de11229b1c1d924894d863788332a6bf0614049450d80720232284c5090a7a14329aec3b104b920463788526885f103421747a78f4e20429adc57703694d662dc8670a6af15342a38520a6ab0c040fc42e1881a010c21642d785c20b5c1cf408783a6021a9a9c28125014ce62e285c70045204e203830926624d0c99c8812a6a3103c2f3804308ce10b29a7c15b03294d3631c92e58cda4ad637085d290b3119c3184809910e21642da47418cae1d0495a420783b2081a3c3c78710111136378844c810f18349724085810a0004043534b8642081a9a4c4050056108a9a3c6390ce14d163ac8672a59f090c1cf4805a59e20129a1c1d30c1e07e29a0c617250d4cfe13581f6a67b0a1c065533b90ca18aa994c60306024ca470e85d684ab0954123839ea673211c3e745d78bae18aa965c26d03ed14a620784692595149e29385450a514cde038925ca66b138429251e9881a47a2999c30926514cc6305851308751e7698b805310ca020c19ac8470f390cce199838b066900c60e88030a653074c994532f84d219ca3d3c87d0f4d4cb6005800702bd4cae0038160a653180c02c81f8888b103c222532780d6112217ec6e90dd6058a17cc2fd07060be2992c56f264716242d2524580e2491243dc1330aee141a36dc5b50db62164443887aa643150429d83d90ec14c7e82a816782fa3ee20b1c1670026058a941c6eb25054c7698e931f2052089482b531f845208c4812531d9d963b141138ebe95970d2c19e834715954c6e7dc905502e23fba98cc10702814c5e300862aa62b1bfc283531389f2155a18ec70d0b51)) (q (ReplayFast.packedGroup 6 0x24cca628b9f055a52d2a75c58b0ec953a641784f4a96b0f943fa930ba39e2da25bcc1fd261524ce49a893307920f145cf94bb16f151f61e48752965f2a9c59794e9173547561a3888a965f47545cf8aa70b161db42d385a90ae615c42588b95165e2e74a3e94b5112221bca7588870d1a0f84313915722b21c74a76c6390bde195aa75c6590cc61d8c1ed8b56a9d3073c51651d582d62a9ca748af524ae2e545cb8563145a0ab40e784cd173615cc8fc948d07461dcc5ce947d23a953a68f98aa6a96b15642b88b95173a194439c4b698b0e52d2553cb6915ea2a9ca748b9aa79b0f449e64aa796d22bd45c38a2d037a2a9ca75933186d24cc2a75ca2d29d62e7c5c382af16ae19843bc80cb0ce603047d554eb96d22bd45c383b107aa53ac5cd877107f628b40de8369154d53ae5b48af529d307145164b6996d22e1aa73c8a1104e12d42c954e587561ac439b4b6996d22a9c51681cb17361de4a4654df90721462a41d2330d2614d4a41886c96d32da45ce877516d22e7497cc3b1294e523a5b4c369243a2d5c5ca9257172e158ca738b690d620eaca6f888f0fca0ec451694e502224be414c8b43099a53a4a1f8b79056a0cf416954e9910e19843b78b9ea5f30eac1fb83d525f22e7aa72c3b129c9539e1d88363026253960cb81b3032200dca71c061012153863ba8096a9bf51f439d54bb8ae20efc2c5876907b249243b087630ca652ea418c3471061537615b82f6a9b71b14a6654d98be210ba3eac7d51125535e905873690630aa41f247958f2a20c2a6ac2b52991534e1f294d1a3f61ce2a67c65f24651cd63288734a99b0efc3b985710e8d513e39c944f0925532e2428492a9931ac491854c78272141a44bc8970d19530e2b994c2a98b162c3b485a6a98747041f6803f016a048c0115231875648c439b54c18c3a080aa5fc57307d952f60348292a97718640a554b9a39e1d52a5bc20f219d52d632f8754a967474439b54b18be607b2a57c3d50b160fec3818760a95b0f543b783b129570da41fd54a987aa0ec43b583fd294f48d42bc8257249152961d6856d0c8e1ce2a51c13105ed52864378694a8bb0ec4157945ca93f1384291549d8d560bda185c1f10615526e2b89456a9331214257549782720bdaa4ac0690045524e3309232a923194439954478b76511aa47c369012d523626a85a8a917133444354899126209c2c9548787aa1dbc1fe548580de4962919d2330ea9520e40c8498a6ab18649aa548187a20d7c1fb547f954e0724516547d8ca22e52a3dc3d106be0feaa3cc8250955077e0ef825ca8ef199c3aa5475823206aa918d23105a551ce3aa8825095d51c60518643090d51be1c9825ea8db1384281546b814e06baa34c3d50ee20ff2a31c77928c5519e91091eca8cb04fc1f6546386ca025aa30c6c70e8d517e3628746a8bb0f4c1fe53ab8ae64eaaa2dc6d90ea551663bc9452a8af16242d35451a8a21252a2ac121035d514e2b785a68fc31f844145451903a1eea41cc8391141112630f8448a89f1fcc449544d890e155aa25c891103a1262a24d05f034e3f5aa23c5c90cad51162b98820a88715cc0dc544180de111aa1fc3d106ba0fea0f1c5e503c550f60c29308a73711bc9cd47eda8060b243f647c382fa4fcc3e18084836300fc0a4819f0362155a8ecc06723b150ee30781f6a8730424160541f8052039c968941e85130a2406740cd8106033404254378b161d82a1ac61125154ec627793b090a3214418087eaa3e301a48f85433866a2194a18c6030c5550be1808b3ea85b0264061542b805250a63cc9267108d4da62e1936890b317ac42c54158bf25052a13c3350101502e022940a8d431a8416054258bf201249ef5423808a17dc17881eca843010c215541f8bba078aa0ec5f9009210c294cc09f2531506e0158082a597009c02692caa833041c1728146a82f0b9c0f65415809210ba99dc3352675504e23282e0a823176ca06540f8bd611c4170539f808e4e7aa06c4230842158c26f883b8932207441d483f8c1220faa05c5ed28130b940f654078c12216aa01c2c9280550162f28420a64f185499353fb8c12009c06893faa807178c0f253998bca4e62a00c4710c614ffe15b83308fdb1fb41a853e3889e4f8a9fec60900a203749fdc27101024fe696981f6a64f11ac99353f78c2a18c29fac46b0c614fce01982c703c94fc62fb81eca7d700d422993eb03c94fbe29d8524821f055408753ed80c2062404953eba4ce218498b53e98a8a16929f3c06101194f9616380310fda0d529f1c5e5257e48ec21153e18c2e17b49efc207040a48040f653dd8bf207b29edc03d08e602429ecc0610312023243bc0310bba21da9ebc06301194f56032846f01214d960329364a7a700f423a809097c70ce4199830117c54f4602f92eaa79f0a1c06452b78c0608740fb51f1851247c294fd29f1ff50546430924709724ada081c10302e205429e6c35d07ed4f2e1e883f8a793165c3d7884aa78f0adc17953c58c420812121c2430ba54f0e2f7871ca7831b343658430a77f140421853b38b82195a9d2c6cd0a053df638885a89ef73dec9d993a51efa11bc8584f7d9efa3dea9d1c3d9073d3df67be93a2a6ab48b437e47438ae21d0a7bfc7b70b393df603290b7277e3df433f93bb1efd016602c9354a77f019485b84a124a2) (ReplayFast.packedGroup 6 0x256cab9959f273156c635d86a8ab3f179c207863925aa0e542a893630dca1aa435d8656ab37076473c53f59c52117c72b539986a6395c6fa86831ce94b4e384852492b7256c65e4e798bce0e542a886390ba61c3c38486a892b737d44ad82151b9d2f1604092d3107d256e678895b26de37d41a9959d12b61854ab985e7081e0e641c38543072a15445e286390cae09740eb85d30d761aa43828746978b009c6e7805101021e5c33a883f1ce92ef691d939890b3185442c495b86a603346fa839903420e1c0d18cf51986396c6e9895b2b1a38b24adc051042a039c013848d08be02043cc8797248e19d421085ad10b607dcacf8d2686a703341a98e6c8f9f08ac7094353997a37d41a9959b07324b941c78293034606841c3825d24e633942aa854b0a8615444ad85fb0c2e185430995712b5e1d9410a87cf1796197c937495b9cf237d41a9959b07324b941c78293034606841c3825d24e633940eb95730bce067c2a1855127ea0814ab8895b004607a402285052b5e08540288b03177a02045e28797024219d46a594071a01256eab8895b042a56be6ec8dc92adf12a46854e79834606841c3839904ba49ccab985e7089e4fdc65a4353870e0e6412e92e5071e0d4c22793970f370a3cab74353a64e068c0d08387073209749398ce525ca37d41c78d852ade0a3c30b820705fe56d4ad785510a86140c71486172b661e6c3f78799248e39e4ad8940b2b22383c0b5822b06a556d630b82070342152c1c783950aa21c3c3809423066214840cb816099cb009c0158ce4ab6703c4040807f045605cc6b092871c1d56c69d88d44ab5f014c71e55ad844208ac6d055ab926636123e7c04d10b61f3c19a9265196a0202ad4c2930409569e1ad82f6ab4b19b43b394fe83c708840f155a3801e174a972c0cd25ca39b2ad0c6110cd94b963088cbd2ae618e42a5838f25ca56642a88611070e0e6412e95730be6075c31c83950e161aa42e9866d1bea068c3b780c72b3622d415488bea5cb1844ab98639070e0e6412e85f3034606849398543072a154438487010a064b940f682f72b2219b40ca86e90dd605a2972c61103ae003c972541f997a32d671484551c7903361cc81a1070e068c066941f2b1a113c9c48cb5196f11847144cb5996e114c65a558da4e60972ab4c6811c650336066941f9bea1a0473a533b809a348a379c6811c8d0336ab98df5197a507c67895690de6068c0d092731c52176c01381d7045e189c71e840f0c364e2401192e92b1a011473e8e0f1a8a17fc0be933b01991bce31c85f303ae152c1c78e3d081e186c2e992510cda1bcc3b05569a83e068c0d092731c5232f46fa8cf101ce08bc0139568a83f33c465e8df5283e36aaacfc2692add507e117941f0d0201440268e751b9e55f4691559d81ea039c675559b81b6039c66855998ec219b2ac6d5730be6075c31c83950aa2563423f861b0ba64ba438686a8ab2f011c98c5595ab2a187430c8ddcab2b3a4c3108dd8ab27014c21d55918342067c0228142ab1f08446ce558d881a103c23f558b8bb617746f480491b394ce60d081a32671562668784a91bfd5616ac28decab0f11dc31855859be2127c687558386062f32964d2c9084102c604c80d50161560671e84591cad55fe3888db8aafb068c144557b834e3622abcc31f265955de028883eaaeb033c9375573870e0e641315571aae209bc1358dd8aae315542a585430aa2342c136926eaadf068c067556da5a60202ab5d56b0446085c6cc556b9b5e082c6e9556980a618042ed933b010121162ba83bb1089559e31180712849554e0e79552aacb17c42f785028c7f1cbc31f8556aac71584a3a5561a46a00fca97555f8b021c8c0cd85610f5d557627085048d9f15748fc46c18d821b3c2e9555b8afa160463c51e5879e199c8f25559a4821662aabc54d0a8e1492aaaca2b2aa70714579555191fe071445e554f8aee1dcc362954a8fab1c843ea554d8c76121aaa5c3c10e8d53ce2bc94f2aa5f15e4a97554982620be2aa3cedb2182087484a45c98b921b4aa9ac5792a6955161ed82958dd216343b04291852a0e34148550d87725432aa1c4df0fad1f563ea8738aa8304cc282553f82b20652a9ec4b7165d54ee2c5876d2a730f6c3b155378ae647daa9ac1312a5d54ce3b99248aa631dcc2d4552f87820fb28e1d1c30ea554b60538498aa1715c4a85552b8c42080aa94c0a70365549e35882d2aa4b0da4a91c77507f552be3b883b50ae252bc3a3552180720242a8fc3b50eee50faa8ec3d30766546e1b4877907f553de1b494f6aa330ed4924551785324cc2a8ac7790b4d544e1d7836307f554460348200a9d353a4447550f87aa1dac1fd550d826206ca3f0c2770fc212baa4ec1112939542e3bb9248aa1315a439c5507863e01b492c46a58d4a50e2a82c3af07f5540e1b283faaa0301b410054ff8dd61d82a7ec56f28ad53ee24c85350b2553e61e68b68a9ef0ecc1fd54f58fb209daa79c3c1249153c62c5876d0b4d53be1e081b6a96b1c1c293547f897e164aa30c11109e547e62428498a3e7162c2d34b978ee65182597c3c90cbe2a9e2c3923292672a9ca3f8aa702d62cbc51691f3039e2bd45cd83bd24ae15cc5ca8b9707da47e42b1811112662e7435883a306725394918889506ea1ffc1f282a7168524ce1d18a2d0672))) (q (q (ReplayFast.packedGroup 6 0x563c0b087111ad9563e2a585512b0a396c29055858a961544237c46f0a414fde28286d2a3974bc44ff4e5b8bce4fda3cfc79f000e00dc03f80390a96150c8e580391b0a067c9788e5aaad7067c2d589fea3970fd42d3819f1b0a16ac72dcd4502da27fa6d3c95b2b5534e6add8dce8f3f1e7c04648078342068c40348158342068c2e585cd00451e7e2a58d3910d256f40328063102a0e641c7854306a6356414b85a51b9e095c3cf8ceb1a3e39846bf80d31b4d1e7e032879f07320e3c031829700ca067c2d58e5b093e472a72dcd1b1c8e369e1388a2486a70d4c72d956b093e369c6e4556b9a4e084468543538a9615542a18551216e0d4c6d452e59cda08446e74d719ae208446c44e5b9b9a084472d4d39902a56f4046814d0a96154402f806300ca284c6ac87090a563dec69c820b1b9a4b946854d399be24b946874a13aad637e4ac78dbc902b56f42f983ff03da094c172825b161a01fc0318815142627fc7338d3902da34ea95cc6190ce1284e2a1855108ea141ca6c481584b601fc02f8065071e0e64031828d161a0b941ff819f0a861544285958525723564ab88a131496280c9cc8814a573561403f8063161a27fc69cce67257205b410b8d38ab0b01fc02f80652b0956f604a808d08ee018c6e795bb04a639b410b8df4ab7736ac1088e6c9b4f39041088da6a7b30624abc93d8a82f17dca0b55b984d219d40fb55b7a596026473cce790f2d479e8f392beab6b0e641c3819f034602e4020825eab6700dc04855a58342068c0ec807100454b462f2803525a24afa067c281019d077e0d081a303bd567e1088914ab3b505c0f6959985ca141a73cc7a50185033e0d18069019d286e0cf8e79033e286aac6cdf11cc220fc6e6557b8ada0eb439c55759c0a08546f055739bfe08546ec5555816201944ad5399a5ca472a9cbc1bf11b54a160389284a5cb128424f8e46a4e74d2c29251cb8aaa152c2a185511a3e49bc24e8d1a9cf3283c0e38a349ccf35d46c482171ae138de71b8dbd045e374a71bc215043a37e2716c22b1b81381e974814a9ab3005400b86111cf12efe196821306022efa6a4c61b268d34f624487d6986b18e430e838f072a179cacd92d50dca0cc2596c6e90a412c36586807f165a337c07280d3195a017c6874b2d81e203ac06f8c9d00be3342586c07f1aea336406a80e71a0e017c6514a1baaaa29ca4adce291cda114c71e48078b7a16fc01148059b6612a468440b18be200f4239842c80ff0e641c3807f03ae097203fc07f01620e1c1cc8804816302c403f8df50342068c01185bd1232023445982a712624ce41c3838f23964f340f682072ad502c6058807f2ae60e641c385e708ee18c499c880580760972059c77507f902c6ab980b301621874403895b1cb62014103495b80fe02cc0ec8807016218746fa95730342068c10392d90be600ec0f68023123208b41ad8e0c902b13a408d95911a85201e6fa868b2ae602cc058861d040e39b4402c61d0c72152c1c785e72b4a195a3d0c68119f102c63d08df5016239843408e5a816301fc05981d908fa06840d192d90076008c207893b100a12340584805881e201c70f47a38c2e4df23d0c399071e02cc30b8205246e0a4a3cfcd7d093a363a3cdc039032116b6693826b1ba511f60d081a3081a00f4011441f8ece1d1a1a9c49f1a11078e1cc838f0f3502ce1c3839904ba02cc03f8cf1034606840eb803b004649cc714848d1275077e0eb803b004502ce6e68ceb00fe37d40d0819f0a8615440d180b3042e082c1098e5b216e38340eb92730076502c1ff80231c46350c733850b09de241c0d38d7e816701fc0d081a325b2075c01d8919004501fe1cc838f03460d4c0f1807f1c6e4b9473080b3051e033c2548d1e819b48dc14640b39bea03341a981e308fa0e641c3895b04b901fe25b807e816302cc673407f997a0d4c0f1958103c601fc0588ce68167127467c40b1893e48dc668407f80fe0e1c1cc81de80ff0e641c3825d1bea0d4c06681e308fa01fc0d181a124e62c340d181a124e608543d18dc880ff0d4c0d181a124e6009c6fa959d019a078c23e80530b5a203c40a92470f421e7c05880b3010201fc10a822b02d6127450d841f09d2046cac88804943738cc50d8d16900b201469c91f11a0116b61a981a3034249cc6fa959d019a078c23e95730b5a08ac1a981e3161b11ec5f94a1ba3e237122d6c5ad12b6152c1c7849d093e286c31c86110e221c24acc4a1b8aaa0e642a5838f0a8615440d1828f2ae9256e0d181a124e61e8a403c49d1c651e8e23d93968b5b014c013895b042a3704586879900fe16b440387a3143516b60b581a3034249cc7038421083e16b427495932b22143c69e816102de3562586c7a1143702c468991f1093a38624adc1a3034249cc70381d7033e0204586896b0f32008c923804503d2107c69e812117a520166d98e192816352a23eccf51986396c720959d096e014c22c80270342067c0d1895b1b5e075c939847d1c5a2cb44e38023008a07a46a48c350232048403f8805083d256e25b805308b2009c11080810f321e8405892371a4d078e6fa8353019a4e64661959d1cb633d40d181a1081e256c0ec8023004a067cac68e2d091a078c6d780451a9255ec50d4bbd8d761d1a0f1c45f177a078aac6c1a303420e641c3958ca733) (ReplayFast.packedGroup 6 0x39c404c8d4912b61e1c6ff8de91b7a343c6fc8cdf08c24fea3c3c0930f0e1f3c69686811a4d1f3e3e787970cea30d442e94071d0930d66e98a1b8d0237624adc46524d51e1e227926b0b5b32dc736409980fe2c343c380991cda118c72b409980d601c40258093013233d469385ad2b6d0266049804b00e201bc035868b1a3e33ac6e687cf013209ac73c47cf810a4b2c50d4787871e01fc035839900e20a3403780931ce236f46878df919be355c6f8802708c64ff49658dff0f2e18e430d86752666380c33787591c09033e91f8738812739c40678093199a38dc3e7825b00fe01c40498ccd0f9e17cc12d807f000e1e1c0f682e71c6e01a400b8c35045e349c72085f3070e150c1ca85510952256c7424c358126333471b87cf04b601fc03485f3000e1e1c0f682e7002e0e1c2a183950aa237b468784a91bfe256e31c861d25aa1aa497487470cad1f3e3e78df9045236723e7c22f044236ba3c3c787046208bc6f247878f9e37e2049c5e70f0e075c12d807f002e30d4309934d012632f4654895b1bfe08ac70c495b81261e1c12d8cbd195201fc4ad8071196201a42548cac996337b41158e08995b344c1158d0e99531c2461acc3501261e1c12d8cbd00fe01b4037806712b63564ab98ca9095237b410a8dc89953343c10a8d0a994b0d6c1b38162986b30d40498cbd0c2e256c3889574986b1e1c12d807f000e179c0f68093197a30d43888d5906b655d41cc838f00d20a4c1014c358bce1e1c12d807f000e07b400b8093197a075c1cc838f072a1544198895b00d2080c14986390ba61afc354495b92b638b46de495b842a08646f2478781261e1c6568ca50126087c6618cb08f0f1e1c6ce957f2b591e1e11282211bca1c44702444d87320e3c19094bd2695033e7388ca9199a033c129809312b61c443c340cf819e39d430b92890506005c0368c350405033e1298617019e333466887091a1201c422693629a1315542a585430aa235da668c7a3019e15542a585430aa233446848d431a1211ac25090b699a3152c30b87a3019e33342a8822519a2103c038936308d64944ad2852502b655e468984a11c1933466668225019e33443888e51199a033c1128cd10e2212a46994d7799a208946848d43895236a2668cd1309523822666c0931979330e3888ccc995339c41298093195232f264ecc9d01a6328a654ce6d045236aa1a9c353198632a410d8cb092b7256c6528ca9041a32c23c3cdb9041e378235bc7870d6d286e66c817319a911f66bb82311b110d4e1a9847c92b7256c11282191b31256e6e0820f1b41201e06c80e519a111f6709821d1b810d4e11882191ba5024e6c2809312660d4c3d181d900c611f492e895a900b056c0c843539b9e201c8f78299041a0d4a049d1ef100e094c0498dcf041a36aa049d1ef1b0a152c2a18093081e11b4ad285a50072022cab5817b1a89024e40393a700c647bc1298d850126399c972854b0a86286c40284770b49024e0498d85100e094c8f793a700c607641c3838f07f64b4c972880508ee1de46a152e583460a040624805900a089c6938e4109523a12402c5550a96150c2a888051b514b4e1c78d85070e024c1fd819f25a6022c3bc85aaa5a7024c0319339243a08126a1c1a1034622cc0118039011655ac0bd93991a85399e03181d90342067c0d192f11cce022c01151ef8126383a6d3c1850119201e6c2809307320e3c403805f00c60a346d38de51a26370406f826b1449369e4038093072a0e3c8f78063065a001c1c383f71b4e4a1e9768b0c9b4f28ac509c3411451201e03f8037100e4ce412d8d85071e024c1c383f70342068c943802303b2369c50952879b0a0e3c049838707ee49ce4598e67833e399a8f7c06100fe00dc9764da79b4e18c2749c93111f2071c4a64da78342152c2a181a308ee16946b88949129a008a1a9cdf504a636aa191c4790121024e2a58551012606241a9832303b24d2c23e85251aaa3a4c8f78da69d2707640d0819f0346022c99c8023040e0d746c288b31ccf24c40e188f89ae3067caa98a1a9aab185c69cc361040d0c8e04981890a9615441918d3925a64e6a6a9c7030a490c8e1a9923706a6024c0c483990a960e3c69c8d5301164ce440a83230e121c441b48761056219b414b4323902a4ce42a585510a460e641c78395051a19c41914d538bce0e641c78091006e01fc442829706d20ac269cc3531a72094c12d807e86a7024c0c4808900be018c0328d531aaa0d4c4994d559cce35c41298d6e86a7024c0c4808900be018c0328d53000e062c2a185512aaa256c1a994d907fe141a6a9c54b0aa2148c1c783951ab20c8e3848337064656bc71e879f1d260c242898b7e8f3f12a469143239a064b946ad40938f3e49cc049805f00c601940308d551aae340c6ad82172b1d024e939879f034201fc01b80932672096c6a98d6102c2057c19195849aa7284c9438d531aae088c6b2527384a636ac939879f00be018c03280611a0635546ad82112b1f35946ac92e5895235a2939c79f2b1e56acadd9273063e4b92939c54b0aa2359410892731aa956ee0d0854b0aa2057c6b282111aaa4d2c9b1852aab5706840b08d65042235549d38d69249e356cadd8201050256aaaddd3a71ad2356cadd82672b5556ee6ad8d69034607fc06295ab8952340aac7c1a10e12)) (q (ReplayFast.packedGroup 6 0x16b425186831c465634015956c894736cc9688e3283c7078c0138cf10946078a04cc0290056033404c8ce48d8301a497545ad81ea1c9a0f1c1e300e64bb2144c01725c1078e738805500e6078c03f80150bce184400b86390ba60e542a882890d521afc0f692d8851300542f38611002e4d320f1c0931bea078c3cf8e7483c7014c58680810f2e19d403f80691cea20fc6e74199884248ec95f40cd88e24d9a039cdf5000e01541cc838f00e6185c06695a9000e4bac03f40cd80aa01cc30b800f1ce2179c31c80cd25a901ce1448073001a003c73880550bce06640038dc91bb2078cab7428980e6001c03f804300aa024c73881ef00a232d414481e32ae216b43cb8675107e07dc3078e468b5b009404080db1a450a26006800f0bce066631c86110ba6033632b8639001a003c1c385430cda381c3604073800e01fc02a8e7100e603340218e2900864fd402880410126395c07a92d11b5501ce02a800724ca01cc07a8e5680e70154003807f008201cc6e7804301260a240cc8e291b56383c2f287c2894f17949f9444d889a281408d8a14889b048408e89fc833315440038615001e39c42a581988513001c03f803f1a8906669a0959b089a149492740cd8c2a11ac9be4073800e4dbc02ace7100aa01cc22793870b5901ce73680551ce201cc0cc80cd005600a404c87590f9d033603980550512129c37980cd081e56940218e288de701540398289081e1bccad280432ad237a2379c05500e6066414484a7012639c437987591cc21a046f846f39bd2371437980511bd2345c06d872501011d662f894128e4b37a4ab887248513015414484a7800e4bb2144c28900e6129c066ce7107320e3c0668d48894f0a240498df50de655c4253804d0e4a036c04047258f2e19d495b8c348de702ec253c681094d0a2603982890de601c491b8d0f01b235d2379c6f300e2036c39246f380e255f4379472781b6347a379cd2301b637d2144c05500e6103cad28041007e01c404982891a7634d43408d4b2afa340402692d08513024c039840f2b4a015402086f30f32499c04982888e4b48dc25386811a1d1bce0388081010a01340bc933b2afa129c3408d74894f15542a585430aa248dc93741998d16066402a8043096201d46ba84831265066697680548133096c6d2407380aa01cc04c8199094700a4738825b1b5506660cf81a3033202e2144c8471b550666020803f0086001c05380930aaa152c2a185510512491c93388471b5236940cc80f11add0a2614481a10f32203c040808301b603c40b58d7d0c0210ec287923702c234040b78d028513068c0298051009a37241448d1a8333176c20280930332014c30080810f2e4b1421d88130e4a1c9c64b81d10ef902660498e711bda014c251809901021e6493380931ce2096c4238d9c8947014c0cf81a30946009405c44a3833e068c05c86011932029c049819900860104ac58de91b3a211c3e087c7258a49a421d8421090a160c25c941080e7015403986f31bda37fc02992ed004a180464c80a70126066402180411bd2367424e88470f821f1c96292690876129c25194108de715542a585430aa2036c340926f25da001c91b407380aa01cc3d086f3012639c402980810f32499c34088470eb1204e2c185db0d161084242940c8f9f096c85b47a19ce200a4340875984b636ca039c0730f9e01a491b407387320e3c14780731bda37fc25480cb1a1d0266014825b1b3901ce03980550d0201440498e7104b636cc014942b010101ce50d8dbc80ab01fc02a806900e6026461a8dbc8133024c03f805500d201cc04c87591026214c01387a119bd214e03f804b161a024c04087970cea4adc3318e74902701fc0258b0d1bf233d46e98e85004e2f12039c09900e61d6696c885d0eb23902039c0551ce218e403f806700d202640258b0d0126204c0398ce71b92356c01380810f2e19d495b933304d24ae4726407381262c3403f804b0132015403480671ce218e4409885300e618649748cfe90a7024c01380810f2e19d49628d611ce218e4429885b256e09a495c8e7c90b7196473895951bba4ba46f048139c8233d46e98d65004e183c40980811d161e5cadc92b880e733d466a8cdb19fa116c409405581324b6403980551c811b062a5838f072a1544354873d0ec1015668d8ded0126339c738875925961e5c33a80551b9217cc03f8015000e005c1ca85510de618e430e92d50cda07b432b86c11ca11d66227846124d6387a039d2d900fe012c586809300e6116c42d8cf1004e02043cb92c50eb2343c65486811a5932a60368d030cb232a23acc07f00da39c42f98015000e005c1ca8551095232a46b486390c3a4b5433681ed0cae35b4360c6c10eb21aa2654c04b03de39c42f98015002e0e1c2a188532b2a39d473e86391951216e42d802719e1216e691845b00fe012c586809301021e5c33a8df5012601546e7407380fe012c58680931bf233d4693802710ba02043cb867500e635940368dd30c1e216a039cd2719ea01fc58692d9013201d40a680731ce221742548e850c3a012c2f98015002e39c431c802701260e1c2a180810f2e4b144298e8b1953381c32b485d88b639b23e7d5891bd91e1e58680931445026604c92d88c13182441f81f704e2343a04cc38f00fe01ac1cc8071051a01bc0258b0d0126) (q (ReplayFast.packedGroup 6 0x80403685269d0b030413c4bc5856e3904900872d1789388e1d291c68df3044437c4acf80720bca55ecabd069a0d0c5f24abd959e0d0455e4ad980f201f456c4e05874e1cda6e6c6fb0ec9355e0658d771ef10e5674282ad072a471c1d28afc99db16146814c958ce64222648c1f104652f1615b920107ae1cbc0ff4b398d9a04e417c4845855a471a393ce330e4e0be21cad1d307761b1c1b38395026215e4aa481bb04b61d2a1cacbc523a60e543638c9106ce388c6ab8c95167202bc4228c5d24024bb466c484599220e943ac87b70fee0f1490143958d8e0eec3b387470a7654e426b83db0ec21ba4334866b0ab214f43d08cb1108a0d9c711865523de0e5491d89e313d6275c0cd83a50986137c0578759090a160c67693bc9b3b19ac9474c938cd619a46e64bc586ce355c6ce82b7176e1b1c1dd8bc519fa0bdc088923f1672308464983a505420f1c2b38e05035548fe3b386eb26421d1a6cecd9d1d0b04c4a9791d29b3b36747428c2105422ce41d2911919213a168e986c707761d9c3a3853b0a7a1e841b38e230caa194c8f78e852477243448583110eba1c5415d86110ba547be12d80b905ea006c00e838b06221d828e9cd57176d32362668c8ca23338143ac4f8789ae130c8294e8b814e099264ac72b0e523252742c0cb1aee2e940578f229cfb14f42914e798b0e51da73ac1f11701399e36a87169cc334d44514e5b82b210fc2934e47882e125a6f0c1dd1bc1355e1568e471aad394626190429c9b48a43c34d578586355a723c3a7238d08fe397823f073d39061db81eb0d960bd271ec05f012138de70291fc9c6707ac36582f89c5b065ca7181909c53068415c91fe9c1f15b41d68e0f0355388e0f4813505f1387e7c395112191384e0f890309c1f48a48f64e0d819635dc7b54e09816e008a703c1290276008a6e2c0af1b89381690683e89c070ee49804dff803a031a6bec3c716bd355e6ab82b1055a35f26fcc5b726b137d617b82f52b220e7a6f8c2ad208137b603682049bd342248428679210d355e5dc8d5716e10e161c9838505e90aee15d86a88d6f1adc66d4d7f8d561b3439b91ed0aca2cda1cac3b707b61cac6e68311072a075c17a4d5789ae35fc6ab4de58dd24dfa6abc72b055a0e9c9008dab1aae0fa26f0c2b900453776a5087fa9ba726841a089709b9f17bc2f387189aff130c6bf4dcd876e47fc90b82bb0ba537260f88f809b8b207469d4dc184b60bea37cc6ab05f51bd637c86f48f271e4c3fe4dbd851e36841494db9a0de42dc10890329b5f010c2414243a42e090c1cf4dab878a2e026cec3c71b393696034934a9b4301a41034d9d878a304a6ccc0e91e61032614485d3003a03226c4c2bb073d322659b8759191136161cf9217047e174a6bec0cb1ed235de0608b5e9aeb010c2184d71854e0a845e34d6f89ae41d26b6c483271e11e26b4c0630401359632c87649ac3135c26191189ab7135c261907485ab0b541cf4d59827e06ea6abc7f723a235226a5c3a71a35352668d8ba49a8b19ac2e94d43854249e237ac6f50ba534ee25c91f89a6b1ffc1f34d2da3da044435585089a4f1ffc1f44d23847e1912666c3b91999347e32884cd23a6346e32895089a2f04e42844d13869a0faa0ffc5d31a1e07fc197426184c2099411d82b09a1f1b9437785d29a170ee41f64d098e464a52683c5e527d532663668c989a070f3ca3b4d01876a5492367c4b50d9d33fe0e0956299fb0ee4a514cf9877e529a67ac3a928e906762f59400820b0674082478383aa1e0a11cc1d504712c361e68b0c8f430eec3d04787875a1e1a678c5911ae133ae01a940499cf0174a1d4ce58aca539266fc3b52a1d336e01993b099ab061ca834cd180c250f2666c57728c9330e2b894c48de70ecc0db42dd85ba1bca304c5f50c1132de20795a4996b0ed4a854cb18af2552a656c475275d32a62c084bf299d04f609e81ba99330adc09f95a6992f0eb42b687b723a206aca4e91ec986b159408d83ad03552f161dd81390da20bda586c58528b5286e2c583d90ec11d662b5875892fb1b34283485d877a530a42dc6eb0661214e2be888c902b33cc678855690270d041f5480f8b2e4a4c3a948078792198415192328f9f12142b185388f8714ec2a287a58d9a531a3d0c6c70e891e7e1478293013a52523ccc3b728de0bd23c3c56d03591d6605781ac8e4f1afc2e943118dce4ad2187c31106ea0c3a392c0290bba1e72379c1090d41182602393be8b5b0184083818502c9128e30d866c871f201c66c80d11a0d078e003926081330c040fc404d809a026465e4199a5da01fa04cc09901264a1c51140738bca01ca066c16903210266003803700fd01ce01a819880ab00d42f292be809b39c4039804d0132015465a80cd2b010266026844f1ce2396c02a404d9bea01cc738805501260e640d0838f0346013404c81e3081e56942359327051a3524ab8897d0046012c9769571161a02043cb86750f4a128c3048cdb285a342a251c5550a96150c2a88cf9285a49ba026c04d03c7078c71e404d8b5a48dc20780732b4a128c028804d1a15128e1c7840f00e656941cc828d1bea068c0d085ad0046075c40a878700aa39c49a88615012619c425145ad8f0e01547389351081e01ccad28df501260e641c7804b00d60a342d6825b094516b630a93468947) (ReplayFast.packedGroup 6 0x304c1e68c20a9c30f64375876f0ec1531e1d694c684e707bc139430d879a1b641868b0c8f13045408f878886ef17cc1bb54cf83fa0a326e2cdc51121532611d921504be01049cac5ed03d909ee13d939486ef00ec0f642798cc2456213ac27906ee09d2942c6f102b64d849428526a98f1edc8e891fd059647b2a62c1212a4d530e16691eca97b1b2438e54b78752159c09081aaa94f15b409094c8a9470f141f35227875a15b43db91d1244d528601c8140a93b32549148d1aa44f1e1c9138738a7bb01249ee4c29a93a30a41a38c48a93b0cf41a08c32a92b0f4c15783f8a907002c009808ca8ef1b242e952818ada0eb49408786a8eb098c12f804127e151ce2368522978f0a941558bc6a677006c00680b8a0af4cec82b546f808200fc17954658776328c1fd545b89ae130c79b46b981ba3b0a35ac3bb06ca548a2d7c6b90b5e1ad2a1ec3c916d135163348d44a8772abc03c8b4a8d83001c0a1429385261b04147542d83460e7aa08c3bb0da215d43a5540d806e4e82a03c3cd154d50161e283e2a80301b41484e619cc21d529fec1db03b20a3a347c86f0d1d1d5e36c8756a59f1cbc9674aa78cbe130c55353fba7f601b41464d898e5a36229fdc293051a4fd630e8206883f0eec363841ea7e73b2c76082111d7d4fae004808c9947328c65849d78d8e1d9c65849d393a6275c01153bf8b0a1b6458684df029e537a9dec3d929fd4ec617985f705ed4ebe088952ea73300e40a1538f8ad602bc1ca5359a6b21ce29c3c3c907d14dfe033815ea6fb226c5b4536fa3f647b29acc52d0ea931761e583cf18b94d4644491cf19d94d1e11390cea5031efc9404ed19dc63b441138ee8a673153c2a08504a3df4b647629031043a415a769ccf920a1328e174952e95bf48341f34395899a0a941e786612905077e65181df072a0ce4769829926722b7c12b83670d8e47bc1f587f70f6e2bf41d28759174947be5f68ad7165231ac03c84cd0ad602bc0808e9b23de3cdc3d4809508e614243db811105754ce61db952f05d22af256fced305320e5419c8ca303be0edc1b386c725421d2c2ac8adf23df2fb456b8b2918e631ac03c811b099a02bc15d91bfa37e040284fc567268d3b4e65190451beb0ab41558bec991321c401b91ee9833306484f94b71ded3066769821d0452422a4bfc58728e50e560ef8ca318324d441ca897f1f0d2b7e950874b0ab20fac3fb87b715fa0e9464481ab0eb2046c56f4abd8af248d412b874a92ff37d455e897f17d937d6363823b0e520edc15b83d705ea37d412992a092ff2b5c4bf8bed0e520edc90085432672024a9a8cc1919460ac29a6c567074a4d1e08d81aaa67708448184d7184a20bca60cc1df0e520edc60c8d712402150c02693398c8e1b1c3a5533380be018c1464df189ae410a6b8c3951ae22af46f84d7199462e3a5bcc15716f130666518c1920820e545c78aaf069a2d2a1cacca3072a2e3a60ccd7117da0a7460c4ca386ca328a769ced304223b8295fc5c50b9619b2799c0d11e65474e30e866ea0b3530482c4ca383be1dd465181df076e0fec1c5904f876e1b1c3d0825305e9328ea7081de857702bc0d441df83be0aec1e992be992b0eb43ac4c7d845608bc10a90dc8577474c0ef82bb07aa2e3a4bfc34518910aee8e982bb192a31f235fc3ad23f90aee1b281df07a2413c4bf8d69194508e627286e30d7e0aea002c2390009413e0ef83d116962e044bf82ab012e410481783030436413c382904692ff077c1e883f316964ccc10195111ad2185c4bf533383be0f445c081df16960fcc993d03f03e22d7a98ec1f1207d077e95f8365243a077a1a9c2b70659077e8e9835303bd4b9620b9162a503225439d4fa5876e04ec05b81b29d670234438803903653aa68e78b0c9c3f40bc7b48271209538366f38cb3045a33126f3ccaf1bce08c46fd4ca383de080ca88861716be0a945a58d771d52387c1188f8a959f01840af447d9bce36fc10c8cae83bf474c0ef83b707ee2e3a0efc1df23a60d4e1b28b8e83bf0ac41a98e0d16960edc1fd82b7076e39040ef83310c421b94382820500c60a2411f847d1945077e15b81d9076e01b49409289040a032c0ef8acf263a07a4122825326720e7c6c68d8b0cf236420efc5c5056e0edc0a981df263a07a4128824500464ce475941df876e061417981e904a209140ef80231d670e7c2a980a492ff35dc4bf4e0d86a654445a582030c2e35a47068d771d4a08c47b9497f9d663e941188f9286a70ac49728b4b076e0fec15b832f0de20cb41db87050dfe25fc17b8cd106a54c0699693e6a5d30d1455752e5969640d473ace7516bd4b86970822504324082970cec1041a3afa96cd2d90436086476552d9a06e08c476049f7a0f241ec33c907692ff0edc15b823f065e4ad472086ef0dfe19bc17a81d7048a343c1cf89f712fe19846c84eefa1c63bbc1129098a5a7089c8104acf876e4f5c0f48acea5a30edc0f4813b05e54afe8e98b8ea56f453480e81771e294ad615b86eb065d325660c86610ef6325294ac06102c90c3e3f4830ea50f00dc12e526f87aa0fea92ed4c12a561d7a927c063278948ee149828d0c3a480e03182069c1302d4704511da23e446c33c911ca3df004405c462b889e18aa8e9c3df23a5324e1ed8c929d0b199c7424d598aee3562104d52b0412))))) (q (q (q (ReplayFast.packedGroup 6 0x304e02f93eb018d2b667988ec301a23da254cc0ad031a0f54a84468f8012001c06343e3a9064a5213cc03b011902b614c81df031a09e4158826907b6304c19c8f330ec21d7c29d865915320f8c1278253249202b21f1c279056206341ed8f330ebe0a0c3b0853b18262b641f183bf0e8d0f8e0c682790562304c79983db0ebe0a0c0ef8a9905322b6438986270cb20ce411d8f411ed6191c5c7958b1b560f8c34787fa9ed7077c1328b8f014e562c6d583e30fee1edc5db878715f93d0613c8c1315320a6419c83a11e822e3a56ccf6b16952a6613c82b1031a0f6c799875f0cd619a414187610a9614ec2a28c13052a08ec0ef872b06c2355c56c824f073e0afc7c387130bda2a627c3d4170bee568a56cc18d04f20ac41ed829518263ccc3af828306c2355c33586690ec214ec2a28f8715b20afc94b4d5783ba007c00a8161066d2b665a58ad903be355c3178a989f0f2d2c0c682790562304c1ed8f330ebe0a0c7b5c70f1aad2b6604a8ad909b2130c7634a998ba610344c8850315313cce13c818d16960ac4609823b03be1bac37087030e123dac1df87451f0e135c26182531e6636e27b5cc13031a1b84375827905620ce41ed823b04d20a640ef8f6b049e3e1c79982970cb202b65c7958b1b560f8c3fa87f70f6e4744a7f8bb70e422bf4a4580ac9f0f0f6c39582872a72152c1cf878105813dae609818d0dd609e419c829903be2e3cac58f419b560f8c3fb87b723a253fc5db8afd298640b2799c1df04f2304c0c686eb0dc20ac41ed872b05064e049a595390026152c160825509ae130ca2d8ec701a23dba6abc4d7098636e2609c18d169609e415883db03be355c3af8283050e19a43358c13070706343b0853b0a8a0a540ef832f066607741c182bf1e663d049248f8709ae130c1298f7b041a40ca799cf4904a23ccc96c85ed0ba6003c0f64f339ed63ccc7624f49a5c241527a0c06119a21c6c38b93d30bd24fda6abc18d169609e40ef86eb182730a482e4279855e355a11ac6550d861d120c6cbb904f2063411a8cf9055a35823eec587018256923e8c3dd073d1d5e1e686d90eae4bf418541b1875206c2162cd3b260e548a0c6c18d171d08d60c68d7f058906c62b39454831b09e416283b523fa50fca2e8c1325f251745af82a50cc20ed4a1f8b8106d2340404b838b209e2d2c5b881f1067a0ad40c681b104ae3d0407280d304ea1f743e887e9046a0c2c31386d50e353d067a094c11e9106c68aa94c121bd06361b48d010716025c827838d076a517ca2e943f0e52191ca8c87450a7a14ec29f81b121c608046b4806d031906c6a118265036200fcab552e983362bf28fec279076a0b148fe945d25d232c4a798cf9246a328c12d83fd16be0f44152945f0e1e56445a5801304023acc60c52e98b560b128fec09719f216aa8efc5750a0509e65db8279074e0ab43c18ba484f309e45c750658bde1b4a6bfcb8f03862bf25e3c8571619222e1d3833b19ca47ec4454279976e09e4162945d178e304c5af8ba50cc20a9426685690ca20e54a45869301a60dbc8ed4c0d86d216aa5e3c35716be2f1c3308ba529160eac5b847838cbe522a13cc2c5176e0ec41fd83d107860e2c04b829928ba1e0c13c8d7f20ca30346b8c1311ae25432832cb71174a54342b48651014e0e526bfcb4b16be2e040f88d7f16e1399e8ef82749aff198457e83ad0ada41946bf82f7022247f47338750a3fb226c44f87b70fbe06bc0698274a0cb19844448891239e1f64437875104ea1b5407086950c4e1c6a6c9c6cd292d09e6a2e83b107f60f445a58b5f17020cf40f882788f072d7c5a58b8103e24ba413cc2792982438a162cbb929fe4c9c6fa9569171d02b6a5b8d930ada530c39c87370f0e47f4816864d0c920b1405480ad06fe1e0c405842527ba419209ec577077a02dc09e4a99828a2a647de543b815e46fc3ac532787624c9ca1f836920ba2e0419e8b4aa64f51741d88b4b28763b3ca3d8d69264e2e02ae0c2111e112cde1e6875695cb0ec4a3d4a99966e2b9454c4b3782322cda709c33d1c2556fe0539234ab7b1bc40b0552587a25492a93c3b507a2549aaddc3b528bd56e612b81ba85a70e8c16955b7855a55a2ad7c7f52b5b473ca1e55ab874e1ce2ad4c6e309ca1482351c61f0d45569e08e9206ab4b199ca91473b87561ceaacdc33f05a556560048019028d5646a979561028d563e8e88d1aab1b48ac93b469f8d3e1b4a728c4d71ca1562e1d183a516352ef61df8bbcab130efc1cf54c3a98647f2ac2c2ad07d556062f98656a09341248258679208d55fe00d801501891d963758764aafb1dbca3d46fb8df64cd2a4ec3ad293955e601f8140aaeb1a9c27382c0aae70f5c9174e6187923982ab8c46d011d1b2628285070d9210b2ab7c5c70b9a19b2ab6c019001602e2ab5c019017148c63588565023a48c23abc5850ead44661d29118aad30e8c8e34b37823a2cdaab1c3ab1a355556a5b922919c934d61d68d34aa970d2456f8cf49a6b226c45194c71a69549e3ba952586be0fe2a2fc57528bd548e24284b9095d544601b80b8aa1f16dc337430d829e0c32a85c2bd066154261d883fc90031b644005507898612aa3d6c7ad07d553fe0ef8b70a9cb1b1438b54e38ad634ea6e6c6472a3131761ec8dcc984318542e94ae5823204845724c1398ba) (ReplayFast.packedGroup 6 0x194401a92c8963b562c17c81112a922c741e295a312660e9c71b55a396160d048a64c858f6e313e42591bc989b313437886eb1909313662786e918a92c7658e86f123521944626558b85321e6258ed58b0dd62c74ad189330d7d568e1d387bf112a346c626558b8b761bf4720c2b71c81470e1e4858523863bf2ab2d17f26da4d8c80e830121e155662b78502aa830ecc828551987f651ec1ea86fcaa131624a4f54778a8a168a3cdd4770bda18bc38487050f360254a74d14d29d242fa3cdd4770e0a17b4384914d217e0834878879b29d3089478a479b8c5e1c2492d879b27411b0600986c0a8ef1c142f394e928ed53fe22a817722fe4db480e54e9968a19448d454b9875e424c1fd545b8ade516aa3bc7010bce1c14a3b5497aab206a2a3bc7451699516e28185450b4d1d161da8744a40f156c2be920728ab4dec2ca54178eee1d1a9fec57303754fde2b791d6a6e3559432b872f26e10c3615a830ca7d71dd4a8c50cf8d8e433a9e9c4bf0cbe46f4349886f109d4ede2b08a0ea7471dd4add539387b61d7a9c3c61508894e0667286b129d14c9e3ff83ea957b0efc55e52b586b64ad215dc56b05754c862bb95408e4b08a43924235877e08d273cc3cf1cf132661dc8c9899ff0ea467f438787320134323838704c51f2e02e87ca8f3f4ff43cf47d5874e1f525f1c14d17c5033e2af80ce981f0f346075295874a4a5297ec6f10a4142a62c090a90b2d30561e483c7078a3052971cf0308ba3c2a970c15b10214b665bb8b0d17252ce61b38b38a52f07649c9529595be06b2087c125021d49be2c0857d176947f62fa84309e47160451c4ea580da4c221c9cc970f0e0e4c8e64ad98c46174a35ccad90d723a940738f2285bf496c29040e385be038c75280f51edd47d6114820f21d53d0e7a08f031e863c2a88bc5b70895433e1dd874aa15352e4424509387160e0417a508d8b364a941f54f8383ae3e0a82bc5790e95413e60c82d51bf632bc10e8dbe9bcf0f246844c7d98fa379a811c3af25c53f7e7ef81a71ea535661dc8d588573138c15c4ec39d86411c10e902e9c1b11848b14c7d9c1a08ac1178e1486a731f41a94f419e82459c22a91749f07076c12f4f699e823c0c7a1c4531e093d0622d846122b93cde2ae855b18cd279e2af855b13cd3bf61d393869de7191c026410f89ce043a6cccd99144529ee2ae855b14f53ba67798219219517a62f485ed05e931d62af855b18e93b8ea0e82f49d8f325c51b4b318ac215742ad8b309d3f16442d589ff1d3b07045074d99838a2baa407c581101d03be51181cb153903b60778e9f1e8603b407b8e9c81df03bc6cc4c7d98fa3b1c10b822d1dc53b1e63e8ee904263bf2703c70d05f537861dc8de105ee0bd40eb8e0685730ae49db410f8572043a071c2df01b6038c7634b358abe15842ae8b349e67157c2ae8a7e9def415c8124d85876e361274dd173230e116c7834d758be235d235cc0db01aa3a6a03fd5b500fd035e35c80d71e6e034476340d781ae037474d4ef180ca3b8601d80908d733dbc79180e91d490b7e7b486b920850b5616f82d49db31cac15b93a29dab15f42cb4ed19db23b8476a821104523b42770ced90462086c7684ed59daa08748464ed99db23b8410682251da13b8686e820f1df93b66854909304323b6273ace751dc208441148ee69dc33b5c10e90909ceb42e4785820f21d903be0778f3701ce3b1a077c0ef01ea3a6a6ccd0431b323b0a1a9c3532192433c1188ee086a70d4c77b821b1de10d4e10e8219220101a6033806906a53946aa98a2b038e283a704c20d204537d62af855d174d37362af855d18d935c6137826b207535866b0829d05420a9c59d4d61944a28ac14d8a22853b2d5414e8b4086170f2c1854c8b8abe15742ad8c8a9ab7164497a89ff039a28aa6a4c34d068628f228ac57d0a291c9e009800702911af635e94768cd70f245dc43838a863734049427d9a0606369108d1a815b09f41c181df25ea0d9c13e8df51ac20e0c13e81df25ea02b41dc91f50a7604c4a86894d031a0ac46b882512a720774334866b0e4d0e0e0c6838307b609f46fa82b11e8130a62f785c98b92195a1c1c27d1bea358413e8b4b070630a40568b7119f209f46fa8b8f074636ac5db920b1a910e0e728827d0706253497a818d0e5602b40cf83bd242e1bac9908d5b07da048c7044e51815a0e0c1de827d25ea25340c6872b033e485c158823b073e0af4704c3bd0dd60d849908d771c1206e21c1c27d1bea394413e8b4b070630a405683bd033e063439582b104760e7c73a827d1bea2e3c5b883a307d61fdc8e88d49176d39d665882dd1e650e0e13e8df5070639426adc27d1bea3d021c1c27d07060d846ad438384fa0ac40c692830cd619a4141933d0dd60e0c5a54d7782ae07f4199427d815a06341d983d52a0606341ea80ad07660ff4827818d07aa02b41d9819f04fa0abc6bb925d0986135c7c18e75169509f639580cb267a09f43c091170ebd413e1af904e9ab74bd46ad5155826606ea828c5770371413e0c680ad1f0f0ecc93740c9aafe03227b5c06702c13d060658d771f1d3cce1de85792b7253ca798cc2917ca2f5c19d8bec953302dc09781b2815b02b454c8d7e9d3f3d0c74f80eb1de5303648581c313712a66056818d07aa0ec460683fa815b2a646fa80ad20a1)) (q (ReplayFast.packedGroup 6 0x94426c84531d0634a467b84911dbe362a26ccbf71c5d09be770805f1a6a113c13784d924d62efc2f6888517c6114469084a91cc52f8e68c84a91c692efe5fd8f9289b309bc69a84d90bda17e45fd8e4289b334d426c82531c8a09bc71c844f24d62fec72188850cf6392226ccd351dc209bc1c8839b00be018c146872b0ce6136471c8d1d0942392226cc39107360a34395867309b234843a8c49d1a5d136639586730952127c731426f889e09bc04a426b87220e6c1468dc71a3237ac1358217167509be1c88ee100be018403180171a6a1cbc1cd872d072e075c1378d1d1b9635743a88e430bda13642e9828d1bde184c13583371c9e0c245a947519dc2018469a8d5d00c6372c1c88397177e0ce410d8301065a2cfa137cee102d60b0c030806304de2efc6e88d630602086c3a84bbf9a6a113c2a0854f17ee3844a0a83ff2b3109be1378e6f09b33b84031805f089e0e6c1c483910bda221414b84d92a360ac2137cee10722017c2a4806100c634d41cd854f051a3f9c5df86130c2214ac1b3826f1c0212a4688426f87220e5c19b826f1ad612a4682426f84de343468a8be31a6109be6b38dc31bbe376c289830504de30426b3c4a91c363a545f1c2130a262f8a5dfc39107360a346948dfb1baa09ac5df83631ac12efe6b38dd507220e5c5df8e149fcf3b8400b872f0e5a075c0f585d29f2738bc2288e5c9dc3113c77040b19c7e39bc22b80b092b730844ad4d359c823e4c7f38bdf0c3639dc2fc86790d0234d4810c2531ce53f9e6308e350cf21a0471882531bd53e4e7208461089e3bc46604eef8d0237da76fc0d3145d39067378c2183ae17b4610404f809e05dc6264e378cda3a3a6d0c68b1bdd2b66397872d081e2b622ebc72f0e52175c69a86810cae3a3a69ac72f0e52195c6fe4d098d1619fc7004ceb808a506266dc45319b5339e39787290d0e195c663495b97be186c7438dfb12b61a0c72e4c218e5e1cb42078c208f97009c22d94310f3a21940b583350f964b2c0338d2499270a1c3394c53882a314c33c8e7298cb1cac95f4c6389221082630c72f18bf1cac2514c539c7e38ac73b861b17bd3136230941a987739bc22d8cc09873330471f84551c5530de7288d7f146930963408e7697f72fec22b845d1c412fee71c84531c492fde71f84531c552f7e397872d03ae10342fc85d2816339cc0588e5897830ed4a0b4b9780c63b82590c5f527ed2c762648651019d2c2e2ed8453262d2b461d981b2959b0b64a1c4ab7a7e608a410e902094db070c3ac4277878e0a8c1f4836f04ed21d63308d088fd71cac649479b877615c45cb479980c200e49af460f8c1e45fa3a8c7eb2685109622780fd08491abe7778219041a3b7a307cf1508aa45ba303c6f102bd1756028821501011096309863086ab183c96e41f581fa184cac340fd80e607d407e870522fd03f63828709229a1c1438091af0e0a17b43cd80fd00e6184c38087090c5e17ac8b784250f8219d43e287ef06aa42fc01a8095056205ac13487ed19ce0bfc90190f08b5f09a46734355a35e453485f9123059200d404a816b0fda0d5417f82a32406339c87844258e0a17b42f580fd22de015485f40738bd61c148b787051e2a1c14384862f00e6453407e85ed0e0200ac22a90bf29fe46bc3f682ff2ac903f62f687090e0a53a438287010bce17ac07e916f080a16bc2f685d50c2642fc8d791a903a2087c106803505921944324912321e2079c9d392030f821f1c8d586f124d24e6c212917f0d5a181c3be465d886a3c122d7c7090e0a453207ec7050e1218bc2f680fd29d2453485f820d0b5e00e49d090f08b5f17ac380870522de46bc2778fe681fb1c1438087090bd617b42ea80fc83eb18bc9b541af806a079a07ed0bf22de46bc8a68035059216bc43a81e680e71e6c317870500e603f411a8c6281fb01cc317870501fa08d45fc40fd8e0a1c2431785e700e603f41a3914c81fb06bc3d0914d17f20d0472080fc835f08d461c40fd98a61e8461240738f3617ac2f385ed0c5e175438487010c261c1431380fd170e06bc0398bd11c6e0d046124073835e1c1438087090c5e17b42f385eb0f362e1c1d385d50daa01cc1a381f5226e456c8ab90af0792101435786510c9207444188ceb0fea200c8e7877d0cba1d42039cbdf067644dc8ab90af0ca201ca0fac1af0e0a184c38087090c5e17b42f385eb0f362e1c2ea82a9068e441489b915b22ae42bc20286af0ca219240e88ceb10061df453690e303ea1e642878c4c94db36849b1952b1f2644ec14184a922b11e66107860f1e024e6c89d44a58cba1df20d7c6eb0de21c1430987010e1218bc2f685e70bd61e6c31380fd170e1b5449981af18762f4461b82a9238506be31786eb0de21c1430987010e1217b42f385eb0f36189c07e8b870daa2e7c4998b99238606bc14c82a305522f041de94c8835f0f242c291c328fa0aa469a8b0a81fb175455b8e4118862fa417c8111070a0b0c39086d51c6e0d14568954916722c8462f819b0ada0eb43cc83b70532099405381af14da1ed43dd91cf0f5621bc07e86e9243e319207ecc6109be130c2c186950fae129449980fc956f0b0c2ea958b163a38dc9648ab7069a39045664ab78daa2adc5ef86f10dd60adc5fb8bfb05ea470c1dc81bf16154b261a08343156d38de89b9157215e) (q (ReplayFast.packedGroup 6 0xe6c1c4826300560a2423484a127a23472144cef105110d56015826717be4f74610861106aa11d4a0a8095027225f21f1c49f0ea10b96133802b17be49ac1728475184218441aaccb9093a332a172c4b10a9215042d2835500564f7412884b1283a35649358bdf009209ac1c4839705ca12046c9927d0dde1bb49eb83e309b235e46a88d8b10fa35ca1fcd27d27b90d56015941d27ba17e4206872f0aa60e742a4854103ae1a8c1aa426780ea12c40158bdf24d619ec1fc84810c36099a1fcc6111ced0d5693e82e5805617e402485410a9e5672146c8cb0a0d0a0603a839b073a0e4463e822f209d099e342867b1d0d054624e8e86805f1274700402b8056054461082671bde00bc344828084cf05440158c21005e1cbc39582531c8a19ec1334151805e00ac1468e4302a21a14722428d85ca39bc14681510e5e317c74742e59cde1a1401740418d0a3312017c02b1cb20b9401783551c86010466243558bda308465c8477110a0a24724402f85ca00ac1aa8e43005e1c44729402f80560fe4316802b1c1617b4017872f0e5a1cac0eb85d3083610746f7867d0cda392220ec02b1c4209444b5849119d1106e0eb872d0e5e17b42e9802b1c4208ac10c8def1b964d4c1288d1d19d2124406888c287f309ac9458e0b07220e5c30986171c9e1adc6e5435585ca390219ac0611b4d0b96172802b1c7d0b961468c611ced0a3633c802e851300ec32c826b07360e445cb8e3d1b96347414b827116ad00be015802f050305447224267ab423922017cc21005e39ba073c21501ce01449fc85d4805f1cbc39584a3204200ba020c46d1de100be61281511bf900ae140872f0e560a24ad0828902a200ac741802f0d1237ea017c72b19260cd2015c289008223c40158151005e10cc3428dd7043a331c13382e480830544144839b0712016c8e6804080b71cbc1cd83910e5619b4339861d05190106017802b086647c41aa804107f236fc117805b19550fe6020802f005610cc10e821700b632ba1aacce1042e337219ac49f1a510a2624e8e7684cf00ec02dc05f064500be017872f0e52016cac08e3080b700ac0178e2500b61a14717405b8bda00ac0178e250e5e1cb40eb867b1c6a184463285d2805f09ac397872d03ae0d5401785ed0502122c1448bf2805f0d5402d811100561504394854f005e17dc28583350d0a39a42778266866b3974744848b09de2ff2017c3550bbe016c019802b080e09ac397872d0e521cac0eb802f1cba122c600896b12ce300c21086490ba6200c33d85fb0cea3a1c3be92d50c32375474686d7268500be1aa868506aa177c015826b07f209446778335005d0fe61aa802b0d0e37ca1aac1511ce50cd692388611615016e2a0854f1a8e508c281805a851325ac2d5405b80b60a060158e5884cf30143288bfc805f00bc63141518e5e1ca4ac0405b9a8e1cbc39482810916016c2f686571ce5026624e8e8e80b71234245826b04ce02645fa841b083a016c1448cf7193e014c585886502a2509a144c25b1c2e3a0c663879d1b19016e13587991266016c12d8d8c80b7338c67b805b19ad0266015843308f1016e02d8099093a0a2466e91f119f50b9624f8d2a8513127c6694267a84600ac219826b0e52232c17285f304ce3a42140c02b12d609ac5f984330e5e1cb40eb84790bda16aa133c47917c507e63408cca805709ac1fc8bf917f60a247158e111cfe00ac118821b045a33046e88df70c424e9c1338e7709523492015ce111cfe326c2ec86010e3e4ed4430885f10ca491c33a92c5066a336c0158d47198207e46e880630c424f14397872b0cda39dc2548d2505023bba0fcc05d00b207e41aa8d6305fe143c2d6404fa4861652015c60100564d2402795930842137c2c184850ac620da5fdc3f91cfe39ec37f8e8097f30fe473f87071d012f8e5fc8bf50d622f424bad483028d25960e5859487f30fe443fc26b1266361a144c2891cdd1ade197821925810fe61fc8289086609ac3958e6f1c5639dc23f803b10fe0ffc73d86992456232c0f68d4705861ada43fc5db04d61cbc3958e1110fe4e0c6e8487f80ba21fa478c72f0e560a0c8e948cb808a50223cec231005605fc3ce43f9851239bc33c8e7304a63bba144c4d517c60a241fc85ed0e5e1cb40eb862d0ba6003c9ca8df70a9210cc2a786d50a42232c2898d6312ea23c41b289651c2125d610a822b1ba24d0470848cb92de0aac465496587120e441fb896487f30a2426a8be30bda1cbc39681d70c5a174c1c483911cfe1c1438483f91c2237dc4b2c22b11e322d415689648513094c26a8be30bda1cbc396872903ae18b42e98289001e4e541288bfb0cbe3044682893b003a1ca4328897500f223c41b38d0d19f6338c944821919b9343624880d11c6a4f3c68c4d0591a619444614c118e5e1cac71b4bfb8e521cac4ed89fb0ca239ca5f1ccc1177f11dc26a45ab8c5a174a135c5ab177e2f7c309861727ba0b0c227941504d625f4a058e7f19821fc66c38e111ba205fc3f84bbf84d634d461c497d8a82153c4be45ab8b5609ac69a8c3b1c8516ae69a826b1982116c71f44d98b563a7c51a426f9ab64bd451a426b9a6a00ec137939527ba09ac5fb8e4284d709bc9ee803b272a3b8402f806309b22efc1358e2e977f114c73744d99a6a09bc9ee803b272a07b42f98ee100be) (ReplayFast.packedGroup 6 0x346c0e1889112262074a9691c08bab254c395831924e60a2418985730ba9127645f88c311a634141d383191a3639c444491cf287a235c14485730939180666189590cbe172c206840f08f21714661866d0e52123c2eb9273062646aa2ebd0891b1e0c4a27ec651165d123e3bc85d70ae215cc24785d509f917b6369871c8bab005c00e80c712a6003c00e80b9063217542efc651127513f63bc85a90bae123c2b9857109fa025c14c84b1081e005c00e80c71186234c45685df075a461444384a91f51177e3238cb51a09175e3bc85a709fa16242e285cf0e360ec4a8c45d59eb6034c7d445ad8b5a27622d7c93b0b5b19444a945ab815e3d6a285c403126913f6201893506d2103c00b800f081a023423f44f786d202320fcc1f9221d134e2c48522891f172c2de848e89430d8c811449d91f2070c459448d8ae6169a244c5131e5d100e0078017089e024422785c50b7a103c20684030c623d0221bd37b09e510960a7894688231b142084403881e10342018f6909423c2a208c40d0826477a201c40f0cba134c208840f1e0a3c442f0849d09ee27ac4ef84eb091a15fc21b874d082227ac2ad88a5091212c4206840f1ed23c2c65d8cbf0806183c21292a30ede1d9c7898849109626dc4f786990db61f5c8e883a70c6a1ce2246c9f10b96171424644f78b8a103c7888f0509a6172c20984f71e2614842c6866d1e1e1a6430585e10806197c453865b0db513de206840f1ed21094785449d8b7a10342078f691e16172c20985030a7615d432b8f0d093a109429044d3881a3c0a250c70b0c1d12764e8865113dd0d562c68354882310342078c3908221224189860e891f15c432b448d8cda197c7874489881e10342448f031e0a11447834489881e1034244845908be4572244c40f081a458c22a91728823103c206941e863300ac39885cb0b7a104418c85730cae240c32884b720e10c66208873100560c64144906d0b96171433684890b961714336840f20d212842108f6c8913127483d4421802e37fa20ec5cb0b8a1082208c73100560c642e585c50822240c2b98289083a276c210c66d0cbe3642208c73100560c642e585bd0cae1944208441d8b961714144866d081e005c00e831320d6422425480c71ef110468438d8d06250c662e585bd001e103400e819f1af602e4481865719b2124473843138822104c2cf85a10aad0a3618c86be8503235c6a189c484d70a8c93c402b86260a3401589e32aaa106a015c26b005641b42d090808057003c0d2801d017209ac20e842112765554140856d03361c8420680af0922122445d957b1112224c1db87bd0d7e30d408884ed11561f5c1b3857b116a024c904839700560bca20ec28d083a273a210c411082620547a8859f1eb11076a4e88c6851b0a34189841c86ab103c2098b2c86270c4c140835510961edc8e88787092255ea1aac26b0ada46ea189c26b0ada0c4c2cc857b08410c4e140840d10960c4c1aa89ce8843103c20985990afa16044e88b2d13b510760108017001e007420e89d287ff02bca2843f987920f9a135c1a50e62172c2de800f003a195c05c83f904d60ffa20ed49d11a1106e46881df13210ffe20683ff091e418a1ffc40d1e690fe626188c287c7134446143558f6e474469686be84d71234245826a863348a4abd43138f6e474435f84ef23d90a3620684130ade0a3428282e58d560444707428d881a104caac42898e56162c9044281881a417a135ce4d2af5099e01b8dae83f34484289900282a30c64189412d823a046458740db825a054476480db1ee1054607880df1d5504b67c48ef501b2411204cc5ef085213f427b873d26e2167c269405b8c72543c32b40418ae22f02017c049004e32dcab34027804e396401593dd005e1b3402d402f805600bc2fc88cb0a82153c283941c805f00aca0e8e11005621fc232847108e60e249ee839705ee04b409c8e0317be00bc02082511cde330411886210e521cac04c81771cf638fc6e88cf31ac617643e5409995722b045488abf0dde1bb41d68ab5157606345864041805621fc2388e6f005621fc239847118fa2f7c01786210c3211942fd85f904d601042eb885f0cea02646e58e492aee37ba04ccdf710be014c33a8e77107e3742020c1f9195d00be015887f08e20fe2013c02f0056009c5ef86190c3e010404c82531a11026604c8e44804f009c02d802f0c4e0fe401540f5875a483cabd402780b6009c01585f90a82153c1ff828c81cf11a49ce40818b4a1dea02dd41d005500be013802b10fe11d47374027805e009c0158bdf00b6256c7218def0c221a0c724405b805e009c6d0802b17be186c684402f804e010401582531c8a30846298e82804f0104258802b17be10cc013926b04a602643088480804f1cbc015840d0e5a17e401392d517be185c6848150804f00ac5ef85f9004e32bc6738683198a18446654027808200bc34586831cee00ac5ef85fb04d61cac3088e831baa096c67b802701cd00be02d8053008200ac5ef93dd04d61cac6fe8dbf04b63384013802f1bf6342414080810f2e19d42d78672805f184401740e7a65e039a02dc04101ea03a46fe825b19c1010613383550082191c1cd838905ca098c14493d100b50a26323839b07120b94131828927a20f8a144c41b0512392220dc02b08d23bc2144c2e50c8e)))) (q (q (ReplayFast.packedGroup 6 0x198491986470ca2254c2bc93ea924b0aac03c80fe92070f44481491986ae49ea45fc5811a0500861e78874803b19b42e2801d07a60abc11d88bf1b7900760108017001e007494b491387a60abc917490d9ae2387a484c3b12a4a19b42e283d3047636f2483c7750f41240e1ab93fe8b5716ac8164901a0f6419c2548f709187426c461821f0446082c86e48c3918608349a348fb86c655223afc3d50ebd237e1d993cc91af0f3c33380c112fd234e0138dac91a3247c06088b2918f159426f811d2701230e8648211220122fe1ae921c8daf0ebc36b48bb83da097a45ac76b249522b61e383e891570ec4a34402b805623e2453c36d1a3522962c089588f97009c1cd8389055e097a336c5cb0b8a1f2c3364815902a24c243fc77528f5216e42d88f890fb0ecc1fb47cb81e210944a6417d82fa3ec21f1c4c907c516be424859a884b0a044328425126242043b38953074e15fc58e893a884b22cc268828111be0f543b78295128e15f421288f90ac21f2c2d78924884b0a0401080170ede0f5414a81611166237c00783b310fa24ac212808d123201e475e487d8ede172c2e286eb25060d7ca9292df0665219646f81cb11650a064328815050220dc498487387aa3402432c0cd21021d9c4a9483787aa20da140c74d0b223a4c3b783690502216e0e288b2907f15842ad8906805700ac4a948378ede53da40fc81d109d20560e788b290074a941f347cb838216549208cfe8f3b12dc242944a8f2f1b1c3ba8cb08f1b1b3468b4751814e1c7e25b91f88db70f040dd46d786ae4f2a2ebc3af0bad1ade68d86511122207424b46a387760bda32ec2b707b2216a32dc3a729ad18d61d5920b19c9183e28990188c031ca40cf85792411177e90681aa8baf0adc1ab82f68bab0f4419645af86ca54122d6c3cf215116ae767820f207d106e25f9454840b13442cc40cd819a03c410289bd0abe106c20684130056240499089b119ca224c41391bd1379081620d82c30e6203c42e285bd002e003c2e7840d08260da40f685ab12e200ac486932113c61b4c358905b2056087c106904d207a0abc10245ab86d216ac1ea876f249916ae2af841b075616ac2d68581005616bc2cc884b23a2346c48145af89a222b22d6c02b122516ae2de800f08360b0c0f683690e62173c206841326421b4c83e90550592409a20dc41b06ab12fc83680f109ad0a0647c8f8712b1033606683a701e20a044c88355131a15f458e898885030a0401588f88a17212c8e88ce485030a0420e855f06aa103420993210a1625bc4b6857d0f1a3392285c34705520faa20ec0f112990a0606680f1081a104c3fb91d1050210744c8932119ca278a20ec2810ffa209c3fb91d1019a0d54209855f1c0a1aac43d85970afa277c672898c85031ff44138355005603c448689090abe3b52066c355005603c4066890d1212157c2be850b019a00ac47d83a705020d04a5140cd86ce0d540108017026216ac20e86ab19fa0adc06645ab8586106e078841a883b0d541d3855f1c0a224c44a88270ffe0a04a5183411daa25ba140c367005610741408efd0b560aa447d45ab856e0f7c0cf83b902620bcc01392011ac10a061ef802b11f20adc2e285bd002e003c0cf83b902620bcc01393df24021084140898088430f6495a441d86aa0e9c07889a1133a15f458e899886ab108420792e106aa16ac20e89588b570e9c01580f1081a104c48693211ba6278ca5187f723a2339420d441d883a16ac19d834112c116ae2c0855f074e528c285c7fd104e123e25f8598883b16042af8355074e0f7c015873101e20d9c20e8e050d56123ca5187f5239e51f436a877b0e2d123e1a08918883b103c9708355111222543ff841d08420d044bc91cf081e104c2c0947d0daa148429d91f711f1108620792e112551076a5183e707922692201c1c10236525a1c7d2930b250c4e2a585a681e322cc201848f0a1611dc078872908060c4c2e585c5198619b42d591aa81cb039475180d91e51039607280d31d610c4e00b800f06264bb41c74403aa6203c20ccc017001e0662144c513200d03c6078932901e20a242e585bd0cae003c00e80b9091e135423b85af1166100c2d68421083916b606980d91d41107675780e51e4d100e00b801d1e723b3406880c71ee90e3e91b838f193a3282144c19f0ae60a2218cc2af24710b1678d80e501b20b12078c5cb0b8a19b42478627080616b42588319139227ec4ec84770b0e197c46985d50bbe03c420e85d68bbf332466583128bab422479080f181e2036434a9523103e21ca18cc959003a100c24785cb0b8a19b42d685bd0cae0c642ef80171266031c23b865f0c02167c2d785d51ce24822300d1b71e423eac06c8d048bbf003c00e85730b42177c32f91b70ca2271c23b8f211a0a02e40728f5c8bbf16842b986271396276c48984770ca20eb478f88d701e2347a2eac65f1ced16b64a985cb0b8a19b42de84210cae103c2d585df232e460c24f8fa68b57197c4ac449d8b121482247c403126a123c2e585bd081e003c206801d08f2180432b849d0b5a26ac4e086511ce217543958289062615cc05c85ab1201175673885cb0b8a19b44e2865f236e3a3c18945ad8b9616f432b849d09620ab42ea860f0c6a16b45974635874e0ab432f948b1275183e4fd89db074e0c642b48651090a) (ReplayFast.packedGroup 6 0x26c60ec8015003e07744d849b7833e1ca41e09216934b030448d420b934a082a068c0d11d9d26c619689abab7a0cba105c1d903ae4094818820b208126960ec81d71c1240ba4d0c4b72931267603c82ab0201266e25a8a2e9333004400380b8932304e49fb498d856e0d6417b4989a8b21b4a4c0c7210aca1eba29bc4950a6e13ca4bec10707d925e63b6894692e31dcc2d3496f8afa22ca00cc01900261e7a4b6c3a729a20fa24b5c3670321259e2c5877107aa1d822efc64725410f8e1d285df07c5258628395970a051e4e3c9810092bf0f240df83a30ada552a4adc5790c31256632393ea92a7162c2b8876102961d8a4a6c3c9101d251e2b991f2927700a4107805123ce4dda49ac58b0ce524c625b8886919b02b4466492b81160224011491f8e8e14ec2a18761242e0c4204ec5db00a20874a198c4c801f027401f800e922317041ad82b70b8616dc0ff4619877e2ef411a92490ca60b820a5c619249218e40a5490d8dd6286a478c6390c360b82459c55b0b2d217626f857d0a2d21462c48e1c81670ed405947f1a55e514a3f5c61d0506054410147a3808635d421885f50e95027e31d809f090d003e00791d88f3f003c6f04799801e361235ec00f0d791bd60078d448d5b003c3f54243801e090a336c00f1789192600786f48c63003c3cf4311801e0c42300c00f10b907fe00781fe8ba7003c68744a5801e4952207c00f2975103600792e68297003c0a542e1801e174a011c00f00450b2693085c1090d08862c686e90eb902c626f85652701026601e842a810317fc2fe8e9480e719b4444405d80ba02640398081004e0e241cb8dad1c22177411380b11c7e4c5c43092670062351c9cf82f5081e2f4202ec09900ba01cc0408e2b266e009c6d68e11044e177471f931710c2499c02a40b1a66e017204cc05d00e60264039805d266e189c71f8c3b016219e43438e7711e237da04cd33717ed017603980811d02017411086011ba238441648cc1004e0e6c1ce838908c239ec71585f501320b8413242c99982009c1cb83890d560bd4224845b1b5a38fc014840f28060b243e0936d0cea01646b1422180e60204013805d08923a047088cc11b5a3744110840d0c91112601384490c62368a224c027044e086c6cd434f8892148a02ec07301023a0402e88d3094a009c1cb83890f320bcc3188e111ba2351c01882c70f821f1433a87ef069e0c0c324c6ff1cfd0d3e6e88e1107220e5c9a18e3f26da0cbc1a8834f14a607246c344a591a618c47088dd11ac601643e692670062351c9cf80551c5501760138dad010201cc25286310c4e1504395854f1c22374420786030e324db471f805d1a0e38ac01e92bd030a141c6a394d9006239cc3e0867503ee19e413486731ced12960408073094a0194313938d0e31129604084a500e518c611382111b8512967088d87044e103c6e88e3f1ac605d4428407381023a04737870b121201ca207c8b31c2101ce7378e8100e61c14040870b081e0e5c013838905ea234c164c39707220cbc7088dd1059239fa207c02707120e6ca0687a304c901ce0398cc085930834ac140739cde3a0404080728443009c1cb838905ea384473d8225081d01ce0138dad0e1601cc11085eb0c62185c7088e7b1cfe0b243f842218e5e1ca425282210bce195a252c2251c2108862a7870b0a82140c013839707120bd47088e7b00520744394872b0592178ca018be317b6257c5ec8bd50f8230e43568c611ce639dc32484a4843f009c1108cb3043e329a110c027044208ac6d14909804e38446d688b3859239ea452c027114a368c6db82cb1a6d22966a682c9059a34fa446c6172405088e0138223042e366a040c4d50101104e014884681033a0420980811bed20fe01385dd0bb236da300ccc108c63962040c5490a821ca439583f50101163e3868506891f088c1058dd48827104c737868b1cb1104e3888e808823198c32f8c1e881f0b245e8440d87220e5c36a832f25810fe62458be086ab13048dd41a9823606a2034c00f07ae08ec15b92011c52068c1c3946f004601a4a6740738c2601cc318428185023fac762816f1f6d0a0695d8eb502da3ae2096c12d1f6a3eec1648fb6845f002c99540f19d8603c47658215206d03c611782171d81003e078894d06aa0a0400740cd854e0faa007c0f1129a229400788b3109222341aa88b30fea03c44a6840f091e156c066883f13ce18041fc92e10b1d03360078355019a1034209932108210fe600783f912da266c47cc2a91025123e459884901e22534452800f091d2346289906691670fe4ad68958902b0e8c418441188222442007c0f1129a003c40a4865a8c254ba20ec82f10350d5620e886506a9216e26882ad211916bead685ae8cdb473c73c45cf89a2166a2e5c2ad254d17167bf884a8b7b0e8c1a483e6884b162c3ae43f9801e24c21f1c3a507f1066632f91aa803b1dd4a47401781762432007c8b301e2253400e88650b9617142de85cf07c6003c06484d711a23dba007c2af03320ec433685cb0b8a16f400b800f055e08ec48989090eea195c3e593df04bd00ae15283cf2925007600e80f1129a216c21282af12121dd40154425923e0074078894d10b61094078894d09a223e44ac856100410076078894d084a19b400e891301e2253445283e312b224ec48f82a5079e)) (q (ReplayFast.packedGroup 6 0x75c17a82e505e51be64a788f50df20f7c096836712aa0f242b683a503b607740eb83b705ea0bcc35581110e6e196c44982990f7a51ac12e46f987be04b42e381d9002a007c2e881dd0df21bf41ad89bd0702058419646f991ea4e5c37c43e387920f8a403c1dd03ae044408d82fb0d9a27a237cc3df025a201c47a83a51286276c4aa83e70fea473c586892687c70e940ee81d70ada235437c83e2900f07641ad88070665238e2af835486eb274c1ba923091c30ad491848d5a6de0f9a3a3c3a515be4d3236dc5890b45123e2bc86da844707640eb82231bf6367c1088dbe844707640eb8223091e36c21fbc36507ed19de3aa867b0b3117560ed81dd07623e0c779839e833317542df85d10e8e066436988d50cee238c47588e111de1ac447785cd0b7e07640eb865711d2194487c90c7041e3c7246ac00d002a023233bc5d5025a19dc0cc800d003e051c0068015011a23520b3c1671df605ec75b416782ce05e47e848d591b6005400f88d511e70d7c0af48db91b605cc0bc8fb091b73adc0b68eba91ab005400f895f02be4aec14081751d75066633b812d0ef217543a3800d002a15bca2c94f10af602342e685bf0cae55bc46d819911a9236e4a78955126e197c2b48651058923660bf8173200d19de096877911b215cca2b890f0b1600542e392510b9a517433b957f1201236609683b10e8e17342df81db03ae4cec32b8264900f005400f8160825b04b44574607882e1ada165c5d511b504b6096876d0baa16fc0069311100e0b2c3a4892d11b24c8c4f1860708610b2e49685d5025a1db49888807059623642c485d50b9a003400a801f003602e49768573077a0fb40a3946d09c21c3437f852524b226c41c8944c91b3277c490480791c6239cadb88f289fb269c0e488e88597470400a801b018e175400692f10596023406b42cb8baa4bc400f800d028204b43b68747002a168440385092aba1c340b0931b11c623bc46c82cb11d104b63a385d5025a243c2c585a9096213f44ae8b2d0392236a4aec747025a243c2c584fd0baa16a4258895d0392238227ec12d0ae61d1c2ea9457121e162c4fd82990b5212c44ae8ac109fa26544ef8a9c92bb2cb44b1490f8ae61754006801f28a6051c482c3bd07d904b62ea874725e204b448288e311de239c47983ab1089241609685d525e2201c00a856f003e00340a094fd02c21fc43a3931b0e1e55bc2e685bf0cae37a2403c01f0baa00340a08747121e201c4d689051315201e4038fb8921f17544e788ea825b1754978812c91fb17342e388fc825b1754487890d0b16514c2df85d10e8e1b4c00f800d0282075c470895d06d604b2487c5d50e8e0764006801503ae02342d4890f121a0dac9788f48921f12c459689950392070c46c48fd8ec227643ae483193d624b22eac99313ce12c44c48915115e1d1c5cb8831121e23f447f83ab06d21752418c99313ce12c448a88af0e8e171c2df85d10ae6251c92b83bd28ae20c4369943f0dfa0da438b4b9787be23d44a3883093271db43bc89e709622454457874710632cb45cb899313f20e8c4184b97854e13f44aa83a710630f24ad78830965b260c4df89c3134e197c1d582ab110d2b064c9956913f1279e3a3894f0b521db497f8ac11112473c4f389db16d22552560cac1161f260cab189a695830e9c55acd1b126d26264c4876d12aa1d1c457891513121de455a8ac1074a0a9c8e34b0b8e222ade55b93f3206e083c8144ac1937e52744d34ab593121de445781c31259262648a88af0b5226540e187471312253a4cac5c70b7e07640eb902d207e084410790852b0e3b3a4c4c3ad13120da44964989925a17562d48915115e1d1c2e385bf03b200542e881d726622624a7885a728ae15144ca8ed10e3a1c6c9ed86d30dfa14140c285d4932b0a643138d1f126d26262d487470b8e16fc2e8853b132a26240cb8a1bab0e1c724fdc5cd0b7e0ef44f8c6571f0527be0ec81dd267d27ae0e188f493cf4bfc4964995801a007c2b7857302912616154891489fb265427e898493cb15bca7849ab8ade13846a991d692bf076400a801f03ba0f444d585d4859717342df800d0036194405780b90cae3d1c79682cb250117560ec81dd0ba924164f2890512be27a2303c589002a007ca4f860710a1278e2e3801524e9277e4a189db07460d241f387f5239e05ac0ec8955061a1614676892728fa246c36a83d71aad276e1e4895493b30f6c33849d399ca47ec2de49d18ade168a4e7c74711c623bcaaa88d8900f046c08e88fc8e8f1dcc2b881d9002a006c3a394f30c8e273ca7885a70b5215ec25880c72ade33e4148948f12aa246c403892c939f1d1caa7801f2b211d1e47a801f001a1d1c0a089210ae253c446d8955023255bc32f8fe293970aa48e3493da53e42c23a3c7730ae2515c2d3854b29e2273c490872903b60774ac488f5001a007c1c0945f0e8e24f40a4812113960d847e849cb92aa250c2e381d90ba2075c49389cb0dfa1b643878fc31fd2567c7e549cf867224844e789d313a21dcc2b883d128ae272a4e9c9d1076a546a4e8c92d068e24524e7c773121a52bc493833b1259272e2e3800d002a007c2e881690dfa0644a7281489393056c9b049c78ee6526a362c6c523ad27161d481bf2a9527062348520937b003400f81dd03ae0bd417986cd0285) (q (ReplayFast.packedGroup 6 0xb2e2af948919c903260648753129d050e1d8951a8193032416588af11ea527449b40c9819224b406482b1077a067c16584f701921d4c14c81430ef61cac1ed92168287003400a81990eda54dc046814312d225dc3288569079225b2165c0c9115e13f40e181c911ea0f8c9889537059513f627b80c9115e1d4c2e685bf09fa25ec2e88657134e27a43288569014e0e544e1876d07c517460648831115d13f606488af1062032445787530b9a16fc0cf865713d2029c4d384cd0ad2194414c8d3b09fa2064436869289fb269c2b4865103ba34ec32f881d1386224439583db270a2c3a27bc0c9115e1d4c27b84fd003e20c42619075132a258a27ec90f210113de3a988af019217342df865709fa02b427b81cf210113de4d3865109ed13f62df85cd0cae0664a9b85d10ca213f484045d1a622421a2e3c3db11d513de1f1908681930ec43a680c9242e0abc45b891b12aa245433783f509ed03262e885bf0b9a0abc2e380c90e9a22bc46a83f5134a34ca46ac91512360fec337876f12a91d361e983d507a224841f9895503b2249c48a88d5123513de0ec800d002a378c4c5820f09ee333a337c5cd0b8e07640eb874d0cde19844c992171c3237641068db29327264c70d820d1bb527a60ed81d7077a09924f3c55f12d9278e0bb8ec881a33de40688f3a85bf4d8c16f4857a98254ac3ae474387922da4154885686531dcc3a1432586520c941cf49c980e227224efc5f9119521de113887693b711a404849d981fa52f229cc569090a14e24e9c3c120ad0596005800702c91ce65a68b450ad219443ce873888fb163423e49cf8ea627ea37dc1c110a506a62b381a8861b0cfc186447d82b61bea10fc21f08f9272601393e08db715bc36d46c586c227222bac5750d890cd601c8334937b0ec4a4a40198016006248cc3d1123126e62b7946c8cbb0d6c32e49b7830e33aa0d7c5e5035d26c61d28a6c921b1db448649ad83b22b624d1c46d2715264e0138db49317009c6dd41ff87ae07fa4c4c3a9298525ce1d694c492bf0f3c742466d86b619b24aecbdf28490b5601382d492a7554c6bf491386ce364a414c76728bd1f861ea876f052914b62718504895f0f1c2968531095e1f84414836f1a4d200e401859691fb1da44a9438387061d4c2e685bf05320ec44f848b783b6077439583d5073d0e0e1c18913054623f445b49498e5256221c1c9850706244e45e82ab12c50e0e0ec891307061cacab7494387b60e7a490c5cd0b8e0f54979426d90321c7a00bc0171c3e3ddc1368f669217178c49d48d58cc207c487d4753915e031646a80c511d20f8c3a948cd86760ad4169475391d2252415688cd136e23a42608ed30ea637c2466c8f511aa233406288e9121e15841d2890b190a06b2485c0af126d2356062892c919b23a4062890f119a242c4dc88d51c461d9c4f9490f981a073caa840c591d203144db894907a60f541e1857912aa246c2c0866109a20a944ac9232900f243c4a440c5818a1ca41c1c3d3055e1752062c8e9129223a42e685c7121e0e0c1e183d50cde246c062895511ea12c440343838eea0e0a487c1c511e90e0e39483b5242e0e0c48a49018b0200aa47ec2ad054a25ea477c3a90eb123ae2c5876291ab003400d80b911a923a63cd819891ab076c0eb8299077e097243ac4d110e91d4e1f9875307ae0ac2403c56110e91d4e14c83f307c61d4c1ee8767125a246c4a783a724f21fdc8e88ab48ea70fcc14c83e307b624b448a8955124e56bc40943e3925a09c645781cf1291031600a801b018a076448d88af129213447b7903304e241ca172c36125090b8e3308e7903e2399a0a1c1d903ae04b655b87111e9100160f881f30009007e00f875311d1007e3a982e511ea0f7c47586d5025a0d6c17188ef11ca0f149cb83df025a0d6c19c83a5001a007c48788d502861aac48042e391d61b543a982e511ea253c0df83df025a0d6c19c800d003e243c0a189010d560b8c3868e0f07c623f440348eb8ea623d49cb88eb0ea60b9447a8921129d23f62c488fc92430f7c096835b06720e94006801f121e050c48086ab05c61c3446a8e971d320f0c90b490187be04b40ee81d705f60e0437c83df025a0d6c480490f87be04b42c480150ade138436691d724b21492475c2e511ea0e941ef812d06b61ba4475890112e6272c4fc49018ada0ce40ed81d71202268c4bb82a9078a25b494a83b70c8e3a2a480c339076e0f8a475c753272e23d23a9c8f5074a0f7c3a9812d06ce276c4aa894f11d64df23a9c2e50b121db437488fc8df31db414a42e5929e1be42c588f507be003400f81dd03ae04b43b682e50ec21d4c480870328a6050c1db82fa92031d4c474c3df025a0edc4de47538df21db42c588f5129e0b9400f8015277a05a4395875307be04b41b385c70b7e16a40ca819105de286a3a9d2170627150c18942e587be04b41c088e906ce1d4c17248e987020f7c096876d0b16003400f81dd03ae26f4474870305f6514c0a148e98eda162c47e4753838622ba37cc95511ea1be44a7833907be04b41d283c911d21d4c475889a91d323d437c88e9129d23ae2b681dd03ae474439b86ab076e0bd2474c33907be04b40ec81dd03ae250c2c288e9065e27bc849891b0d56519c68148e9924e0d0448a47bd876e0b923a9c6d50ea616144a142e583ba) (ReplayFast.packedGroup 6 0x256e1ff855f0ad227524a7c3ff129e27842b189d492ab245c4c7494f8ab615744e649379172245e2b289108f471014205893f0ab613cc416884b0f46164a473c775015923963b380ac8837106c46e48d5876655f220dc41b11ed207e20584090b2e207c424837306e21f5a2cdc4bf11a9106e4a3841b0b3624bc49f88e50692073442d88b091cb3334491485d9b064f2240fc40b0812200c1bc837b2791166e1d9859b07da15dc49f47bd903e164a2cdc111127e22c466681cb12461ef43d1859a8f7b072c42687b30f7a245a40fc81f092920ae26088c48f47134445846bd8abe165a062c0c526b519763bd80ac88370ffc20d894a8a530f042bc87a3091e011c30484310be2274a20dc41b080a1af4713841b0d7a13a428784070cba38ec2948cbb10ba360a32ec41b0d7a0de432e8585080e20ac49b846711ca39aa42ec55b080a102c203817302f2239c42e48e58ab61014205867f21521d540bc88e5113524de2038e3a905738ec2348cba8d7b156c2c28723080a102c20489370d7a20ac279816d279114a603291170a5119762ad841b0b0a1c8c202840b129e255449b86bd105619724aac4051c4e3954203895508ca38ea4aac94f0836156c2c2850f080a102c2038e3b26e605b4a208d5e929f106c2ad85850b2a21246c189368a630d6c298494d8ab610142058ad102224dca20dc3ff0836252c41dc1cb116119760b684f2883723dc20d895112ae15941ff840b080e252c2be891112de248c42488330a2e05340a7865d1251106e202840b0af20f044a3857d0ab6106c41d494787fe252a493c4050816102449349378816102439185850fad24b62c5945892571dc44a349278ac6107624a841d09e524863bc848c923b15c43bb85a68d7b102c20386bc9237162499a491580ba155a46ac587080e102446a4445888a111c2db800708592446202840b19ca1ac4966408f807a0194047490f8792271247fc2ad223123f61ed821e91eb346cad6888891d70a8c1d384b711d523c632f8e6091d7198c4434747837e1d1a41dd46107d9125e2b983bd238200341f643ff91e212c424b88b112720ffc4a884ad874e15a447543ff892e20ec4ab83ff11ee101420384090ed20f04a79821f0c8e0f6c48e80c10cc612b441188190926158ca2f893e91e322c49948957092e20ee1e48b69104a20ea475c40508121334328944e91d312dc4bf46bd8d7a20d428b4497892e22c2473c83511cb20b4279483b8b0e101c204865f2a0d125e24b92ff125d125e25888e511d215c44978cb50c8e24e44ab87230b0e125c0cd883a892f23dc2c38405080e102441080a70cbe239c24b48e992721014203840912a2255c2b486510cbe161c24988e7a60e12aa472c92f12724a7432c83d50ee212c42028407081223942b580af092a205c3f384ab0b060a544a248e58ee2251c47b43ff880a10244d8856b07fd235e32f84c312fd2356a1e865f28f122f626684949077102c204856b015e20ea45bc2ad112f15a4328896c90eb19443ea48318602439a403c6512af51ff63b885a68f7b01e41a581828ebf0eec363923e895f03041e384c1039e15fc25792a906aa0dbca7a88488d4750443688dc08a630adc35144fd89fa14c446b46f58ffe46e235ec40908161eba067c3ad019d19de0b293ec8cdb19b477d820f214d19b610682191dad192600a8141028e02d4828463b808a4e5230cc3bd0371180611d82968bab0e2c90c45d38ffa209c3fa91cf079216042af867713cd12963b7875e884b1db4212440f90d621b48e791d126b10fc625b943d0cbe225a1f1c6d912990e0e5b484c32445003e2f7863b00350036006800e8623003449542e1801a23c20a5c00d029509c60068618844700344ad421f801a23f2105c00d122101a6006806883ff003435e41dd801a1bd20edc00d0cd90766006864883af00341884199801a07fa064c00d0ba5031600684a480470034207401f801a180200dc00d05c10056011800d916e007c388801b001a005448a81d703b203241c1808d1831007e00f801b122a03240ec800d002a07740cc832f070603141f185d5011a087a0ccc3830192076448a81d7118622dc38590930332006c4e784d90415031606490fe803f03240ec891503ae230c38288b68037032448a822300362614105801b003e09c200dc875001a006c06288bd0172076a062c2230706032448a80c52662201c10540c58446031447f89bf07e220c43de43f18706032448a82230332243c105422386ce088c1c188d4844722dc48a80c907e21c4411148d5916e1c444728983116e1c344738915019207640eb8c1911aa062447482cd0e0e0d848458ff721460c244cb48e9922a03240ec81d721424354108912887e322dc06483f10ba9239e45b8915019207640eb818b0e223062472c8b70e2206640eb89150192076413892c291ab245406481d903ae3efc7e282111f9922de1c188b687c724541f18997068a239a45bc0c9224522be2b9932290eb03244e74807900e22ba0edc0c903b6075c9ae45abaa8e16ac879820f1e2d16ae11482111dd504b609685aa8ea70f04414474d83e2400200fc8e9033254dc00f46af8d5e438c857820f1e0119be8428211207d174610690f68b9b454c8718211215d16fe87890bf041e3c5227ec3cf10e913de1e7855f10e90f8e1a0834d11c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49fa05fc5d3017e13c451986df03920ab42ce46df87922ed2368c6df10821df2278c4f1146516761d3859d07d113c62c586d0800b13c45da4003800600123c2c0030f111dfe00188088b6b000c2da477d800620f23b1c0030ef91d2e001877e8b3b1fdc8e8859c8da307243b68ba3055a0e9c2b48651291625b432c83c30ec5175e06086630bad174e55685d315f628cc0de949d174519962b286b10e7519364d088d710460db4ac745df8cc2175e32884cd054a221c349836f06da476a2e9cb8d017e5114053892b14662ed45d185cf8ca215a469d8817103a473c44888a716d116f623c861f1ad916cea10929b256516c6332874f0c1612aa257c2ad0cc612ba2d7c84b10aa531c993430b886e3102170c43718b5079e15a830a835b1f744128e78822f0eac58e40bf976202fc5198bb325ea2e34556857f0abe1344156859910aa1ffc1f5834d1691044e1e28b7e817f2ec45198113022e02fa0d5c76f28b9045e5d982e10227072c55640bf946613dc5d980bf15f60ecc5a48b5d07aa1dbca3d925d263a2dfa05fcb5d155a0f545a480bf0af653845bf81f10ede497481f40ff87aa1dbca8140cf856e325a05fc00300f20eb415284d11282157c2cc80cf1096213c32687b723a21eac3e981ab035a33d48f680ff0222044c08b80a916de1aac05f87850bae1f1c5bf81e7068a324227bcbb316ba13dc5da42e1855e238c42591d10b3a0eac1708b6e8b3b346c5d1459b92063a9448c457587aa22d228bc3cd1951087e1df821e8a2b07c41a0829b21910e161b38e3283b30ec476c835703b207ac1c244f187920a8c8e28d02894b1de4a2e449585460f1c9544437897e197c6f3440b888211fa204c0cb1ef1101e3bb945c880b174c77e43e7874a272a17bc2af05c30d9481141038ef251ea027c3a70546221a001c2e1094a251c2b0819b08161024001894505ee254439087b080070b84027892f0aea12944a385610b66000c20585b1080e15f4429881f1092212c41987b70a2e14542ce83050b9e040a17bc4a505c2251c2b082f7237a0b84027892f128e212c3db84370b390bde2ba89570ece129449f849512460eec4a382f70afe22ca17bc04f125e15d44ab92ad12520f14252849512460b841d289470ac21014205884b10aa1edc41687ff0b3a13c41f381110d560ce417b838b0529013e2cd83df094a1f8402789448b3715d44ab45958afe2c722bac94705c21584252840b0812557c62744a585c2251c0e288b0809f251c25f892f0aea0b844a38561009e165436a8849094a1f9c368404f85c2251c2b0840b080e013c28a45758afe251a15fc2bf2b6112564a382e1296e04843dc882f0929124e37686e3003510de0888574883719543a542238ece088430d87670445010e02192fa87ff0c440cb42e191ee0b844a383ff086e23742c087230abe101420488b10836073c49786f3127e245c491950d1272029c4b4441b8abe106a21bc55f0b021c8c20584091076217220dc40b081221721ffc41b0f460ffc47689ed128e0b8447b88c90396160424989dd275e10da249d3a30b3626d21ffc7a305c2251c47b83ff12a2124c46e85af274624fa2d7c5810f2e248c08e8436892720ec46e43ff92a21e8c17089470b0223dc3de81110926177c2d784371056177c1ff95af098216f22d7c5df0b5d16f61e488b90b7a22a22efc1cf039a22a224ac4050816156c279449385c2251c47b89a90aba0f042c084050812132424a8593135e212c40c85df09251ef6a9788f68f470b844a388f70b021ef408881330f451ef6a978950886f1014205855b086e22ca36ec3a311e11b4632c86dc87ff15e427086d1027e141a170c8f708360b844ab83ff128a1f8449743ff92a222c44a3855f07fe0e9c390840b081212b415688550ffe0fa41bc87b18afe4f221ffc3ff039e252a170c2e10ece255a170c957128a32c4a7983c128be0b846ba9234892b157420284090f6256fc24a47b1880a102c40d882f10c90b8635d85ef080a101c11082e122b91b762038409097e12aa20dc41b11ed173e3d888810db912b60e785ce8837251c20d84ad117a54bc3de857d080a102c0888133129e2734279882d109613042c948bd88361ef425684cb2a5e04440999235014e249c49f47bd895a230425a952f022204cc46295bf124d12b64a8895b12221ef4256857d117a230425a84050812233a45ec57d12b6101420488bd1352132c467c593109620641de9529092922f62be8721081610241d381cf27920de42e544ad8f7a25441ff88cf13aa12b44dd47bd922225444ad83ff080a102456880a70f7a233c4ea88bd07fe1bcc4f084050816205c40d91cf105e13c435586b1106e263c4fa85d7161a267a3dec91115a2029c4a8895b080a10242be8937118212d43de493792b624e42be8ad1014e10142048968922325444ad840508120444099813112aa24dc4a680a712c615f448889cd12d3132c3de491192c615f44ad8405081613cc416884b1222164c265898692c70ffc4f089d50972249a4aac13102660ffc4aa81330262258c088895b0e42102c204857d12d223144d781cf10b925a62be8405081613cc416884b1222164c26588b8929b04c40998951126e25344b1c9cd122e261a49bc131026624dc462494d826204cc1ff894d12ab25544f0494d8266132c2be894d127d) (ReplayFast.packedGroup 6 0xfb405b814682870194ab840ef98da319c6728c2c81bf135c83640b38ab615745d0401d86c61ad43638907003a094c849404f8b22013c61b87e1016616440278c3709b20da490e8a39144a22fc45088271e464edca3f40b38b22013c61b84d9038a1f845808369243a2bb445f889f0fbe0a941728aeb15e207c44af404f81be03bc517804f1ab6517426482f7144e1f84791921d0e1a0abc1e980b3146e20cc1d58a3109c215dc0a18503014e105435b40ef81be072c554804f1ab60abc1e983bd0fc252040598ab301de2a8c55882ab0ca2145a06fc0df102e0ef40db8a2f1462132436f8a370af254bc91a8529024602d400a84db107a396c376827089b7164426d89328dbf037c4128a27145e0ef40db86df146120eea1e8a3881bf013c3ee81cf09a20ef40db8b8b102e037c5c8952f246a14a409180b5002a210472d8821062210fc41d4841971216445c384db89b64b9241ec0151cb61c1c41040df839e20945b384d117120ef40db8b8b009e33941d588890fce20f45c98de50cb2221c2bf80df134120f61de81b7039e2e2c4128b6709a2160416540eb82aa0052027c04f01d6289451787e11e4628e42ae86e690670b2c51b482b896a2a02075c04f039603ac4128a9f03962aa43f0879715661ef455848259f4a20aa075c1cb009e1f840758a9f156606b455440eb809e03ac3d8c77525f103ae02786f30fc203ac5d38b5917522dac3d88ba081d7013c3f080ea90430054188953e81d71644065867309ae03ac7cd8b6081d719cc7cd8b5116c60eac32f85cf01d6522a027cd5b102e20ac02746df8afe2082027c825077a356c0db86df0b1a20cc41e8a31145e28945138a3705461324027888b0cb231745144833902e20ca36fcd5b104a0ef40db8f23146228bc51c8a2509921b7c45f483d904a28aa41dc70908fd20966ad8817104a20ae098810f2a1a02d400a815912d520960e78d5b104a2e4c40b882b172220cea979235024602d400a815904471ba411185269057073c5b38d5b17120ef40db8b8b16aa339444487e7022520960e78b89035a2d52410c4c90595206e05a80a50a7e18623d1c33f11c11bd619d8a3c8dcf539c45f45b58f1616d236fd2932545093e51985910f46135c32780051466517412780cb1edd174e2e980bf000a4be4327c0bf0eea00122e9c005017e0ed43ba947b0af220849f5879704b654bc9d18595196228cca2e8257012e1c3c7598825040230645a445958026001c0a3440b807225d2002ca33000a174c2ca8b8c86ab18b42054005817e00145c68a330ba6193c3cd8355108a2ed2327c005198602fa2e9cb8d14660ab400280bf0ee60f04a7986470ba623f43278c8f09862cba327cb8d017e00143b983c10ba623f4a79864714660ab4a9e8bb48ba728cc05f80050ee6093c0658b8d055a0ac47c744ed846a075a002c00517610c2e05b8014800b28cc00281cf171900162e9800514660c2c156864e86ab0e941d18b18861731a40028b2714660d5405f40058ba600145c68a330dbe49bc05f953506150d562b083551092212c3db88190afe15840cd80af0eb223bc15d86cf108612141b98c310c8e1f5ca0884ed18e11b862bc86d18ece08d41388bbd03ba1b9c9c9469b8dc20772002ca3310362ec40028a3310762e342e9864f89a20b8436f926f25520e9457d45d39466134440f80be85c315842ae8b32800b28cc41d80bf000a2b9c63b81df187e1e8c1a483eb0ff61eac91a80a7020201e46044005817e0014519882b05c10c2e5d1855d0b960e8c5b742e19076193c1708add15d2157421b42e18af2067c17085d306aa21543ff83eb06920c2a2e9c55d191e55a461e42e183b6433c2e9864705c215746548c8e85c30d5417086f510a9193e260883b18d231e4aad855d0b3221243f391cf0e4626cca7c8b69090a487c9e985b106f21f5c327864b0d361b42415ca33017e130441d876719f237c227ec6550ca6006a002cbb114661304002883b1be10016519883b017e20ac55e86c71762130427e8b5d24de20cc1d18004907720ec57381c918ed20ee0e781cb15a920ce6208c3d0aba008227ec4c1182e13f463c482b817e28cc4728a3309a228cc05f92f5103f1d9c6b741138afe030433189a0817f02fc40f87dd022628cc412c2a516b9207e0898a3310370ab45c64783875e546a187c30f1139044e0898bb2863301840b44205807a065a0a1c2af04760ec418c825d0be6232c9ee85088227044c0a18205017e0da43bc89bc88230ad4a534143840a02fc08981431466032c12786730ef210447d5414387aa050a089c20502262e341d38a33176a1e0c5d1459d875a15b43288dc51a35044e519890d12f22e340898afb03861672133c26725dd16560e18afa881f103c34942058b2a0f7c10287dd017d16565d88b8d1466073c1d385951745205e1de8a988fbb0da490e4205840a2e345d887dd146620260e28afa8fbb02fc5198b5d174620dc5da87bd8996194448047b1917e13de9108ce4840b13dc1028b8c89430abc2504205976202fc519855f06d20f4c1d882af137a21f43b7926f15f6489c425820487271edc1c944f7971a02fc51994ad09ed093e0608b5c848b0914127839e89ef13dc5d847a389a232323c4c12f016e2b4205fc0bf17651df69838d3a817f02fc55645d387920f1462d44f18e5a)) (q (ReplayFast.packedGroup 6 0x4744a488a3683b30f6439583b7056e067c1cf823d047e0d5c96881d90f3e240c036927a905f008441483571056337c1db83570aba15f42cb884b056e3b1c507482b809e28ca414c82914460d2c51348298042013c415882f171a0ef42ae857d0b2e212c4168b67124a20a491f86ab13cd24962ae857d0b2e212c8e89563172120be01085910ede0d7c26b84bf228520ae027855d146615f42cb884b0f6e283c67a8a268df71dbca92448f8482209a010c48f0042013c2ae81cd176a15f42cb88550ffe07344da8b4e8a630d3406644f38d320b4a247c82f004300844f48b9286e71f240a341a98d8e14c2010c9e90042072c51c4021809e06a42e9855d1472132c01082f7009e174c2be8597109e1eac5a78215124900862ae857d0b2e21343d9802106e62d3a010c4cb0aba123c2bc87752746549c9f58cb10d560082247c55d0afa165c42591d113550dce5c28181829e06020d4c1a90996072c2ae824f0afa2594424884b109e1f9c3db87ab06e60bdc24781131629123e05782bb192a046c4ce8c0b2746301a1b9c1cb0aba27b458041a98aba013c5108a330336070437d857d1092212c3db882d23a220ac4038a8d0eea4e8c54381a909be046c84f84f306e634f2010c1cb055e095c2478111240e00845ad49fb829e28a24fcc6d929bd27d61d9948093e30ed443f49e9899227c42c0855d13d127ce157948093e3013c51981cb049d27be754884893db212c3db8cf516e927ae26489e98b26212442591cf0fce1c8c242865f243e2da4255851106f21eba4f3d5a7171501a60ed839d00d1278e1a6834917a5273e1a489ce93c30f245d449dd878a2dea4eacc8519fd274e2b08436939f0d0c613418180f20d140c049cd95ee33d45b541a98aba28840d48a86905f15740e68436904f0f5c96d47f38ca22bfa034c35b00d11eee1d383a515fd1ee655481c115ed1d1651781cb155112662ae88270fe653ea201c3ad04f906a608d8403035214d429987bb0f722074417849909ea191c3a249cb93962cd23a2c6ab0e89272e9d18b3093572eecab18b748c87121c321839e8983197c5b144b5898212d249fc215147123fe206893e8d47070c47f4677831219da1ddc3bb0d4514e63908538929f16244d5437586920dd2344c689129d257e0b3895e930f0ef44c34939875224e2276c76709d91b960ba89e2849f013c12742bf8dca0afa07fc3af01fd023e234808e9393017c438420b996e27220eac3d70415000e0ea8002923f1d9c48f45cb839e172a3f8c56f0fe11fb611387ec80d30edc03449c5844e4f924e1c3c707922d8a401c55f074e200a4dfc4c1141126ee2b083a5100526d61548d1289d72e4439084850b32212c8e888190ca2346c40381170d9e532c963837115e62d9c05387af1ab213ac5c549b38aba156c56d439385320e4a4d7c11b185d063673c83ad031926a659a8598896b12d453749a784721b2c00d4843806e210a04ec461013926563838524870f01344ca8386872747441c949a583122ada4cfc03d08610e4ea528392924f157449345ad8cc216b24cbc1f11f09265632395b493272a4455c949d157d100e2b08402931f05dc807498b8a7a14ec2914987a5ee0c2a4c2c68120e5260e11e80a492ff00f401c850492ef0184032949e84574cb44cc8976842b03045b14213842a3ba4115821292f743fc88d821b2199085e83b9035042e41124bbd56b02bd25360cb866d8c1211fa10cc66d129a089410c90908cdb19b486d49759dee25b64b6821b25a525b6814820d206d25a601e91fc8b9b17342e8c5d10436089c84c4963a16e258c113820d21d5258e89f821121b117462e890c492bf4c7c764495b8b6e4eca4a0c5511281255e11d9333012200ec94349559f7241f4277905e92a344544a791910d02465a4a7c67d0d0e464a3e4c1a10f911a762af855d15c117b634e85ec8427084c772494d8cda3b9a4a5cfdd1e0e05bc8074949884e11fa4a3c70508fd124e249871a928b14f445394850a41098e13185f304b9250e0308eb289b7138426d49418a9e55d41cf493f802a0c2c052481b847a206a010c021175d24e615a81192b3524de27093a4925f4804530492992223de2493c4c90041248e1d68886922f311c6228417188524460608b54920f13f486749018562358482248f7a65a4ac2478c3a71639013e02788ef8b22135c25f906c91db1384290806f2669238e1e483c5170923862688900915b0a8445648dd8a4a14840ac93889193232454348d7807a4d9a467d1950cf24662464ca2114be555454648c5874e0e9450f46c3807a011c0c7441b877e1b0c20d48c1889a2874505811914b122f6395823b12851bd645e86f5147522f61a3834114a5085677c90d9042a43f245cc6512b5522c60ac8155116122d632882a50d2522ce1d1865f06923982458c30b2469214e2bc86ed10a609c2362d2e1266e1b12454ca7114ea339452a48a78a7a4fba445d39527ba11fa440c71305d21c6a432c3c9079e303a42ec62d0c5e006a429c6e30dfe20ca272c4e50a49204e1a1834918550b2616485568cab274c32a86530926204c00d48438072123a420c147002a02d4247483389fa274a409c4e50d511b7e05a80ea8d6b0a9c4094619868e2d3a075c15901d50c2e05a830a8a2f05642918065031d0af615e894889b70ef429e84e70c32) (q (ReplayFast.packedGroup 6 0x4a9a417c4c9291222e2415d00929823ff2414c3d90dd60d84407c1532a151e3e1a38b4a843b1e3c76e90c3043a425a3c7c78f042208a4776478fa1ea083c78c423184621e3c113820d21e51e3e860821b212908c68a790ab0422437a112c2310f1e08941138f168f1f3bfc114914e846342ac86082311db51dde9718f068ee3011c216476580de05823b0d3691bf21b4a3afcf6109524012275c4eb10722cda0b2c16526311d06a3885568e7f01b40ca44eb8b0a13aa39dc361269d1b7627089608da3065494887188d530f245e346a1874a1b72337c661054644ca333c7bf0361177e1a3863489fb2d2c1a08b8089db0f643b2440387b61d9c20144c7898e391a09ac125026a0052201c6d10a7654e43b0866909d9063629e865309fa1cfc27686a880b7016c55785df1552100c0c6881f156227fc2ce8a8e880706341dac589124109260608a9e831b2aa41da82490806199c3bc945d0319199e12483b50cce100e4968ab2876b092405f83b50b0a1de43508ab10ca2517433789fd0806280a350c249076a199ea2280a71562173c4ff43b584921d7c5598aab156203fc32889ff151e158c55080af0d621cec91481b084934e8c3bb8041295e0ed43338ab30d8e21fc0a2945d101e032c339865f0492025c19c878e8493152c2b8877704e232d4329945d076a21fc02086c7295e2acc394825704a62a74350877704925232350c33907de1d0415986a1290603945198a070eae280a124c62d089e17ec1244667996a1ddc02094af076a51149d595610ba61b1c43f825b0b2a33e4a2e809706721c3c046820110522a7c333877090532834562923d054a306240fc5710eee515a3c7c78f0ee32a7c5518aa10ee22a723c7ca9715862b2455d878f15c506365588a8f031a2a7a3cec5690f3907a60f480148bbf2abc2ef805a901f15c44b848038b0a09f23f5c4850cbe23a23dcc5832a85177e5528aa92396470405383bd0ae627fc15694f115660f242e78aa71562191ca9943958ad219442ef80d307291e3e14f81211f9d1c7e38f881d112255ea3b8c2b50ead1d7e4958ab28df715bc28345199302146236ed4b7068e4de202dc05b155d19be547938f153d016e02d8773210118e6154953c8b8b1a0c841452f8f02210215ec23b07ae0af2124d0bb22923f8c43b919e83b32a545698121158d016e55781d915522ac43288569094a016ca22892b014e27fc54f83951565016e55884a50ca2092429785c50cc21de4843805b21111716501949d152509263b890871b2e36541d8929d07aa22ac31c83fb04a6092432b87eb205a179c3378993140114be506949d153507665588aaf155207644868aa5074e346c44a87ff1546528c1a08a9c886f067c1de88bc880b1db4aa243bb8dd21092170c30b238107665598ab1154a2aa40c0c3a711e9008605981810042275c1dd802183b20084027835705c22e8c2be8b8913ba2dec1a18803174d0d5e0c0826b81fe02ca0c0c1d901660084027826b0ba60604417876702c60d5a0c0c04f04d6174c0ec80210e8a2dec6fa8ed5145e2d140c0884c84d709ac1ddc1d9009e058c05980210f721d9c5d183579fea09ee0a78b7a84d700840278b350f720eea0ecc02103b20b8421b84050166275c0ec8437080a067c059872b0042013c5d18b89174e37d476a88550ffe09ac9008b5883b302cc21b84050772067c76c83570ede1bac37d928304f619040ec443780421d1401080b3080a23545b588351711101601087b9080a02cc3af802115ee00840278561077510160108af7166a013c0108ba31daa212c3db89cd10562e9a1ddcba31daa212c3db89cc816700845d48021009e1604202878f01660eec0e681c118d23114591830d103e54bc61684df027e319a1ddc021009e00142978c4513a62c7c2e284370ab60eea2e2c581139e1b74613452f8b020f3436c881f0a5e203a1ddcccd18ad02ce010878f01660b860e68b8881671e3c20282e1105200845c485c5077602cc76a88550ffe26d45a248358692216c51745c580422dac2c088b285c30b843c78405004220d40d4811112062bdc76a85c5171120d641a89038ac22bda41acaf71712243c5b542e18f1e00840278c6905c210da3c7c021009e20d45d185810042240c3c787b892071604481852f103e2dea481ced513de2dea41ac9f1080b1014417c0210e891e3e5bd8b0d061a053c36c889d16d61e3c6669205174110166fa8021105e20a476a8ba71096474441a8b8907921014ad5867d215120d60108ed51092473c45f8b59077a2c344f98b7a905f2cd4010882915ee3b545d388491096473c3db8b0d139a2dec415c3b7019d20a6010804f1745207e586814f13f1033e1ad80ce8a3320d428c479f875e51ea338c14f16ed13ae0a786d9240906063d98180804300840e688ee83b34ae4338861d123100862c881d90396132c010881f09d51d363b3907489d707643a681cb049e15f426581cb0aba13aa3a6c1cb0042132c2c8876f1add0eee15b813f077635620ecc1d91456008402780ff1d3a52a4519857d0aba289c51b84c92912558a2cbc7111ce908fe1db872b0ece1b1c3d082350ca6247a0ecca2b03b206ac010423d8762521a0ecc1d90042013c51983d502c628943b78a29144649740a7874c83b328ac4148021105620bc0ec86ab13ae15742be85971096) (ReplayFast.packedGroup 6 0x44e010810d02260e4c1278117095e15f41e38a370546157c2d64117821a24640898393031a12bc5134113849e15f40d58117021a373451584d10b3221243f3839302262e2208bc76703560702086c10d0356164461b81168493249c518423f941e0304576413d946e03045b04117849e08fc09e857d04920d5c2be810d022e2bda1abc55f09a20ab42d78598849315f41bc423f821a04f4204823f0afa093a11fcb35146e12fc2cc82ad10aa1ffc45983ea8383032c124413d849e04f40d5857d06c504f60d58409172104360e0875306ae0e8c16181ab009e0ef409e8005004215f425a84bf092a157c2cc884b10aa47443ff87370d560de420188ad125a08fc05a887b086e216c0864495835607041de84b5009e00142be8021027a1d4c1ab83a31bea2ac451b84950b9624b45b0854b016a216a25ac1b71ab50de608b8a2e8383013c0d580050afa0d5c0d585910382073c2ad8a3109920b2c51b876709ae463a0e0c57d06ae0e8c20481c10a1621920e0c4bf0afa322c2cc8849074628dc5d38bad0b9612141bc81c08813164426b84bf0e990d5e02781ab000a15f41ab8d5b24ae3cdc25a8b8b09be0b2c2c98b9110961d9c4164357809e0d5a1bdc91114550d5e0d5853306ae1d4c5c88363822e2e221abc35703560b0c63a804f0a660d8c42591d101de045c5c84363809e00144b7859914e2132c633435783561b840658767049324a451541c186f61ee20d5c1ab0382175c3b5824906c615d467c853484930d5c20441c186ae175c3b58591038220dc25f8248838307044398a8e8493135c06582491f3907062b081c10bae069439883d50bee10262eb876b081221ce43985d6838307044ea45d786ae52b454f94ad12ca2ac43a285d713fd259602780bf0afa52b413589651542045c5544965a95a2ac245cc3d50ede52aa204c249081120b6658882d0d5622e24a3c57d0b022ba24a2c33b124924b62bb9154924f03045ad45f79d3e340435e41d78e361c742fb81d683cf0cf40f349258746501248fcf4f034e3f6a0ecc1d9135e047608c811d164924661358aa08c8b19140eb49138ac21b9a487c3b71225219658e8ba08797219460d83cb1895088637488dd04410a6e1d1829b23a9241e328833b29a506361b3818c8eaf0ad43ab430f8db20c3a1f1c35907c520be2b4882e9207236c7dc47158aca5352122c027048914c60e485308d4f1c5402d435782d60d5a15ec1a1057909ae161826a821b043435340b382d602ca010c16b004123d629d89448b63161c2d843838cbe0e0a474c6631629005618891e1002923567a18932851f48ac147457f9502340c524455d8afe0b2a29bc2c1048514d651381c515dd14ce2be8b8c883b2e2c20e8b86898b0d1c19d8b3e883b157426284170a6e212c2c985350a66107229bc819105a14da45ec3c716c1142e285896e91734ebc27a48b3868e2d322efcb75175e177c5a744f789ee50f2260c663098122ae8c8916509223d4a450cb75117e0e4a42dc6eb101d042e0a481a10215203e1b08d7707ae203c00a4835a522251a3abc33d0ead1a761d1869c8d5315f44f5469d86761aa230bcaab039628c22adcb89039e28ba0e3c55b1442071c53b455b838a073c595430f861e2c321b1c3d519be1dac1b194651d3d0f361e687ea8aa32e0c5dd8b0d1765152e1e28b8289db217438c448f91c60fa2210d363040e185c24043e3856e2de415f813485df019ca0042bf8346123a141c2ef272108d638c855b086107566378b0d188901a616182350b220bdc1f181db00d207542a885430a963654141877b057e241a141c421050613b21f1c2c3046a0bdc127857d00421c541f1869d0b32212c8e88aa508072aa445c8ab087c70084161823505ee093c2018835199a26cc5528ab307c62a8a41ac57d154a27fc5518835151d21369b192030c42149a41cc7811ed511ee218847a901311648ba47a19e263aec2898f048ebb403c28991728e2b13244df46fda23a1bf433e868123391bf68d38687233d1b1e8b68513201509ae3638393046a356c07f826b15663a7c4ff8797199a322c2ddc57d09a20e3c676426b84d6356a2adc5bb0b6e1bf211ac393046a008407f8ab3124e2aa2124c24913fd05f60be8eba846b1b1c1c9855b00422a9438a83c70afa2a3c11a8ab08e2b2a9466683c70afa322c55882a30b5b0e9c953455b872600842ad8aa510722a3a2adcccd1556156c2d689d715651b1e02785d31466202412746bd946e071457f465386062cfa2f4cab1039628da11ac9bb067208d2256c5e90e310e4e5a8885b0726107c07f8b63095a21dc512813115a22d6405384cb009e21fc5ae8b530ca2194a256c4ad16c1194e5868499114112b600e841f96aa073c512439390b60e4c20f8b63095a16042af83af049e21342cc88491096473c5868b5310fe033c57644ad803a2d8220fc0ff072712b45aa83a7009e2d742be823f963a2d6211ac3a7076e157c1c986bc831b1b1c3b3841f047e1e8411a853b0716194c0c681d70e2a18443ae44ad91562d545128aed074a2d643ac9241095922ae42d953516c121fe8fb85410262067c1b183af07a20adc46f8245278d21de57681c51449216e0108a9e909b134451246a78d4e0b02420c3a7110d20e61d281c70ac215fc24ac4bf092920d61e28561074a172a1c9c84b0726)))) (q (q (ReplayFast.packedGroup 6 0x1ce00c801d038e0ee40988c99131a06a4355818d039a01cc0e7cba5035a2ee2039c01914e62a2c54183a70aca01cc39b41cd877204c41b093c7033e3b64125950c83970064a9a8bb6838f00645b841bb80320f1c1d58a7d14ce0a8c059c569120d020e2278082816302c45d0401da4ae06ec00e81c712f202cc5b184f716b502ce0dd80b3003a071c4bc89c307560b0c0e5829b0542177c4018b4483971fd43fb91cf23a233946768bae816700740dd81c712f202ca0e3c0191afa2eac5af8a350d621594150878f0cb5071631a8bae837700740dd81c516aa0ecc379892b16b62d8c672951b11120f0c98541c5838a06ec0e39445016a4eac091892b0de60ecc00e83ab266224843bc8369291a095c128857b126a50fc1888663032a54040e5827d0d5e2d120e5cbaf17522d3c5c285650ca20b1470941c7837600741d589791726161413e8b88838b06ec00e8a2b144a1bcc49580b3946202cc51c41bb803200745c78b5f0de620dc5d58bb901674d44672401d81662d8400e80b3117a06ec2c286610eaa228c3ff829b169906ee059818d12f22eea0c6c019176d02ce00e83c10166045ca218979144a0ab43b9848d29e624d412b84c12265045e00c8b5e81670074059818d0782045ca21418d803a02cc1e09443031a0a843b994f312f2095c2468935019624fc2608f8c831b25e451c41178ee653cc12b848d126a19ba059c019003a02cc2c28d0311461ffc14d8b4a816700645dc88e51469007605987b116c2007405981170f620ecc3308779287e2e0c3ab8b4c822f00640598bb70032239c089c019146904361bd8f8c816700740108b91246a1dcca79825714562d5433082a5091a24d406589111f19013ea1c87d0803b007402787b10039013e41b8bba803b006400e802119862e4a010c019171d007663d897918fd006600c88ef003a07340e789fe803323bc00e83df0b2230dc477801d039e013c5199257003228e41ef855b14f61aa200ec01d11de02cc010401d804206944778591186e00743ee8876803b00844778019038a28e40278a330afa00741d6827d145d0076010801d11de02ce0d28e9e803b008405988ef034a164461b86bd003a14d2059c0b30fba008447781a51ca102ce01080b3034a23bc35e8877003223bc0e28a39009e28cc0d288bf113a1fa44f88a291b321b640f340b391de00840e28a4711de00840e28a6f11de006401081a5038e07140278a330afa244a010c10d00423a7c4774021821a00840898117003202cc0c682f71541063647787450ca21a9c2af95630aba224430b881d0ea25502089c10d0042006405988ef04d6006454f804f128e1d14089839504fa0eac5024117821a356c477410d8042045c08687dd11de21dc00c8a0f16021cc402780bf0abe16ea086c1170fba045c010810d09a21cc402780bf0abe00640c68ba90b762d620c6d257003206345d787bd16b506362af8731009e02fc2be85931092473c00c855d11425434427886f109647441c98651116a0a9496386590d2e1aac31388fb04a2096c37e410d93360084398804f017e15f42af8019021a0e3c2bf410d8042495c0c683930e62013c05f857d0abe164c42491cf1a0604320c6c731009e02fc2be801907561574543827d1495045e01088ef0b22045c4a98a18822f1cc402780bf0afa157c00c9257037613440c68b8b0aba164c08b8849239e4b620c6c1bb031a23bc5c48395083d06ee477925719e21cc402780bf0afa157c00c8a7714e229bc26482cb0b26295442491f7239e15046818b0d125e291a010c021037607740e586bd11dd072e47781cb1562495c0278c8b0ba62e443ee85bb16c1077601081bb03ba093c47782b710ee0f4c2fb42b7809e2bec4e585ba849f077401081bb0f62093c3ba945c849f15e447781cb153e256447041dd804206ec477859112a623bc6ad952f022248d405395610b02495c091804f016a13442e98f3700322e2420e85931092473c96c8361002900860dd8a0f11de00840ee85e90b021f747998a7f0dce293a0eeca75004307743d8802113fd07764778d5b0b02495c0278a7b14de27ac2e941bb80322eec00c8b01021a063447781cb00321ec455941ab855a29120c6c0191725045e11d83bd033e045c5b3813106b24f1c0138826822f0abc46f411380322aca086c019147101a61de830b24290066034810d035616440278c371ab60014a9a80190afa073c2ad882f146d00662c88c371ab6543405a80a7009e00142be9535076e12d4645813117222e2c5c486510992164c24c83671096224c40c8733098e1aac499801907fd043608681ab16ce073c51340698812093c2be81bb00d212fc4d440698812044c08b8069031a1cac1ed8e290382093c25f82b683771024089811700d2063439583db1c520704127857d04760edc0cf81311b1212fc1c281dd056e16642ac8c8b03762ce41288292856f212c42a91d10ffe0adc15682bf078a1ad49558b4c857f2dec6a58b82856f21543ff884b23a207a447c8a2283d329a46a58a62831b06ac0c6840917222e24579949d145507061db8359057e0f8c15b93c716f207a20c6c117035601a4127857d076e10246e684bf0b322124425881917221c845c48651163a121436783710f72029c4968b8a822f102408b810d049e15f45b588f116e5045e08681ab16cd) (ReplayFast.packedGroup 6 0x2dec060866309860a944d087e710d61a443288b82839b18bc0dd876d07be0ac4156912283771db40dd81c4839715c40ee41c587b650da0ddc69b2a7506de2b98d0a8367006457e41ab91a241fa097c73b08da4b82091d43d175d03be00c865c81671ddc059918708be459a059c4631c1901a600c8b9a803b00542e9801f076a007c3ee80150ba61f8400e401f802a174c40b801f003200542e980690dd2214c32e811280d3006400a85d301de04bc1de81b700d202cc0918157902e0ef41f681b30dbe229a091c1110cba006452d8a7314ce0cec0dd40b3825e22c4a9792350a4e555c091830b02ae02ca034c0150ba603bc097823b102e0ef4370858d07b637944a088dd0a4a396c0758069103504be40b83bd0de2056c40788a7016a06e2077c0150ba603bc37888530dd2205c097801f8ae64c8c00f8011002616242d3883d09a904be00c865d025d03be06580150ba6205c1de881b01d6149caab88a707da03bc72d8065035506ee00c8a5b1512299c38a8a82835700542e986c509aa0ac499181ab01b604ba0d5c817002a174c40d80eb04460072034c23b077a00542e98de50f024bac334933d00d2098c32b415782b201ac293412f8032296c5268a7303762a22077c12f024623fa059c5790836004c221807104e203bc2ea80b30ca903be2bc823b08361ca41de819f245a497c4198537050a51d200ec01d022502ce35d873d1a46006a00ec019039e2d7a00ac01d002a1284058c019016200541b3801d2a6e04c40cf8e33016654348fb8fa50a7614fc2a0865d04760f6c3568e290c624a3c12b86448167006400a9537146902c6a9a8015803a02cca8e815701de02cc8e080a712f200540588b6b16ea173c5b940b1a382029c52e8a570ca202c20abc0b30ee653bc00f948d0112072a077c01516cd02c652e8a570f3a352a00ac0b3003a547407780b1016615cca46801512f20ef400f91c124ae0fb404480a70222072c0ab88e304d62eec5c281ab038903be05880b3291a00544bc801f2382495c04480a7039603bc5c941cb8ae607742948354838b0cec0e241ab854e06aa058c0b30ee600544bc91c124ae029c058815781de238c32f81ca81df2e4451580ef1112473c2e781d4816302cc2b983bd07da044492b80b106721dcc00a89791726238c1358bbb02ae1c545d7415798b20ab431a40b181661dcc00a89790ae600741de801f24ae0fb4088815703ce018c02f81e911c602c40e5865905220a6434e8b83098a18d45be41cb8b0a1d5445187ff039a072c2c2875511461ffc1d182ad2916205434e8be08163238c13580b1053209f2058c2910cb22eec1d182ad0162522c2678c8083d302cc8e080a724ae1dcc00a8979172628ac5c883ab01de22248e78b0d03aa245c26686b681df558c07741e78166495c0ab85b30ae60ef41f681112382029c00f801d0ee600544bc819500da01bc0f383a311c607a414c8251046a1a7414d824b16f6347c45b862711a9092e10c8be6846b238c13e41e991c60e8c033814d05de196411a85850eaa226c44e88a323a21fa43ff880103d20ab40e6881529162f8211ac24b0469079e059801f032a01bc036925702ae16cc8e087731456079c14c825117220eac12786271a3e08645f5424f9e863b445f441e78166007c033801d047600549fd82ef078619640f3424b8962092c07184bd1265092e53c84b3150108d61d18235177602c61d182ad110e02c211aca7915022a343038a8683cf02cc92b877312f22e4c2c287551136474406d88a882af02cc40b9257003e00544bc850f01120654037824b046a18bc23d850f016625e400a9257102e007c044819500de092c11a8627003a1dcc1de806d1116055c14c80670ae64704009823b033e167c0f383c3049e09f434e8383053729a453286f50c6909f62ef8bba84d729ac37a8a8d0e2a2a1a127c01d077a007c0ca815705322e4c1c18a2a846b08d423f424b8e1625320f3c29726aa48b494c922b05821a7c96784ec82af08ec12f958d05dd0056059815706c20054a464157a4ae055a0e5c89b114647443ff8ce5102a29020abc1e703961614059877306c200741eb83bd0476007c8e081fd02ae35dc05381950daa255c02f8299052e19643a7889b114647443ff824b07460f241f283470e71092e45480ef17220eaca4541e781660d8400a41cd902a2d3200ac01f2382205c05a80130029072e92b80b30ee60d8400e83d712f215cc1de801f2382205c05a83ed002607f40ab8b79002a04440ca8e3d0baa255c32c829917760eac51c948b016102ce00c8b71003a1f7405941ad80322d2a056c019015902ce0e58021035a044c00c83ab1b562e045d282ad0165072e00c8361003a00840d687310226197441486eb1aee135c00c83d70e62067c1de823b061613c44968ba51756130c2b486510b06121426f87d51cbe41943588e64835b00640d6802107922da445187ff102a2d2a0d6c019176e006400e86e1177101ce3ca82d2803b0074039953716a207340399537003a072c0d68b6a83bb1dcc13841cd80e625e4a9b801d16e9072e0399537003a289a039c01916be00740398019106e071c3cb818d0226077c0d48395174906a600c8bb880e7006400e8073038e044c1dc813107da15640e58021078e0a845d28019074e194427e94d280e70074039887f038d)) (q (ReplayFast.packedGroup 6 0x12040be4449a02e05cc7874435a2a244fc3419100843f10d4224821e8907263c78340b38166120c034441f8942107c87e44a18d161a048a0448182e205dc75b44498d16261221ad0470b8a41ba20fc67f2205105e21a8068823b05ac08e4403890214dc034440180de4eea1f1cf4300d10f661b18112822f045c08981df04de1e5c26c41178226077ca9a8117186d0f0620b8068868f0f040988015068e076405b841e87830a541c1c02105960f7c61b41c19c5207021bec4df090a160c28c421fa08619fc825406980d2087a1bcc0af29c50dc6ab6957880d324cc840877900d10c3e822825720f1087e5c3830f173e0dc4264821e86e3330c034421f96ae0dc410f8af512f201a210fc37100d20f6c10f8a2d173a24cca4e8b9486e32e7c187cb4300d20aa41e4893306ae0c3a1b1c76701590d5e3b9948c86ab14f4a3b41cf839e28fa1a2c9fb14650b061a28c22857f151c2d342a185420d341a582c085430a841a482be863f13542ae430f973a225c5ca401faa6e007a0f7c1ef27b24d0418f806d248a108429b80690b12142c16f42e3837e283a168c42d164210aa136ca6114e229d450c841114a907be9899341063e07bc0a6833905a20b8c240835706c60d541b8830f04d90d8e1ab934105c61204168831f00da24cc2d4870727ea41fc5cc907b06c6197c62a43638db22e7a1abd34105c61204168831f00da4fd4a80953b00d10b961ed94ea85c70c7c0c4816285a34d0418f844f0cee14da167c08d012a019423c42cb83be044a08bc11709b10a6e17781c703520cf4709866120b10a5614a8117022610dc3ba8275836608de11a949d0319045e0d6811307620da445c921d05560b8c21b811306d2487408b83b1117206a41e782ab05960f44172864f0b0a33b444d889f0fc61f7c43782370706045c33082ab04360a6a11bc2ab022e071c1ab862912660b14313866123ca09d411b836f06fa07bc108844905a20b3c35581110e3206440cb8153064e50b418843578cc20aac34a84cd04690b8e08b82ef058a0b8c0d442cb886e0b2c169c76f03510b2e25081171cf20a5421b877511360ade8e883e285370b1413a42958f12007400a81312a1a107c2e9427d84fa0b041d2829484fb0e8c1d4829a84e30f0415f82b704e2100c13e82a10ac21d62162c0c1022d028e051839e81df066c05786670a7102c629d8379016210042bb835705a615e4162837901de0b2c160836307560f642ad82ab054115e697a81de86af0de405884010a7614f400e81d9021e04c417bc517061502c61bc82f706ae0b040ef840101624bd21abc37905960b0c1ab801d0803254c14d857905950d5e16988c706ae15dc14d84010af35274162455b85960de407786e91aca522a29bce9b0a6e156c782424383aa090a2bad1250cf6449a0ecd50d003905b60b68fd4823b076408e8b16898f131c467867b0cfe46ca2b6c80d0b4d1596806913902ee3c121b1c2c105960d5c3d183628ac34834492455f8ce646aa267c569099d15762c481dc8ab7115c785454ba16e47d4ae08ee48a6f118c4044535a2a208448704533839a2212287c50f098241ea287c4c1057345240ba90168213182408482b91dc5142e29e93e889fb1a642da44f7a1ce43bc2898ffe8513452c144913884f709ec5d1416f91b605ba276d0550dca3fba0b7c9031d9205bc7f744d18b6e4942267c6510e3d0876358821c8997197c3318c1c89932e744758b94898f46dc8da8685233512fe386945287330e643a044bd8a7e4ea225ac8a7264512ce2c587fc82070ecc08144af89c2139c0a343f7875e0fda24cc7790f3d12563cd954f028d11ee901873f040d11d6157811688df1c14237444387ea10de0568112885f1334a1d441f816a03ac4b5441d802a0ed405f417d82fa401a1c3c2af070d106e1cb802705e510260d28c370226077caaa81c688070a840e1827c851b194414643ff8d122544341868b23610f8e0c681b3100e08d21e3c3a729a5016e23a803d085d006600c805a878300647984393803219aa1c7c01925d1077e00c81de870b00646d5437b80322aba1bcc01914e50dc600c8c5086c70064624435980322eaa1abc01918e50d5600c8c82868f00645d842f7803231da177c01917010b4e00c8ad68597006463d42c5803231aa160c01918650afe00c8bd6856f00645f242a180322fb214dc01916510a5600c8b1a84fb0064588427180322ffa136c019190d09ae2c4945884c7092c853424f875a0eac50a424ba28a084486d423580322e92111ca391602070c5c94203933256ca0f8c57323ee00720f4c6f71b39079e2f3927683bb15c43b985a283ab1cb4397801a839f35241a28a60839b330c0e6862f03760754511890d145e28dc51481f111d6073c51541d5837628920e7c019121a4a744b387e107aa0ec432c870903ba02fa0e6c62d0396073431781bb0eda162c31381cf16762d845ac8b55055613343288569253a123432c8aed0d2202bc136886c839f073c0e6890d0c5a18bc0dd8203054a25e40ea929d12ce1f8432c8709017e079c5758b45169a15b405780c10b062684328877c83cf00643f080bf253a19641ea8967121a07c41d881ddaa36016c17e814f068a20aa0eac0cb05622d044888dc8839f18bc0dd890d16a60734313890d039e0f545bb41cf921a1db414a80bf0b06) (q (ReplayFast.packedGroup 6 0x7c5118a2b074a080a108c189000602a4108846901124f6c28584d3000a007c1c782bf06c20d9c994829d04450afe05784b91ea10846001818b042203e414fc56f057d08ce2b5819b144628ac1d284850b061d0c1118cc310ea28da108c21103160a7c16883671e56289c51583a509d2007c1c7800309220bdc6618a370466199444787e5119a0d8451442f784460d845118203053a0012168c37f053f0e3c0c581c3015e0d9c5b381211e5508460c582d0840728ac19c80b10e86088a054c18b01520194048803d006e080c1c7821101f20f04168421181520194048803d0006062c2b7829f12fd080e05480650122000c101856f12fe13849ce4203803e02a457c8065012200dc01e8a0f06122bda054c01f000606240c580a90406084404c82f7069e104457c8af7078207d408f80f5000910461c780f9078210440578f4a88233f5c1bfc12106ce289a1a7c34f06fe0e3c1e080f981f228c21c7ca2f03862e221bfcfd9034e3d321a7d16715f20f0457b411f8b12047a17bc211003e080c0c5809905ee283c57b8af906130f047a580d324223e5217bc91f07960b46a248f4a8423000c0c5856f04220afe282829f8a12151438685a68423000c2b7801f0312062c01e82d1195a49ac9d081d9000a15142d3836106ce53c4383893d070a088c14e84f704222d040e18aea853b289c5118a2914560aa434e40a98006062c28580a903e700f40ec842a8153000c285818b2772000c2d4801f01521c340f940a986ce16a419c83610ee602a4119c2330386289c518827d8d6228da119caef15fe1ac457c40a984da02a457941f3a2f6462c1dd916a83b315bc364411f8a4614f4a5a9456822b1624285834f0969043e29f82be81f3070c5c540f58d8e4572054c1c317162e445bb841116cd007e00f800281370a7451f829f148d000e1b083690042062c04d800305dd026e1ef81d9003a00548fb80050a7a14ec08782f68007044c1ef8953071e077c13e81b30226077c0e381ad0672044c06687fb0fa61eac3fa83c5054e06240c58075056a1a8400180ad0e221c34383907f022a0c2407a8d4f01520dfc04d80f8822b062c19c8075046641f41668fb881eb074c18481f31f5a3fcc7f887850d32176443c86b280070ad406687fb0fa61fdc8e887b70fea0f14153872101ea1afc3c3898906fe18dc08f81150152000c1194423889e108a21dc44f08750216227808480d318a4034445188c201a203ec07d00d110e625d8068886b117c034441f88ba01a220cc41900d1107622d806888371164034440988ae01a2202c45500d10f2e2298068877711440344399887201a21c6c46300d10e1620e91748707107c21a4109820e04221c0c39b07310dd6224907a86c730541e543558712106a02dc5eb00b507a62c681e8868f1e6c08b42b783aa1e62138c34d06920d0c5e642218ae64acc01c8882839b17ac3b84131845e4c6206fc005274602fa058c0df080a0eec3b680b10dd253f4a2b93290ada229c03792650e26271c3b040df8fc204c413780df022602c426184d7039a414a098c221022604c4156836301621f8400e847d04fa254c1c283e9056e1fda06fc221022604c415680ad09c21ba42c6933501621f84388870d01be007423e818704fa254c28482df04e24f744d240df8fc209bc08984c301bd04c6110811306c602c43f0813104de071c0c6837b06ea0d620e6c2a1003104c6089836301621f8400e818d036610241ac40b1839a045c3f0813102260e0c0ef8d0b016207241a3801884431f840104131839a1f841c1813104410bee36584ac85cf120c89e42218af2044a0e6c58d0dd21db448682e71102073417d85a306aa088447a42fb8dd21db41738881039a1352173c7e1080a0ac437c838d07020e2c1dd879b05ce0bec365927723910b9e37c838107160eec3b686e905ce4ec4299871a85cf1db41738713039a50d22aac5551d9641bc06e8f728aab15547cc80d91e1115560798eac8a73070c3f98af689cb1b8c272441da026144c8d141ab83563fba1e8cf0502fe44e2122c6430aad057e083815f0de24c220b2c245066a05943368779020e4a44037871b06d223ca0b2c7790e3a0da41af83650aea0592122c1cd0a721c04020824525fe11c420e87010ef2516c99892ff00821c0438484b105321b5419a862707a2544ca5c83d304a6094433980cb0aaa13242b0855d234d15869128a808abb194451b45558ce615821e8c70924b60cd4083863b029200fc34789bd0ce615dc2ae857d0ab63dc2122c62f0e121c040e687790aea15fc3788327019208bc1e8810702820ebc36b82f504a626f412286730aaa348a2bfc5750ef205940b188f70ade1b6c23889368aeb0ed408181628a7315d41b4835f06ca1c3c0b283b50a7105960a281650ade1b722bac779137a15d229cc22f0a7115f60608b3a8aeb18b46f687790e2e508c19a81cd020e16a423586730762072ca3d80cb0ada02fc0b485750ac215de10c8a228aeb00fc29c8015133115b62c4856c8ac3156c068455d9e92156e26080e48a8f197c4744539820e058c081859b028114de32f8a4480f701ec03445358ef20bba1ffc3ff12a215d44a8867f0d0a44b228cc62300e2162492842e3a5e20b8c51544c98cbe198c52844a18a6a42b2240c447288206543604281832e257c00c417d8502) (ReplayFast.packedGroup 6 0x1324122824f110d09160658a4f148604f44cb41218032048412281a509d2051422680ff0226101c2648fe2848b03fc0898245080e19ca122c0190243289c1d48a2f04fa24e43f28a37111e1cd207fc2ff034a044ca5783d512ce02c451980ff093213a451b8a270d6204841d8951b1446006417e8145048a0d2c0a787031f5d126601189e5022509be089895307ee09ba171c2e3003109be00e826e83c317740f04281882e45fa135c6e51df50916519801902c6051446089fb1f650426122813f075e09ac14086092126042496b878302250a0617c8969050109ae122811304d618243bc94b8863b0c7483f426b848a1b3417c424582265074935824505b20b6c14086fb08e6142a122d41d022609ac90e8113283a15bc25982450ce6132424c890f02c5126624a91dd0031125615c907a848b126408940a38146091209fc13f022624ac51c413f822654dc00c8113275604fc49583af00460ed43bc947b06ca174c51483fb09d60f4c26443b9877228ac1fb95370032288c1a68573092a28dc1d394f10e8628e224ac1b7025204eca9b849487730fdc0db8129027654dc00c81c9077212545c843b987ee54dc00c81c917120ee4a2180a70ae61586a7885cf17250fde1fb882500290fde1658117022608d40c68561047b045c0c692f5047a0fdc0d483d3072a4c122b0c11325ea11d421b839505a503260648336839f35240e7427184e20b022aec9e317d505864cc956d02c115468c49169077645da299c55d145d1456764905f080a419a289cefb226a101489c4509a2d645ec2028f1081f303e457c45058b42245225dc60d0c0a182c87444358b6e10d40089260895b395c1c68e6c893701bc984895e825705ac80a8f0d02fe05e48a38fe10e2204ac3b2840289232d045a7953d1689048e2c4812329fa13840c3899485bf16249b182df09a5120e38880b28147028c2ab447d9e1a45a4202917688c71c1429044358b72121a207d1a5071a463a1e7d16f231e10d478a4387a01605d489a436f82b60a9637888a684e70f640d98113186e08da015c3cf0cc20a94015840f0d2616141b783ab10d6174c0e387d90de209cc93d43739fbe41ba16ac23b07ae48041b94293855e0f4c11d83b109360a4c1c3868f242a097416a94b088c3446c88383cb221d117e433808288bb0f5c11d933288b7162497e44598e1206aa22bc75d23190cfe7d08f630a263e5a160d30d05822f7419f8bce85832b2c160445388a60dfa22acf4b07963d3a229d517052a113a00ac0150ba5113e15680208823197c5f841c58eda0712102c233008e08121bfc2ad05562d021bcc4b7145d0d66a419374869f1c1420141238b1215bc2d384e127ee14142fa870d0dfe0a044e08122863b406c0b98f1285ef304c91d40a9815245ea167c2cf016503ce85b8f7b05ee03cc06e8f6485ef3afc0708ea6853f35a439f8200824710b49cf897f050104662b9801528ae174a011c02302322e2c5188359053e07c45558b47024614c2011c29f077a04641ac81f117162d1c2c582f700461da447e8b7d10ae2d6c1588515068e0daa17bc35902322e2c5a38a31053e07c45558bad074e14c43fb91d11a362e8214fc11917162be414f8baf01f228c417b8bad293a2e8217bccc306b1085e3bc8ae4823304641ac8647196a085c5d6411986b22d1c51882f7175a52bc5d782ab0232501c5be4119868e2db41ac87792a3e0d7c0818aab028a2be408c834b1fa90bde1ac877905ee2df4486835f02062ebc57c957b1112473c4de8e7916b50bde1ac8a3105ee2ebc4958af92af6224440e837917410bde5a38a310556501a14fc3a5053e2114518429f87be03e210bc6511741048e3fa91cf024507061eb81c08423177431541898cea217c31540ef8a4e11b425a40a98c1e46b200fc369000703bc00f803d085602a400181890316253c9ce80df03561c1c108401f8006062c14f80a9003e000c0c5821721010a9e4539456842f1c343b6895515f22e2c5a383e7175d068e148923b0eb64d52077c003031602a417b90810e1a062407780050e0e06ac234850906c24d8c3b681a305323ee483e905f042e13bc5a341a383160624001801f01520d841b380ef000a01d4153833907d61fd48e788e30e1a1c1c3b981ab034615442348b0d0a12177a153c36714562bcc5a08b6705560ea42178b88819b0334153879286232bcc0578b88861328ac5798b890b3a2e420d1ca2915e22e0ca4e8b7a8343068c0d0831085ef000c17b84771ef90bde054800303121c4438482f70b4e229c9cd82d085ef16249c382d18356001215fc7070b4d0a761db8260846741dc83383cb20bd084638187f0840722dc58940ef81de162408f899508da142a077c5890b52169c2368e7c8153007c0548aeb000603bc1018cc304462bcc19c874307460d9c577420395e60a9c57b833915fe15a41b08af10a720f141e340ef803e283c054c0a90112007c001818b071e084410180ef0ade0a7c9ed85a90a16163a077c1c3014e03bc0028233138e2e42119c0a701de00142e780b1044503be07c81c301de0d9c5b340ef8b06121426f81c30ad6066c0d880ef0f6a2e443dc8cc30e46088a101c01f071e000c19c8203000a0a7407c84df04650a761018005003e0e3c05480890006062c19c856f053a141c28293db06390a7626e82328407))))) (q (q (q (ReplayFast.packedGroup 6 0x6b41319055261e288a0d6c175061e41dc342906c81fb40347b1849f201d03ce0bb81ac8193470400e4055806a1794211880b0f1601540d7834b04c502a600e890d07ae044c0f883bd047615cc0cf801901e6032416a839f0f920c5c2748315123600140d981b90c920744025870d0e220bfc13480a9063a071c07e81cc83a308ec128828f03d907363888597039a409c7fd81731dad073601a85e500aa1f043e3867524d207ec2118ee708a243b20e3d05f1e0605cc80540a980960bfc134809508ba0194128893d01520e1407a84f70bc6071a0d9c01d0226067c0f883bd01920b5411d831707ae0e7c18a891b000a13a43e480f300320bfc134864928b616a4025870f27e213540d98065127a0e142ee80f509ee071e01a860303f6484c21141b3863a03f487881fb0cea217c73a91a5042242fa07ec5ff0c1a43b2064c01d01e60f5c0f885730a9e152406484bf0a05032639783970816165498180c9066e16dc07e86f10366112c1f141b3a4a211fa079c01d07ae07c41de8573033e03cc16a9303072e152415f833681e700741eb823b01e615240d9870728a506ce0cf83bd09e21cbc0d983970c120bfc19b833500ba109c00d85fb1982234c6e8893b0bc620fc74441b390ba0732079c01d27ba067c11d83d7077a13c4089839f062e0c540e380f30be249dcab98257238103ce00e823b077a067c18b83d7073e0c5448d82b309f24f74304811109e207c413281b30e2203cc04a84d5088a100a079d3dd077a08ec13281b3084e03cc00d41b3803a1c4ca0785a881e70074319842727ba0ef411d8265014e097c089891b000a07c400c83390ae6067c38880f3282611cc2cf81ab127a02a41c2831d0c7e11240e885d90d3217f43b1885f0c5619e42d540f3803a18cc14c891b000a4f7400c84bd1a460a1c0d9808f063a077c2aa80f303c207245c88561171107860e885ff0bba04b45a0862b07d621843fb92670efe1f8c27981e083bf39d451141b3836606aa0e3c01d1236001430483bd0476067c2db85c1085a2174389895b04be098405a89870882121c0d5862509fe0a1c2cf81b3867e115c0708378835302dc8e041a585aa4c0c1cb832c81b303645178219228e19445214113894a007600e8112831b07442f184fd2805060e461837706a5045e9e18492818b105c80640ada7ba18ec05940a1800e4eb203dc009000e00dc0624021a6c62ada00ec07b06f60a5401080ad07be060c08b82ad07be09bc0e383a3003a471c0d4407b80f610dc0508183803a1dea050c07b014254bc0d9801d0319028603d81a503be0a8403d81a501421ecc3fc95850041028608881a50142060a10bc84701b749b4315407b886e1dd40d2827501b601ec0d281df086e193c0e382ef061a0b4a0d2c1bd036609bc03d81bd036609bc21b80db0c9e0bbc16993bf061a008c66681c681b705ac06d84d9036610dc0d28775046d069606d81b30162063601083930349036e05881a9086e036c3ba811704de0084adb81c681b705ac21b80b10ef600ac06d81c7031a08d4ab18889239e10dc058877b035201eca7c853481b70b2c11e823480f727d4015c1470056036c03d80950ef23c520d6c26b1d75051e01580db003215cc495807b07660abc0a385890b4e19cc26083f5092a250c78741478056511412382af01b600649d5803f125601ec1d9819f035a0fd41f7848d0a920b5c12a87c9028e085c18a8162842f16a449584c10ce64eac1ba847328b6040c16e41ad8ce6130424a810726ea3c3a06dc2730055025e0c29472805710dc1f984750886025c3b78235005606a41ca818c805713341fb8269012e06340d681a90ca200ac14d407b846201ec00a837b014301e40d6407b80f601e411881ac80d701ac050407b80f601d410b801880f708c414a8075003201ec26b80db0f02032c9bf945d055e03b4975843f069e149a06dc07501b6135c22182af098603641628f6e846308c400c82738ef20462118c3b5020605ac0b1892b00ea0ecc118877907fa12341e98935048908c6118810300ea0fd4a2e816b02c624ac127c673048b13041ba4231820605ac0b1817681b303640bf8f9082ef236482a81771fdd085e00a835d269d025e3ba80ad275607c42038cf9012e328c065954f0816036a00ec01d04e506963518234803b044c227811304de077c00e837b07b200840c681c706920fac3fb91d12ac608d2090c5f1133d042627384d281870e3c57b40ab895a32f202bc3ad1a362244437881d11121f9c8e786510e4215ac0cd8485096e197c2c384cf243e16c473c89a129961f5c34684ab01560f2c288805701861e9c21d40ff81fe28a410b811281ff044c3bc8121145e03fc9d194fd146604241188019034a0912118ca39061a289a084c11328b215142b7836502124e92090c02302261de409083af06ca0fec1e9946305320424127801902360d1c07f8a2f0ce60bf42d484b10992032c24a823102ca3d7a17ec3c1012a0a7e82f913502fe3c0a127c12102260ebca8d83d326620a6497f84b1068e03fc51786730992032c7cf8231924604f2090c0ff05fe044c090933106d208c42b893eb1a020d5c1e9867309920a7c0e582530c5a288c250833d144d08c609080ff034a091451742258bda08c411285b7240509161b4811326620a6497f84b105fe1de4a2e829f0ce6) (ReplayFast.packedGroup 6 0x3f423684732672140c0c286ff0a460cc43278e6f051203d408484c5061103f600e872d0e5e21742a485410b4e0e441cb8195032e049c08e86ff129a07fc07e806f02a104760ca872d0e5e21740138b390e521c6492d8ed11212042207ec94d0c4607fa02ac01d002615241ce85530a9e15042d38505004e1cbc3968391072e217402a8195032e041c07e806f25221c6408e82fb03aa26b40a8c43d065e05a208ec72d004e0e6c394814920ca00fc13240fd832e06540838067129a011c17a814880ab00742a4839d0aa6153c2a085a70a0a1cb4397885d002611b4239805501fa39bc4698e3f1c56384448480f51a0d04265828a3b17b216745e940fd803a15242a085a70ef21cb4394872b0da648ac73b8e6f1c2203d46c3872b01b3036457540f5844e234a06cc41100bf070c5114055803a15242a085a70ef2009c39483970a9e0d5417a81850dfe148c3278e6f051206ac49e822715d6288c0e18308802700742a4839d0aa6153c2a085a70a0a009c1cb801300be11b406c835505ea00e407a92b10a46193c3bc86ff00a903d601383970d9a0bd206cc01d0a920e742a9854f0a82169c282805f08e6004c01383972906381c17485032731017e660801d0aa60e742a785490a82169c00c80131b0e03646a382c30a0a234c0b9817f0052358c70882e91cf6178c3888e6f04520794933886100be33546e8405f8c0618aa009c39d0a9e15242a08019004e0e6c394801301b2017c6a340d99b0e05e46604013803a004c2a9839d0a9e15242a085a700321414013839b0e5a1ca423980d9267203d48328c8904ba361c00e85490a82169c0e481bd01fa22943bc8b1681fb00742a485410b4e0fd408e8d4681eb009c1cd8c8904c9004e00e854f0a9215042d38019002603644af870d1a8e141c46040d9804e0e6c1ce85490a821ca42a7805f86e205149b88264802700742a485410b4e1de42a9839d0a9e141423684730026351c0a294a10a06041c08486ff0c9e015617181aa8027044499c88c0801b00742b983bd07da00741de81f100be3acc009800d022601541b5934b003a0ef411d819f02a207c4984800500324c4c0d587a102e6358a02ac01d002607c402f9309077a3acc00e81f100a9033618580c880bf00740f88019003a07c4089800d03fa0dac031806d01e5004e00e83bd0ae60fb400e800d03e2004c003807100da12bc2694013803a0b84006801309ce041c02f82070de200742c4852480bf00742c486210c4614aa02ac0f30031003606680fd02be017c079801d077a15cc0dc80b702ee07c426d85890b4e017c0af80fd02ce03d402a8113033e4964981800d26e223b437f87050a0606749ee80d91da206bc77f40cd803a03f40bb858902be017c07a8055022607c41de857303720fb42d285a709b6029c05b84b109da496498188ed0dfe1c1428191ef082a06740668b41168a0e9c35b40cd946e2e445d38b4d099a01e40664177803a01540f881630226057c02f801902ee00740f8801900aa044c00289fb029e19c45b281c9069241520bbc177033a3ae20afc01d03e2044c02a836a8257072433840fd803a07c400c405f803a01540f883bd01fa04ac0af82991d66017c0328198833b09c49864199803a07c4089805506d6001407a8019031a066436a9355092a067482a81a313f61d7a0d1c1c916ee2e4c1868b66833b073c16081c910260d341a491c317b106661b582890356073c0e482c0831b25e400e415f803a0ef42b981b9016e03d402a81f104760bdc4e483db052248acac688ba828701949dd412b803a015407e81f10ae6162408b8039095e148c0a19322822f00741de94be81fb00740f883bd0ae625f456740f580aa03d400e81cb0c3e18543b9811303e20dac38d40f5803a072c2e0954f0a5215cc3b98bbd299a07c400c8055022603f4033870f0c26217407a831f02c503d62938565000a1e8420280f481fb00740e585c10ee653ccaa78055022607c41de823b01fa0dac04a840b0c5a045c9fe871b04ae068a07ec01d1086553c0f8805f0a5d015600e81f100aa0af4aa7959080ab00741de857300aa0fb2054c4cd1689019e23f83e280ab00740d4801d07ae07c41de819f0152069400e91c1003a0154054806701fa13a40f8857328a616a400c8545281e140c3808333291a0cd40cc4055803a02a403380fd09d2067c11d83d7077a13c40f8871b0e3a1bbc4ec850104860c9c00c948d035a42041c3817500aa3fea07ec63b28461c72033c01d03e203f4981814d0152243411d83d705fe0cd40af93950e161c140c684f910b2116c9848067052e18440ce925f00320864095907f20fa40d48138ec920ce182c485412b825606be5a286511699063600e87050e160cd4274810704760f5c08981f113720014984876500ce0a5c00c81e7031a066610c829f0332429c813817f1dad066601a93e2831b1454284851308fa0f4410c829f02fe15741cc8f131dae1064325818c82bf007419a83d703e20ef411d8573033e057c1978719072e140427d82cf0b3e06e424b855725320a5a0afc3d709e20c9c0af92cf073e0664037894900b903f600e80a9033e0f5c1de81f106660cb4382839705aa13a400c80c9130e03cc04a886908ba0a6412880fd035a06bc02a902702ea3fea0d7c38720bd06b68538055226903f6234847301fa)) (q (ReplayFast.packedGroup 6 0x69623690b0812f04bc426405b830e05e40d284e112ee25fc13a8097012100b60c3802d034a25dc9ed402da83a016c129803d003e00b485990a504b21b14008809101d6018c7fc908f043650ba12cc25300b600b4859847301da42d485b402d805a094c00f9138805b016c129803d02d645d412c8fdb030a0a1c806825d08e64f6ca1091e900c63d3c8bd802d21cd0966129805b22ea00f400f81111c5a11cc07691730d0a45da129c03d00ca276a126c3a5085d08e6382852680230024008809083b305e40ec80ab00120b220f7c4b703a3130c517418b941e55ec44a87ff14563bf451c413d89c209d2090ca2f119209b41e48a230552225c51b40ed83a20694090829f04ba09bc0ce80ed0166062c0c282a503de04f400e897512c6087e1bc82198972030a09ec26f03a203d411a819d0c8e04f4109ca2f148a290c02b8a10805b00b418087ec83df074409081a5053e03b40598185054a061c2728acd0a8203d4126854304b20e7c1e185f324ee256c9018253031608d40ce864704de0f7414880bb03de082c517821f0fd6088a105c37f12f507be09e80bb043228ba076c147046a048412e8255030e1c44382826b0a4206140ad81ef04a6011412d820b01da03ac51789830176084c10cca3d079a2912109c4b7042507be0a3870504d6056c09081850e22189c0ce864703de28bc11a825d003a086451f83f1148907be0a38711046a0974323801d043204f61bf84908243051c090870b03de097409e801f100a191c0ce823504720a5c261801d06fe258c248429b86060d4214bc26f145e288c1118639145508e6402825d003a25d483680a9144507be09085ef03de04f400f880503a203d42a1864704de094c16d819d046a08e44ad9277056e0f0c10f829706fe2a9c111429787060c245098a22824307bc09e801f03220694090818704ba145c0a382f9052e00ec38c851f06450a5e0c3829683df04f40c3814704ba07bc14bc70526ca14820f7c1a503a203d4614813d003e064409081ef0e324db414a41ef827a007c0c881d1034a048407a84790a3e1c646e785c8827b063c0cb815b03de0a841518367034a0744938868f0be235d4a0e833901ea1564323826f033a08d432b92770c7a04f414c82b1052e0f0c14d80d70aaa039433f854b01b10a6e13683c7146d04f60768291099209b41b1829b1f1a0f1c09e42a3832e1c440a342a1832e120c0a3429f808e49c214dc2a905462f2c5e18b0300ae2f2214ac29522c645742049166852b0a548b983cb230d0a561dd841f22e9007616f801c8247048c00e41198232007208fc11f00390a4ea84801c81df03bc00e428f854e0072143c4d3003907660ec801c83e707cc00e4275a77200720e2c1c5003909ce28c801c82cb059400e42218442007208ac1150039043e087801c84e30c4c00e426f915e0072135c4b5003909964e8801c84c7536c00e426193ca0072081c1030039097e40f801c84bb142c00e4255897a00720eec1dd0039093e4e3801c836f06dc00e41bb837600720f8c1f10039091ea9d801c8487248400e423d891a007211dc425003908de48e801c846b4ca400e423186520072108c5c70039081e36d801c83ff264400e41fd921a00720fdc8510039079e49a801c83c326e400e4041808200720efd45b00390756a8d801c83a34c8c00e41cfa99a00720e6d4430039072ea2b801c838f53f400e41b9a8a600720d9d48d003906be661801c835b4cc400e41a9a56600720d2d3250039068e3a4801c833b4bfc00e4199a53a00720c3c589003905e62b7801c82cf162c00e415f8ee600720a8c76d0039051e2d4801c827f169c00e41278b4a007208ec5a1003904262cf801c81fb15cc00e40f58ae20072040c2e5003901563bc801c807f127400e4027a9e20072009c05500261ca43958027001a02043e5958d0525009e00e854100260fb40dc803f073a153c2a481f10032009c1cd872901ea0ac412f93710102102c981872b049d03d600e85410a92545202ac01d0a9215042d38779003a03d40098549073a154c2a785410b4e14140f8805507da009c397839b0e5a1ca4158885d01fa097c63e9371081503d6009800d243a03f202ac01d0e561ca41c885490a82169c2a9839d0a9e141400983ed037200fc013839b00aa03d407e81f104be00649b89303081603ca07ec081002503d6158800d01030ee46c3405590fa0a640a3813f145e28ec5218537075624c2009c01300aa00742a4839d0aa6153c2a085a70a0a007c394816b0e5e1cb442e870d0e0e0d9c07a818701fa04240408e6f1982047439288d2823b009c2a985490a82153c6d48d41059a392a040c72f0e56128c6608e6f107e0204315886124ce104c46940fd9cde330411488d281eb007407a85490a82169c383839d0aa6153c282872d0e5e21741b4801f06c2009c4ca818f0c9e03f408e8e6f127a08a43d0411d803a15241ce85530a9e15042d385050e5a1cbc42e802726c639d207ec01d0a9215042d3864f0e5e1cac07e84a31b0e1cac06c8e7681fb1cac03381ab008e10c406c922b1ced03d600e85490a82169c383870d073a154c2a785050e5a1cbc42e801f02d6009c09185030a0e193c23281871cde24f43d087251c7d015600e80130a920e742a9854f0a82169c28280270e5e1cb41c88729072e015459c877910ba) (q (ReplayFast.packedGroup 6 0x4ae43ad86410e3a0a0c2f64017812e051c018800303220ac400284d508da032c05c84770e3a493ca11801711862cea04dc02700620ac408c809702d604fc0f380d300be069c04d82a92265026e06581e700620ac404d810c81a7130484440b980620ac40d5828903f20f8404d40978022072c219898a806306741d88055032e135423b8089006252b404b81ad002a007ca1f82af0ce6080406580fb021e13040aa80d3017245620aac6731f3d043e38e942312ea15f47b840fb832e007c0d682af287e00c404b801503220c64ab69081019619cc2608f9f01a719cc0698f5c812f00c400a803280b3032c339855b0d7100c60188369040900c60cb80310116007c008843300aa072c29e828702aa208412f818502b2067438e81ad25c2055c37692030ab21aac14c84b1021e01d41d8921d081a07540658059014a0e2c04b80a705e6173459e857d169a03ec1d594b30f5100c60cb8031002210cc0c3817909c2071c70e8293030a4c52018c031032f0da40cb403f88ca00fa0cbc195032e06740b284d4840b067426a8bbf032e05940ca41d183a205e41b387c30f1a47ac239812683a31e3409c836703a107ce0028237017d004e1c4801280bb02cc02e8402839b004404a4087810e4392021c0430399046e124811b047d07ae2be8a2283c715a42b18a8483b33d5c2448f4e818303045ac41d1832e00f471640d98166036414a413394e22e4451f821d14a903662198010813309bc00a402d81b2051c12e805502be006404c81f311ae10e4099802c835310e422b41a780c6005400c412b825627ea0d2c14f0ce22bc44718747004502ee5a081c9153902e601b810f017611dc05c857d1ad2025c2e8418980aa0ff20adc601056103fe0de8afa81db06543848711051d03ae8c78f15083645fa070c0eb01c203b207bc17b1fc503b68db8681225d03ae8d980e181c219e4343913281c346d433e912a81b7446c77a841d221d02ae11792bc80bf2bac02f8b4081433b2483b845120bd017602e80a124c5017606d844500ba13840c381790156155c21a842d0ee2001c0ec40dba51a10a404c842b0b6e078c20140d9887241b2048c4d50339018e32f822280b72bfc5c88ba7074a0ab40e1842e80b3061c121803381fe283a018c1b300aa00c426a81148063093c0d98099002210cc019803109aa03b400d8550806713541374031802210cc04c8233030a1c2c4aa8022803b40e481b8679207500460198031002200740f78187024e067407a80ed04de00b600d9188803b41b4076868520f1006e2998539061100460198031005a004400d80ed22e245948308187024e03d4137819d043214ca00dd365030e00cc018814704ba118a008c187006600c4016814704ba0044237805908f210f40458187024e03d42a1854104aa03b402d801f00360644075851f01b2018c0ce837f0e324fc48f191ff134e348c142828b003a024482340d984aa032c04b83ff046a19ca04bc251130502460709112803b3dcc7cc80f71f15006e0a380ed030a03bc00d9345033a0ac41ff401b80b2024423c843d011603b4137805b003e006c0a4956d243a00748c3821920ed007651784b71155006e0c28187024e03d42a1854104aa03b409a82eb05b209041cf83d309ca07ac00d8d23050a0074031ca2f096e14cc8c8401d84ba0074076801f06fe082c8808063222502460c3836f024d01660c3812706de03b423c801f00b2147c0c3812701ea097400e8091228a42e4876820d00c502468c8913f12c643ac808830117c219445f3406383a2122c80f8b3f060243ca02cc25d003a03b400f9187228a42e487691a3233a083418183f8802300cc018825d04de007c36280110122548400e95110076064402c851f26ca10e485b913f21d60dcc0ad4059828e09740c385210e0a45d2019c01f030e0184032808900c60a1c362853d027e00cc11c9174806744e4873825304362cfa018c01f0066022c01b803b00721b140188fd1214e06a402c913926c6189c82a8f450496069c50880d324223e4202cd14526ca44e2018c01f006600e40c880370352022c362803b02d6025c9b1851f26ca036406d803100b243b40adc20d160e0c0c8d1415780aa1c6a02cd077034e3d52018c2c7044e00c43e287ef00b2055c81a829b20fd055e113805f1389036e06d82271fca194c7e340db9fd23f24181820d167d03660d48f3d1f82424406c81a7204d036685c90bd04360c0c5834097807642c401c8fdb20ce022c01b86c5012e223406d80d9034e3d3a06dc20d21cd036601c803703522baa04bc01f007200dc0d4808b007600b4102917508aa3f6c85881a700b3089c5754033812211b423b805922ea00b48ae816b003e061489c80910bb63f6c019809721ce180c10d80d9094e42c4315886110c6491c3f7842309de45ec9f882c306a20c0c8bf86ff22f903662ed80da812f0614048815b003e44e47ed85db0342496c90193f51ad202042fd85b722f2025c858822701b600c204bc01f005a44e471f906700b607b40ab921d076e0364116824f0e32443c8f1827e80b300b4048847708da007c0c881a52846062404b80592271025e04b8090831306248af85e1230106262ed85d922c1016687391750c06086c806818900b10696048846d08ee06948ba846d003e025c0979139044e2cfc129c8312019) (ReplayFast.packedGroup 6 0x54928806f0042006c02f4009802604240a8815f023a189c0018007007a11940298051006210fc097800f06720d9c38381230e1a018c323958d009a07c489880250aae01acaa6809f0522002402c8363296228bc0998a3703c60f1a012c0030c4e153428d818f02160094022909d1832177410b4063807a001c21f810902a2057c08e862700061194029805102d601fc03080630a36025c010400f802604240a8815f023a000c0b58627032a1b4428d800f00fe0184031c097209218fc2514061a2120274868400f8c8e511c007804d0aad014e9b180710c464c4c69c934e80a3000c77a403d8006135477a838d22210046301805108be18aa003c0030c4e019c00393dd03a25072003d09d0006189c06d816b1dea443c114802900a650a4041400380c612c4008803d0006001c04580d9088e118201ec03d0007018c258801f00e638b404c80310006017c82240038342018c2588011000600b40308063003e004488d90ff12f6089c84e867f12ba187488f4063803e0044018807d034202240459111005a004c04d90452236018c00a808102a6017c4bd8227065642742068719064a0bb49f8408180c600540089045003e00c4040897b00bd02060319045005a01f4044803102d6496c6b493f50102069c88f406383e2007c03988050022411403e80890062017c4bd820908f64fd40f48063223d026e00f90fe80fb1354888401183de2efc8884003816611e401884330022000c989897a80e706140164069967a2cfc57589450fee1edc4d88b4480b701bc0b4401b803600b40ca805b0e221c3c0a3847103bd016e018802d032a0d84002801b04c2088c0318069113e1e442c2818f026e0d9c03e805b00e6222a02dc02d003601f4018819506c20014130822300c601a444f87910b0a016c039c43300e501f6018821e80e712ac24280c280d32cdca1e8b7680b7006c130803100c6088c016819506c20d9c19c818f080619b40098e7500b6369438386a526960c849aa82711332039451582a90e8644cc1d0827e80b700c40028385127a1c4c114815f0149006e016819506c20d9c19c818f00621c9c02d806900e601f4033866d0d8610c42db85f11a7208c400d85aa80fb00c400280f909be1c9c219936324a64eec2c1823b0446018c391807d0962030c24285630956208c3c887af113e066ca1e8af280fb051c2a5815f098609b43a183a7146d01ce465804509a2222a034c031000a00b40c781950e12502c3168d3924a224f427b820f0f41016e1b38727006203e4002811106c20ce402d87092816226449e87a1041e355427b405b80d2137c0188f0b00fa283c51585671452289c15a805b0d5601cc27a405ba342073c13e402180b600b40188195031e028404d806913be008400290770e1221640d54021805a06541b080ed0042047a050c02d032a02840568123005a06541b08031000a034438880b9028d034655b9363204e06ac83b82290e0e3b3a056c261005a063c09b819506ce502c46594b1245627da050c02d032a0d841b38339031e00c405081870162093c076811f26c62adc078804504a207c40a4812109ce1e044ca80d0814300b40ca836106ce063c0188005002a1c9c05080ad0172034c55b9423283a1c4c929806681a74d2c9b181aa817311ac22c40ad8e0e06ac92893130b6e232c09640a1828e02b42108b0a813700b40ca8367031e028428a87110e1e03b444c811903be1c9a02dc05b02a2420203ac25d1329016e016819500620ce41b08b4111c6288cac287f5239e2da45a7402d805a022c00b80750062057c0a8805b08ee4f54382809901de00140d580a500bd016e04d80b901a607c400b815102be007c0c8811100ea00c407082ab021a2bcc1558af7021e2c0477e805a821f1fdc8e88d4b00b5043607d8ba70d7e0eb43db87f7171227841f440fb899a02bc8df82ba81c328bc507828d17220f9c54640d3802e057c00f8191022201d401880d3002a03845178a43051a2842070c0e117d62c24a4e8bee81c30ab45a2824d15d5034e00b815102be00c43788b4111c607c41098b450d46080a05cc031017207c402f40a5806200540b581ef034e029205cc01702a2057c03a81f103de00c403180a5814a0c2204dc02d01de007c0c880310e32508c0028015017211b498981ef0136258c02f8b3f20fe3fb4182905281730a241c281ab127a089c02f402d805a10cc008939c8137007c1994097806207c400d402d89aa005c0b580970e0a00b414a4097806204540d48004802f00c408c801700ea051c258809b08ee007c840805f012e059c10881af037219640528b91023200c402f80c30ca20844334871d037607f40eb94ed0d960892052c0c3055202944208a36814b1eec443805a812f046401881470962420402f8223012e0aa45978647003603d41df9248812f051c04d809708da4204018811900c6017c0028a2b023200c41558309062203d405283bf2492095c89140a581ea07647ae83bf0295026e0188097273a0a0400240178062046400b805f013614fc1588003012e00140a381910072034c26a808908da11dc06580b901c2493c0c188c3024a04d4206825b0149034e01880030322051c04d817901ea150c2a0809701a6001200bc09b02f203d42a185410062000c04b8005028e064400b80d3934602e40fa86731bf2)))) (q (q (ReplayFast.packedGroup 6 0x1545724011804a015401440018002005402a80112355005600a80010062059c26083d30042007c0158000803f000402a8167003e5174260401f803e061c0008025005a27ec01881630022405a016c001002a067402a8011030e0094018835f02061e7c01082b9026203dc01d88c11fa500ae01583b30311004600081e700220424a2e401f802a061c00080251466174c07f4015800200bc0ce4011833a00060c38001002a059c0088a0f15e62c041e4943d11461ffc00b8845003e2bbc40a805e803f059c0c38001002a00445808af3141e0ab400b884509862cbc1a38538802f0e8c3dd834715dd00460088167147228aca1e88a30ffe0f2400b8a37068e289c40a8a22802f00440b38a3900ae28ba008c1870002005400883090022061c0008015068e2d9c1888263004606c40c3800509be059c0088b930e46066c2bd87bf0f9e2e22008c2ad03860e948e38011038600040b38549002e2dd41a38bbb076e070406784c116c608543ed87f704ed005e0b381c3002e1fdc30c9584802f0e940e181670f6e1d645d44011874a070c156816711c6123c35187f5239e50f45d44009805a0652003c01903de252a000c1870a76151400f8001001200d400d801100de1d94200930924a214b428385b70b8211943868007098d004600f8001001200d400b8019002204240209080802f061c29d854501ce00dc281870d002d00d60048001003e061c29d8545006a4e74073846d12fe0b3a01ac0090002007c00c8187093600d438e810903de0b9a01ac17d0a0202cc08492b68013000400f8019030e14ec2a2861526ca4e1c23392510a0601bc38780f28003007c00c8187001200f41718001006a08bc01c804480030024000803d003e00640c3804712be1204360925124a618b438c4047801200f41718019030e00140b38339194a0d6c0d28fee807b00f408483b9210100f60c3801f036e04a43b28019027600d407981470e22004201ac065011900060048347003e09cc00c8187000a059c00081b702520ba43b280f3273a4d94073846d0b7a0ccc0f7900f0256003a000c009003e00640c382e3000208bc65292b106b2257a000c00102de0ba42764001858609cc0c3939d26ca039c23685bd1ada051c83f85fb0e1a41dc98d905505e24e644b687811ef61774315886110be499c33a81e5000200d40434009803e00640c3803d008e0b8c0a2800902de4c6c9ce846d0e1a051a004c04705c600f400f8273030e08bc0b1883900de4a44200944124a2170c2db862d0da6057c0a3871b08da058418d93f102b6002435c8a22808f14ec482803d003e09cc00c818702ce1654aca930924a24eec22380c70b8616dc369815f29e648d40a3825708da0a44122403d803e061c023803d0b2a4c249289253088e18b438c871302120042023c01f04e600640c382e3028a01141178163107201bc9488401288249441ac85b70c5a257c0f6871306362adc084815b01c6288a022c18702de4c6c9ce936508da004201dc1870a8a09d44af8473015500de0c38358803f07bc00f906d005f0424840401f830e0b8c0178037021200ec022822f007a3a940238ccd003e222c2df4047808a061c171803d045e0ee49814045807600dc0848019008340740b98f1480770b8c01e803900320b8c01b81090076061c002816701924f4480e817502563e8c8a6917f27ae0d6c25481770abd00f629d89048077061c29d8cd1120900de0c38005028e00dc383871103de115c1ac8402806f006401b817b02fe05d40f781871fba3c1c668900e806f07bc89e402f8036061c002802f082e44e2017c01b0032061c0028175005e02ac062402f830e001420b83d0803f02ec511400f817e003c4fd827b029e238c45b8b82802307bc00f803d005e010401b808f008a037c4b48010806f007c609853b007a006c23c85bd059e050c1398017007600e401b8055036a0dac171921b1b7207ac7b74041803607bc00f803d068e0d6c1b280bf008a11a40328d6d04f221c44ad8040808b115c383918e805f07bc00f8019007a02cc201894b04e618244ef80110a9600bc1ad8b3f029e403a017c0b3003207bc4a58047033a288c05d8045005e444400682b0808b05041b8878101ad007e018809906c20d9c00f80b308064f749b181ef0a96017c0188b411446114c034403d83de061c03a918e805f00346b0401b805e00f426a801b0805010614e836a807b1354017805d273a10cc0e6802f09aa0172017c7110365005e00b846d028d00a680e802902e205d47de402982da417200bc029002e0254014c4d501d60f3c014840f1e2900a69c382072519009601880188017002c01b82208043196417181990042197c51c81bd1601008632f8ab28037007c04a4011800a010405f400f8ce22e32004c2e3156d001e13186568007189c0b58003000e00f40288009013202cc00d8021213a30642ee8029004a00440074025a8560212010d3dd009217e4a0e836727820edc0d1813903fe1e9427194dd00b6064a00dc0030c4e0024059809900a2001c018936304e600bc0fe81dd213a08a402f91110d0a02a40c58a42801f432c06e80e91f02099c79f40098012000c003803d08ca014c028816b21ae027488640098006001c01e846500a601440b5815f0012186c4ad80610cf2442c04e90d2801300f400380310012) (ReplayFast.packedGroup 5 0x4fc01381ef0026001c00d8673001a204400281ab0e0e143a006c00101fa009c0f78013024e13540f880190016006c339846d0489002e0f8800d00164f9a006c1f103de004c003800d02c6240400dc19f00350036000800901fa067c0f8801f077a032408b80b7020e033400e806d0032049c26a813f03de004c003815d2b52003423f88350c4e21749ab837f208a094412b812d1a462cfc5a086591bba46e2006c001022e041c066815d019202d405b83bd01fa049c26a8027033e001c02184710e3214742ab8381090e16e42188ccd001a013a00ec001001201b40258111014e053400c813f004e07bc009800706721c44383806720fe00840ae81fb0a4226dc2188d7509ba04b4915837f167e2d0425d91b90f5a1fd43fd857d003a1eac13481d303ee0c1c08087cd020a01dc05e874a804300040b18ca506360c542ca84f90145007e0378117020e0332008c0090cbe161c24280110c99005600484c3002e0054010801f004d00860048bbb160216745d44015802e001c1848009002a211200fd081023a41b200bc001002d00260038a2b0002002400bc0f502be04fa004c017003207c45078a2f146e352c44491cf107628bc51b8d4b111e1f9400f8009144e0cec15a897304c2008a004ca2f146e005c00c8367001209840a68023004223ac5124021816228cc0cd8a2f038a1b541be4017945e28dc6a588950ffe005c0df89b51445005e5178021118a287c6a58889112a473c3ff8017142e0f141a183e50552284200bc1fd002d00860c68a39146e0604517401f83fa28a200dd2010019005ea1e8a20802b0e9400b400b80f6002a009c0131b01004632f84cd0ca2173c06a8aa706da221a001c4cd0ca215a415683a71a96221c68f88950cb21ffc57582ad012614c400c80030562091c58083c9078e20541a08aef03b62bc2003c007006200441af816300aa006480e83450002015411e801106be00c400c800702c640740f99081029e06f457840078226000400a803100aa006411e80070066046c2be80c100f20aac11f81bd01f5001e00080cb002202c4339803100aa08f41b2801506be001c115801b1f3e151c26580af1e49006e3398145099223047af40078002004405886730062015411e8365002a05147cf8547099613240578f251912001c008811f0002004400d803100aa08f41b28015028a0064236816e802b0004008801b00aa099400a933505261c0c23281e0802b0004270805504ca05e40088365003608f4018816512c204f4381803e8023000402a81b9000201540488025047a00c40088165003d0046012895f002a00c49808010803f1b0428692b6802b)) (q (ReplayFast.packedGroup 2 0x2c008846d09da00040f88019001603f409384d5000a04fc0138017000e003c21f899509ce0332007c00f1fdd00460008015001603f409f800700221c1ca5a82d08023005400281f1003203f40138017000e0034008834320a900465c28b7b00222e0a006cb91172600445c440058002002c0f8801901fa) (q (ReplayFast.packedGroup 1 0x140f883090012000400281f1000e030c00b81c300062bfa002c00705c6005c00380fd004e002400c81c900190006000801501fa07c409384d50032) (ReplayFast.packedGroup 0 0x380170002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32880 : (runProg 6 (evenMask 217) (s32880,get4 s32880 0) p32880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h39 h44 h56 h64 h72 h79 h80 h84 h86 h102 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32880 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R Z7331 u64 64),(R u1 Z3 1)⟩,⟨(R Z983 u84 84),(R (R Z4735 u72 72) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1658 u80 80),(R (R Z5388 u84 84) u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2578 49),Z6480,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z164,Z3856,(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),Z164⟩,⟨Z1180,(R (R Z4875 u72 72) u102 102),Z1180,Z1180⟩,⟨(R Z1869 u108 108),(R Z5760 u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2847 56),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z379,Z4148,Z7637,Z379⟩,⟨Z1368,(R (R Z5072 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2182,Z6102,Z2182,Z2182⟩,⟨(R u124 Z3080 124),(R Z6838 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z590 u44 44),Z4420,Z7784,(R Z590 u44 44)⟩,⟨(R u93 Z1484 93),(R (R Z5253 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),(R Z6320 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3320,Z7095,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R Z7398 u80 80),(R u65 Z32 65)⟩,⟨Z1001,(R Z4767 u72 72),Z1001,Z1001⟩,⟨Z1735,Z5580,Z1735,Z1735⟩,⟨(R u113 Z2616 113),Z6536,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,Z7509,(R u65 Z233 65)⟩,⟨Z1209,(R (R Z4924 u15 15) u79 79),Z1209,Z1209⟩,⟨(R u39 Z1987 39),Z5958,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2928 113),Z6726,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z478,(R (R Z4202 u15 15) u79 79),(R (R Z7671 u44 44) u108 108),Z478⟩,⟨Z1395,Z5138,Z1395,Z1395⟩,⟨(R Z2236 u108 108),Z6140,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6880 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4496,(R (R Z7820 u44 44) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,(R (R (R Z5278 u15 15) u79 79) u102 102),Z1500,Z1500⟩,⟨Z2475,Z6358,Z2475,Z2475⟩,⟨Z3373,(R (R Z7156 u44 44) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,(R Z7423 u80 80),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),(R (R Z4792 u72 72) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1801,Z5642,Z1801,Z1801⟩,⟨(R u113 Z2720 113),Z6578,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4015 u72 72) u102 102),Z7552,(R u39 Z310 39)⟩,⟨Z1304,(R Z4951 u84 84),Z1304,Z1304⟩,⟨(R u39 Z2039 39),(R (R Z6004 u44 44) u108 108),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2979,(R Z6780 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z506,(R (R Z4229 u15 15) u79 79),Z7708,Z506⟩,⟨Z1418,(R (R (R Z5197 u15 15) u79 79) u84 84),Z1418,Z1418⟩,⟨(R u109 Z2316 109),Z6200,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3202,Z6960,Z3202,Z3202⟩⟩,⟨⟨Z790,Z4548,Z790,Z790⟩,⟨(R u93 Z1536 93),(R Z5330 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),Z6406,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3488,(R (R Z7208 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R Z7447 u80 80),(R u65 Z116 65)⟩,⟨(R u86 Z1144 86),(R Z4838 u72 72),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1834,Z5711,Z1834,Z1834⟩,⟨(R u56 Z2796 56),Z6614,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z362,(R Z4058 u84 84),Z7584,Z362⟩,⟨Z1345,(R Z5027 u102 102),Z1345,Z1345⟩,⟨(R u109 Z2110 109),Z6056,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3026 124),Z6806,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4264 u84 84),Z7738,(R Z560 u79 79)⟩,⟨(R u124 Z1449 124),(R (R Z5233 u15 15) u79 79),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2333 45),(R (R Z6266 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3260,Z7057,Z3260,Z3260⟩⟩,⟨⟨(R Z905 u22 22),Z4655,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1623,(R (R Z5354 u84 84) u102 102),Z1623,Z1623⟩,⟨(R u49 Z2530 49),(R Z6446 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3543,(R (R Z7273 u44 44) u108 108),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z7349,(R u65 Z20 65)⟩,⟨Z988,(R (R Z4742 u72 72) u102 102),Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5403 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),Z6498,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z176,Z3873,(R (R Z7485 u64 64) u80 80),Z176⟩,⟨Z1193,(R Z4896 u72 72),Z1193,Z1193⟩,⟨Z1931,(R Z5797 u102 102),Z1931,Z1931⟩,⟨(R u56 Z2856 56),Z6664,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4168,Z7647,(R u65 Z440 65)⟩,⟨Z1380,(R Z5077 u84 84),Z1380,Z1380⟩,⟨(R Z2186 u108 108),Z6114,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3087 124),Z6857,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z599,(R Z4436 u102 102),(R (R Z7798 u44 44) u108 108),Z599⟩,⟨(R u93 Z1488 93),(R (R (R Z5259 u15 15) u79 79) u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),(R Z6326 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3327,(R (R Z7111 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,(R Z7405 u80 80),(R u1 Z38 1)⟩,⟨Z1005,(R (R (R Z4772 u15 15) u72 72) u79 79),Z1005,Z1005⟩,⟨(R Z1759 u102 102),Z5593,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u56 Z2647 56),(R (R Z6542 u44 44) u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z249,(R Z3975 u72 72),Z7516,Z249⟩,⟨(R u56 Z1219 56),(R (R (R Z4928 u15 15) u79 79) u102 102),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u39 Z1996 39),Z5978,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2942,Z6736,Z2942,Z2942⟩⟩,⟨⟨Z491,(R (R Z4207 u15 15) u79 79),Z7675,Z491⟩,⟨Z1403,Z5143,Z1403,Z1403⟩,⟨(R Z2240 u108 108),Z6148,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6897,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z693,(R Z4519 u102 102),(R (R (R Z7826 u44 44) u64 64) u108 108),Z693⟩,⟨(R u29 Z1506 29),(R (R (R Z5284 u15 15) u79 79) u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6368,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3393,(R Z7166 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R Z7429 u80 80),(R u65 Z71 65)⟩,⟨(R u86 Z1125 86),(R (R Z4817 u72 72) u102 102),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z1814 u103 103),Z5658,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2736 56),Z6588,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4027 u72 72),Z7567,(R (R Z349 u72 72) u103 103)⟩,⟨Z1322,Z4985,Z1322,Z1322⟩,⟨(R u56 Z2044 56),Z6014,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2986 124),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z510,(R (R Z4234 u15 15) u79 79),(R (R Z7714 u44 44) u108 108),Z510⟩,⟨Z1425,(R (R (R Z5202 u15 15) u79 79) u84 84),Z1425,Z1425⟩,⟨(R u109 Z2320 109),Z6210,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3208,Z6988,Z3208,Z3208⟩⟩,⟨⟨Z794,Z4584,Z794,Z794⟩,⟨(R u29 Z1557 29),(R Z5338 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),Z6414,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3496,Z7221,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R Z7457 u80 80),(R u65 Z126 65)⟩,⟨Z1148,(R Z4847 u72 72),Z1148,Z1148⟩,⟨Z1848,(R Z5719 u102 102),Z1848,Z1848⟩,⟨Z2828,Z6620,Z2828,Z2828⟩⟩,⟨⟨Z366,(R Z4086 u102 102),Z7601,Z366⟩,⟨Z1349,Z5046,Z1349,Z1349⟩,⟨Z2136,Z6068,Z2136,Z2136⟩,⟨(R u124 Z3031 124),Z6812,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4278 u84 84) u102 102),(R (R Z7749 u44 44) u108 108),(R Z564 u79 79)⟩,⟨(R u124 Z1458 124),(R (R Z5237 u15 15) u79 79),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2337 45),Z6278,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3293,(R Z7070 u80 80),Z3293,Z3293⟩⟩,⟨⟨(R u86 Z926 86),Z4670,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R Z1630 u64 64),(R Z5363 u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2550 113),Z6454,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3575,Z7281,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,Z7371,(R u65 Z24 65)⟩,⟨Z993,(R (R Z4752 u72 72) u84 84),Z993,Z993⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5526,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z6508 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3877,(R (R Z7494 u44 44) u108 108),(R (R Z190 u72 72) u84 84)⟩,⟨Z1197,(R Z4905 u84 84),Z1197,Z1197⟩,⟨Z1943,(R Z5810 u102 102),Z1943,Z1943⟩,⟨(R u56 Z2863 56),Z6680,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z459,Z4184,(R (R Z7660 u44 44) u108 108),Z459⟩,⟨Z1385,(R Z5083 u84 84),Z1385,Z1385⟩,⟨Z2203,Z6124,Z2203,Z2203⟩,⟨(R u124 Z3096 124),(R (R Z6866 u44 44) u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4452,Z7803,(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),(R (R Z5266 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,(R Z6336 u80 80),Z2435,Z2435⟩,⟨Z3335,(R (R Z7121 u44 44) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R Z7412 u80 80),(R u1 Z43 1)⟩,⟨Z1009,(R (R (R Z4777 u15 15) u72 72) u79 79),Z1009,Z1009⟩,⟨(R Z1763 u102 102),Z5602,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6552,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z3983 u15 15) u72 72) u79 79),(R (R Z7532 u44 44) u108 108),(R Z270 u22 22)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z4935 u15 15) u79 79),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z2030,Z5986,Z2030,Z2030⟩,⟨Z2965,Z6744,Z2965,Z2965⟩⟩,⟨⟨Z497,(R (R Z4212 u15 15) u79 79),Z7683,Z497⟩,⟨Z1409,(R Z5158 u102 102),Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z6164,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3158,(R Z6934 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z715,Z4528,Z7833,Z715⟩,⟨(R u93 (R u86 Z1528 86) 93),(R (R Z5298 u15 15) u79 79),(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R u49 Z2497 49),Z6380,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3428,(R (R Z7181 u44 44) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R (R Z7433 u64 64) u80 80),(R u1 Z91 1)⟩,⟨(R u86 Z1133 86),(R Z4825 u72 72),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1819,Z5667,Z1819,Z1819⟩,⟨(R u56 Z2748 56),(R Z6598 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z354,(R Z4032 u72 72),Z7573,Z354⟩,⟨Z1329,Z5002,Z1329,Z1329⟩,⟨(R u56 Z2050 56),Z6030,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2991,Z6793,Z2991,Z2991⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z4247 u15 15) u79 79),Z7719,(R Z533 u15 15)⟩,⟨(R Z1437 u60 60),(R (R Z5222 u15 15) u79 79),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2324 109),(R Z6236 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3233 u64 64),(R (R Z7009 u44 44) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4600 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5342 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),(R (R Z6424 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3510,(R (R Z7241 u44 44) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R Z7463 u80 80),(R u65 Z130 65)⟩,⟨Z1167,(R Z4852 u72 72),Z1167,Z1167⟩,⟨Z1856,Z5732,Z1856,Z1856⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6634 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z370,Z4116,(R (R (R Z7617 u44 44) u64 64) u108 108),Z370⟩,⟨Z1353,(R (R Z5061 u15 15) u79 79),Z1353,Z1353⟩,⟨(R Z2157 u44 44),(R (R Z6074 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3035 124),Z6818,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z568,(R Z4296 u84 84),Z7754,Z568⟩,⟨(R u29 Z1471 29),(R (R Z5242 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2358 109),(R Z6298 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3300,(R (R (R Z7075 u44 44) u80 80) u108 108),Z3300,Z3300⟩⟩,⟨⟨Z941,Z4692,Z941,Z941⟩,⟨Z1639,(R Z5372 u84 84),Z1639,Z1639⟩,⟨(R u113 Z2554 113),Z6462,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3589,(R Z7301 u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R (R Z7380 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z997,(R Z4757 u72 72),Z997,Z997⟩,⟨Z1725,Z5537,Z1725,Z1725⟩,⟨(R u113 Z2612 113),Z6518,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3881,(R Z7500 u64 64),(R u1 Z195 1)⟩,⟨Z1201,Z4916,Z1201,Z1201⟩,⟨Z1948,Z5907,Z1948,Z1948⟩,⟨(R u49 Z2895 49),(R Z6712 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z471,(R (R (R Z4192 u15 15) u79 79) u84 84),(R Z7666 u64 64),Z471⟩,⟨Z1391,Z5121,Z1391,Z1391⟩,⟨(R Z2212 u44 44),Z6132,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6871,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z618,(R Z4480 u102 102),(R Z7811 u64 64),Z618⟩,⟨(R u93 Z1496 93),(R (R Z5271 u15 15) u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2459 u64 64),Z6350,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3352,Z7146,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R Z7418 u80 80),(R u65 Z63 65)⟩,⟨(R Z1065 u22 22),(R (R (R Z4783 u15 15) u72 72) u79 79),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1773,Z5615,Z1773,Z1773⟩,⟨(R u113 Z2708 113),Z6572,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z3999 u72 72),(R (R Z7546 u44 44) u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨(R u93 Z1286 93),(R (R Z4943 u84 84) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2034 39),Z5996,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z2972 u60 60),Z6768,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z501,(R (R (R Z4219 u15 15) u79 79) u102 102),(R (R Z7698 u44 44) u108 108),Z501⟩,⟨Z1413,Z5186,Z1413,Z1413⟩,⟨(R u45 Z2312 45),Z6182,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u64 64),(R Z6941 u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4534,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5306 u15 15) u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),(R Z6398 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3454,(R (R (R Z7195 u44 44) u80 80) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,(R Z7440 u80 80),(R u1 Z102 1)⟩,⟨(R u86 Z1139 86),(R Z4831 u72 72),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1825,Z5692,Z1825,Z1825⟩,⟨Z2787,(R (R Z6604 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z358,Z4050,Z7580,Z358⟩,⟨Z1341,Z5016,Z1341,Z1341⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6042 u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3018,Z6800,Z3018,Z3018⟩⟩,⟨⟨Z547,(R (R Z4252 u15 15) u79 79),(R Z7729 u64 64),Z547⟩,⟨Z1442,(R (R (R Z5226 u15 15) u79 79) u102 102),Z1442,Z1442⟩,⟨Z2329,Z6250,Z2329,Z2329⟩,⟨Z3242,(R (R (R Z7021 u44 44) u64 64) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4616 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5350 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2524 49),Z6434,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3536,Z7251,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z158,Z3849,(R (R (R Z7469 u44 44) u80 80) u108 108),Z158⟩,⟨Z1173,(R Z4867 u72 72),Z1173,Z1173⟩,⟨(R Z1865 u108 108),Z5742,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2841 56),(R (R Z6642 u44 44) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z374,(R (R Z4124 u15 15) u79 79),Z7624,Z374⟩,⟨Z1357,(R (R Z5066 u15 15) u79 79),Z1357,Z1357⟩,⟨Z2171,Z6086,Z2171,Z2171⟩,⟨Z3043,Z6831,Z3043,Z3043⟩⟩,⟨⟨Z576,(R Z4312 u84 84),(R (R Z7778 u44 44) u108 108),Z576⟩,⟨(R u29 Z1475 29),(R (R Z5248 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2365 109),(R Z6308 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3309 124),(R (R Z7081 u64 64) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z960,Z4730,Z960,Z960⟩,⟨Z1654,(R Z5380 u84 84),Z1654,Z1654⟩,⟨(R u113 Z2558 113),Z6470,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3616,Z7311,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R (R Z7336 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R Z984 u84 84),(R Z4737 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1659,(R (R Z5389 u84 84) u102 102),Z1659,Z1659⟩,⟨(R u49 Z2579 49),Z6486,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z165,Z3861,(R Z7475 u80 80),Z165⟩,⟨Z1181,(R Z4884 u72 72),Z1181,Z1181⟩,⟨(R Z1870 u108 108),Z5774,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2850 56),Z6656,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4156 u102 102),Z7639,(R u1 Z408 1)⟩,⟨Z1369,(R Z5074 u84 84),Z1369,Z1369⟩,⟨(R Z2183 u108 108),Z6106,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3082 124),(R (R Z6841 u44 44) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z591 u44 44),Z4426,Z7787,(R Z591 u44 44)⟩,⟨(R u93 Z1485 93),(R (R Z5256 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3321,Z7099,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R Z7399 u80 80),(R u65 Z34 65)⟩,⟨Z1002,(R (R (R (R Z4768 u15 15) u72 72) u79 79) u84 84),Z1002,Z1002⟩,⟨Z1736,Z5587,Z1736,Z1736⟩,⟨(R u113 Z2617 113),Z6538,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,Z7510,(R u65 Z239 65)⟩,⟨(R u56 Z1210 56),(R (R Z4925 u15 15) u79 79),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u39 Z1989 39),(R Z5970 u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2933 113),Z6727,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z486,(R (R Z4203 u15 15) u79 79),(R (R (R Z7672 u44 44) u64 64) u108 108),Z486⟩,⟨Z1396,(R Z5139 u102 102),Z1396,Z1396⟩,⟨(R Z2237 u108 108),(R (R Z6142 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6886 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4510,(R (R Z7821 u44 44) u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),(R (R (R Z5279 u15 15) u79 79) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2482 u108 108),Z6360,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3375,(R (R (R Z7157 u44 44) u64 64) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R Z7426 u80 80),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),(R (R Z4797 u72 72) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1811,Z5653,Z1811,Z1811⟩,⟨(R u113 Z2726 113),Z6580,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4016 u72 72) u102 102),Z7554,(R Z321 u15 15)⟩,⟨Z1307,Z4973,Z1307,Z1307⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6006,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z2983 124),(R Z6781 u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z507,(R (R Z4230 u15 15) u79 79),(R Z7711 u64 64),Z507⟩,⟨Z1419,(R (R (R Z5198 u15 15) u79 79) u84 84),Z1419,Z1419⟩,⟨(R u109 Z2317 109),Z6202,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3205,Z6974,Z3205,Z3205⟩⟩,⟨⟨Z791,Z4550,Z791,Z791⟩,⟨Z1553,(R (R Z5331 u84 84) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6408,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3489,Z7213,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3797,(R Z7448 u80 80),(R u65 Z117 65)⟩,⟨(R u86 Z1145 86),(R (R Z4840 u72 72) u102 102),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1837,Z5715,Z1837,Z1837⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6616,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z363,Z4070,(R Z7587 u64 64),Z363⟩,⟨Z1346,Z5036,Z1346,Z1346⟩,⟨(R u109 Z2116 109),Z6060,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3028 124),Z6807,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4270 u84 84),(R (R Z7741 u44 44) u108 108),(R Z561 u79 79)⟩,⟨Z1451,(R (R Z5234 u15 15) u79 79),Z1451,Z1451⟩,⟨(R u45 Z2334 45),(R (R Z6268 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3261,(R (R Z7061 u44 44) u108 108),Z3261,Z3261⟩⟩,⟨⟨(R Z906 u22 22),Z4656,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1627,(R Z5357 u84 84),Z1627,Z1627⟩,⟨(R u49 Z2531 49),(R Z6448 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3564,(R (R Z7274 u44 44) u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R (R Z7355 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z990,(R Z4744 u72 72),Z990,Z990⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5417 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),Z6500,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z182,Z3874,Z7489,Z182⟩,⟨Z1194,(R Z4897 u72 72),Z1194,Z1194⟩,⟨Z1936,(R Z5800 u102 102),Z1936,Z1936⟩,⟨(R u56 Z2859 56),Z6666,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4170,Z7648,(R u65 Z441 65)⟩,⟨Z1382,(R Z5078 u84 84),Z1382,Z1382⟩,⟨Z2187,Z6118,Z2187,Z2187⟩,⟨(R u124 Z3089 124),(R (R Z6863 u44 44) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z605,Z4442,(R (R Z7800 u44 44) u108 108),Z605⟩,⟨(R u93 Z1489 93),(R (R Z5261 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),(R Z6328 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3328,Z7112,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R Z7408 u80 80),(R u1 Z39 1)⟩,⟨Z1006,(R (R (R Z4773 u15 15) u72 72) u79 79),Z1006,Z1006⟩,⟨(R Z1760 u102 102),Z5597,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2652 u60 60),(R (R Z6544 u44 44) u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z256,(R Z3976 u72 72),Z7517,Z256⟩,⟨(R u56 Z1220 56),(R (R Z4930 u15 15) u79 79),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u39 Z1998 39),Z5980,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2946,(R (R Z6741 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z492,(R (R Z4208 u15 15) u79 79),(R Z7677 u64 64),Z492⟩,⟨Z1406,Z5147,Z1406,Z1406⟩,⟨Z2241,Z6152,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6910 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z694,(R Z4520 u102 102),(R (R (R Z7829 u44 44) u64 64) u108 108),Z694⟩,⟨(R u29 Z1507 29),(R (R Z5293 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6374 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3395,(R Z7169 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3759,(R Z7430 u80 80),Z88⟩,⟨(R u86 Z1127 86),(R Z4819 u72 72),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1815,Z5662,Z1815,Z1815⟩,⟨(R u56 Z2737 56),Z6592,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z4028 u72 72),Z7570,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1323,Z4991,Z1323,Z1323⟩,⟨Z2045,Z6016,Z2045,Z2045⟩,⟨(R u124 Z2987 124),(R Z6787 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z511,(R (R Z4235 u15 15) u79 79),(R (R Z7716 u44 44) u108 108),Z511⟩,⟨Z1427,(R (R (R Z5203 u15 15) u79 79) u84 84),Z1427,Z1427⟩,⟨(R u109 Z2321 109),Z6218,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,(R (R Z6994 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z795,Z4588,Z795,Z795⟩,⟨(R u29 Z1564 29),(R Z5339 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),Z6416,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3498,Z7225,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R (R Z7460 u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z1154,(R Z4848 u72 72),Z1154,Z1154⟩,⟨Z1850,(R Z5720 u102 102),Z1850,Z1850⟩,⟨Z2831,(R (R Z6629 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z367,Z4094,Z7606,Z367⟩,⟨Z1350,(R (R (R Z5057 u15 15) u79 79) u84 84),Z1350,Z1350⟩,⟨Z2144,Z6070,Z2144,Z2144⟩,⟨(R u124 Z3032 124),Z6813,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z565,(R (R Z4280 u84 84) u102 102),(R (R Z7751 u44 44) u108 108),Z565⟩,⟨(R Z1460 u84 84),(R (R (R Z5238 u15 15) u79 79) u102 102),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2338 45),Z6280,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3294,(R Z7071 u80 80),Z3294,Z3294⟩⟩,⟨⟨(R u86 Z927 86),Z4676,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R Z1631 u64 64),(R (R Z5364 u84 84) u102 102),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2551 113),Z6456,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3581,(R Z7296 u80 80),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R (R Z7377 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z994,(R Z4754 u72 72),Z994,Z994⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5527,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z6510,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3878,Z7495,(R Z191 u84 84)⟩,⟨Z1198,Z4907,Z1198,Z1198⟩,⟨Z1945,Z5846,Z1945,Z1945⟩,⟨(R (R u56 Z2864 56) u64 64),Z6694,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z460,Z4188,Z7661,Z460⟩,⟨Z1388,(R Z5086 u84 84),Z1388,Z1388⟩,⟨Z2209,Z6126,Z2209,Z2209⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z6867 u44 44) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z615 u108 108),Z4462,Z7804,(R Z615 u108 108)⟩,⟨(R u93 Z1493 93),(R (R Z5267 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6345 u64 64) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3337,(R Z7127 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R Z7415 u80 80),(R u1 Z44 1)⟩,⟨Z1010,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1010,Z1010⟩,⟨Z1765,Z5603,Z1765,Z1765⟩,⟨Z2681,Z6554,Z2681,Z2681⟩⟩,⟨⟨(R Z273 u22 22),(R (R (R Z3984 u15 15) u72 72) u79 79),Z7533,(R Z273 u22 22)⟩,⟨Z1254,(R (R Z4936 u15 15) u79 79),Z1254,Z1254⟩,⟨(R u39 Z2031 39),Z5988,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2967 u60 60),(R Z6747 u64 64),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z498,(R (R Z4214 u15 15) u79 79),(R Z7684 u64 64),Z498⟩,⟨Z1410,(R Z5159 u102 102),Z1410,Z1410⟩,⟨(R u45 Z2302 45),(R Z6166 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3179 u64 64),(R Z6935 u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4529,(R Z7836 u64 64),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5301 u15 15) u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2502 49),Z6386,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3434,Z7185,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R Z7436 u80 80),(R u1 Z92 1)⟩,⟨(R u86 Z1134 86),(R Z4826 u72 72),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1821,Z5670,Z1821,Z1821⟩,⟨(R u86 Z2769 86),(R Z6600 u64 64),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨Z355,(R Z4044 u72 72),Z7574,Z355⟩,⟨Z1330,Z5005,Z1330,Z1330⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6032,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨Z2997,Z6794,Z2997,Z2997⟩⟩,⟨⟨Z541,(R (R Z4248 u15 15) u79 79),(R Z7722 u64 64),Z541⟩,⟨(R Z1438 u60 60),(R (R Z5223 u15 15) u79 79),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 Z2325 109),Z6238,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3234 u64 64),Z7010,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4602 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z5343 u84 84) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z6426,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3512,Z7244,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z139,Z3831,(R Z7464 u80 80),Z139⟩,⟨Z1170,(R Z4854 u72 72),Z1170,Z1170⟩,⟨Z1857,Z5733,Z1857,Z1857⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6636 u44 44) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z371,Z4118,Z7618,Z371⟩,⟨Z1354,(R (R Z5062 u15 15) u79 79),Z1354,Z1354⟩,⟨(R Z2158 u44 44),(R (R Z6076 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3037,Z6821,Z3037,Z3037⟩⟩,⟨⟨Z570,(R Z4306 u84 84),(R (R Z7769 u44 44) u108 108),Z570⟩,⟨(R u29 Z1472 29),(R (R Z5245 u15 15) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2359 109),(R Z6300 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3302 124),(R Z7076 u80 80),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z944,Z4706,Z944,Z944⟩,⟨Z1641,(R (R Z5373 u84 84) u102 102),Z1641,Z1641⟩,⟨(R u113 Z2555 113),Z6464,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3613,(R Z7304 u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3674,(R (R Z7381 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z998,(R (R Z4759 u72 72) u102 102),Z998,Z998⟩,⟨Z1729,Z5541,Z1729,Z1729⟩,⟨(R u113 Z2613 113),Z6520,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3882,Z7501,(R u1 Z206 1)⟩,⟨Z1206,Z4920,Z1206,Z1206⟩,⟨Z1950,(R (R Z5926 u44 44) u108 108),Z1950,Z1950⟩,⟨(R u49 Z2907 49),(R Z6716 u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z472,(R (R Z4198 u15 15) u79 79),(R (R Z7667 u44 44) u108 108),Z472⟩,⟨Z1392,Z5122,Z1392,Z1392⟩,⟨Z2230,Z6134,Z2230,Z2230⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6874,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4488,(R Z7814 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),(R (R Z5272 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6352,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3355,Z7148,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R Z7419 u80 80),(R u65 Z64 65)⟩,⟨(R u93 (R u86 Z1070 86) 93),(R (R Z4786 u72 72) u84 84),(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1789,Z5616,Z1789,Z1789⟩,⟨(R u113 Z2713 113),(R (R Z6573 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,(R Z4000 u72 72),(R (R Z7548 u44 44) u108 108),Z300⟩,⟨(R u93 Z1287 93),(R Z4946 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z6001 u44 44) u108 108),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z2973 124),(R (R Z6772 u44 44) u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z502,(R (R (R Z4220 u15 15) u79 79) u102 102),(R Z7704 u64 64),Z502⟩,⟨Z1414,(R (R (R Z5194 u15 15) u79 79) u84 84),Z1414,Z1414⟩,⟨(R u109 Z2313 109),Z6186,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3183,(R (R Z6945 u64 64) u80 80),Z3183,Z3183⟩⟩,⟨⟨Z722,Z4535,Z722,Z722⟩,⟨(R u93 Z1533 93),(R (R Z5312 u15 15) u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),(R Z6400 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3455,(R Z7199 u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3771,(R Z7441 u80 80),(R u1 Z103 1)⟩,⟨(R u86 Z1140 86),(R Z4833 u72 72),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1828,Z5697,Z1828,Z1828⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6606,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z359,(R (R Z4054 u15 15) u79 79),(R (R Z7581 u44 44) u108 108),Z359⟩,⟨Z1342,(R Z5022 u102 102),Z1342,Z1342⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z6050,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R Z3020 u60 60),Z6801,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z548,(R Z4260 u84 84),(R Z7731 u64 64),Z548⟩,⟨(R u124 Z1443 124),(R (R Z5228 u15 15) u79 79),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2330 45),Z6258,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3255,(R Z7030 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4620 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5351 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2525 49),Z6436,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3538,(R (R Z7258 u44 44) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z159,Z3852,(R (R (R Z7470 u44 44) u80 80) u108 108),Z159⟩,⟨Z1175,(R (R Z4869 u72 72) u102 102),Z1175,Z1175⟩,⟨(R Z1866 u108 108),Z5745,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2843 56),(R (R Z6644 u44 44) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z376,(R Z4128 u84 84),(R Z7629 u64 64),Z376⟩,⟨Z1358,(R (R Z5067 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2172,Z6088,Z2172,Z2172⟩,⟨Z3044,(R (R Z6832 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨Z577,Z4378,(R (R Z7779 u44 44) u108 108),Z577⟩,⟨(R u29 Z1476 29),(R (R (R Z5249 u15 15) u79 79) u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2382,(R Z6310 u80 80),Z2382,Z2382⟩,⟨(R Z3314 u120 120),(R (R Z7088 u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z962,Z4732,Z962,Z962⟩,⟨(R Z1655 u80 80),(R Z5381 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2575,Z6472,Z2575,Z2575⟩,⟨Z3617,(R (R Z7313 u44 44) u108 108),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z7344,(R u1 Z18 1)⟩,⟨(R Z985 u84 84),(R Z4738 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5401 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),(R Z6490 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z166,Z3866,(R (R Z7478 u64 64) u80 80),Z166⟩,⟨Z1183,(R Z4887 u72 72),Z1183,Z1183⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5778,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2852 56),Z6658,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z429,Z4162,(R Z7642 u64 64),Z429⟩,⟨Z1370,(R Z5075 u84 84),Z1370,Z1370⟩,⟨(R Z2184 u108 108),Z6108,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3083 124),(R (R Z6849 u44 44) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z593,(R Z4434 u102 102),(R Z7790 u64 64),Z593⟩,⟨(R u93 Z1486 93),(R (R Z5257 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2394 45),(R (R (R Z6322 u44 44) u80 80) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3325,Z7103,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R Z7400 u80 80),Z35⟩,⟨Z1003,(R (R (R Z4770 u15 15) u72 72) u79 79),Z1003,Z1003⟩,⟨Z1737,Z5588,Z1737,Z1737⟩,⟨Z2626,Z6540,Z2626,Z2626⟩⟩,⟨⟨Z244,Z3950,Z7513,Z244⟩,⟨(R u56 Z1211 56),(R (R Z4926 u15 15) u79 79),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u39 Z1993 39),Z5974,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2934 113),(R Z6733 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z488,(R (R Z4204 u15 15) u79 79),Z7673,Z488⟩,⟨Z1400,Z5141,Z1400,Z1400⟩,⟨(R Z2238 u108 108),(R (R Z6144 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6894 u44 44) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z671,Z4512,(R (R (R Z7822 u44 44) u64 64) u108 108),Z671⟩,⟨(R u29 Z1503 29),(R (R (R Z5280 u15 15) u79 79) u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6362,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3382,(R Z7162 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,(R (R (R Z7427 u44 44) u80 80) u108 108),(R u65 Z69 65)⟩,⟨(R u86 Z1122 86),(R (R Z4798 u72 72) u84 84),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z1812 u103 103),(R Z5654 u102 102),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2731,Z6584,Z2731,Z2731⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4023 u72 72),(R Z7556 u64 64),(R (R Z347 u72 72) u79 79)⟩,⟨Z1317,Z4978,Z1317,Z1317⟩,⟨Z2041,Z6008,Z2041,Z2041⟩,⟨(R u124 Z2984 124),(R Z6782 u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z508,(R (R Z4231 u15 15) u79 79),(R (R Z7712 u44 44) u108 108),Z508⟩,⟨Z1421,(R (R (R (R Z5199 u15 15) u79 79) u84 84) u102 102),Z1421,Z1421⟩,⟨(R u109 Z2318 109),(R (R Z6206 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3206,(R (R Z6985 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨Z792,Z4552,Z792,Z792⟩,⟨(R u29 Z1554 29),(R Z5333 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6410,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3493,Z7215,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R (R Z7452 u64 64) u80 80),(R u65 Z118 65)⟩,⟨(R u86 Z1146 86),(R Z4842 u72 72),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1845,Z5716,Z1845,Z1845⟩,⟨(R u39 Z2804 39),Z6617,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z364,Z4074,(R (R Z7590 u44 44) u108 108),Z364⟩,⟨Z1347,Z5037,Z1347,Z1347⟩,⟨(R u109 Z2121 109),Z6062,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3029 124),Z6810,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z562,(R Z4272 u84 84),Z7742,Z562⟩,⟨(R u124 Z1452 124),(R (R Z5235 u15 15) u79 79),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2335 45),Z6270,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3263,(R Z7068 u80 80),Z3263,Z3263⟩⟩,⟨⟨Z907,Z4666,Z907,Z907⟩,⟨(R Z1628 u64 64),(R Z5358 u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2532 49),Z6450,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3566,(R (R Z7276 u44 44) u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R (R Z7363 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z991,(R Z4750 u72 72),Z991,Z991⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5516,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),Z6502,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3875,Z7490,(R (R Z188 u72 72) u84 84)⟩,⟨Z1195,(R Z4903 u72 72),Z1195,Z1195⟩,⟨Z1937,(R Z5802 u102 102),Z1937,Z1937⟩,⟨(R (R u56 Z2861 56) u64 64),Z6668,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u65 Z452 65),Z4172,(R Z7651 u64 64),(R u65 Z452 65)⟩,⟨Z1383,(R (R Z5079 u84 84) u102 102),Z1383,Z1383⟩,⟨(R Z2188 u108 108),Z6120,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3091 124),(R (R Z6864 u44 44) u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4448,(R (R Z7801 u44 44) u108 108),(R Z612 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5262 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),(R Z6332 u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3331,Z7114,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R (R Z7410 u64 64) u80 80),(R u1 Z41 1)⟩,⟨Z1007,(R (R (R Z4774 u15 15) u72 72) u79 79),Z1007,Z1007⟩,⟨(R Z1761 u102 102),(R Z5599 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u124 Z2662 124),Z6546,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z258,(R Z3980 u72 72),Z7518,Z258⟩,⟨(R u56 Z1221 56),(R (R Z4931 u15 15) u79 79),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u39 Z2000 39),Z5982,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2952,Z6742,Z2952,Z2952⟩⟩,⟨⟨Z495,(R (R Z4210 u15 15) u79 79),Z7678,Z495⟩,⟨Z1407,(R Z5148 u102 102),Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z6154,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6912,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z695,Z4526,(R (R Z7830 u44 44) u108 108),Z695⟩,⟨(R u29 Z1510 29),(R (R Z5296 u15 15) u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2490 49),(R (R Z6376 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3397,(R Z7173 u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R Z7431 u80 80),(R u1 Z89 1)⟩,⟨(R u86 Z1128 86),(R Z4821 u72 72),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z1817 u103 103),(R Z5663 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2745 56),Z6594,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z4030 u72 72),(R (R Z7571 u44 44) u108 108),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1327,Z4992,Z1327,Z1327⟩,⟨(R u56 Z2046 56),(R Z6026 u64 64),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z2988 124),(R Z6788 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z512,(R (R Z4236 u15 15) u79 79),(R (R (R Z7717 u44 44) u64 64) u108 108),Z512⟩,⟨Z1430,(R (R (R Z5206 u15 15) u79 79) u84 84),Z1430,Z1430⟩,⟨(R u109 Z2322 109),Z6224,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,Z6995,Z3211,Z3211⟩⟩,⟨⟨Z796,(R Z4595 u102 102),Z796,Z796⟩,⟨(R u29 Z1566 29),(R Z5340 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),Z6418,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,Z7232,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R (R (R Z7461 u44 44) u80 80) u108 108),(R u65 Z128 65)⟩,⟨Z1155,(R Z4849 u72 72),Z1155,Z1155⟩,⟨Z1851,(R Z5723 u102 102),Z1851,Z1851⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6630 u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z368,Z4099,(R (R Z7612 u44 44) u108 108),Z368⟩,⟨Z1351,(R (R Z5059 u15 15) u79 79),Z1351,Z1351⟩,⟨Z2145,Z6071,Z2145,Z2145⟩,⟨(R u124 Z3033 124),Z6815,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z566,(R Z4288 u84 84),(R (R Z7752 u44 44) u108 108),Z566⟩,⟨(R u29 Z1468 29),(R (R Z5240 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2339 45),(R Z6290 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3296 124),(R Z7073 u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z933 u84 84),Z4687,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1632 u64 64),(R Z5368 u84 84),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2552 113),Z6458,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3582,(R Z7299 u80 80),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R (R Z7378 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z995,(R Z4755 u72 72),Z995,Z995⟩,⟨Z1712,Z5531,Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z6512,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3879,Z7496,(R (R Z192 u72 72) u84 84)⟩,⟨Z1199,Z4910,Z1199,Z1199⟩,⟨Z1946,Z5868,Z1946,Z1946⟩,⟨(R (R u56 Z2865 56) u64 64),Z6696,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z465,(R (R (R Z4190 u15 15) u79 79) u84 84),Z7662,Z465⟩,⟨Z1389,Z5114,Z1389,Z1389⟩,⟨(R Z2210 u44 44),Z6128,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3100 124),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4466,(R Z7807 u64 64),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1494 93),(R (R (R Z5268 u15 15) u79 79) u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2457 u44 44),(R (R Z6346 u64 64) u80 80),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3339,(R (R Z7130 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R (R (R Z7416 u44 44) u80 80) u108 108),(R u1 Z45 1)⟩,⟨Z1014,(R (R (R Z4779 u15 15) u72 72) u79 79),Z1014,Z1014⟩,⟨(R u39 Z1770 39),(R Z5608 u102 102),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2687 49),Z6556,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z3988 u72 72) u84 84),Z7534,(R u86 Z281 86)⟩,⟨(R u29 Z1255 29),(R Z4940 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2032 39),Z5990,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2969 u60 60),Z6753,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z499,(R (R Z4216 u15 15) u79 79),(R (R Z7690 u44 44) u108 108),Z499⟩,⟨Z1411,(R Z5163 u102 102),Z1411,Z1411⟩,⟨(R u45 Z2303 45),Z6178,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3180 u64 64),(R Z6936 u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4531,(R Z7839 u64 64),(R Z719 u80 80)⟩,⟨(R u93 Z1530 93),(R (R Z5302 u15 15) u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),Z6388,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3451,(R Z7188 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R (R (R Z7437 u44 44) u80 80) u108 108),(R u1 Z100 1)⟩,⟨(R u86 Z1135 86),(R Z4827 u72 72),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1822,Z5671,Z1822,Z1822⟩,⟨(R u86 Z2778 86),(R (R Z6601 u44 44) u108 108),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨Z356,(R Z4046 u72 72),Z7575,Z356⟩,⟨Z1335,Z5006,Z1335,Z1335⟩,⟨(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),Z6038,(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2999,Z6795,Z2999,Z2999⟩⟩,⟨⟨Z542,(R (R Z4250 u15 15) u79 79),Z7723,Z542⟩,⟨(R Z1439 u60 60),(R (R Z5224 u15 15) u79 79),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2326 109),Z6242,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3235 u64 64),(R (R Z7016 u44 44) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4603 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1583 93),(R Z5345 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,Z6428,Z2522,Z2522⟩,⟨Z3521,(R Z7247 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3847,(R (R Z7467 u64 64) u80 80),Z141⟩,⟨Z1171,(R Z4857 u72 72),Z1171,Z1171⟩,⟨Z1860,Z5736,Z1860,Z1860⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6638 u44 44) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z372,(R (R Z4122 u15 15) u79 79),Z7620,Z372⟩,⟨Z1355,(R (R Z5063 u15 15) u79 79),Z1355,Z1355⟩,⟨(R Z2159 u44 44),Z6078,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3038,(R (R Z6822 u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨Z571,(R Z4308 u84 84),(R (R Z7776 u44 44) u108 108),Z571⟩,⟨(R u29 Z1473 29),(R (R Z5246 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2361 109),(R Z6302 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3303 124),(R Z7077 u80 80),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z945,Z4707,Z945,Z945⟩,⟨Z1650,(R Z5375 u84 84),Z1650,Z1650⟩,⟨(R u113 Z2556 113),(R (R Z6466 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3614,(R (R Z7306 u64 64) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,(R (R (R Z7382 u44 44) u64 64) u108 108),(R u65 Z30 65)⟩,⟨Z999,(R Z4761 u72 72),Z999,Z999⟩,⟨Z1730,(R Z5558 u102 102),Z1730,Z1730⟩,⟨(R u113 Z2614 113),Z6524,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R (R Z7505 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1207,(R (R (R Z4921 u15 15) u79 79) u84 84),Z1207,Z1207⟩,⟨(R u39 Z1983 39),Z5954,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2921 113),Z6719,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z475,(R (R Z4199 u15 15) u79 79),(R (R Z7668 u44 44) u108 108),Z475⟩,⟨Z1393,Z5128,Z1393,Z1393⟩,⟨Z2231,Z6136,Z2231,Z2231⟩,⟨(R u124 (R Z3104 u108 108) 124),Z6875,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4492,(R (R Z7818 u44 44) u108 108),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1498 93),(R (R Z5275 u15 15) u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6354,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3357,(R Z7151 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R Z7420 u80 80),(R u65 Z65 65)⟩,⟨(R u93 (R u86 Z1076 86) 93),(R (R Z4787 u72 72) u84 84),(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1799,(R Z5619 u102 102),Z1799,Z1799⟩,⟨(R u113 Z2714 113),(R (R Z6574 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u39 Z304 39),(R Z4006 u72 72),(R (R Z7550 u44 44) u108 108),(R u39 Z304 39)⟩,⟨(R u93 Z1292 93),(R Z4947 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2037 39),(R (R Z6002 u44 44) u108 108),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z2975 124),(R Z6778 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z503,(R (R Z4226 u15 15) u79 79),(R (R Z7705 u44 44) u108 108),Z503⟩,⟨Z1415,(R (R (R Z5195 u15 15) u79 79) u84 84),Z1415,Z1415⟩,⟨(R u109 Z2314 109),Z6190,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3195,(R (R Z6952 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z788,Z4536,Z788,Z788⟩,⟨(R u93 (R u86 Z1534 86) 93),(R Z5327 u84 84),(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R u113 Z2509 113),Z6402,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3456,(R (R Z7201 u64 64) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R (R Z7443 u64 64) u80 80),(R u1 Z104 1)⟩,⟨(R u86 Z1142 86),(R Z4836 u72 72),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1830,Z5701,Z1830,Z1830⟩,⟨(R u56 Z2792 56),Z6608,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z360,(R (R Z4055 u15 15) u79 79),Z7582,Z360⟩,⟨Z1343,(R Z5023 u102 102),Z1343,Z1343⟩,⟨Z2083,Z6052,Z2083,Z2083⟩,⟨(R Z3021 u60 60),Z6803,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z558,(R Z4262 u84 84),(R (R Z7734 u44 44) u108 108),Z558⟩,⟨Z1445,(R (R Z5229 u15 15) u79 79),Z1445,Z1445⟩,⟨(R u45 Z2331 45),Z6260,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3258,(R Z7033 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4651,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1604 u79 79),(R Z5352 u84 84),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2526 49),Z6442,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3539,(R (R Z7265 u44 44) u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z160,Z3854,(R (R (R Z7471 u44 44) u80 80) u108 108),Z160⟩,⟨Z1177,(R (R Z4871 u72 72) u102 102),Z1177,Z1177⟩,⟨Z1867,Z5746,Z1867,Z1867⟩,⟨(R u56 Z2844 56),(R (R Z6646 u44 44) u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z377,Z4138,Z7635,Z377⟩,⟨Z1359,(R (R Z5068 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2179,Z6094,Z2179,Z2179⟩,⟨Z3051,Z6833,Z3051,Z3051⟩⟩,⟨⟨Z579,Z4382,(R (R Z7780 u44 44) u108 108),Z579⟩,⟨(R u29 Z1477 29),(R (R Z5251 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),(R Z6314 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,Z7089,Z3318,Z3318⟩⟩,⟨⟨Z979,(R Z4733 u72 72),Z979,Z979⟩,⟨(R Z1656 u80 80),(R (R Z5383 u84 84) u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2576 49),Z6476,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3618,Z7321,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R (R Z7346 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R Z986 u84 84),(R Z4739 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5402 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),Z6494,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z167,Z3868,(R (R Z7482 u64 64) u80 80),Z167⟩,⟨Z1184,(R Z4888 u72 72),Z1184,Z1184⟩,⟨(R (R Z1920 u102 102) u103 103),Z5782,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u56 Z2853 56),Z6660,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4164,(R (R Z7645 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1375,(R Z5076 u84 84),Z1375,Z1375⟩,⟨(R Z2185 u108 108),(R Z6110 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3085 124),(R (R Z6856 u44 44) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z594,(R Z4435 u102 102),(R (R Z7797 u44 44) u108 108),Z594⟩,⟨(R u93 Z1487 93),(R (R Z5258 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3326,Z7107,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R (R (R Z7404 u44 44) u80 80) u108 108),(R u1 Z36 1)⟩,⟨Z1004,(R (R (R Z4771 u15 15) u72 72) u79 79),Z1004,Z1004⟩,⟨Z1752,(R Z5589 u102 102),Z1752,Z1752⟩,⟨Z2628,(R (R Z6541 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z247,Z3970,(R (R Z7515 u44 44) u108 108),Z247⟩,⟨Z1218,(R (R Z4927 u15 15) u79 79),Z1218,Z1218⟩,⟨(R u39 Z1994 39),Z5976,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u113 Z2939 113),Z6734,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z489,(R (R Z4206 u15 15) u79 79),Z7674,Z489⟩,⟨Z1402,Z5142,Z1402,Z1402⟩,⟨(R Z2239 u108 108),Z6146,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6896,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z682,(R Z4518 u102 102),(R (R Z7823 u44 44) u108 108),Z682⟩,⟨(R u29 Z1504 29),(R (R (R Z5283 u15 15) u79 79) u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6366,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3385,Z7163,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R Z7428 u80 80),(R u65 Z70 65)⟩,⟨(R u86 Z1124 86),(R Z4815 u72 72),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z1813 u103 103),Z5656,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2734,Z6586,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4024 u72 72),Z7558,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1321,Z4980,Z1321,Z1321⟩,⟨(R u56 Z2042 56),Z6012,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2985 124),(R Z6785 u80 80),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z509,(R (R Z4232 u15 15) u79 79),(R (R Z7713 u44 44) u108 108),Z509⟩,⟨Z1424,(R (R (R Z5201 u15 15) u79 79) u84 84),Z1424,Z1424⟩,⟨(R u109 Z2319 109),(R (R Z6208 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3207,Z6987,Z3207,Z3207⟩⟩,⟨⟨Z793,(R Z4556 u102 102),Z793,Z793⟩,⟨(R u29 Z1555 29),(R Z5335 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6412,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3495,(R (R Z7220 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R (R (R Z7454 u44 44) u80 80) u108 108),(R u65 Z125 65)⟩,⟨(R u86 Z1147 86),(R Z4844 u72 72),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1847,(R Z5718 u102 102),Z1847,Z1847⟩,⟨(R u39 Z2807 39),Z6618,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z365,Z4078,(R (R Z7598 u44 44) u108 108),Z365⟩,⟨Z1348,Z5042,Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z6066,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3030 124),(R (R Z6811 u44 44) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4277 u84 84) u102 102),(R (R Z7748 u44 44) u108 108),(R Z563 u79 79)⟩,⟨(R u124 Z1455 124),(R (R Z5236 u15 15) u79 79),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2336 45),Z6272,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3291 124),(R Z7069 u80 80),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z908 u22 22),Z4668,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1629 u64 64),(R Z5361 u84 84),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2549 113),Z6452,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3570,(R (R (R Z7277 u44 44) u64 64) u108 108),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R (R Z7370 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z992,(R (R (R Z4751 u15 15) u72 72) u79 79),Z992,Z992⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5521,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z6506 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3876,Z7492,(R Z189 u72 72)⟩,⟨Z1196,(R (R Z4904 u15 15) u79 79),Z1196,Z1196⟩,⟨Z1940,(R Z5806 u102 102),Z1940,Z1940⟩,⟨(R (R u56 Z2862 56) u64 64),Z6676,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z455,Z4182,(R (R Z7653 u44 44) u108 108),Z455⟩,⟨Z1384,(R Z5081 u84 84),Z1384,Z1384⟩,⟨Z2189,Z6122,Z2189,Z2189⟩,⟨(R u124 Z3093 124),(R (R Z6865 u44 44) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4451,(R (R (R Z7802 u44 44) u64 64) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),(R (R Z5263 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6334 u80 80),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3333,(R Z7117 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R Z7411 u80 80),(R u1 Z42 1)⟩,⟨Z1008,(R (R (R (R Z4775 u15 15) u72 72) u79 79) u102 102),Z1008,Z1008⟩,⟨Z1762,Z5601,Z1762,Z1762⟩,⟨(R u124 Z2668 124),Z6548,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z262,(R (R (R Z3982 u15 15) u72 72) u79 79),(R Z7521 u64 64),Z262⟩,⟨(R u86 Z1229 86),(R (R Z4932 u15 15) u79 79),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u39 Z2001 39),Z5984,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2953,Z6743,Z2953,Z2953⟩⟩,⟨⟨Z496,(R (R Z4211 u15 15) u79 79),(R Z7681 u64 64),Z496⟩,⟨Z1408,Z5155,Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z6156,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6925 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z696,Z4527,(R (R (R Z7831 u44 44) u64 64) u108 108),Z696⟩,⟨(R u93 Z1527 93),(R (R Z5297 u15 15) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2492 49),Z6378,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3401,Z7177,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R Z7432 u80 80),(R u1 Z90 1)⟩,⟨(R u86 Z1132 86),(R Z4824 u72 72),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1818,Z5666,Z1818,Z1818⟩,⟨(R u56 Z2746 56),Z6596,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4031 u72 72),Z7572,(R (R Z352 u79 79) u103 103)⟩,⟨Z1328,Z4997,Z1328,Z1328⟩,⟨(R u56 Z2049 56),(R Z6028 u64 64),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2990,(R (R Z6792 u64 64) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z522,(R (R Z4246 u15 15) u79 79),Z7718,Z522⟩,⟨(R Z1435 u60 60),(R (R (R Z5207 u15 15) u79 79) u84 84),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2323 109),(R Z6235 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3232 u64 64),(R (R Z7002 u44 44) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z797,(R Z4596 u102 102),Z797,Z797⟩,⟨(R u29 Z1568 29),(R Z5341 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),(R (R Z6422 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3505,Z7234,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R Z7462 u80 80),(R u65 Z129 65)⟩,⟨Z1158,(R (R Z4850 u72 72) u102 102),Z1158,Z1158⟩,⟨Z1854,(R Z5724 u102 102),Z1854,Z1854⟩,⟨(R Z2835 u120 120),(R (R Z6632 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z369,Z4114,(R (R Z7616 u44 44) u108 108),Z369⟩,⟨Z1352,(R (R Z5060 u15 15) u79 79),Z1352,Z1352⟩,⟨Z2156,Z6072,Z2156,Z2156⟩,⟨(R u124 Z3034 124),(R Z6817 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z567,(R Z4292 u84 84),(R (R (R Z7753 u44 44) u64 64) u108 108),Z567⟩,⟨(R u29 Z1470 29),(R (R Z5241 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2356 109),(R Z6294 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3297 124),(R Z7074 u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z936,Z4688,Z936,Z936⟩,⟨Z1637,(R Z5371 u84 84),Z1637,Z1637⟩,⟨(R u113 Z2553 113),Z6460,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3585,(R (R (R Z7300 u44 44) u80 80) u108 108),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R (R Z7379 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z996,(R Z4756 u72 72),Z996,Z996⟩,⟨Z1723,Z5536,Z1723,Z1723⟩,⟨(R u113 Z2605 113),Z6516,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3880,Z7498,(R (R Z193 u72 72) u84 84)⟩,⟨Z1200,Z4915,Z1200,Z1200⟩,⟨Z1947,Z5899,Z1947,Z1947⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6710 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z470,(R (R (R Z4191 u15 15) u79 79) u84 84),Z7663,Z470⟩,⟨Z1390,Z5116,Z1390,Z1390⟩,⟨(R Z2211 u44 44),Z6130,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6869,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4470,Z7808,(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),(R (R Z5270 u15 15) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z6348 u64 64) u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3351,(R (R Z7138 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R Z7417 u80 80),(R u65 Z62 65)⟩,⟨Z1042,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1042,Z1042⟩,⟨(R u39 Z1771 39),Z5611,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2688 49),Z6570,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u86 Z290 86),(R Z3994 u72 72),(R (R Z7539 u44 44) u108 108),(R u86 Z290 86)⟩,⟨(R u93 Z1281 93),(R Z4942 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5994,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z2970 u60 60),(R (R Z6757 u44 44) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z500,(R (R (R Z4218 u15 15) u79 79) u102 102),(R Z7696 u64 64),Z500⟩,⟨Z1412,Z5173,Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z6180,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3181 u64 64),(R Z6938 u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4532,(R Z7845 u64 64),(R Z720 u80 80)⟩,⟨(R u93 (R u86 Z1531 86) 93),(R (R Z5305 u15 15) u79 79),(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u113 Z2506 113),Z6392,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,(R Z7191 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,(R Z7438 u80 80),(R u1 Z101 1)⟩,⟨(R u86 Z1137 86),(R (R Z4829 u72 72) u102 102),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1824,(R Z5673 u102 102),Z1824,Z1824⟩,⟨(R (R Z2781 u102 102) u120 120),(R (R Z6602 u44 44) u108 108),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z357,(R Z4048 u72 72),(R Z7577 u64 64),Z357⟩,⟨Z1336,Z5007,Z1336,Z1336⟩,⟨(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),Z6040,(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z3012,(R (R Z6799 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨Z546,(R (R Z4251 u15 15) u79 79),(R Z7726 u64 64),Z546⟩,⟨Z1440,(R (R Z5225 u15 15) u79 79),Z1440,Z1440⟩,⟨(R u109 Z2328 109),Z6246,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3237,(R (R Z7020 u44 44) u108 108),Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4604 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5347 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6432,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3525,(R (R Z7250 u44 44) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z152,Z3848,(R (R (R Z7468 u44 44) u80 80) u108 108),Z152⟩,⟨Z1172,(R Z4858 u72 72),Z1172,Z1172⟩,⟨Z1863,Z5738,Z1863,Z1863⟩,⟨(R Z2839 u103 103),(R (R Z6640 u44 44) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z373,(R (R Z4123 u15 15) u79 79),(R Z7622 u64 64),Z373⟩,⟨Z1356,(R (R (R Z5064 u15 15) u79 79) u102 102),Z1356,Z1356⟩,⟨Z2170,Z6080,Z2170,Z2170⟩,⟨Z3042,Z6823,Z3042,Z3042⟩⟩,⟨⟨Z573,(R Z4310 u84 84),(R (R Z7777 u44 44) u108 108),Z573⟩,⟨(R u29 Z1474 29),(R (R Z5247 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2362 109),(R Z6306 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3306,(R Z7078 u80 80),Z3306,Z3306⟩⟩,⟨⟨Z959,Z4708,Z959,Z959⟩,⟨(R Z1653 u80 80),(R Z5376 u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2557 113),(R (R Z6468 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3615,Z7308,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3677,Z7383,(R u65 Z31 65)⟩,⟨Z1000,(R Z4766 u72 72),Z1000,Z1000⟩,⟨Z1734,Z5576,Z1734,Z1734⟩,⟨(R u113 Z2615 113),Z6534,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,Z7506,(R u65 Z227 65)⟩,⟨(R u56 Z1208 56),(R (R Z4923 u15 15) u79 79),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u39 Z1984 39),Z5956,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2927 113),Z6723,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z476,(R (R Z4200 u15 15) u79 79),(R (R Z7669 u44 44) u108 108),Z476⟩,⟨Z1394,(R Z5129 u102 102),Z1394,Z1394⟩,⟨Z2235,Z6138,Z2235,Z2235⟩,⟨Z3105,(R Z6877 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4495,(R (R Z7819 u44 44) u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z5276 u15 15) u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2469,Z6356,Z2469,Z2469⟩,⟨Z3359,(R (R Z7154 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R (R Z7422 u64 64) u80 80),(R u65 Z66 65)⟩,⟨(R u93 (R u86 Z1077 86) 93),(R (R Z4788 u72 72) u84 84),(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1800,Z5638,Z1800,Z1800⟩,⟨(R u113 Z2719 113),(R (R Z6576 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z306,(R Z4008 u72 72),(R (R (R Z7551 u44 44) u64 64) u108 108),Z306⟩,⟨(R u93 Z1293 93),(R Z4950 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z6003 u44 44) u108 108),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2976 124),(R Z6779 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z504,(R (R Z4227 u15 15) u79 79),Z7706,Z504⟩,⟨Z1416,(R (R (R Z5196 u15 15) u79 79) u84 84),Z1416,Z1416⟩,⟨(R u109 Z2315 109),Z6192,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3201,Z6959,Z3201,Z3201⟩⟩,⟨⟨Z789,Z4546,Z789,Z789⟩,⟨(R u93 (R u86 Z1535 86) 93),(R Z5328 u84 84),(R u93 (R u86 Z1535 86) 93),(R u93 (R u86 Z1535 86) 93)⟩,⟨(R u113 Z2510 113),Z6404,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3458,Z7203,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R (R (R Z7446 u44 44) u80 80) u108 108),(R u65 Z115 65)⟩,⟨(R u86 Z1143 86),(R Z4837 u72 72),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1831,Z5710,Z1831,Z1831⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6609,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z361,(R (R Z4056 u15 15) u79 79),Z7583,Z361⟩,⟨Z1344,(R Z5024 u102 102),Z1344,Z1344⟩,⟨(R u45 Z2084 45),Z6054,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3023 u60 60),(R Z6805 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4263 u84 84),Z7735,(R Z559 u79 79)⟩,⟨(R u124 Z1446 124),(R (R Z5230 u15 15) u79 79),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2332 45),(R (R Z6265 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3259,Z7049,Z3259,Z3259⟩⟩,⟨⟨Z883,Z4652,Z883,Z883⟩,⟨Z1606,(R Z5353 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2528 49),Z6444,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3540,Z7266,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z163,Z3855,(R (R (R Z7472 u44 44) u80 80) u108 108),Z163⟩,⟨Z1179,(R (R Z4874 u72 72) u102 102),Z1179,Z1179⟩,⟨(R Z1868 u108 108),Z5752,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2846 56),(R (R Z6648 u44 44) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z378,Z4146,(R (R Z7636 u44 44) u108 108),Z378⟩,⟨Z1360,(R (R Z5071 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2180,(R Z6098 u64 64),Z2180,Z2180⟩,⟨(R u124 Z3079 124),Z6834,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z582,Z4404,(R (R (R Z7781 u44 44) u64 64) u108 108),Z582⟩,⟨(R u29 Z1483 29),(R (R Z5252 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6318 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3319,Z7091,Z3319,Z3319⟩⟩,⟨⟨Z980,(R (R (R Z4734 u15 15) u72 72) u79 79),Z980,Z980⟩,⟨(R Z1657 u80 80),(R (R Z5385 u84 84) u102 102),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2577 49),Z6478,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3619,(R (R Z7325 u44 44) u108 108),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32880 ok32880)
