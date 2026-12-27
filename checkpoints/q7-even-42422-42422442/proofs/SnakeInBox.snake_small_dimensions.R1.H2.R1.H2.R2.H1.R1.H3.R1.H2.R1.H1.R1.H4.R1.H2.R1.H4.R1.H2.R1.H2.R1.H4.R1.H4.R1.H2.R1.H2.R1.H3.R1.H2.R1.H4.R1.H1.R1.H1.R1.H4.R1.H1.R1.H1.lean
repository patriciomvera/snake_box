import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s29948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211609) (lf 57349) (lf 57349)) (node (lf 59926403964941) (lf 138550679928886) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921925) (lf 90170355810340) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980484325) (lf 140747555143702) (lf 16980484325) (lf 16980484325))) (node (node (lf 13490004103) (lf 13087522846) (lf 13490004103) (lf 13490004103)) (node (lf 1098981675319574676) (lf 9371900838335818137628) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1744981) (lf 1130537660042870852) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 8560172046994641551398) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516339626131) (lf 900827139401121836) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559213) (lf 9298023803242437673012) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 7231871349203642138632) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106334) (lf 936857580050448454) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123158188507292) (lf 98966515908636) (lf 123158188507292) (lf 123158188507292)) (node (lf 56630687948871) (lf 1130484879725854732) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852630117) (lf 1153012773601722382) (lf 7852630117) (lf 7852630117)) (lf 3490079))) (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 7449468971) (lf 139651399532616) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323589) (lf 137999849816102) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503516619794991923246) (lf 747687704002871332) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 42333143932933) (lf 12885450816) (lf 42333143932933) (lf 42333143932933)) (node (lf 135801968320663) (lf 9371810767442782191646) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 140750776918086) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 891820483057057848) (lf 17114783987) (lf 17114783987))) (node (node (lf 10256777044238822162438) (lf 954862082686738484) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523341879) (lf 954868679756595264) (lf 8523341879) (lf 8523341879)) (node (lf 9298167940976408625308) (lf 7674737322161552801800) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249050817) (lf 1062977062656868440) (lf 17249050817) (lf 17249050817))) (node (node (lf 1026919682631049378) (lf 109961766567966) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1646665) (lf 1130533258238197772) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 7305649324896429572116) (lf 7449944167) (lf 7449944167)) (lf 3309881))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 532527) (lf 123159664394326) (lf 532527) (lf 532527)) (node (lf 61028331806735) (lf 1130538757541249062) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906709713) (lf 7674728330355460833316) (lf 15906709713) (lf 15906709713))) (node (node (lf 25840603750411) (lf 16912769148) (lf 25840603750411) (lf 25840603750411)) (node (lf 516123) (lf 7896071249239915102252) (lf 516123) (lf 516123)) (node (lf 12618104419557713788998) (lf 17180876888) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17249001717) (lf 1044949469739221048) (lf 17249001717) (lf 17249001717))) (node (node (lf 1237129) (lf 918844280247222339) (lf 1237129) (lf 1237129)) (node (lf 17248559293) (lf 9372081013107238862932) (lf 17248559293) (lf 17248559293)) (node (lf 17248821471) (lf 1153052355618258952) (lf 17248821471) (lf 17248821471)) (lf 3482023)) (node (node (lf 3825524773) (lf 117659287601196) (lf 3825524773) (lf 3825524773)) (node (lf 57729259970569) (lf 1130531059349127182) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 7674728321559367811092) (lf 16577781959) (lf 16577781959)) (lf 3293509))) (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (node (lf 31339638464533) (lf 9371720694350722990108) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 138005084799032) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 1098968476817227812) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 774708756708950046) (lf 1204243) (lf 1204243)) (node (lf 1400987) (lf 7896026214343152943150) (lf 1400987) (lf 1400987)) (node (lf 53332287348809) (lf 1099009161364930670) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 891820484265033796) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 116553870327875) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 936833943771676680) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 1153029266142167052) (lf 1892581) (lf 1892581)) (lf 3277077)) (node (node (lf 860217) (lf 105565196386356) (lf 860217) (lf 860217)) (node (lf 1044949476249747652) (lf 1062934734143586324) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960235) (lf 7305649325995941199894) (lf 16040960235) (lf 16040960235)) (lf 3408207)))) (node (node (node (node (lf 90119) (lf 3342681) (lf 90119) (lf 90119)) (node (lf 59926403915789) (lf 12885540928) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 1130512369127571492) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980484269) (lf 891795195497594902) (lf 16980484269) (lf 16980484269))) (node (node (lf 1006739467) (lf 11678277678) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 7895981169550786134046) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 936857584546742342) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461525) (lf 8560226090190170095654) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12147925125) (lf 107213927071788) (lf 12147925125) (lf 12147925125)) (node (lf 12685058205) (lf 7822284278442500816950) (lf 12685058205) (lf 12685058205)) (node (lf 2056395) (lf 1153012773199069192) (lf 2056395) (lf 2056395)) (node (lf 9408965512754617893054) (lf 1044943972181147718) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 417827) (lf 112160655638556) (lf 417827) (lf 417827)) (node (lf 98531217785703672605851654) (lf 1130494775330652172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 882783598196326414) (lf 15906709733) (lf 15906709733)) (lf 3309863))) (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (node (lf 61026049810447) (lf 123158993305676) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886822541) (lf 1130512369261789222) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 9076545771971115532324) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479093899) (lf 13423370312) (lf 112710479093899) (lf 112710479093899)) (node (lf 1107986125593821334) (lf 9371954882630858309662) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1098995421161226388) (lf 1044949473161969744) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783959) (lf 1062957271447273528) (lf 17114783959) (lf 17114783959))) (node (node (lf 14429642899) (lf 1144013269854871604) (lf 14429642899) (lf 14429642899)) (node (lf 12953575607) (lf 9371900858127027437632) (lf 12953575607) (lf 12953575607)) (node (lf 17114587351) (lf 1153030365385375752) (lf 17114587351) (lf 17114587351)) (node (lf 2105569) (lf 140753998102616) (lf 2105569) (lf 2105569))) (node (node (lf 1368103) (lf 117658348077086) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 140754333827084) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 747678905762365460) (lf 7986864231) (lf 7986864231)) (lf 3522875))) (node (node (node (lf 10000375941) (lf 3228021) (lf 10000375941) (lf 10000375941)) (node (lf 92487031301390908245950482) (lf 139653010145376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028197523471) (lf 108862053597240) (lf 61028197523471) (lf 61028197523471)) (node (lf 140753462198504) (lf 1153029267752779812) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 43433863667727) (lf 17046683715) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564861) (lf 918828887218683948) (lf 1564861) (lf 1564861)) (node (lf 118211661586583) (lf 1071984265065775208) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999134952) (lf 127550328864824) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 253979) (lf 109964249645128) (lf 253979) (lf 253979)) (node (lf 614467) (lf 698139315229851656) (lf 614467) (lf 614467)) (node (lf 1153045214564942032) (lf 6125057699778824273932) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211529)) (node (node (lf 319497) (lf 98967723868206) (lf 319497) (lf 319497)) (node (lf 57730333745161) (lf 1130534357884059662) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621353597059760200) (lf 1153030366190682132) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3227975))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 93089501971846011145191444) (lf 7822203199355556839452) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734856) (lf 891820488761327684) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727329300533) (lf 9003056033251550101540) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12013707411) (lf 819741998096760862) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 900815588220796974) (lf 1548349) (lf 1548349)) (node (lf 1549287205854937160) (lf 7231754255613330292744) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1711436586065690684) (lf 8560226106682844512324) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10551816850382935736334) (lf 139646433083459) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125908377215173) (lf 1044920334828765192) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 9076861010750892507148) (lf 1876131) (lf 1876131)) (lf 3293463)) (node (node (lf 3154485291) (lf 116560312827956) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249731208) (lf 1130493676490096662) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224444023324234301610) (lf 9076536757075279380502) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211601)))) (node (node (node (node (lf 548875) (lf 3490139) (lf 548875) (lf 548875)) (node (lf 846771849111306380) (lf 138551351017536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 1062939682415673380) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 1107967979624792086) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5033287691) (lf 12080930868) (lf 5033287691) (lf 5033287691)) (node (lf 65424767508503) (lf 7527055295275178770462) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308436063486623812) (lf 1044943975603830854) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023543) (lf 1062940778773020710) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 918829992434565166) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091037) (lf 9298167919530025418806) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 1062924286098341896) (lf 15101305037) (lf 15101305037)) (node (lf 2105599) (lf 9076861042636729712710) (lf 2105599) (lf 2105599))) (node (node (lf 1466531) (lf 123155772080156) (lf 1466531) (lf 1466531)) (node (lf 118210990497927) (lf 1130511268005314572) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 8781713106670514438158) (lf 16443613413) (lf 16443613413)) (lf 3195187))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 855780147877691534) (lf 14362001486) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898132620) (lf 137999850078246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 936838887815708708) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552835717) (lf 639043) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825655861) (lf 7084360466799689891884) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254355) (lf 140751448268880) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577650871) (lf 936857579513495608) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 1144014369366499382) (lf 12282159239) (lf 12282159239)) (node (lf 12819292319) (lf 9372081002112122585152) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 1153035862943596552) (lf 1843297) (lf 1843297)) (lf 3195139)) (node (node (lf 127005875364007) (lf 95669054717996) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 1130494775464869902) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 882786895388934164) (lf 6912794663) (lf 6912794663)) (lf 3440961))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 12282388627) (lf 7379409283991684235292) (lf 12282388627) (lf 12282388627)) (node (lf 12322920481182758518798) (lf 10402594872) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 140753327947984) (lf 8781541981979301953572) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 96217938911371) (lf 878301993364799516) (lf 96217938911371) (lf 96217938911371)) (node (lf 2056381) (lf 963864884029276204) (lf 2056381) (lf 2056381)) (node (lf 1108007568553951430) (lf 140754334580840) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17181884648) (lf 17180590136) (lf 17181884648) (lf 17181884648))) (node (node (lf 1269899) (lf 1135017065582231619) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 747682759421771784) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 738667310608580620) (lf 942183) (lf 942183)) (lf 3195149)) (node (node (lf 7046750217) (lf 112161863598126) (lf 7046750217) (lf 7046750217)) (node (lf 110514274869385) (lf 747682760227078164) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908965) (lf 140747421188116) (lf 1908965) (lf 1908965)) (lf 3457353))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573477) (lf 7084369465202851627036) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839151123) (lf 107762542116932) (lf 5839151123) (lf 5839151123)) (node (lf 13724904574675183108148) (lf 882796790993584166) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29139004465171) (lf 954849988058832926) (lf 29139004465171) (lf 29139004465171)) (node (lf 8389140541) (lf 9298113871936450363438) (lf 8389140541) (lf 8389140541)) (node (lf 1827037) (lf 8707538817509052563464) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345000124) (lf 1062957271447437380) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140077751713934) (lf 1135023662652096579) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747289221) (lf 1071941932593037320) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 738668407972724750) (lf 1892515) (lf 1892515)) (lf 3440925)) (node (node (lf 15772000427) (lf 139650057355316) (lf 15772000427) (lf 15772000427)) (node (lf 7181295691) (lf 137998776074262) (lf 7181295691) (lf 7181295691)) (node (lf 68726792429613) (lf 8560036930209727168534) (lf 68726792429613) (lf 68726792429613)) (lf 3391829)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 8707709974640019669132) (lf 116561655005256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 1130538757407031332) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324271) (lf 747687701855387684) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7453250302387237781643) (lf 12214362166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855654) (lf 9297942726354516951070) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 1130534361642156102) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975162423) (lf 9003056034351061729318) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 47830836371475) (lf 954858784151855150) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362592287) (lf 9371846814931498893376) (lf 4362592287) (lf 4362592287)) (node (lf 14832803997) (lf 882780299661443080) (lf 14832803997) (lf 14832803997)) (node (lf 17249067201) (lf 140751447720016) (lf 17249067201) (lf 17249067201))) (node (node (lf 99517413499013) (lf 95668115193886) (lf 99517413499013) (lf 99517413499013)) (node (lf 963880284776317062) (lf 137998105247756) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 8559964871516177481748) (lf 16443547813) (lf 16443547813)) (lf 3424565))) (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664227982) (lf 117661971955796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028331806795) (lf 1130533259983028262) (lf 61028331806795) (lf 61028331806795)) (node (lf 17248936169) (lf 1098968476816965668) (lf 17248936169) (lf 17248936169))) (node (node (lf 918828891447050372) (lf 14362001475) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516157) (lf 9297969755648862617644) (lf 516157) (lf 516157)) (node (lf 65426915254295) (lf 129752774836312) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310323415) (lf 1098987168514752568) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782210711) (lf 1135012667535654947) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325151) (lf 1144024264971239496) (lf 17114325151) (lf 17114325151)) (node (lf 23623114832) (lf 8707908112678497615880) (lf 23623114832) (lf 23623114832)) (lf 3293443)) (node (node (lf 1035923583015338118) (lf 109962706092076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874309) (lf 1130511268139532302) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 1044916484390191124) (lf 15638257831) (lf 15638257831)) (lf 3178821))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (node (lf 31339638579221) (lf 7084324429206577840156) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750412365) (lf 129752774836280) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880275) (lf 936838888352776228) (lf 16577880275) (lf 16577880275))) (node (node (lf 95667109314694) (lf 963877533110681628) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056383) (lf 9372080991117006307372) (lf 2056383) (lf 2056383)) (node (lf 1108007568553853078) (lf 1130537662727225452) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072827) (lf 140753326932024) (lf 2072827) (lf 2072827))) (node (node (lf 1279055281468424204) (lf 954875284275494988) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 97926681115943860034904130) (lf 882790748243132424) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876611) (lf 936825693676175372) (lf 876611) (lf 876611)) (lf 3211535)) (node (node (lf 3825508361) (lf 123156980039726) (lf 3825508361) (lf 3825508361)) (node (lf 128107132035269) (lf 891797948303196180) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 9076861015148939018260) (lf 7449976939) (lf 7449976939)) (lf 3375437))) (node (node (node (lf 13356032135) (lf 10469531676) (lf 13356032135) (lf 13356032135)) (node (lf 134702859460757) (lf 864776895597117468) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295916691) (lf 1062957274601717828) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 1062940778772758566) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981059645083369476) (lf 1144001175226966046) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4094009373) (lf 7896026217641687826484) (lf 4094009373) (lf 4094009373)) (node (lf 1810587) (lf 738665111585325064) (lf 1810587) (lf 1810587)) (node (lf 1720444884832141374) (lf 8707908145663846449220) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1581213) (lf 1144052852273938499) (lf 1581213) (lf 1581213)) (node (lf 8412670170696942895236) (lf 140754333794312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 8560027918612425900046) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359007)) (node (node (lf 1417261) (lf 12214452278) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 137998776336406) (lf 13758980235) (lf 13758980235)) (node (lf 15906726093) (lf 82469278122006) (lf 15906726093) (lf 15906726093)) (lf 3408215))))) (node (node (node (node (node (lf 90117) (lf 3227993) (lf 90117) (lf 90117)) (node (lf 3020201997) (lf 139650191573046) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162635) (lf 137999715598372) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906676941) (lf 882787996242837526) (lf 15906676941) (lf 15906676941))) (node (node (lf 13490004101) (lf 11544059948) (lf 13490004101) (lf 13490004101)) (node (lf 1098977826827436180) (lf 9371909845535072895004) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 64327403610195) (lf 140750642962500) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443547861) (lf 1153029267886997542) (lf 16443547861) (lf 16443547861))) (node (node (lf 10537312389) (lf 918828892922937388) (lf 10537312389) (lf 10537312389)) (node (lf 12953559197) (lf 9372080995515052818484) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 747672310840082440) (lf 1728715) (lf 1728715)) (node (lf 9445881521099734106302) (lf 8560226107782356140102) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 303139) (lf 100066027552796) (lf 303139) (lf 303139)) (node (lf 47834057990151) (lf 738675560435449868) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 882783596854050830) (lf 7315693637) (lf 7315693637)) (lf 3522847))) (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 3154436111) (lf 13690847308) (lf 3154436111) (lf 3154436111)) (node (lf 114912724033677) (lf 882796796832153638) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718443) (lf 8560036937906308562980) (lf 17114718443) (lf 17114718443))) (node (node (lf 42334217805837) (lf 13087801408) (lf 42334217805837) (lf 42334217805837)) (node (lf 855784546461073558) (lf 900806792127774750) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1098999269653364932) (lf 140754334302278) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880279) (lf 936856480001851448) (lf 16577880279) (lf 16577880279))) (node (node (lf 84023517546408279781031942) (lf 963869282075697204) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228243487) (lf 1008911876090347584) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 891787498916200456) (lf 15101321431) (lf 15101321431)) (node (lf 17249050849) (lf 140753058463832) (lf 17249050849) (lf 17249050849))) (node (node (lf 1026915284114751620) (lf 112160789856286) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 1130534357749841932) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 7674584206371291693076) (lf 7986815079) (lf 7986815079)) (lf 3359035))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 532525) (lf 138552827412566) (lf 532525) (lf 532525)) (node (lf 61028197556295) (lf 140754334040102) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248919761) (lf 882795692824231972) (lf 17248919761) (lf 17248919761))) (node (node (lf 43432789794827) (lf 16912449603) (lf 43432789794827) (lf 43432789794827)) (node (lf 1007679) (lf 9298023798844391161900) (lf 1007679) (lf 1007679)) (node (lf 12617969311018801217558) (lf 17181925464) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16577896681) (lf 1062963868517138488) (lf 16577896681) (lf 16577896681))) (node (node (lf 1220745) (lf 918844288233209928) (lf 1220745) (lf 1220745)) (node (lf 140750441922748) (lf 9372081019704308629600) (lf 140750441922748) (lf 140750441922748)) (node (lf 15101305041) (lf 1153055654153191432) (lf 15101305041) (lf 15101305041)) (lf 3514795)) (node (node (lf 2617548809) (lf 123156845821996) (lf 2617548809) (lf 2617548809)) (node (lf 57730333810761) (lf 1062934733740933134) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781927) (lf 882786896731209748) (lf 16577781927) (lf 16577781927)) (lf 3342661))) (node (node (node (lf 4764917767) (lf 3441021) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864357) (lf 6715398554930970476572) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432137) (lf 138005219033144) (lf 14027432137) (lf 14027432137)) (node (lf 68727329415253) (lf 1107975676206186532) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1543675923) (lf 878296495940796446) (lf 1543675923) (lf 1543675923)) (node (lf 2056363) (lf 9297978763947629002798) (lf 2056363) (lf 2056363)) (node (lf 53332287332425) (lf 1108016360619688046) (lf 53332287332425) (lf 53332287332425)) (node (lf 1711436586065756268) (lf 8560181070686570725444) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 34636696838159) (lf 117653516173379) (lf 34636696838159) (lf 34636696838159)) (node (lf 117111747322053) (lf 1130517864806744072) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 936825694213242892) (lf 1925349) (lf 1925349)) (lf 3162391)) (node (node (lf 860169) (lf 109963242962996) (lf 860169) (lf 860169)) (node (lf 936859236700815496) (lf 1130533258775068692) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726091) (lf 7674584207470803320854) (lf 15906726091) (lf 15906726091)) (lf 3457359)))) (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 90673421238057828838834188) (lf 116561118134336) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 137999715860516) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906480301) (lf 8560181045397803286550) (lf 15906480301) (lf 15906480301))) (node (node (lf 2885787659) (lf 11677491246) (lf 2885787659) (lf 2885787659)) (node (lf 31339772796951) (lf 6715398556030482104350) (lf 31339772796951) (lf 31339772796951)) (node (lf 48933972254741) (lf 1130517868967493702) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461493) (lf 8707800042780114944038) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295408773) (lf 1144008871808360492) (lf 14295408773) (lf 14295408773)) (node (lf 16980091061) (lf 8265006136212335362102) (lf 16980091061) (lf 16980091061)) (node (lf 1663131) (lf 882780298319167496) (lf 1663131) (lf 1663131)) (node (lf 17249067261) (lf 1062958370959065158) (lf 17249067261) (lf 17249067261))) (node (node (lf 1351843) (lf 10469621788) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 85221546852364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 8560172033800502018062) (lf 16443580645) (lf 16443580645)) (lf 3326247))) (node (node (node (lf 1335435) (lf 3342691) (lf 1335435) (lf 1335435)) (node (lf 61026049777679) (lf 138552156323916) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 936839992360697894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718383) (lf 1153012775078117412) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552835723) (lf 13690830915) (lf 112711552835723) (lf 112711552835723)) (node (lf 1107989974220062870) (lf 9372080983420424912926) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9003002017000365523092) (lf 1130531063778312272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 1071964470836232248) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671546503) (lf 954863182198366262) (lf 10671546503) (lf 10671546503)) (node (lf 12953575599) (lf 9298122889031309770816) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 936823495189987336) (lf 14967038111) (lf 14967038111)) (node (lf 2105537) (lf 9076861061328427384936) (lf 2105537) (lf 2105537))) (node (node (lf 3691372583) (lf 123155906297886) (lf 3691372583) (lf 3691372583)) (node (lf 48933703852103) (lf 1130485979371716622) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 7231871355800711905300) (lf 7449927751) (lf 7449927751)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3277173) (lf 11074117765) (lf 11074117765)) (node (lf 12282405043) (lf 139654889193596) (lf 12282405043) (lf 12282405043)) (node (lf 12322920481182758551622) (lf 138001997414456) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 130857723298000) (lf 7674737337554715590692) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 9961448981879698046982) (lf 17047249022) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1548467) (lf 7822338316140471222316) (lf 1548467) (lf 1548467)) (node (lf 135804653068487) (lf 1130534363923857512) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753999134952) (lf 129749620555832) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1286299) (lf 954873077803057187) (lf 1286299) (lf 1286299)) (node (lf 680003) (lf 698140414741495816) (lf 680003) (lf 680003)) (node (lf 843877) (lf 738667308461096972) (lf 843877) (lf 843877)) (lf 3260681)) (node (node (lf 860199) (lf 100067235512366) (lf 860199) (lf 860199)) (node (lf 99135754527527676485861384) (lf 1130538755930636302) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908967) (lf 8560226080294565445652) (lf 1908967) (lf 1908967)) (lf 3260743))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593337380) (lf 7895990175650529263644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 1130512371275055172) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 9076843009546522525732) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161207443) (lf 864777994370547742) (lf 14161207443) (lf 14161207443)) (node (lf 4362575925) (lf 7896107279136445759534) (lf 4362575925) (lf 4362575925)) (node (lf 1549291054346977352) (lf 7305541231908302716936) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 139104664527037) (lf 8707800059272789360708) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10671546511) (lf 963886879429279828) (lf 10671546511) (lf 10671546511)) (node (lf 117111478853765) (lf 1130531058946473992) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 6051198666989325418510) (lf 1925351) (lf 1925351)) (lf 3326231)) (node (node (lf 90068884478223274941366282) (lf 117659824472116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302231115) (lf 747682760361295894) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 1153011674626949142) (lf 1941613) (lf 1941613)) (lf 3244369)))) (node (node (node (node (lf 548883) (lf 3539291) (lf 548883) (lf 548883)) (node (lf 1062952877763674276) (lf 139650862661696) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12248998395249496195084) (lf 1130533259848810532) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 139104127393965) (lf 140747555405846) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9597722763) (lf 12080144436) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258007) (lf 783713201815928862) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544182333624451366932) (lf 1130531063107223622) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826975260759) (lf 1071947978161979430) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 117110136348821) (lf 918841538044854318) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564735) (lf 9372080996614564446262) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 140746615619592) (lf 16980386013) (lf 16980386013)) (node (lf 17249067233) (lf 1153051260267364422) (lf 17249067233) (lf 17249067233))) (node (node (lf 1351717) (lf 138548935098396) (lf 1351717) (lf 1351717)) (node (lf 127007083520135) (lf 891797947766325260) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676933) (lf 9076861011850404134926) (lf 15906676933) (lf 15906676933)) (lf 3277107))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260774) (lf 15033172046) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854107422429315212) (lf 1044926383417786406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960233) (lf 90165859516452) (lf 16040960233) (lf 16040960233))) (node (node (lf 112711552966797) (lf 1597518) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362543159) (lf 7379508371979579588652) (lf 4362543159) (lf 4362543159)) (node (lf 48934106587159) (lf 140754334384208) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310421719) (lf 108857557303352) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14429642887) (lf 105558351306816) (lf 14429642887) (lf 14429642887)) (node (lf 17114325175) (lf 918844280381472840) (lf 17114325175) (lf 17114325175)) (node (lf 193520556769360) (lf 1044909887320686600) (lf 193520556769360) (lf 193520556769360)) (lf 3219847)) (node (node (lf 127005338427527) (lf 98967589650476) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933166964745) (lf 85221681070094) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 891794094777892884) (lf 16040927463) (lf 16040927463)) (lf 3506497))) (node (node (node (lf 13221798021) (lf 3309943) (lf 13221798021) (lf 13221798021)) (node (lf 16308953267) (lf 711654508266242076) (lf 16308953267) (lf 16308953267)) (node (lf 12322920480632667160590) (lf 16845045816) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1990771) (lf 9002902910864219226148) (lf 1990771) (lf 1990771))) (node (node (lf 96217938911367) (lf 864776894858919964) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564851) (lf 9298113870836938735660) (lf 1564851) (lf 1564851)) (node (lf 999917328870719638) (lf 1071986464089030764) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17181868264) (lf 1099005860212703288) (lf 17181868264) (lf 17181868264))) (node (node (lf 1286173) (lf 1135017070347386952) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 1130494775062216712) (lf 1728707) (lf 1728707)) (node (lf 843843) (lf 9002749775282748817420) (lf 843843) (lf 843843)) (lf 3244301)) (node (node (lf 466981) (lf 11677581358) (lf 466981) (lf 466981)) (node (lf 128107132035271) (lf 85222083723284) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241481) (lf 8707908119275567382548) (lf 15638241481) (lf 15638241481)) (lf 3162443))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573461) (lf 7822239228152575868956) (lf 134702322573461) (lf 134702322573461)) (node (lf 102158438002440724053245970) (lf 138001863344196) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549875) (lf 891803990382542886) (lf 16980549875) (lf 16980549875))) (node (node (lf 29139004465157) (lf 963857187447791646) (lf 29139004465157) (lf 29139004465157)) (node (lf 4094074925) (lf 9298122879135705120814) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 6125057697579801018376) (lf 1810643) (lf 1810643)) (node (lf 9445872513899808129212) (lf 1071964470836396100) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302685) (lf 1144030862041055299) (lf 1302685) (lf 1302685)) (node (lf 8412670172896167502018) (lf 1130534357481406472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 7231862345302922264590) (lf 1925315) (lf 1925315)) (lf 3473693)) (node (node (lf 11745452171) (lf 105565330604086) (lf 11745452171) (lf 11745452171)) (node (lf 5302214667) (lf 1130511268676403222) (lf 5302214667) (lf 5302214667)) (node (lf 68726792233005) (lf 8707610882799672016918) (lf 68726792233005) (lf 68726792233005)) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 1062952877763625100) (lf 117661166649416) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871749) (lf 140748495478820) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438291535) (lf 7231871364596804927524) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155085) (lf 13087719478) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 9371729702649489375262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 1107994368239648838) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975031351) (lf 1153049059096592422) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47830836371463) (lf 1135002771931029550) (lf 47830836371463) (lf 47830836371463)) (node (lf 8523358271) (lf 7822338327135587500096) (lf 8523358271) (lf 8523358271)) (node (lf 16980353229) (lf 8560172030501967134728) (lf 16980353229) (lf 16980353229)) (node (lf 141304358772929) (lf 1153049061915164752) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 125906229502117) (lf 98966650126366) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035937878814244998) (lf 1044920335097200652) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 6125057704176870785044) (lf 15369543845) (lf 15369543845)) (lf 3408183))) (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959233624260750) (lf 123159530176596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523139599) (lf 1071947981182058534) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040927441) (lf 1107975676205924388) (lf 16040927441) (lf 16040927441))) (node (node (lf 918828892453707914) (lf 14362894422) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 499739) (lf 7822239236948668891180) (lf 499739) (lf 499739)) (node (lf 65426781003847) (lf 138004547862616) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310323383) (lf 1107994367903711288) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7896026205551422750854) (lf 1135012667535679552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9371810785588483047582) (lf 7896161336625625464904) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 193520556769360) (lf 1153049057083326472) (lf 193520556769360) (lf 193520556769360)) (lf 3326211)) (node (node (lf 1035927981061849222) (lf 112161729380396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 1130512367651176462) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 1062930883168108564) (lf 16577847527) (lf 16577847527)) (lf 3195205))) (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (node (lf 64325255864371) (lf 7527046286976412385308) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412361) (lf 138004547862584) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880243) (lf 8560226089090658467876) (lf 16577880243) (lf 16577880243))) (node (node (lf 95668115988618) (lf 1008913529384468508) (lf 95668115988618) (lf 95668115988618)) (node (lf 1466539) (lf 7084369475098456277038) (lf 1466539) (lf 1466539)) (node (lf 9076798001593970114710) (lf 1108015261108060268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 140753461166136) (lf 2089211) (lf 2089211))) (node (node (lf 10478020865789331144716) (lf 963882476215304259) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 97926090784102505085681668) (lf 1130511267736879112) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942147) (lf 1062926485121597452) (lf 942147) (lf 942147)) (lf 3244303)) (node (node (lf 7046897701) (lf 138550143057966) (lf 7046897701) (lf 7046897701)) (node (lf 114912455598217) (lf 85222083985428) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742795) (lf 6125057705276382412822) (lf 7315742795) (lf 7315742795)) (lf 3391821))) (node (node (node (lf 7305658333200028598407) (lf 13087506460) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322458773) (lf 7822284264148849655836) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 1130533261996294212) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 1098969576328593446) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537312403) (lf 783720904101576748) (lf 10537312403) (lf 10537312403)) (node (lf 8389107757) (lf 8264961099116549947444) (lf 8389107757) (lf 8389107757)) (node (lf 1827027) (lf 8707601867903835865096) (lf 1827027) (lf 1827027)) (node (lf 1720444884832075838) (lf 1153049061109858372) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1843357) (lf 86871887822876) (lf 1843357) (lf 1843357)) (node (lf 8412670172895966150788) (lf 698136016963354636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 8781388847497343172622) (lf 1876069) (lf 1876069)) (lf 3408159)) (node (node (lf 3020251149) (lf 116560447045686) (lf 3020251149) (lf 3020251149)) (node (lf 15772246155) (lf 1130531059885998102) (lf 15772246155) (lf 15772246155)) (node (lf 15906726061) (lf 1044917583901818902) (lf 15906726061) (lf 15906726061)) (lf 3424599))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 155653) (lf 155653)) (node (lf 7315234853) (lf 109964048269376) (lf 7315234853) (lf 7315234853)) (node (lf 44535388921869) (lf 882795697320525860) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676909) (lf 8560172038198548529174) (lf 15906676909) (lf 15906676909))) (node (node (lf 109960357789828) (lf 11543273516) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857884217955877012) (lf 9372080982320913285148) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 46734814781461) (lf 140750642700356) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547829) (lf 8560181054193896308774) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147990677) (lf 918841537910636588) (lf 12147990677) (lf 12147990677)) (node (lf 16980123837) (lf 7527136373262611120182) (lf 16980123837) (lf 16980123837)) (node (lf 2056403) (lf 8560036922513145774088) (lf 2056403) (lf 2056403)) (node (lf 9445881521099733975230) (lf 8707800060372300988486) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 319523) (lf 105563585773596) (lf 319523) (lf 319523)) (node (lf 56630151012359) (lf 1130493675819008012) (lf 56630151012359) (lf 56630151012359)) (node (lf 7852564549) (lf 78071231610894) (lf 7852564549) (lf 7852564549)) (lf 3309861))) (node (node (node (lf 1335431) (lf 3228003) (lf 1335431) (lf 1335431)) (node (lf 7449468967) (lf 116561923440716) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323533) (lf 1130511269750145062) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943791) (lf 8707610890496253411364) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887797121270128132100) (lf 13422362659) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1107989974220161190) (lf 9298122870339612098590) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 990909030104334484) (lf 114359611883600) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880247) (lf 107758045659192) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546515) (lf 1008913530995081268) (lf 10671546515) (lf 10671546515)) (node (lf 8523341871) (lf 1135012667535769664) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 8560181037701221892104) (lf 17114603743) (lf 17114603743)) (node (lf 17249050817) (lf 1108015258624950360) (lf 17249050817) (lf 17249050817))) (node (node (lf 1026919682161262724) (lf 10603839518) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166964805) (lf 1130537656284774412) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 738671708655091732) (lf 7047274567) (lf 7047274567)) (lf 3391803))) (node (node (node (lf 11074084997) (lf 3178869) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 139652339056726) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 107762541953080) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248886993) (lf 8560172045895129923620) (lf 17248886993) (lf 17248886993))) (node (node (lf 25840603750407) (lf 16913031292) (lf 25840603750407) (lf 25840603750407)) (node (lf 417835) (lf 7527172396562072010796) (lf 417835) (lf 417835)) (node (lf 12618104419557713788950) (lf 1062977065811017832) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17249001705) (lf 1098992666072973368) (lf 17249001705) (lf 17249001705))) (node (node (lf 10067542152) (lf 109956397858851) (lf 10067542152) (lf 10067542152)) (node (lf 565315) (lf 698134917183275016) (lf 565315) (lf 565315)) (node (lf 17248821469) (lf 6051171644292049518604) (lf 17248821469) (lf 17248821469)) (lf 3547567)) (node (node (lf 7046750245) (lf 138550008840236) (lf 7046750245) (lf 7046750245)) (node (lf 48933703852041) (lf 1130533258372415502) (lf 48933703852041) (lf 48933703852041)) (node (lf 15503777959) (lf 8560172037099036901396) (lf 15503777959) (lf 15503777959)) (lf 3162439))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864341) (lf 7379481341585722294300) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206733) (lf 17181139000) (lf 15101206733) (lf 15101206733)) (node (lf 68727329415221) (lf 140748494929956) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3422724115) (lf 783713201077731358) (lf 3422724115) (lf 3422724115)) (node (lf 2056347) (lf 9371765740242601426990) (lf 2056347) (lf 2056347)) (node (lf 12691792317210438565960) (lf 140754334629998) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 14020088513050675347516) (lf 1153030369411907652) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1288063580369010710) (lf 138546787237955) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 125907840344261) (lf 85221278679048) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 1062926485121859596) (lf 1990885) (lf 1990885)) (lf 3211543)) (node (node (lf 7046897673) (lf 112162266251316) (lf 7046897673) (lf 7046897673)) (node (lf 1044945627757707400) (lf 1130537656821645332) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 738672808166719510) (lf 16040943819) (lf 16040943819)) (lf 3539279)))) (node (node (node (node (lf 548871) (lf 3391835) (lf 548871) (lf 548871)) (node (lf 103915460010125) (lf 117660629778496) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 1044925283906158628) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 1153035863883120662) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5033271307) (lf 13087653934) (lf 5033271307) (lf 5033271307)) (node (lf 31339772698647) (lf 7084333437505344225310) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610133) (lf 108862053744710) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664330421) (lf 1153035864956862502) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295670933) (lf 819750794189783086) (lf 14295670933) (lf 14295670933)) (node (lf 12684992669) (lf 900819986267308086) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956932425629850) (lf 74772696727560) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067261) (lf 140750776631366) (lf 17249067261) (lf 17249067261))) (node (node (lf 1368227) (lf 116558702215196) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 137998104985612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241477) (lf 1044913185855569934) (lf 15638241477) (lf 15638241477)) (lf 3244331))) (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 96218744414351) (lf 139651667968076) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117504253868195217548) (lf 1130517866820010022) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485231) (lf 882795691481956388) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95118293049477) (lf 13691805772) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653868811560468630) (lf 7527055302971760164908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653250196) (lf 1062963871671484496) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577781975) (lf 1107993268392067128) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282224791) (lf 963870381587324982) (lf 12282224791) (lf 12282224791)) (node (lf 17114341567) (lf 9298167925027583557696) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 8560226073697495678984) (lf 17114587295) (lf 17114587295)) (node (lf 3162371) (lf 9076870070726705397868) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120685952352403462) (lf 138549069316126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 738675560569667598) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 747678907909849108) (lf 7449927719) (lf 7449927719)) (lf 3375425))) (node (node (node (lf 13221601413) (lf 3342709) (lf 13221601413) (lf 13221601413)) (node (lf 12148170899) (lf 6346391615862070296604) (lf 12148170899) (lf 12148170899)) (node (lf 12322785372643846045710) (lf 114359611818040) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 140753462198480) (lf 891802892078989348) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 9961593105863866925062) (lf 878288799225069596) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1548459) (lf 9298077842039919706156) (lf 1548459) (lf 1548459)) (node (lf 122609976533143) (lf 1130537662458789992) (lf 122609976533143) (lf 122609976533143)) (node (lf 17181884660) (lf 130849266401336) (lf 17181884660) (lf 17181884660))) (node (node (lf 1302683) (lf 954873085252239432) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 738675560167014408) (lf 1614019) (lf 1614019)) (node (lf 827459) (lf 7231862344203410636812) (lf 827459) (lf 827459)) (lf 3326217)) (node (node (lf 3825524745) (lf 105564793733166) (lf 3825524745) (lf 3825524745)) (node (lf 114912455614661) (lf 140754333843470) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 1153035863748902932) (lf 15638257865) (lf 15638257865)) (lf 3293511))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337364) (lf 9297942725255005323292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 936856485035114564) (lf 5839167571) (lf 5839167571)) (node (lf 13724936101522781798484) (lf 1153049058962374692) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7748434236364146507923) (lf 900827138461597726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 918829986730311726) (lf 4362575917) (lf 4362575917)) (node (lf 1549291054346960968) (lf 630578720528236552) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 9445872513900345131228) (lf 1153035866970128452) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14966579351) (lf 963886881576763476) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 1062934733338279944) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 6051207674188580175886) (lf 1990887) (lf 1990887)) (lf 3375389)) (node (node (lf 11745468587) (lf 123157382692916) (lf 11745468587) (lf 11745468587)) (node (lf 7181279307) (lf 1130494776001740822) (lf 7181279307) (lf 7181279307)) (node (lf 68726792478797) (lf 747680005273993238) (lf 68726792478797) (lf 68726792478797)) (lf 3293523)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062944631225090188) (lf 112163608428616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124496039062568972) (lf 1071946881670430756) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9298226494919463764140) (lf 8707908120375079010326) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624254603) (lf 13087703092) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 7822203200455068467230) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308436063486623764) (lf 1062958374113345606) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 69826975260727) (lf 140748629147686) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7822230220957683957892) (lf 95668451000366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592311) (lf 7822320312737077985344) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 7305793433487435923464) (lf 14832804045) (lf 14832804045)) (node (lf 17249067201) (lf 1044949469739286608) (lf 17249067201) (lf 17249067201))) (node (node (lf 3557138469) (lf 139648446742556) (lf 3557138469) (lf 3557138469)) (node (lf 127008023044231) (lf 936833944040112140) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676901) (lf 6124994653782087483412) (lf 15906676901) (lf 15906676901)) (lf 3375413))) (node (node (node (lf 4630585349) (lf 3244397) (lf 4630585349) (lf 4630585349)) (node (lf 1071952929991475342) (lf 16912449614) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854109071898083468) (lf 1130531060959739942) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248936173) (lf 1044925280483213348) (lf 17248936173) (lf 17248936173))) (node (node (lf 774704907278172292) (lf 14227767363) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362543157) (lf 7527082324569524437036) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254343) (lf 127553751547992) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310421687) (lf 1044943972181000248) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14429905047) (lf 954868679756505152) (lf 14429905047) (lf 14429905047)) (node (lf 12819226783) (lf 7896125307828606435400) (lf 12819226783) (lf 12819226783)) (node (lf 193520556769360) (lf 1062924286098604040) (lf 193520556769360) (lf 193520556769360)) (lf 3260675)) (node (node (lf 819750800901554310) (lf 100067101294636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259986953) (lf 137998239203342) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 936830091722686484) (lf 16577798375) (lf 16577798375)) (lf 3522881))) (node (node (node (lf 1105927) (lf 3342711) (lf 1105927) (lf 1105927)) (node (lf 8929043885775664726162) (lf 9371657643955939688476) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 127553751547960) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 9076689887159191650340) (lf 16577896691) (lf 16577896691))) (node (node (lf 783713206178758790) (lf 900827138327379996) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564843) (lf 9371900847131911159852) (lf 1564843) (lf 1564843)) (node (lf 1108007568553951382) (lf 1130534364192292972) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1024123) (lf 140753058463800) (lf 1024123) (lf 1024123))) (node (node (lf 1279038238836817932) (lf 112163272900684) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 85221278416904) (lf 1613893) (lf 1613893)) (node (lf 843811) (lf 7674593209172499939340) (lf 843811) (lf 843811)) (lf 3293453)) (node (node (lf 303113) (lf 116559910174766) (lf 303113) (lf 303113)) (node (lf 114912455614601) (lf 137998641856532) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 9003056024455457079316) (lf 15638241481) (lf 15638241481)) (lf 3244363))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (node (lf 103915996881045) (lf 9297978754052024352796) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 1044942876092203076) (lf 14430150867) (lf 14430150867)) (node (lf 16443662549) (lf 91265371144230) (lf 16443662549) (lf 16443662549))) (node (node (lf 46731190509573) (lf 1134993975838007326) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094074909) (lf 9372080992216517935150) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 738665109437841416) (lf 1810635) (lf 1810635)) (node (lf 9335178535360133824700) (lf 1107993268392230980) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1581215) (lf 1135024762163740739) (lf 1581215) (lf 1581215)) (node (lf 7822338331541218279556) (lf 140747891343368) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 7305649321597894688782) (lf 1990851) (lf 1990851)) (lf 3490077)) (node (node (lf 15772016811) (lf 109963377180726) (lf 15772016811) (lf 15772016811)) (node (lf 99740291179273090748661770) (lf 1130512368188047382) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429720636300764741676) (lf 882787994900561942) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 123158724870216) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 140754334023716) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291503) (lf 7305658340891777351716) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 42333143932939) (lf 12885426211) (lf 42333143932939) (lf 42333143932939)) (node (lf 93696104730988573316399126) (lf 9297978755151535980574) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007206597) (lf 1130538759688732742) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798732086116386390070) (lf 9076861025044543668262) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 47832447049751) (lf 1144009971319988270) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309039) (lf 7896125303430559924288) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 8707745983091911983112) (lf 14832738461) (lf 14832738461)) (node (lf 2105597) (lf 9076861048134287851600) (lf 2105597) (lf 2105597))) (node (node (lf 125905692565637) (lf 100066161770526) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466154191170060422) (lf 1130531059214909452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 738671706507608084) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 385069) (lf 138552693194836) (lf 385069) (lf 385069)) (node (lf 61028331806791) (lf 1130534359494672422) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248936145) (lf 140748494667812) (lf 17248936145) (lf 17248936145))) (node (node (lf 918828892453707908) (lf 15033172035) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1007677) (lf 9371765739143089799212) (lf 1007677) (lf 1007677)) (node (lf 65426781003799) (lf 134148673929304) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310192311) (lf 140750776483896) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237141) (lf 1144019866924638272) (lf 1237141) (lf 1237141)) (node (lf 1581121) (lf 9372081006510169096264) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 9076861008551869251592) (lf 141302345490641) (lf 141302345490641)) (lf 3416479)) (node (node (lf 8486322024707295297670) (lf 11543363628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745221) (lf 936833944174329870) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 1098959680723943444) (lf 16040911047) (lf 16040911047)) (lf 3227973))) (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (node (lf 64324987412517) (lf 7822194192156302082076) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395977) (lf 130852286480440) (lf 53331750395977) (lf 53331750395977)) (node (lf 16309182643) (lf 1044925280483475492) (lf 16309182643) (lf 16309182643))) (node (node (lf 95668115988614) (lf 1135014318951071772) (lf 95668115988614) (lf 95668115988614)) (node (lf 1466523) (lf 819750794927980590) (lf 1466523) (lf 1466523)) (node (lf 53332287348821) (lf 1130538762238869612) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056435) (lf 140753863868472) (lf 2056435) (lf 2056435))) (node (node (lf 10537312397) (lf 1135019264605519939) (lf 10537312397) (lf 10537312397)) (node (lf 97926681079912863791333380) (lf 891797947497889800) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 548899) (lf 140746884055052) (lf 548899) (lf 548899)) (lf 3326223)) (node (node (lf 7046733833) (lf 139649654702126) (lf 7046733833) (lf 7046733833)) (node (lf 128106595131529) (lf 1044920335634071572) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960523) (lf 738672806019235862) (lf 7449960523) (lf 7449960523)) (lf 3457357))) (node (node (node (lf 1122313) (lf 10940039198) (lf 1122313) (lf 1122313)) (node (lf 846776247694688404) (lf 9298023790048298139676) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430134419) (lf 1071964473856475204) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 140748628885542) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147925139) (lf 878297596391964716) (lf 12147925139) (lf 12147925139)) (node (lf 8389107741) (lf 7379562419573154644020) (lf 8389107741) (lf 8389107741)) (node (lf 1827019) (lf 1153011673687425032) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902529086) (lf 9076861041537218084932) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15101075613) (lf 94568469331996) (lf 15101075613) (lf 15101075613)) (node (lf 1630279) (lf 1130481581190922252) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 9076536752677232869390) (lf 7315726437) (lf 7315726437)) (lf 3440927)) (node (node (lf 7315234859) (lf 117659958689846) (lf 7315234859) (lf 7315234859)) (node (lf 1053954476615417994) (lf 1062934734277804054) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 1098960780235571222) (lf 139104127639725) (lf 139104127639725)) (lf 3539287))))) (node (node (node (node (node (lf 548869) (lf 3293529) (lf 548869) (lf 548869)) (node (lf 7315234829) (lf 112163071557696) (lf 7315234829) (lf 7315234829)) (node (lf 42336231399437) (lf 891802896575283236) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484301) (lf 1153029266813255702) (lf 16980484301) (lf 16980484301))) (node (node (lf 1138699) (lf 13087637548) (lf 1138699) (lf 1138699)) (node (lf 1098981675319459988) (lf 6420241643651337650206) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 64327135158293) (lf 140754334285892) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443416757) (lf 1153030367398641702) (lf 16443416757) (lf 16443416757))) (node (node (lf 14295474325) (lf 94568939372588) (lf 14295474325) (lf 14295474325)) (node (lf 12685058221) (lf 864791189248278582) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 8707610875103090622472) (lf 1728667) (lf 1728667)) (node (lf 9445881521099197104318) (lf 1153035867104346182) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 352291) (lf 109961632350236) (lf 352291) (lf 352291)) (node (lf 98530627489893313900199942) (lf 747682759690207244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 140747018272782) (lf 6778560549) (lf 6778560549)) (lf 3227943))) (node (node (node (lf 1597575) (lf 3260771) (lf 1597575) (lf 1597575)) (node (lf 7449468943) (lf 117661435084876) (lf 7449468943) (lf 7449468943)) (node (lf 130306960629957) (lf 891803996086911014) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 9002758795676143108132) (lf 17114718439) (lf 17114718439))) (node (node (lf 95118293049483) (lf 13422362691) (lf 95118293049483) (lf 95118293049483)) (node (lf 1107989974220161174) (lf 9298167906335885885470) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1098999269653364884) (lf 138002668650576) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783975) (lf 1044942872669356088) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282159251) (lf 1135006070465912884) (lf 12282159251) (lf 12282159251)) (node (lf 8523341855) (lf 9298113881832055013440) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 8707754990291166740488) (lf 15101321375) (lf 15101321375)) (node (lf 141304224555201) (lf 140753326932056) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8412526040113556504708) (lf 116558836432926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 140746884603916) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 8560027921910960783380) (lf 7047274535) (lf 7047274535)) (lf 3506491))) (node (node (node (lf 13221568645) (lf 3195253) (lf 13221568645) (lf 13221568645)) (node (lf 3691421747) (lf 138553498501216) (lf 3691421747) (lf 3691421747)) (node (lf 61028197556239) (lf 138001863180344) (lf 61028197556239) (lf 61028197556239)) (node (lf 1153052362330144976) (lf 8781532974780047196196) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 43432789794823) (lf 17046986878) (lf 43432789794823) (lf 43432789794823)) (node (lf 94905178124558540946620442) (lf 7822320301741961707564) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804116164807) (lf 1130533264412213352) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248985321) (lf 140751447654456) (lf 17248985321) (lf 17248985321))) (node (node (lf 237595) (lf 109956397858883) (lf 237595) (lf 237595)) (node (lf 581699) (lf 698136016694919176) (lf 581699) (lf 581699)) (node (lf 17248821457) (lf 6051207673089068548108) (lf 17248821457) (lf 17248821457)) (lf 3178761)) (node (node (lf 466983) (lf 139649520484396) (lf 466983) (lf 466983)) (node (lf 57729796874249) (lf 1071941932995690510) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 8560181044298291658772) (lf 1908841) (lf 1908841)) (lf 3211591))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 64324987297813) (lf 783712102304301084) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206729) (lf 17181925432) (lf 15101206729) (lf 15101206729)) (node (lf 68727329300565) (lf 8707908128071660404772) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3422740499) (lf 810734798842003486) (lf 3422740499) (lf 3422740499)) (node (lf 9224227824150015983770) (lf 8265006131814288850990) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12691792317210438565960) (lf 140753863925876) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1711436586065756220) (lf 936856480538820676) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1288063580369010702) (lf 138551552344142) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 112713432342661) (lf 137997836812296) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 140746884317196) (lf 1876163) (lf 1876163)) (lf 3277079)) (node (node (lf 1400875) (lf 12080234548) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747592) (lf 140747421474836) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15772246187) (lf 8560027923010472411158) (lf 15772246187) (lf 15772246187)) (lf 3178833)))) (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 130303739076749) (lf 123158187999296) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1130531060825522212) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 1044917583902081046) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2885804043) (lf 12080021539) (lf 2885804043) (lf 2885804043)) (node (lf 65424767508519) (lf 7379481342685233922078) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 138001997561926) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 1044926379995103270) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99516339626117) (lf 900815593925050414) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980091053) (lf 7896107283534492270646) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 1044909887320424456) (lf 15101305045) (lf 15101305045)) (node (lf 141304359002337) (lf 1153049061244076102) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1400995) (lf 117658213859356) (lf 1400995) (lf 1400995)) (node (lf 127008023060679) (lf 882790748511567884) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 1071934784022446094) (lf 15638241445) (lf 15638241445)) (lf 3457325))) (node (node (node (lf 7158066364012550996100) (lf 3260777) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 14227767374) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 91269867700262) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773452463) (lf 891802890870915108) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112710479093893) (lf 639011) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737953558581) (lf 783720898397323308) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 1071971070926241872) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 140750642249784) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429708439) (lf 1135007169977540662) (lf 14429708439) (lf 14429708439)) (node (lf 12819292335) (lf 9371954901322555981888) (lf 12819292335) (lf 12819292335)) (node (lf 1144037465621446814) (lf 8707800026287440527368) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3187075)) (node (node (lf 100617059360903) (lf 139648580960286) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 747682759824424974) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 8560036929110215540756) (lf 7986798663) (lf 7986798663)) (lf 3408193))) (node (node (node (lf 11074183301) (lf 3211639) (lf 11074183301) (lf 11074183301)) (node (lf 16308936883) (lf 6420178592157042720796) (lf 16308936883) (lf 16308936883)) (node (lf 12322920481182758551566) (lf 138002668585016) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 140753462165712) (lf 8560181053094384680996) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 9961593105864873598982) (lf 783715955829489692) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1548443) (lf 9371864818334892130348) (lf 1548443) (lf 1548443)) (node (lf 135804116066455) (lf 1130538761970434152) (lf 135804116066455) (lf 135804116066455)) (node (lf 16510779624) (lf 135247849783352) (lf 16510779624) (lf 16510779624))) (node (node (lf 1269907) (lf 963880284506996808) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 1130493675550572552) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 7305649320498383061004) (lf 876647) (lf 876647)) (lf 3178765)) (node (node (lf 7046897703) (lf 109962840309806) (lf 7046897703) (lf 7046897703)) (node (lf 128106595147973) (lf 1130493676355878932) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 1044916484390453268) (lf 15638257865) (lf 15638257865)) (lf 3342663))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (node (lf 99517816152213) (lf 9371729701549977747484) (lf 99517816152213) (lf 99517816152213)) (node (lf 7718232147) (lf 1130517868833275972) (lf 7718232147) (lf 7718232147)) (node (lf 13724936101522781798452) (lf 9076861023945032040484) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1220629) (lf 918821190502998046) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 963865983540903982) (lf 4362575901) (lf 4362575901)) (node (lf 1558312546783019034) (lf 1152998479547695112) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 9445872513900345131196) (lf 1044942872669519940) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12819095695) (lf 1008922877850550356) (lf 12819095695) (lf 12819095695)) (node (lf 125908377247941) (lf 1130533257969762312) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 6125057700878335901710) (lf 1892547) (lf 1892547)) (lf 3391773)) (node (node (lf 11611234443) (lf 138550545711156) (lf 11611234443) (lf 11611234443)) (node (lf 5167996939) (lf 85222217941014) (lf 5167996939) (lf 5167996939)) (node (lf 68726792429645) (lf 747680007421476886) (lf 68726792429645) (lf 68726792429645)) (lf 3342675)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 1062952877763674252) (lf 13422411848) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249124497688531337228) (lf 1130537657895387172) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1957999) (lf 9076861016248450646038) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 12215148598) (lf 13624270987) (lf 13624270987)) (node (lf 93694038668630720082395158) (lf 7895990176750040891422) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308434414017740820) (lf 1130533262130511942) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 69826975162455) (lf 8707908129171172032550) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1237015) (lf 107214061289518) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 8265042170506912530496) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 7674728314962298044424) (lf 16980353237) (lf 16980353237)) (node (lf 17249067233) (lf 1062963868517204048) (lf 17249067233) (lf 17249067233))) (node (node (lf 88255274414894044026257412) (lf 94568603549726) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575462789314) (lf 85221547114508) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 675621311724306452) (lf 16443547845) (lf 16443547845)) (lf 3391797))) (node (node (node (lf 1409392645) (lf 3260781) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260750) (lf 17046683726) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523139655) (lf 1062940781927301158) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040960209) (lf 1062939679261130788) (lf 16040960209) (lf 16040960209))) (node (node (lf 918820095354028164) (lf 14228676692) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1405158271937331252) (lf 7822230229749414133804) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 48934106488855) (lf 138004279394392) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805995245751) (lf 1062958370958917688) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782145171) (lf 963875879145463872) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325167) (lf 963880277192065096) (lf 17114325167) (lf 17114325167)) (node (lf 23623114840) (lf 140746615881736) (lf 23623114840) (lf 23623114840)) (lf 3285391)) (node (node (lf 1035927981531652258) (lf 105564659515436) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933703852101) (lf 882790748645785614) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257863) (lf 81369766494228) (lf 15638257863) (lf 15638257863)) (lf 3547567))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (node (lf 1482805) (lf 6641602571436743295004) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 138004279394360) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662547) (lf 1153030367264423972) (lf 16443662547) (lf 16443662547))) (node (node (lf 86871016292486) (lf 954870333855924252) (lf 86871016292486) (lf 86871016292486)) (node (lf 1564827) (lf 9371909854331165917228) (lf 1564827) (lf 1564827)) (node (lf 1108003719927611542) (lf 1099008061853302892) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040507) (lf 1108015258624950328) (lf 1040507) (lf 1040507))) (node (node (lf 1279055281468424212) (lf 954875276826345539) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 46734412161093) (lf 137997836550152) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 882782497342423052) (lf 942187) (lf 942187)) (lf 3162383)) (node (node (lf 860197) (lf 117659421818926) (lf 860197) (lf 860197)) (node (lf 128106595147913) (lf 1130511268542185492) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908937) (lf 1153049057888632852) (lf 1908937) (lf 1908937)) (lf 3293515))) (node (node (node (lf 13355901063) (lf 10940022812) (lf 13355901063) (lf 13355901063)) (node (lf 134702859460773) (lf 9371765730346996776988) (lf 134702859460773) (lf 134702859460773)) (node (lf 16309199059) (lf 1130531062973005892) (lf 16309199059) (lf 16309199059)) (node (lf 16443662517) (lf 1044926379994841126) (lf 16443662517) (lf 16443662517))) (node (node (lf 46732801187861) (lf 1135014319085289502) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 7822239241346715402292) (lf 8389107765) (lf 8389107765)) (node (lf 2056413) (lf 7674584199774221926408) (lf 2056413) (lf 2056413)) (node (lf 1720444884832141422) (lf 140750642413636) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1843359) (lf 1144031961552699459) (lf 1843359) (lf 1843359)) (node (lf 8412634141899923931268) (lf 140746616168456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1597603) (lf 738668410120208398) (lf 1597603) (lf 1597603)) (lf 3522845)) (node (node (lf 15771984011) (lf 112162400469046) (lf 15771984011) (lf 15771984011)) (node (lf 15772262603) (lf 85222218203158) (lf 15772262603) (lf 15772262603)) (node (lf 16980484331) (lf 891795194289520662) (lf 16980484331) (lf 16980484331)) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 3154468903) (lf 138551887888456) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871693) (lf 91269867438118) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438094895) (lf 7674593222366639472676) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 24740957888517) (lf 12886237248) (lf 24740957888517) (lf 24740957888517)) (node (lf 135802505322663) (lf 8265006123018195828766) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330671253) (lf 140750777180230) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798700558169410289718) (lf 1153052357631524902) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10256632915856606773254) (lf 900827139937992756) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228309023) (lf 9371864829330008408128) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 1153029265873731592) (lf 16980353181) (lf 16980353181)) (node (lf 17249050849) (lf 1153056758496673872) (lf 17249050849) (lf 17249050849))) (node (node (lf 810742502000967812) (lf 105563719991326) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035945575395639430) (lf 1062934733606715404) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 7231862348601457147924) (lf 1892455) (lf 1892455)) (lf 3277113))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (node (lf 4362461229) (lf 139652204838996) (lf 4362461229) (lf 4362461229)) (node (lf 44535523106831) (lf 1130537658029604902) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248919785) (lf 7305793448880598712356) (lf 17248919785) (lf 17248919785))) (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (node (lf 516147) (lf 7822284272944942678060) (lf 516147) (lf 516147)) (node (lf 65426780905495) (lf 17181139032) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 114355115524152) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10134659209) (lf 918844280247222307) (lf 10134659209) (lf 10134659209)) (node (lf 1441187619047702584) (lf 9371909876321398472788) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321425) (lf 1153051256106614792) (lf 15101321425) (lf 15101321425)) (lf 3449251)) (node (node (lf 319525) (lf 116559775957036) (lf 319525) (lf 319525)) (node (lf 48933166948361) (lf 1044920335231418382) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 140747420925972) (lf 16040911015) (lf 16040911015)) (lf 3260741))) (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (node (lf 64324987412501) (lf 9297933718055750565916) (lf 64324987412501) (lf 64324987412501)) (node (lf 1513254010252525640) (lf 138004682096696) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 9224480056519836713138) (lf 1062939679261392932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783713206178758790) (lf 1144021518205829148) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056371) (lf 7822239238048180518958) (lf 2056371) (lf 2056371)) (node (lf 48934106603593) (lf 140754334613612) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056427) (lf 7674737355146901635140) (lf 2056427) (lf 2056427))) (node (node (lf 8117414155484147122316) (lf 1144026463994478659) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115941660810297348) (lf 1130512367248523272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 882782498684698636) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195157)) (node (node (lf 466953) (lf 100067638165556) (lf 466953) (lf 466953)) (node (lf 128107132035209) (lf 1130531059751780372) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 7231862349700968775702) (lf 7449960491) (lf 7449960491)) (lf 3359055))) (node (node (node (lf 1188989884648439812) (lf 10603749406) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1098981675319574692) (lf 9371810766343270563868) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8929188018558074372242) (lf 1130534361507938372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549845) (lf 882796792335859750) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295408787) (lf 810742501865848876) (lf 14295408787) (lf 14295408787)) (node (lf 12953559221) (lf 8265006135112823734324) (lf 12953559221) (lf 12953559221)) (node (lf 2056415) (lf 747672308692598792) (lf 2056415) (lf 2056415)) (node (lf 141304358953199) (lf 1153051260133146692) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1843393) (lf 95667980976156) (lf 1843393) (lf 1843393)) (node (lf 47834058006599) (lf 698139315498287116) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 747675609374965774) (lf 7047258181) (lf 7047258181)) (lf 3473695)) (node (node (lf 59926403964965) (lf 123157516910646) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 747687708499165220) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1107967979624529942) (lf 130307900154029) (lf 130307900154029)) (lf 3178841))))))
set_option maxRecDepth 524288 in
private def p29948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x368c0358e1f038e38c27bfc7ab0ed5378e2d584490711368e71881df19ed1d661a78758837740f467b8e5b037620261a785b70eb30f5c1cd45cf831a3dfa256c6b1055106ee81e8cf71cb605040dd44a9895213cc25641bb9c96378c3ac8e59096e38c41ee8e4100c606ec70f828d101106ee3ac8e4b1bc6396425b83dd1c82173c031818d03760a24404cda301c6122c09084e90ecf1dac3d588088eb3378c72587591c3e38c414685b100c60d1c72c84b707161f2c41e87670242038c6d147598b7206340dd8de31c96396425b8a1b0e631ac426b40cb8b6201940c283470112088c80b873b0e721cc43d5881510b61f3c3c48759071606b408e80ca86f30d341bc505d8712416e066875b0f91416628184fd09a1415e0e38e1ea0ab401419782db0461412e01e848b01c60d7c09087b90ec721643b1469f85221a7a3ddc34d009a412a276c7bb0916216c40084eca0a717642fa505181c60482827c16b01ad41362b78571005d412e2148376a093131c28650478d4215e2822c0592059410e3d58854a08306340dd503f8f0a3f9e7f3807ea07b077c718503b8f9a188440a883ea07300140905037844a188281ac76f0ef540ce0fa82e69fcf3f9c3dd5031806a1e12817c861103214d2816c3470b5e12d41c5502b80a20512814cf810f8d40963e690250b91409e27e842aa04b20544184785868a1614244835e89b30d3c1e8878489af135c27d84d8a04701e47ca502188ea135280fc6550b2e15e26d1c1431b454076245835ea037406409040dd869a037280cd0150f950aae2e0806d07390aa615482d30555405e02d808900291d6e428875a872f0d3c1cb5015907a1d9a143c07307350a0e14382cb0505404e0a486d7064e1be479c81649eff01e47bf5011825e14ac26a4b01820e14642534ab195722c0417d8ab095730bc417582ed1571403e27b84f106661c12806c6ab0939402e0c5804b033d1e3e421878ea013166c0d3500789361432802c32f054506f62e181bca00703640f78093043140061a6850f0a220dea3d4c2c70f6e1ea27ffc29b10df21bc3cec8570f393ff6109821b03de02da7fdc093016d3fe60a8814b016d3fde23b865e908f216c4234ff58126035a7f9c18f03de00ba7f8c0250af13fbe2d88389868e0e227f6c34700ca0e2a425c83d10953fae0c685bf0af13fa611189d29fcf216c3a44fb59fca1f9a3e2c7c510b21d1a5f2c0231f69218e630826117c9217e43187f390ae1fca3c2c04706f1065e0c18785032d1cf642f873d103214da1aec34506b93f9642c87c49fc713e4285842c8dcb1b543724fdf8dba3f7a7f0c3450afe0ee41ae4fdf8cae1432346c68d0de13f761f584129fb704bc2958170817b14b419c8706817702ec00c80bc9fb314541b1842c9faf052419180c902cd1a262eb84630ca119e634486790af13f5617d85f30dd11c6e40e881f0f651bce36d832d0a4a1c6c38285bb060a144c37985e11f913f3e2928fce9fa7138c2994fd18db2145c33f86f49f9f1b6c38d832d0e0d3f36262873f0ef9055e0a38537091a055a7e5c51b0de53f2636c86f10de619542c885789f8f01441ba4733802a1ccc3984fc58bca0ff21cfc077073d3f0e36d86a10e0a13ec32f4fc18a721bec7dfc869102d0e7e1a784cf0b820e7a7dec3370e113eee2c68372893b0ccc3814499893212742864fb98a6206027dbc2710d9d3ed601480d69f67145421848058d0e1b3a39bc737100a13a27d0c14b1f411c2636d87088f3f20f43cf4fb1869a062c029802e9f5f11d42864fad879e3e927d5c593084e0dea7b9c00b00023dca3afc85b0ebd2f1e5e48bc70a193ea62cd805306ed1f0640a87c09ee703e47b984e89f4f0f4c7d2c5b71f3d02660a88098905f20bc7d1c83d10093e8628682d102bd0e661a783989f3f0d3c1cd4f998b7a17141194f95869e3e623bccf950ef13e7630b82369f3711347a1c7410efd1b8e36a86e28fc73d0c3f14f998b8a0e6a7cbc5c303753e5643588169f2703fc085802e9f2307b411b4f8f8a2a12927c6c34f073d3e2e1a785c5073d3e260c685c503793dee3058f7a9f0f1ef43a9c8510ea51f7e43587de8ec320f43b0483590a220d27c2c51108593dce7b9875e9f071b643794f8190b61eea7bfc5c503753df640b87f790d61fda7bdc463085d3dbe3b788188e831d043f147fb9e7e206239fc73f0ff52a867b78aa102f229527b7c1751edd1e163e088150f093de61808f5a9eef13a47bac7bb1ee7216c4004f718f32215c3b84f6f82e629fa381c6db0e053db63dd885b10593dae0a6815101ad3da63cc885710c53d9e0f682329ecb1d0c4324f63813617ac7ad4f6190d221727afc2ad05b608ea7aec18f03220b9a7adc1ed042d3d6616682329eaf1b6418786130de91b9e36a86e69eab019c042801901ad3d4e411833e9ea31ebc3b7c8610edd1e5e43087969e9f0d441a9850c9e9b02c40cc82189e9703bc33084a69e93092c7a3c1ed060e0b9a7a2c14702ad208e79f87ae8f6b285c06489a081bb165c1bc40db81b6008406e47458e8a1ed2397c72f1046157a7a1c84310e13d0623a84a69e7f218442f4f3d8f5a3cee43587789e7321cc3c0c81f0f0121a643588689e6f026c10b477590d221ac3d647438e861dd279ac14705de055a799c14906320592798c3f708553cbe2f482e10a19) (ReplayFast.packedGroup 6 0x1ee47c0872d105a15542e44d479a8e379c6f08ddf0b4a10fc02f8039205221826cdc43f096e2cda587c4b709723952414c1bb104a207c0a0806d05560e740a182a910522c3c72e8e21039e38ca587c05b161e39ac711829520f92c3e6cd8e2d1b3a38ec70c83450afe0a545874d9b839e386c6cd8e29068a15fc1488b0f8972412a414cde71bba073c6ed481f905201b440f8e451c860ee472e4825904a35c483181c71add251e6b6806d05560e746be8d6f052a12e41548b0e904b41e441281410376050c4a3843f166e41ec6f584b71b4a387c8318e209bd7379425a8de90d8a37aa4a3d0790b1a3f3c023837906ee050c1ff8825028206ec6f08d4f1c9a38bc6d0805b0112038c01b89471ca2418c70e8e61051a0aa472a907d89722c3a831c06b20c5251e4a38945928a1ccc3f4845ea0f3394c41281410376214421f885690a32cdc42b9079096e2144719507b9a8e12dc6a850799bce3f860f08ddc9ca3110421f8e509fab128406e4e5380da0e62412c1bb104a394c7e78d75075635da7e7c06d103d394e831806b00da009402388250b1a0de41bb8515069a050472985b30c6610c428185e50af219d40a184a69ca706ec0a18e530d863f841548fd51f9e39447268e55088212e45184fcf875610fc7108fcf13f141de0dd8fe11cb60eac83ac1c71c4141ae29681709cc3145436184a70a0618cc2184e539fc20a0c72983ab087e36948358e609ca736847288e53088241ae13289e6a03f057c0c04fe19c5e0eac7194fd59bca0eac6f0482583763f5403688249fbb0fe404c4c09980e30242864f5f865e3d7a7eac1bb073220927e7c28d051e37a2797c35d0a960e2272dce1d038e38ba42bc8571c5d39161e183b71c8921ae2d2838883f707ec12c878c90c310347f0485b8da6195436848598b260dda42bc1e11c9d21460f08e5c908710fc21e8d7a904b209472683ad1cb920f60f081c71c4520ae2df81b8905320a472683a31c8520a61db83ab1c7d209e3b08014904b0f0c1d58e4e873b17141ce481f8b6e0e72075cf4f01d520760338f9e819f017406748158dbe3cba409c34d20d520461a6901e901f1b547ea468d8db21a32379c6f31f9d203622c8fdc82cf05240b34159828e05620adc14702b505560a3815486b30d141ac435b868a0d6a1b0c34506c105a60a4816882cb05240b241ad830a06b21c5c34707151bf636b86fc8df31b5c37c46f78dae1bda1c3c347070d1ba636a86e88df71b5c37d47b7877a396a3c1c7b70f051dde3db87768fa7207c3e947ab903e207239dc7ab0e751d763d5875c8e9b1eac3a647a5902a1e923c8c8150f211ce640a8738900f205440347cd902a1f323b4c8150ed11d5640a87548fbb210c3ee47d190861f423ccc8570f311e9e43087a68f1b21843c647db90c21f6a3eac86b0fa91cd641e873487eb21441fa41eb90a207aa3f5c8510fd5092642d82488ea3216c3a8479390b21e4a396c8590e59157e415855e901720a42af47ef904e157a3f6c8250abd13be40984ee8faf203c27747d5901613ba3e9c81109dd1e9e40684ee88e71fbc23947a58fda11ca1fac7d507e91e4e3e983f48f231f5c1fa42c78f4e0b1a3c6c7a5058d09263c882488e6b1e4c12441eb8f1a07aa00ac73500291cb639680148e731ce400a473b8e760052839c5b100ca10fc1c450718b7a0e5a6f1c05f1bc50aae1a782aaa08b0ecc8224287869e0a1a804c18b20113fde36e8ff69fdf01947f74fdb829a3f6a7e2c3511f893f2e36c8fca9f8f0d347e34fab869a3eaa7ddc34d1f7503b60a780ec8cbf1b7432f47018db61c02382c6db0e091c1e36d8706837306340dc41b7831a06da1fec35107f9057e0a5815e834f062c0d341a5831606920d0c18b0341068e0c581a2836b06340da4375869a0dd21bdc34d06f517a636f85e88de31b6437846ef8db21bba376c6d90dd90e761a7839c84ab064412a419f8316067a0b8c14d02e11bd636c86f4a0df0bf43734377869a0dda1b9c34d06e50a8603a82a0817b1b6c05e4f8980f23e227d4c34d1f513d5e28d8f56a0db017c0328d6ea0d7108c1bb506985b60b541524125824a00ba833c7570f71086e13982e6842b0854166821aa0cb1ac4367505787a23e7a824c0c1023d40f627782c7207a2042718c06d1f3d06ee0dd81e11c61396e01e8e5aa08716f47cf4f9580da3e52814d02907111eee2c987ba9e930cbc7a4503d903e1e9a3c5c7ab0f153ef61fc84309f2f14a47de476ba0861daa150c18d05423e5a817c7330f8d40761f48f9e8ecf1d9c090500790321fc643087f09cb70d142bf901c9c9705840c0447f868e392a075cfdf0a1a03ac23f449f893e401a1afc34506bd06f603a818d054206f2725c4b7071533de0398f8c8737124c81787f0871b01e47c541bb9cb60e342db834f03760e8481e839b19ed3906265904890771454253400f801e03321cdc06d07351e1e5808180871b38c47258e4119ed033e11185b1030a0d1c22490651076210442887ab0f921e1c3ae838d035a04740674e419c8201ac82b5065889239662ec86209c97392c0dd83b31cb120ce42d88329c83392c0dd8e59074a39041d083b319ee418e02380848eaf21643ab506190a220ea6d1c2070b06104482947a390d61e8c16341bb9b4606ea82fc0e3202f122c01e80f89c3f038c01b80ca9b47)) (q (ReplayFast.packedGroup 6 0x424284ec5950349426e17e85eb0dd142660828280a12f11d426950958cc20a02849c071005d42463048f82a11f21943d58532889f3d0c227508d864e1be4845cf3902cd42262e0839690e3032436b861f089e1f843f287410f4e1e0c4388169097a1bf23f1c3eb0fc5421e04d85eb042d421630f86fa9ed33da413647e38df61f8c227508385b6084a840c3551f52104c04d8214a0ff1f4c439507d865608da12ec69b0df1082e12e820aa0f70bcc051815b81ee056a83cc5b9036d41de2e08e30a0eb16640d050738946014442c5067809e067a831c1170d220a9a82dc58f0341415603b8398a09f122c01e8f7706bd412e2c79049808a068a7e7c3d71f9d03a60748254a05f01cc8214d45891e3512415c071105540a603b84d4a04b012c0d14fb58b363ed280cc59b00a6398a7f0c04f0b3209ec0d24fd58b36014c1bd4fc5812a3f127dac05306f13eb600c83fc9f2b0f344094f8b80de413a7c3c58d07b2204a797c0511fa9204e02688129daf163476b4f2d80f23eb2795c0771f493bf62db8efc9e4b04341404f1d87ee17a2788c24b054d3bf61e982869daf0f3c1bb4e9d8b8a06e269ec5ab00b200cc21e87c58f8a0e22065ced70196077c69e47c58f8a01fa737c599034939ae125832f054d385e27884d49b2715847cf4d6d860e3d6a6b5c12901d935a6022806b1cd533763438ff6886b163c0d1422d89160d7a065c141019635a40208cdd1e2201b41168d6d1e5508b666e8f1100da08b425784351f163a72116c22d03963a72116ccdd1e22385c1168d9300b63c9473783a107a23bf41a2857f0b9e0a248258d6a9cdf33747ca8f1099bb08b40658d6900823c941be84d71cde33744148e9c9cdf0e8470b84b71b26016c7378f2b0b4a0e2c3e38f811e5a3c741ed8efd0f6e35aa796ce17096e35f46c94e6f9c2e12dc6c983df1e3a35f621f8a30845b08b474e8cdd838e3b5a116c067019635a40208093031a08b4788834f0b8a173c01781b9065e0944153422d80ce20ac79680cb1ad2010404283a10126385c7928cdd19b6018c25b85ab07161f1c7c08d7d1e560f7473585b91dfa39bc0dc8587007e0d7411683ff01723fec18682129bb312dc1d5838a8197032c6c98dd900ce02140228e6f03a63b5a6ecc0cb1b26019c6ec8f1107ae0f54795864b039620ac74e4dd99e4a385c1be84b709ae37646be8f2a9bb3026c1ee83df1dfa3c74217840d144d35f60f08ed6819735f470b81431bb2038c01b8ed70102020c1d08cdd19b6074c73781e11e560f5c7358f1101963a72735c5b90b1e398e82081b9034a3d240d14e618b36069272dc2d5042d35f676b81d31cde0114042806b038e3a726bdc59b0345202603688089af311fc25b87378e6e1f2a6bbc0e3011200dc1a3902f08fd35d60368fa49ae301b46b6c3d7010935ae0a18dd895bb011c1ee8084886b073c76b442f885e13d421a494b8c16192a415c22f1055215e4a584b715b91556071811e80bb017403588570aaa3e2c6ba455590ae01742aa83a11aee35e46bd85ab028235b403184b708fe1f2c80a806b028635ac6b8905105120a4482085c31af935e66bb834700d60e842df90410512050c0a08d6b1ada018c25b9051202a1f2c23f854b0b4a412c6bc83dd1ae511fe031847e9cab205c29b48578aaa175c42b4ddd896e37721adc089081a0d6a728c3290685391601c840d1c7538fe29b87a7103138ee22f87e90fce3e047f28f2e9bd3017c6f1822720b5215e6f48e5d0376215c21f8a31096e05046f34de990ae37a40dd843f146212dc0a08fe09bd307847194de58b8606e26b7c2531fed215e6b788569bc307d42bc4da5a04a0e22250c4a106f5367611389d29adf01740358f8a961f2c3c6f04b358f6e3db42e4405d80ba35bc0e38d708f17160c0448039040e02947c3835c80bb06ec0a08de5087e2cd402e8de91c4101762aa83a1028237940dd8b35068e050c40f83dd0b6241cc6d287c70f961f3c80a8fa30f16017425b8e3b038e36726f2c555103e0f5c72d4da5838e38b202ec05d030a05040a18e331bca369414680e3007a06b482487329c77122c2744e299f461f2a70fc5130dd937ae2be85c89bd312dc5184ddb8b7a3e326d0c7d50ed913b627687b69b37143c2524d518a2210aa1adc0cd20ce0d6a6a7cfb508bd218601c88609a8b16141af4aef808e24fe2c683768aab394c49f8555008205045778d6d1aee35d425b8063028635ac4148d711ade0a342d8905120320e2a577ce53127e155402081411052351459a8aef20ea38ca6a2ce2f1bc23874146822313ea41544e74b359bba071c6ed4aef896e286a56ec4bf1cc5252e6f284b51bd1251e3e5901520a1251604a80b6927f15540208e53105241da41ecaef023a2b72414c06b010920960c685bf208200bc12880ec903f20f471a81cb1c31155641281410376207c2aa8d451ae635b46bb840d128e35d425b8b35028635ac2458d47167515560dd8825103e05042aa8fcf028620a402d893f1c9a390c6a88da5068e10fc01c8089081a038c4a2493f80b606ec6cd8e3f1a9e36841a2803901121034071848b06b61ee4396893f1296351e28a8851894a140c21648299bc210fc6f58b368aab06ec412881f028220a46a385551c9a10fc428455580b6050c6cd8e3f1c9e353c6d08345007221842bf808901c6) (ReplayFast.packedGroup 6 0x13e41aa83a508662b121b5c56901be238c16782e1042e2dfc5a4850b09f2447c1aa841108660daa88fcac916b20f643c5c1d716d10dae1d0856901be238c16782e1042e2dfc1038f6b168e1e2c1b54b49840e0b3c17082170a1613e4218911f16c10dae0a58a5b059e0b745648b59032601445a4836b15962e3e07b827d15692dfe28584f9168a011c0228043086640b45c181d7173618ec4818b7f171e13e42838b97094a122c56548e391c6416e0ef8b8a91c7037c2b482cf05c2085c82d912511c6449c0f18bbf121208bc0e48c32a24f078c8938c7500a60754606512787521e2a471c8e303c63242471c50b09f216f47cf83a1079a10cc4718f6b040e30ec5db48e38f16238a892d05b224a142c27c8431040e0b3c17082171375449620781e31951416e0ea905aa247448c64483c51919448e1d783b31949444e0a58a5b09f2141c889505ba0b644860ef81c9183d416e06f85b3040e15a416782e1042e06e4890862520b51e2e208878aa24318ec16782e1042e142c27c84310376447e20789baa0b7007c16782dd009e163c82d8feb222b19dc1404c3b882226ea3e0c8390f820d7260acac903a62d5206fc151029a0b8416b80df159f035c11b4ac99592014c0238b4c95932d640228c04955b1f3441f40df81be2ab45648b4d2232078c0dc85b918192b2655680df223207540eb81b90b722da2556c0df155a2e0c0eb81bf1736241c5c34aad89f2142c2b4804708660b3c170821701be2b3c8168047182a30142088aad044a2b245ff4c15808e075c0df89bb082231d44838c22959f30540eb81bf159d037e2b4804501be30ec5b8511381ee12945654c3b8392078c567cc3b1992241e2dc81b881bf13e42858151029e3ec42198569008a0b3c170821701be2d140e48b87037216e40f18b9a81bf05440a68207120e10445568ac901be2f1a564caad0a020b5c0dc85c30e122b3c30f8ac8920f2d640e48c23037216e4471c1e318e915a616782e1042e23842b482cf05c2085c0a782d702a2241c4718233031a00bc816888691fb07545b648e3a05a053c0a888fd11c6334c1128c37031a00bc2b781b891c723f40a8814d01be053c0a88bc7031a00bc1a688e2a05b444c8168b9e920f15a416782e1042e142c0a782d709f20544219834d005e06341198909178e23f48898907173d444e101820718212f1e5e38227044630ea5e3c50b0a0213e42838baf044a2f1a484c151029a037a483cb8716f62e0c111820511f923860a7815111c115a688a82cf05c2085c0a781510ad208141038b8311c3068c0c58567005d15a616782e1042e444c88a856909f2142c2198f6b11c1241618c833e9207240c207840b171d240e5ca841118d92386170814f05ae05440a6823111fa238c017890711c2447c48148e3829a242448288e3223f03245db841116f515a616782e1042e444c0a781511f6215a488ed10507ba446688c81bf03aa2d4288ccbff03922d32882d10503ae072c5ff5105981a06fc6194569859e0b8410b8151029e0d3401785692226142c27c8377086244140eb81bf0c7630ca882c151029e3ec45ff8f6b02a2053c1a6802f1f620b5c8828bad044623f288ac2cf05c2085c889814f02a230dc88a802f0316446288ac2cf05c2085c8898c37222a44660df8c10a22b159c0d151138a16053c27c8151031a00bc1a685670866444c5cf91150346304288ac34d18f2080c482840d195a075c31d8cc4a22713e4285834d0866444c1028905222a446488dc1d71735446627c850b069a10cc1028905222a2e3c205863b172944561a68411081e445463651178c7631d288ac34d0c7a320a889c567069a444c10389050822068c602511383462e0a47ec14f02a223f447d802ea05b08145c1468d8a2e0c2c3464737896a1cdc816511181460562301c5f90c0615e2887c353069e134a886c5930b22128a885cf530dd1431e38e90c6a21314ac358813909a9441e38e83110a3e438c7c186730d151ec63ce87b08bcb1b7c2f2850ca20b063c0c682308cf3118c303851b08ea0d8c87b84a31e6219e2881c6d7028e1e9a880c27b21b943fe1a6835108551a2e30085f70af119ee33d868b0af10f8e1f483e30b6e3e3287ec607086543ee7b78536a1f33dbc29c50f78b9a0e3c1f050f58b2e3cbc1bc90f3815e057a878c50309fa1352877c16721db1de429b50eb87760ee469d50e99dda347c1e38efaa1cf01ac11d50e58bc60ff2871c3110de1438628f90c6a1bf33ec73381d11c4943762cc81a684731aa42948704846b08e416a8234a1b71c5c86ac62b21a9436608384a4a0d341a411950d78e8a13ba86ac3370e0d1c9e2898726836f170c0db50d388fa03b2868c3051f05433e19386faa12b03bc84a507b85f241ec335877710ce4322393c7271f0521be43786fc9f3b02fc7ce41a18b2a0682866c6ab0e09432e2cc85950de943262f986e4a18f0c447c14f698cd63da2862c7110c564032861c71f21831a0437850bf835e401285ec6050bf615e285dc31b0df142e617b866b0dcd427e187909ea16f20ac15450b584960a02859c4fd086110062008490a163164c1bc50af8fa62192856c691022e0aa2855c4a70a0610c2854c10d094d3da617b8f690dcd429e3ce877ca13f144c84f50a58b2e0dda851c8690df5428623c80ec8feb1ddc3fa509f8e46))) (q (q (ReplayFast.packedGroup 6 0x1ac06f490988aa142c27c809b08620b84167814b1512010c10b807912123252544c1c9186d242621f8908922f17247b68860922b0bf437449119e7a0cfa487c0791d3924264c589bd0146288a47dc14b029a06023dac043002e0b8416787b5168e01c448488fb16ea242602187b5168e01c45a881cb16d11ed602187b516ba01e488b4827904e03e247dc217086a4462470c44113a5207621082168f6b2d941be80430a02141c5aa8b5100ea2d2c26984b70f6a35f45b047b580862d545a88075169612dc280850706fa134c5a282e1059e05343da822716e218dc10b8b6d040e2a240648ad08f6b010c5aa8b5100ea2d2c280850706fa134c3da881d096e2d1417082cf042e2db410389c0903b0b8405f82d70c6e08da3dac04300ea2d2c25b85010a0e0df426989d686d71aa4268404381be2f64021856906d515c63da89ce8ad3164c02383db10390dae1b5857117b22384022856903c2075c60048e18ad22f640a78151005e07841a7850109f2141c0a18141094a2f4c2698bef188a3124628848b119f12dc4b645718316063488245698ad240b4021456986d615c47b5836b19920b8416b8237177e089c1b58cc917362f6417082cf12123a740dc8bbf192215a42248045042230341018aae8ae330cc0e38c5486d74134021c043119e338c06f404397b215c40c68bb7008623ec1b583ad077231a21b5c8fb008615c446785bf03720874470861717b206345db81a906d631a463e85a500be022421f905c86d705440a78571031a0dac01788e10a1613e45ec8bb7085a44a21b5c8fb0086037c2b88bd9031a2edc467863310562384022836b081a21843de87eb08be075c5d6843f180d23ee2b88bd9031a233c2df814f02a20d3c01780831f3d0dae02289108087037c2b8850b09f22f640c68bb7085a233c319882b11c20b840a782cf02a231d4206803911f60d3c0178045008608446068bdd0406161c1b58ac5076e32d247dcbbf192210fc51148e1919e037c4708633173523862b888cf10562dec5ec818d029e05444708045005e0d3c5c9843f116523860eb8b82919f23ec5ec8571031a053c0a888cf195223841a7802f008a075c0dd48e191f6233c6548caf17b215c40c68bb718da2e540a8814d19120e9c5ed80d71779233e5ec857105c20b5c0a8814d11c201142b488ce91c32f642b888fb11c2142c27c818d176e10b417082cf0422243c5a4891198ea075c60248e183f2244402288e09223243c1018c0d03c23002487d11b170523ee2b882e105ae05440a685b9119f2b3c0dc4843826a1ac41534009881a00222b8cf6b122e037c722890f05ae0b841188843059e245c1088bd9029624542b888fb119e080c0518c071222415c7f149159086245c5ec8bb7170e0e84882850b0a0213e42838fa512292ede0a78151069a011c0174b87921e0b8442182cf122e08445ec850b0a0213e4283842d220a2e1c1eb8915922a309a5c3d1050a16140427c85071f4a444c48ac1bf1811243e48b890e92271c2c3784843922e210c487cb87037e2e0a421c2d705c23dac118850b12260b3c48b821118562f6406f84f91086243c2168bb7122a080c5a4491597fe41b45d685b1087e0224111905c921f0b5c17082311086053c0a88047005e391488e890e9087053c0a883a3176e011c017912b0c662f1c47d89150406210a5dbcc05176e308c101843f04462aba895c3ad075632d2489cf6b05c2245c06f850b09f20d342168c2b05ae08c489689131c8b2f1c3199104922f30ac5ec80df0a160b840a782d709f205440c58fb1008a10b4017912b1ed608c48968913178e18cc48b8c33175e308c1d6843f00be391248bc22303962efa489c913122e103421f8bb6a25b2e1c5bd843f0446245a895c34f172631a4894c40d1159449e0c58045005d30ae61581c71899338e31a8cb080130e8c01c845f1c8a1fa40048751014931f663e8bb71056308a670c63319c21b0c671511f887a117a880c1df18912f665ec911f22014496339865ea23f037c88f863f03be319288fc0df16eb18fc5ba511796a22d560e38b54a22730ac6118bff081a080c562510198762da2826c64101bd40b631b80de9bd3013c8804c3b83be315260ac8bb09ba22da5edc089089237a25a6c1d716992f660f181e116a92e3e1a6834f07c92b2625b894e91fb164c40ec42106ed15a60a7815120990dae1aa83a12226065c1ae40df8ad20b3c17082170a1613e406f8b9f06d610cc63c88fd16da01148168c11103a2b245a48cad16ff0f7c0eb8cc4969310344dd4ac9992a26e4481c3a51971207606f82cf05c2085c2b4836b18f223f45b68045205a13e42858433173e207482183d513761034656481d81be15a447e8b6d008a304417082d7037e075c61b8cc50b7206e41eb881d046d23f606f878a91c7078c662478b83be31621b5c053008e23f460840df8ad20b3c17082170a1613e406f88e316fe081c1b5804708661e2c5a48ac912060f7c0eb8c749693081c61d478b8a0e13e40238043094a142c219804516fe081c3c5841115962d245ed911f20862f625a4c14b14b60b3c16e8b8e8f17011c1038ac90f16240e48189ba8f17075c88b436b859e0b8410b856901be238c5bf8b4906d61044564863b0f150dae47180df0ad20b3c170821716fe0dac8218b5d16ca081c60a911f8a16) (ReplayFast.packedGroup 6 0x146c87e4beb861242625f0c3af1a792f760318dd88f4b0d2c3d24473869611ca39ac1890e6909260c4824883d7061c0f543f586920fd23c8c3490f211e4e1a4879297b70be4888425d86420972567c30b159d2f6617e815891fb01b447e4bd38a3e431a5e8c3bf20612f1e01e8d4497870bec8644bbf8b1e06925dec4490b56089c72c44a18b2e12825dbc0531af51c9e18287269767147c8714aef87ba2bba1cec07907392ebe0299008975b0c9c79d8869172a0594348811709a90446088815e973f092c089828097370bc43738b9990ba3cec4348167172f089c8674b95864e1be25c9c2fd0ede3cfc7a2909520dd2e2e35286af0c052e1e29283330e092e0e28884650a912dfe1b9851d21e92dee79d886902ca0a4437c4b7582262dc634384a696db18ac38880bc96bb2e645cb850c96ab3f340b24b518a5a0ce4384812d216e109a413c089006e209a5a6cf5906852d2e29b8b499f7e1be25a2c52d06721c1259dc3eb09dd2bb627884fb15d71a1c8544acf8d021bba564c233046e024c8494aaf8d521b32549c6131f95299e19b862b0e0525ae353904692130ce429680bd0e0a189c8234427867241aa20dc41b084e1432481c16f066e036a47ec3d51511128602884a091c70f746ba48cf8b86410241ec06b0b8640623e2c0171f3d1eee33f86f08f6b1ed46468c89076e31a23dac7b518e20eac63647b5874a0e8c652478b828213522c4c60b016d14060138ff087a70f6447e43cd879a23f216ec3cd05af10847d4416381be0b5c16e82d702c61ed45b4820f16990b760f18c3a85af18cc16b820f02c61ed416e81df18b90b760b182d7041e1ed4021912100f24404280807107a6112416e45018c82448a1e9c1df17650b762d5816305ae083c3da905b0066010c02a87c4841f012c10742d782c62dd40ea863f1835003e0078120841f165410781a282c705040a183d30f161eec16b83dd07ae0b74035814b02a2010c0b18ff885bb140428384d3119e071c28384f9094a053c0a88bd1185e309c41e8c2285af1e2c3dd850105ae0b742838829010a0a8c033806d09a6233c0e38c2f184e12dc5d7858905c20b3c16b82dd0462074c5ff81a5050219844fe89d70522089c67048cf838e2faa3ddc8cf10521eec60f48cf98a22f4c5f7814f0a0213e4283815107ba0f5c2528c4509a6312441ec48b096e25b44b58081005d1eee5f78061030a31445e985010a0e0214033806d1766134c62484b70b6220f42b487bb189a2e2c1d58d76907b31445e984f90a0e1294622848b074a2cea1e9c3d30f17005c020804287a71e2c62a83d3038e30ca3c5c3d303c2072c60f43d3829e05440c6806b176e00bc021834f07a610961f0808487a710947fc422d8456112441e8a9282c7182c05a40df921232b448180df18221e2c5bf8b6c827f058c81e40df827e005c02580de827f08b47f08903074204fc6628909195a32e41e98c9507be2db402c822d17c2238c63c848b0d861cdc065422d921232b4481813f198a0f7c5b683d3192a01644718c79006a32e41d0903f19ad04fe0c588e318f2240c4848cad029e140427c850702a2078c5b683d5197232545338cd7094612241168081027e00bc5fe910f119d08b64848cad1206078c5b68cb914ce238c63c83d5192a16942bf818b0742053c16782dd02a22f8401e822d0f723f9423f8bfd00d200bc2b382810349299e4818909195a078c5b683d5192a32e44718c790afe0e8462c8fe117c2413c0e784b5096e30dc66d82a117f9238e4848cad12060f6c5b683d911c5240e4818a67155e2ff4034807715912abe5578b6d14ce01b45678c95022e30dc28082d705ba141c65c84d318b20a8c25b828d13f92b3e4818a6700f201ac564cc9516da0ecc65c4903920631e45338055121232b45578b6d00ce01ac0368069178630dc64a8bfd159232e40a181850b622e7c6bb8be0955f078c662890318f2299c00b8909195a3e1c17082cf042e075421a8c109207299c5578c3715da30dc4818a6705c2140416b850700ce01b40348bc3046232545fe8cb909a6088c25b8aea9207240c5b683bf1971240e533806d12063252533c0df159e3314533804100962db40ee8c1094cf2b3c6628a67192a0d3c0a78151168a00bc61b818b038a3042564c04d08463fe2533cacf198a24246568b47084631e41d3837d159e331417082cf02961404283815103c62db402080b5197205041098bfd09a62b245334b4785c20b3c0a58151016e02ec0258212959f24246568acf1f4e32547b58bc3089218ec6694acf921232b45678b6d1f4e32540218f8718f20ea450b4acf81be2a260208084921311544848b9f15120b841678213159d2d160a78151031a01e40174acf8a16052c27c8151017602d4026842a951324245cf84550a16053c27c815100962b3c5a38c95168a30dc17082d715122f0c21f82311fd12a260338a88968f01b4544cb6d15122d165a28aaf80d62aba5a2c151029e24245cf804b0a16115427c8acf9f6210ac7fc4aaf8f162db2484c09b12122f0c5678aaf15db07245b64ad180e60f9a567cc3700e2010a557c9091786026c03380de94cf053c0a891269213026c4848b6d14ce10fc64a806d01bd299e5678c37017e115428584f9013610c417082cf02960b5c10b82310446299c57680a3155d2b3e4848b6d0136)) (q (ReplayFast.packedGroup 6 0x473e3308f40a14f0bf48534fff86421a6c7ff825c8e7703c4079873a969b0a6437e81a90c2e2d325a8c6ab16a147360d78230a397094c33a8ff6a393050c1f451c7a3063d6a8e2cf3b10d2418c16d8f9ca38707b48d6886d0ef63e728e0c6b1026a12b448784d69edb118c7b651bfa312140c7ec51bd8cc21b328ddc045028946e67a28e3d236f099c83751b58d061b4a8d9c2f501ee3d127b4c0f71ed146c63d791af862a0cfa8d6c2fd0ede3cfc8d64f9d864e3e72624c31f189146b65ec8f630dd146ae34890ba9cc31dbc7a2479980a63982134c7710f3209a2853c76f1e7e3d1457fc26520dd0a6e08e829b214e059257dcaff15f60ad45854aff85620acc57f51a986560d0a7b8cf7104d9469e3418578a34b0ac473e486785fa219c5ec51a3842e084c0258e6ea343207c8d081d703aa343a8d0c1d3103d467e025804904f945ce8b987ac992318b4648519d8502013c13f502582ba40928cdc02d003e02d28ccc32702c92dee1938b7aa32b050c8ca5197864e059a255c5150866140c2555195a2f2011413e5193887e361a8c8c38f07cd07fe0ff86e4a31f163c2c58282a31b185c05f8234a31711d48c4c3631f1d461e88b86faa30b063c0c68232a117433c193908aa30708dc11980711fe945e613e91790345460634d86fca2ff092c3428677184d40ce36f9032a2bb11d428a83630945079e434915d0dae0c7c0a48f3b10d2059c14980bf0f46079c11b4075a2fa01d4118429386422e54149816499931b74664517d846e08c42df904092270c2c34089129f5f14547d7517b8d021c2c5d9410f8a3a0c240875135866244d2089c6870a32044a812d179204a09f2831c3271e7621a483150cd866643328bcc27d0b320a0262ac24b18a9044e0898f40858f1e04163517784fe16546ec517590e61bf28b9c869172945c635582a6a2df175c3694823904641ba8b6c52b027205c289ec32d2279219e3bb8866a2d7189c38151278c46449a606c609181945a67a8833e96ab11b45aa516780ce01ac11850bf826242fa8b2c2db04e2084a8b1c32b22c31c941a15145860e06648a248cf89ae01ac467515f83be078c0e48e769a03071c680515d8c2e433a8adc2fd1e8945662e586d0a2af11ec35186771bc145560c090a9860e42a289dc3272275454e3958342a2a3092c151514981364522864c2fd2191219e43386e48b131624108514f90ba21a412e514d96ae07845b540d580ce021400c80d4a21f0c9c12e811d221d09be13782e6a29739f468481d91c5545263a18bd8a28f092c35582a4a10f0bf484351458082084289dc1ed04623d9c05f86172276059a8a1c06b1bc9450611b82310b7e44fe0359040a27b1c641a1513b9e72433a88cc337223144e63558b44a26f12247574f47866a3d1a608c605182144d63588139054d44ce20786e8836b06dc7c481b500ea135a894c24b212a3d2436e9128a1571454855513185e21b9a897c681225b1c745d9512b8c2e252a894c24b1e920cbc36f8c26a24f17e478e51238d0e043414151218b761afa88ec6910c2e1bf2484c71d1211446e2eb83e6a23318bc3168d769213182456740bd817a188c4844aa782e62a9a7e5c6071f95445e63e8874a22719dc5f5511182660e4426b510f9e720592831cb9520c60592885c4f30a0610ca882c16b028944060a08427030143f60c88d7aa1eb07b419b862b14ce338c2e18f66a1e718ac05e50938636424a7ced0cf1f3a059a871c4111d4543263748f6517b1431e27890b2a16f0b4c13e50879e7e1dbc1838b9317b21ba416d9086a153041435d50998dbe07c41735095860e066c342827ea1272174433906d96f631f2835c5d70d9d04960958124a0bb019c04246bb81661aea82dc6850ba21b4a826c19b0d0a0a0a823c711201940fe330903d88ea2c02818c14f049a3d1a7fcc2fd1ff23d12816c5d50d0a1b3a72cc0d31cb140660cc8109050540267468e0d051a3b1a087c10f21e53fe67b2906e9fe3118c4a54fe983323fea7f1c3070c0a066c10c4fcd97261dea7e0c07503710406080810f005d3e5e28a8c949edb0d8c2174f6b976e12a27acc46d16753cf61b28cac99c30b6c16682e119c13a7616d82cd04fd3966068802e9c8b03f40174de1849e197a6ecc27f0502013c0d14d7d8d523e5a6bdc24d005d35de1838f471eba093c2bc4d758a2a0d8c61d84a29a8b3cfc37246bb8a3a057a35ac6bb0d6934f66568017008e3e341f34ce38466335c11b4ce19eba37841734cdb80e60f9266bc0712081334e2808579005a0362664c24f05cd308e1a6834f07c10a166118284998b0b9c7ae8cb983e215e2568d00315a2019c8014caf809a0dea32cc6590af132b61f483e100da3e3264ac363085514b629683390e11324631785788d6b1ad42bc4c8d83e23c72644c3151ea531f63a2833e98f341bc634c0ef0cc212a262ec31902cd316618680b3042d315619882e6989b07c42f44c49823a0592622c363186d30ee281842a986f04342544c338d4a3022617c24b025a0a9a615c3650b39309e2bc8c1b03620a92611c2db0431307e137821898371a94357857898230c1c0cd8c0d83da084a604c6250c5215e2603c6d71f812d361958b4c980b0f7c4144c0185e2442a276c3bd09d92e7e3438b9e96ff165c5bf4b758a322dd25ffc5a11bd52ff623a90d897df) (ReplayFast.packedGroup 6 0x4ab43618edd1d5e1614768913708160d643de87bf106a212c47e85f50aae19c412b8aad177e38f2556c6c50d863b4489b8edd1d5e161495687c11d8e102c1ac87bd106a23f42fa854f0f723f942da81bf1cfa0a8489f8e010d622f7495948fd83f208148258e3c8f834ab436186c51dba3abc2c283df0c8218ec76c8edb0f8223f46ae47c1882200e43e08da291fb010447e905d1d7a361c6f18aad17794ab63628eaf1da216d41d092aca56b3bb41d28f06a5673f3c75e52b189ba14da89bd1371db94abe3b7915aa22f445c85d5273a4e642ea956c3a5077e344c7188ebca557143c2514e839d0e0e9474152a981de12a27dfc5391f7e2e520ecc1bb1a56076475f52a78a0613d42514e798a46425a712c4fb0a91344693f8a8899f7389467d8d110382341a712ce7903b207347124e799c6e070c73c52a584ce050c6df43618a2a128a0cbc19706c14a8e1ce86b10b9d409e7688e6503b234da72bc511204e1522724ce57074a3922950c50f1e814a7e395916ea06b456c81a8164a53b0bc429c8817103221a479f90bb0dce1a4433086cea537092c79252998e42434293ac68124e94a5e303928ea52b0c143928fcaa40f1c849035293866e1c0a948c5b7072d4a3e38e91d2889f0324227528d85ea3d12945c3251695436628c90d892db0bbc4b65215861e4852842c32521092e7e1848b9e85c30b840b185eb059e085a09fc149027d2b268c28ac890e30c9c4384e3b874638ea5cdc32517352b6e1908adaa2d30bbc8b45247a48e1dea5ccc3171731428e8518536a5130c6c18b831515c93a4e92b92431b1f34641dc8d329aff3a4c6bf82251b1d4a1e17d86e6a50b0be40ac4f6b826a1cc2561c10d0d0e3dac8914a59901e29624b6c2f91585253e4b6894f09ba25324b6c4e109c625b28b4d16902b1093607e824c9a03340473881c91a1534060ef8d00a507165c1bd4f659eca203a79bcb9317b20b6c79b5281901e26da93fc021002e02d2657c7790a712cae2e2857895e72bc426e8af2964f2c9c26e8b2a885310a4657527d854213420fbc1f70bd10a161428374a4f7495c92ccd1924b234ca93cc50309ea129a93bc2f91e8949d618586f4a4e748dc4395271969214e2851d0a3102d49be12189c684ff0b4c164827ea4b7062c92d4fe9860e084c7f48216a4db147c37a526b910608f444452698636301a933c2db0496338a561c2fd1585420e05b81992106467a932c479027533761278cdca4c70f047734c55829a31528a6d14d24c3077c0f18c56a4bf01341bc4d05860e066480c8d0504f949761778158a4af495c77783a91e11496e0c78212a4b30e9c6915257876a0f04770424d88fa093292acfa906e63f1c2cb82829a1b34340ef81e11a65343668681e31d91494e2c5858f04fd494691c8a06a2cb16341bc515f8ff61b9a6b5cdf91d9e0a5473a4d0f938e277411f8a12850b014c1424d05860e4592681d15f1a06072c0f08cfe9a07457c68281c71a1d040618490fd050209fc0c5810099f335ac68181bf19f135ae0ea81c91c4109361268d6aa49f265c121899ea49b443430a524b940a492612089ce998b0c1c66250e3a1c63b0a923c76f02b139162f988668093012472252458ede2f6a921cf011e2a0ed469552418b260dca657c593195d297e17782ed05e2297a91fc06d247b011404247798ef20592876d0ed02c948ee022905c850b0c1c0268051050948c6918899ea2a304bc269406f80de01c48a8523993a208fc4dd5225a44e48926bdcf5d1af60b9a91bc7ab0a71489691289cc9d27089c1118e92a46b01bc0338144a4672664120899ea463265c11f8998a45f0c64916c5390ef2059a915c2b3151548a618c90eea44f090412189b0a44b08f44db5223a06a3122910c023002e04528d3c675234d474e28b91d295530c6c18c8aa8a43f11ac26d51f785fa1dbc79f8bd90dd2026c8fb521d826206bc154521b820e057a5fec51917f9474600c91d0a433006400b80d684ab0694011856504a919667a786590a19485e2cb868ea42b183c33e86eea427196c12a429b848e0c7c14d415b85ea056a908c5170945483e3438f24a38b04747ff46bb861a1aea088c519061a02b4088518186424602833c52b2041402e19791c4834341d40d0900b175e419c255520da0ea0684377520b860a0ca48b05209848e3dc2903c3050f7509b6175826ca40b12e40b248158bca2052901c2f10dd1480634886c8852f1a8c14b51ff8d4611ec26851fd8d461ab485e42978d5a180a10fc21f052d31663058c58a3f70bdc3724a938286057a3d8c30f15250a661238315235e1ec414c51b7a36e3d127b8c2f51ee246ca8fcc6a9204147de2f582148d7b1af481051f58162084232ec65d08fa09528e1c60923461bba8c3c32b0602470a135c24704d521be18d9186853b0c84437829ca3e7479437d4f9d9e7621a47ce51f18bd6198437251ef8cfe3d5a8e7cf4520de03bc8e751ed8d22135a8f5d06f23d31a448de51e7a3663d9485c51e585fa21b443a8c7da14e31f28f1c6b10da11eee28b87ba9ee303dc7b851e1808202da8efc85d0eda0bd47a2825f20dd477630386eca33708043d14bef869a0d448cd8bee8c1b146c30651db80820512306c60d23b319f437651d78b6e15e28eac67f0da5474e33f86eca2731c2c89c51d1802e03628b6c33122d9)))) (q (q (q (ReplayFast.packedGroup 6 0x2d7c56e8c6a8f9f212c3e182dd07421f3c7da883716e3142427b842d041e10aa3e7c7cf1096013c0868bbe906f191441b47cf8f860b745b887990f9d2dc627b850516e1212e5fa87c305ba2dac64983b310952fd63e182dd17ea0ed465c4bf598662d7a570c43f13a51f0e16c8c0500ce01a4035802705ba1b7c17186dd05be062c5708bbb18522fd43e18c930b1e15e411885b504460ab464e829513951f0e60282dd00d630a40e787c295c330140358ae107621f0c0e78c308f870b743e14ae1980a0b6403384ff00d201ac16e82e30a0a08c46478ca70b6a16cc116c4db05b20b7c15684ff02e208b45f681c717e108b61168bb1038e2ed2116c22d1842310461e84bf0522089c570422d845a071c62f4ca7986a071c62b4c8f980a009c36f86dd03161d6c2bc858f18ee0e9465b4c05808a2f461d08084909321245e88c8f0746329a5e8c3b7074a322a424cc6b18de0eac63942dd8742212491f82dc90932f4467781e318ee2116677818b0b362cac3a9c1c91869004642288490e5e1d4c00880a485bb2f445ad83a119de2dac6028b63176e166c17182d105ba204e409821697a32f4467e83bd1a1135060e58b529a13062c59581cb186133f65e883bd07820e846c9806d16cd2f466778bd116d60e8491f4cef8316163c4714cb98792323a658cfeb0c95319622a85c500f24072595c6df0dba0d3c5954c3387622d9a602c3c316cd2f461df8cb696f3151c6534add8776322c556c645194523f63228b7891c71b7c36e834f23ad212e65b83b516cd20de65187eb990e0ea45bc47cf8f9e2d9c64783a918e51f3e3e78b5b076631aa3e7c3a5077e2d7a3e1cc530762312a3e0c14117f51ee6625806518411d6e36f86dd03160d342cd85788eb31604244840b06b11d46035923c8e97165c95047498e5646a2000c3a30816160c1c4800106b91d1e1928fd70c3e194e3c091748aaf1b6c88c449b8616144c86144498ede3cfc3d5835b82ae41ba0cbc587032d07d63388847100106de0db849b1a5106e6265908880730e842e886c30b6a1b1401c801f002e00741ad8051008e112495181b92082107460d86410c7607d478e85e924f23eea224c6c5006600e41ad804700a60f3220ec41d08923c341d78f1888930ecc1e28f06883b34dc69883ab1a510f368a581cd038233f21c3c41d1e0e3b941db8f0c86b700e41ad83a1008a005c01986c5070e074c1e643878b6a3e7a1adc5b5074200e400b86c5036e11247cf849a807317442da83a10d8a00e41c386c300660d6c224849b254634041df81c91d29126e77283bf1e19112601986c51a52408c1e9c1c71a110e1e2e886c50b6a1b0c019803906b60e1c0ef8032870f1b1469486c51e5a0e1c684435b874206dc1a6837906ee12041ff835b07560ecc6a18d311f0e0f4c31d8cef1a7e350410385810bb217d441b884b03a633f40c58bbf0346095c1838671042e194c65c435b83be34da0dbc1b71a6e0ea477b41b7874a0ecc68f403980661b1401c835b06fa06dc1d08829038e3a0a20ec41d1dee0e8c78c441d86fa0eac95a43cd9c9239921c3c1c7006500e601c835b874200cc3628d711052071c74340398d8a00cc01c81b7997e330c0e381d31d2a35a47324057838e3a5201cc3a1075600e43628cb1196600cc0e981bb107a071c746403980661b14602863b20ba071c11a8e9f1b0211246ce40338d8a3b4401c80330742015c0db8d1311c63af41d58ec70ad2301431d8ed91cfa3b6c56e905d00d2361c0678e00836f0ecc75e8f2d0aad015e7688017008e344c1e283b31d8e3e9c75e40338d8a00cc68988fd0d8a00e40198d1311c63af42e88ed10d863b741ee87b9069a16d40db806b00ad06de6bc85b10b5639f476d818d227e30cc6f240579cfa16c46bc40338d8a1d647008057036e3574019807f0d8a3b443ac8e01079a3af425b805700721b0c76e85d10e8e1d2c7f28fa31b4611fc1c384e91cfa16ac3dc8edb07b23b1c4159192836f1b1476887591c020f3475e84b700ae00e47c38ec706b6361c21f83870f921f2c3e7875b202a1d3403f8003000a033409081c9043a0a240db8e7c86b71b1401c8f871d8e3b443ac8e01079a3af425b86c31dba17442eb87b906b61ffc7f28da317ba39f42d5882b1db50f36362803900fa1d64700902b1dae0ffc02b85d1083a3b1c7ca83cd1dfa357476c8d870066022403f87490ea2081c052441d8d8a16d436185d100721d641e7807d20563b5c22a87c106f23194633849b083a1fac24f449b807217441e786c50d8601f43ac902b06f216d476b87c1093614546328c670f86106c3f5c4cb072d1f0e2e885b5086242247d283f70d4614023e0c07d20560de428a8f41072d1ee6240848d06f201446df47598d8a0a842abc1c91cf90d6e25b84e880731b147578ed10d863b7401c8d1317a21f0c3a68035255a072473e807f00ae0a847004039a55a1b0c3628edd1d5e161476891370b6a1f0476385571aba10341ac87b90f7a3f943f58aad00723af40368758807300e4206911f1db6368c73e82a100d606e44158e01043a361c031843f06b5368e2d88fec955b12bc7e78ebd096e23f60a08e008aaf1b1495686c31d5e3b4402085571db23b741078e3d007e1e143df876111fa06fc73e82a10286380482f8dbe91fb3b7410792a51c79155e36287c11d8e) (ReplayFast.packedGroup 6 0x240008c6b006a000c16e8055192e160c205835d0f7a20d41c481f920a611fc64c4389800200242c786df0dba062c21a801f0f0a15e21accc29039a312a004c00308aa2dc400082dd0dbe0b8c36e82d1031600242c78cef18d62d7c8258055192e085c205847f19321fac1c4835888ff18e46514055800233bc31f8ca28013002402a435988822eea02ac00100aa324a115c1cb185100260c5800904560d645b78595165635021acc35908fe078462d447f869e1b7c36e818b0b2a2cac2bc85bd039630f21acc18b06b231ec2ca8b2b16690d662d0800305ba15fc2e4882d1f02218427287b706b220dc7f0847e89cb142427f84f70a0a2b721acc2dd0b42000c2bf85c9105a3e045e3848906b2050c272422b80120d3c001845516e21b7c17186dd05b2062c6638c77041e16545ce8b2b0af2103461a85bd199608cc11289d080130d3c00182dd0dbe1b740c58009229a08ac63b8ccb0b7a15e42cc8ccd196e1d643df87610282050c5fd8bdf18ae099482f422b909608ac036818b165616642e785c520ca3e32115c003081615f42f5834f08aa2dc416e86df0dba13dc282818b0c9616f42bc8599039630fc61884a30eb2122411587bd0a9e20d4328872b0bea090c58d422b8eb23e044168dea801317ac30b8003000b115432540038002000c002822b0f92002464947c999de2d7c1ef863b00bf017c64c422b800a000c000822b192600045564785989616e40e68c288c2b073461a422b99de498202fc0450c2e0b7417182d90ea241746148bbb047608ac4e740058006017c00284258b8e453202fc00100ab0784625400996d600161ea923e800700046458cef0011000600080050006002665581e1189d000e00280010f0a163c00080050dbe1b740c580030af216e461681c7189d000e00f8435000200140018b7105c60b4410b8c4f004e0b8c16c81df038e2d8c6168389046e241a001c001000a18e4659400180aa0b7400480030c6618e402f840b00022f344158c43038e319a02fc63919bd000e02a80030816103402f8cc7041e2e7202fc00900aa000c206805f041e18d45d4405f80120154001840d084a169420582dd122e10fc3e74003801200145b882dd0f92000c1078b9d0c2a10945be400380120154002837d05ba21ac6638001178220ac61a81c916d60f8491d40018b06017c21f845f1c761fa43f3800310663e047f28757000203342a7823d0be921ae00487c905ba109448b843f1a9e21aa48bc1e117691096002837d1056245c02581cb03c62d4c0338424922f072c5c4461586fa18523e4c7c900aa00145b882dd01360b8c168821706fa245c663820707c22b123e4c05500120b7431a891719a116165e081cb1761002602a82dd0012161466a820f17461f2466589178b4a15fc48b47c98c7e33922c2c00900aa0b742c1840b0b0a2dcc02c80351fce0d722c2c055081617ac004800516e216143254615887e1f222c2c2dd0dbe0b8c36e82d10316163c82587eb087e2f2410b838980ce01147fd81731fe900260028b7100aa0e242c28055087a083c0028b710dbe1b642ca861503f200244b3840d03c22e324b3c43d000a2dc41be82dd0f930f84599400980122e722c2c00516e201543258389887a0b7436f86dd0316163c1c48b5b0af10e2621e85b90b1e0b7436f82e30dba0b640c585cd0fd6102c2068585187208cc1128ae880ab212c63b805518f618fc6434055800a31bc59f8c7f087a2cfc63f85ab000a1f244258c770b1e31bc5b882dd0dbe1b740c587eb12ce103c41f8b910f9a024c7f78389184a015403185b919ae2fcc09680d6967f1f244158c25038e311a4b3c84b18ee163c0028b7105ba1b7c36e818b0fd6259c2cf85b30b7231fc61285d9206d259e36f86dd0db215e428089670bda321c31c8c7f0b56188410e8225120e30923f5cb3312aa1faa3e4c84b18ee163c0028c6f05ba2ee421f8b81167e1f225c0c6df0dba3fbc6f18c2518fe3fac5adc5d712912cfe8308bbd18fe18e46434b35984a073c623486b80be10fc4354add9976083c5ae48fd998e1b0c065483799b2083c5d247eb8b9a15e23e0c5d707c11e1631f8cb28b0b083c31f8ba889cb102c206847f97c6083c5c0422d8bae308a002c22d229a1fac11682dd000a3f8423f858509ca07845ea458585ba08b43f580051fc2212c23f44e585ba08b43f580051fc211fc2d2857f166911fe63b8bdf091605045fd84b71af2152c8274123896a3dcc39b40058fd608b416e800518ee33343e08585096e413c0a18bde800b00140f08c60800b001409187eb05ba16940e58c25091235e2091c00502822fb40e78bf0800b141427b84a3000a08b436740058b4a1fac16e82a1000a11fc27240058b8644fc144850506fa13fc3f582a109a61a4422a82dd0db61f1c3e58f81202a3e8c41b8063109612243c280050245212e0f08c46906f0a84272c1e117e1048e25b8b3f09ca3efc09147eb845a32dc0f08c528f9f2f1463d805f0afe36923e1cc5b03ca2dba116c5d7045a19143e185b90392310a3e1c58f05ba1b7c36e818b115215e2116c8fd0b1e0df436f82e30dba13fc16c8505008a0f7c31d923b010a01a43a8823b0a0216d411642dd87421f0c42587cf1f520b7441b86450fd520de41b83af075231ba41bcb6307462d6a16ec7c307421f3c7d482dd1096)) (q (ReplayFast.packedGroup 6 0x7c04281e3024a0d3c1a68425090a13962558d150756345a255c3b7074a3482242cd2b069e12141d18d22890b0d3468c442583c604941a7834d117e109440c80590a7611fe1dd83af1dc101661df8058884b0d343b78f3f084a2f6448a809b0bd610bc4564425824a0d3416b842500b23b9a21fc3072535078e0f188be87b33d945ed41e383c611541a683d90a7220643b78f3f22b62f64837891501de026c33085eb095622da1ecc125074211a2156c18703121e320f1c8b308aa049445f84e30a7620648f381e3112a3cfc48a85eb20de19843b78bd90136456c0778567003e35b40d1828284470bfc3a441e3911a115409288bf09c614ec40b88691e7615dc2b9856f0ace15d47eb908519a622040928153119605d41a7834d0e2244040db4125844622fc0f182ad07b2049421f8093116d10fe2a185451e31049600f8153005a22a409280b7055a0f6423f8093087e121445644db994a151c65f448f96f2330a242c2ad028e1b542088407122a2174432874322b612143ea447f83c622da21fc35106a62d74210cd630a7a359a0f1c1e3044622fa1b5c34f06a60daa111c3d90a72108411188a9069a20643b78f3f17b2245404d85eb087b118c2174421855a108440c84258ede3cfc5ec8411122910861ec853884470f6429c82ad069a20641118420855b0f6402f834d084a0ab440c8539117d109645b84251152118c240843f07b2017c0a986e1069a148421e853910321dbc79f915b20de12346398c711e9d10fe21283d9028e1b541a8834d09e210f429c881710321dbc79f915b17b241bc48a809b0bd610cc21f8487091a1f542048955069e0d3477b8ee1088618f4779443f869a0f6421e853910320ab445b443d87b2017c45f4425845a22a2210c2ad12b1017e21085470a86017a210c34d1dda31bc6368358824b118409243d985ba22a21c4c31b067d0496288812486b315042a28f4e85bb115411642d785fa1dbc79f913317b10ab63b78f3f18f2456a115c52b22a1088e3b78f3f22b6123c83741e3869a0d4c28781e3094a083e33080ef1ff1078e1a68353255504961a8834d21fe10b42f5812381364322049c48909163fe202fc34d1906321c29f8f4e80b30d3c1a683c507663b7a02ac18d0af2140400f8e62800b075c002400983a63b02002c1d31d91000e2e08810800300140018c4f000207846554001800600140008c4f0eb616e40e38c2c800700242128002806b1ab4268400980021e6427b850507b62bac7da40038002166c5db82e305a2000c1ed85691025000e02a80010eb6166c0c58003001233bc595861516d5002602f8b5e800700045db82e305a200d402a800300021e640048fe10eb6095c16e848100b20f645ef8b6b0246333c2e1861480b300042cd8bb705c60b4416b881280ab000c000875b05ba01645ab805518ae33bc2da85b907b21e1463187b91f6a120439b4059800600043ad859f00a60b741ed923f010a3ed46258069090235e45f840558002166c0c58b5700aa312c59581d1184101560008b570006166c1a682dd0dbe1b7402c805518c6411439b87cd090220c47ea81d1084230843e18feb17fe317a02ac0010eb6170c0e58c20800700045db80030002314c7d483db07b22d9c0f28cb68007108c2108002801300045db82e305a2002401acfd508462072004c0010f320b4416f8f24800b0014000875b006a170c0044035806a00043cc80050b8e2012024c2fd1ea6245201ac0050b8e00045db859b069a1b7c36e8fb51faa00d47f58ff0806b0014004c1cb03c23082002c009000200141ee84550eb61e642cd8bb7069a1b7c36e8c57038e30d47f585c3129620147ea40058012015400280010f322edc16e8fa91f6a00d43058c96806b0434240825705a20b7c140860b11fa2f8c0918cba80130004004803500922114000875b00bf1e14649404983c600d600080090b36062c5af8cef165635045b5400986fa1154000875b0b360d3436f86dd001216e47f583e700022edc22a894b1f51002616e80010eb6002401a837d000a11545db80490b66331c30583e71f51012600281c9187230f41078be1171100d617182d916a62dac2d9823316e610f411285cd15d100260f18d40800b00042f5834d0b36002401a800516d6115436f86dd039632c45a94005806a00043ad8055000a16fc024822b192501260028001176e17ac17182d1042e01243ad85bf006a017c21f858480bf00043ad80050b7616fc5db85eb05c60b4410b80550092050416c82e3046213fc16f850502e2136c15689f900be2b8411189a5146204745f6405f97622eac14a8bca800b17ac01a8004809300043cc8053069a0b7c282818b0091015600083d1247d012603380931fea3ec4092804901d900d600080090eb6167c02982dd09fe0b6436d82df19de16cc2da85b9006a0f747da8085247601a48108171055a015402f843f087a2f2202acb3716722c348878aa2806b2d7c5b98b530bb210f4112903b1fdd00262f5845500021d6c0048cef0b7a192a004c0010eb60b7400485b30b72173450b8035087a0d6201ac1c91879002600084550eb60b7432585bb03c613fc28284d100fa11541f38cb71926333c25a8a1a80070b8c16882168003000401a8cef001201f46328002806b00240008cef03c61d4a000c001006a324c0f18008806b) (ReplayFast.packedGroup 6 0x7c37944f7803e3f22272c01f0af100be00f802e89b70bfc409434f9f3e15ac1fe434d8a521aa43804011802219c216ec06d20ad0b6602281a485472d2c29b82b922bd08ae023837483af08ac00081e103ae300a133cf611729098e15791ae845708ac000826316ae074c5a74263800207540ef8c0284570d3411581410286099c02088290d8a0a8c36382628547141427f84d500020b7c168827d05b20a8c1a78c0a85b300041a78c0285470b6416f82a300020b741a78be885bb000416e834f18310b7614884b915f1099e00082df05a209f411582e30a1213dc28282110c7e0b7426d84e515de1294133858b04c62acc55b835718e632042468bd684c7000413142678a0a13dc25286d900020b7c168827d0dba1a3c322826704c7098c6018c1704ca2f3a133cab311fe238c424426390c6098c1338bd489cb13dc28284ff0a123e8417182d10002084416f827d04561b6416e84db15de2b3455a8a5b094a479c56544db8c8a10c21a7c1d3037e30821a6c001181e074c62b42dd80020d3416e8c12869b08141018ba085bb081c5c2422b800230740e98c6683c711d4251406f803e0cbc0f6824b1e9240c40a882e1233e00bc03791cc80bf0b6c166827c804f009c02f8d630816357a02fc40f08223b9a013cf171aca1034778401f89b622fc013801e80b3421479c8fd6803f139400f881709b622fc16e8538803f0d3c45184db119621a485d86911e760164799811709ae017c00f834d0a5e231439b818080b3017c02c88ed069a23dc45188cb10d242ec34885d70e3a1b4202fc1730456017c1a681e311b9017e02f88c503c608ae0bb88bf045630540b9887b045622dc45d8177115a22fc451831b169614dc40b886904ba20643b786912366226c3fa8894915b22cc45f48a3803e228a38dc5370e36159a2bfd229044e428a2b3c2ef071108b61998706805b0ca4788401f803e05e42bf401f845a0c042b3801f005a05e430492950e4a23f41809083115923f60d28ffc915b396c1a148878e422b3a116c179045a11540bf88bf10f6017c462887b110e2fbc40e88ac903f207c0e981d7037e39da46fc72b11b7175c36848d9865a1c0a116c22d09c9235e2eb864e91ab1cf437448d180020842466ce19039233d2459c027119522a605f908a8aff15fc462488d865622061808342908b43ac87448338616430240ed0f917b51f0e17c820702b1165600082e305a2084a1b5c2ff068502e608e8b54804f02e41b5871110660cf42988027005a2db406c817322021f0c02c834d12a6078c4228594817320cc388833d0a6206041a6881d118a0c447e580b88b2b2354177894f129225344a184590a6a20643b7815923661654484891e90d714d4430c7dd10351ee619b87b890971c6c19f48458f622fba420c4590a7120de19c82388013075c00448359e763122419c8a3069a2314416c3052279207602c87c31151204e85b83429023000473148058d021c845d947f5866230ba3f5c60917a50d4e3038bd284570d3c1a9822a8fd30c3c30486ee8f9f0c3c84840b9803e00b428f831117a6182405c8a928f9346cc3fa84948f87175c5c747c1820e1aea3adc24b0eb51efe28b87bd8e4a182486847b98c5608da3dac68117651e16188815e8ebb0bfc85a475b8d020c2c140475384960ccc8b847378db2052c28f8f4e8c2b3d447a245b386520a8a2cfc5d70ca1165646a8943014624022c2c31b16950d361a688a302f215fe02f887a8adf0bfc2b4c32d06850d362b788950ad20bc402f834d056a46bc19f890511a20c6c4668b5111bd15d640c8f3f217115a61a682f1056a24140b98880869b15bc26d834d06a61ebc79f85750ad2249486c90b912dd15a62ba87b30f561ebc79f856906a644c43308b010a6e161429c45758f661eac02f84db00b20d3c1a688d511b615fc29c456f8ad2017c26d834d0aea236c46c856f0f5e1ecc79f87ab226214dc33084dd186e235a2b7c2f10ade15de15991ae8aeb05cc44085690aea0d4c5ba88bb182a15da2c2c2dd129d15fe22a87c08aef0c64876811d0add15d626d88be8adf017c44d856f10f6092c19e801f02960c240828beb04fa45e40b9866100023d249198b9b111915be02f887b049615bc2b38027003e052c184810504fa000473188cb0ae70ccc8a34569869e3dac44d836b11960acc178834f06a646bc3d68f3b10d242ec348901109ae045c79988808a9f1a1c61b44db89b6175c272453d8a261494387854889b7136c272c0591151136e1a7834d08ce0f82247c68f0da5121629184d2819b21043ae80cc86b3148c2a441b7838e39fa02cc01f004e2f441a6834f06b211fc02c8645036d11fe92b83b307920efc771435980b21214322835908fd12161a6834f036d0d661a7834d06b210961d283b11a35078e33f8424832f0bfc89e405980b2078a01fc03f032d11fe1a7834d24b110961a6835324210dae294836a86b334541a8c3bd1a49078e1a7834d03c6346469183a31a55078e1a7834d08fe0d3c1a68ee707523c02092c31f195d017e09281e300be0d3c1a6835906a21ed422a854709b60e9464f435980be0d3c1a6884908aa151c24783a519450d461a78351069a0d4c1ac83870a8614fc286405f869e0d441a6835300be11541c385450a8221243da850c80b301641a7834d09c9078e09283a1004e))) (q (q (ReplayFast.packedGroup 6 0x7446e4949803a2aca48fc01d12dd127600e849c91ef007447b428b803a0a2a476c01d1291238e00e88ec8b1300742c4456d803a15b2037c01d00dd000e00e8002917700744714659803a196245bc01d11750a5e00e82969167007445b48ad803a22ca451c01d115921ee00e88a2817b007405e4849803a21ea35ac01d0d6920a600e8848904b00744144813803a209239bc01d10251bce00e87368d170074379467b803a1a2a33cc01d0cf519c600e86788c070074338458b803a180a282c01d0b1513de00e850489cb007427b418b803a1392017c02f003b062c00e489f8566247a00ecb7d003a227a5c5c10d171300ac2819188970b146c8ee41c7838e074c679418b8486062a5c0c5231f192df60fc818a8387437c5be8e97038634e25bec1dd038a341a1e6c3cd1cfa38f40e18d1296f3070474d4b759daa39f40e28e3c96e7148c5624b718a1e119c2a44b6ba11e42e2580c33716012d9e79d8869233242b45ca4b63976e013c2544b5f8b9e49f25aec64f0bc2194238fc71f1c3d23160cc88c496b701ac022859910212d5e12890d296a71a9412982a6969f145c33f871d251e18042fb86f10d920b2c2e58ff709c92cfe2e891b496731b3401c86d2966f0c449364b3581c62cce148812095470c6c8f94009801206ea35ec5290d792a4e25987a692df1c4482386ab0c46189c45d86cc91bb1c2c4b7867f11b90a6617582988057145401548d78e52235a13ec6dd04f925ae3918aa292b305347a34425876610923acc3b70eb11af609a86bc907b000441e43598a1e0d623c9c70d12d51c4e28b8a928b1f0cdc4ac401f8036007a0f1c50f03c50b8e16a82e2883f1c4c3c94101883e040216cc58f05b12cae2ff8c8c96370bf48e74813865e204a14cc2af05312c3e17a91b6961b0c2481248b3865e22ca438c14910e12b260848d04850b4904142489585a6499a171c2e3112902f638880bc956714a44a4870491fb094c32f48c78cfe40f2460c70b0f7522a633f912c9113402c3d64883862221f63868fca865b0cb438a823890ef07b462c484b909614da2c4c70f11f9062e44185890316222444f418b8316227c441858982f216220c5c18b110516ce19b82e6831f0bbc559418d863601220c5c18d031e062c58685b31182231c178831b115221f419a82330c2e1bec43691f702e621da454c18d031622a456482c9038e074c92d881f0c7e38aa564cac9120922a60c6818f046608c430b88a8919b2e5c8cb41d5848e47120dfc8cd037e075467f45b3831a063c2d94b0d861e3032580c5250e0d2be626e90ec8b670cdc2d94aef85fa2ba6159833e95c30ad419f4add89c214da48fc2ef062a46bc48f8822868319841a04acd88da1f2248fc6610f5e247c14148918a4a2242565c52521b52b263d68f3b10d21e12562c72917052ad6157889785e2322437348918e2e2e0a411c823067d1e168cb918d219d16ce3158232868303bc95043038a3e1e12112d1730acd007600e832b24d5088643487a304421bea0c8c227044a3602015c4631929007600e82d122a500961ed84a8803b00ac01285d7003900960c6818b103d007600e80250109010e10382051aa500ae1a0804311060c0c00e802b040e02d40c6818b040a23340e38d488087063c0c8804305cd0d060b183411eb9080e71b82031ab50d0617f834111222ad40c58883028206542d98897156f0ac471e4ab58316063440f818f19f618cc119926a80870074012802b029602d40214589860200740c7818b0056162492d488984822222559c2af23ee46c2556cf3f0ede0bdc85391b891af119c46b45b3831a06442d94aa38a262e0c23286072165215e42b8b0f1c9912b609a84ac952719fc7a04a5b8a5247e24b7c6a70d4219e4947429b855e0a6a4b5c5f712d61c1c27884fd1f060b342f4496b85920b547c184f50bd1127635a849c92cf0abc90449598c561c224aac9a508b2268a255c47f1d2612ac4a9c4251a29253e11b9185114502de0108017016d24464888164929b153c7d4912288031b543d340298d4e18bc949402388021f5200fc0290046007a4a4c6b90d6613924a1c73d2171125626e846d0a6a401c24a40cd819a188230ac2ef0c2a159a492c76f1e7e473a48fc0ef255d245e294870092031dbc79f915b1e961b9a47fcf3b1fad23f629285130e0a23b4383444f889e3f5a3e4c0f70f9123de0418081005d13e637884f109f21c147ae88488adb15ac125856d0ac2204a476c5bb1f06178427b47938d562e1a347c07307310a2e2f085bd09c909267ef84990d1d039e073828b04921d9409045db8bb60244201843b08be1e4c3f348dd8f764a3c16582c91f861c0c3138678904f1aac36842dfa2b6209c5ec427d85be1b64168800104fa1a3a01ac52308ea00d23bcc7790a6910a6026842906f6165c37a41018bc602541fe401f803e0402465c01f1989231600f90fc917f007c6bd48bb803e469a14bc01f052d22de00f91fc9167007c8bf48ad803e3242451c01f1cb1155e00f85569137007c6bb4895803e338205ec01f017921ee00f91288d6b007c35a4863803e2b22424c01f12d520a600f8b8a904b007c85e4813803e309a39bc01f18111bce00f8c1a8d17007c7c9467b803e441a33cc01f0d1519c600f86788c07007c301458b803e19ea2bcc01f1049142600f8ff28a0b) (ReplayFast.packedGroup 6 0x2b3c494459b8a9e448c343859b0d9a45bc414894d0c462cac5db48b1803a18042fb888b8d5a1a8c0c5487d8146105243cc0e7028e0d2c1a4888a90ab198485a485185de047448846578c461e4a272c60f0de910a60978a5a81cf2cdc07388788737175c36882970d1104061b18b7c81cf039c4618bcb10aa0e6c0808bcd116a138c453838f0cf10406080885507362f3418d86d702e621fc0a48ab308f2045c43691ab09ad0406464839b01ce21544588429179a0c4428f814b0a52214432b838f0e1a17dc3388bb309ca11ec7ef84d5020222e232bc8510a521c342fb8601176623b448b85bd05163e7c32b902888530c4443e8429068a0d1c3868ee4917304f418140af815202bc01748b192f222164b884dd12ea217e48d8bc490ab039c45488c2901b2104430880c827f109c5d08073012e21ec06c40e790aa0e6c0bc80e71772228436a814908f21dec1a4834b0faa217489888c90cc240f445c891f18922262073c17301ce21fc36a834b069205243ea88171156210445840e782e605e443f8bcd0daa052423c877b06920d2c3ea885d0f5a156c00684af114222d417883191e66234c90190b902ce224c073813f215207f4442449790be125a5e7c013001a0d2c1a4814906321f5455987ad02420a4419f4b8d8bae4a7223bc46308ed258e1a58349029241fc4b1485582e60e6c42a8b8d029221fa5c6c6d506960d243d3886d10fe258e1938b8c90ab215436a834b069223cc0a483270faa1e9c40b886d0ef614e437d8963232d2f3645c84dd11692f1e47984dd11e12cce49b84dd12692156257817902e61b54009800d06960d2443f88a102920c9c5598bc705e21a7c3d3885510da3dfc59990ba8d3f0d2c1a481490f4e1a7a4b1c44112c5124e1a2834b09252f2e0bc88a097931c7433c86ad22b12f1e0a4834b0692234c20087ae978b25d4196893a978325d448dc6a90a520d1c1a4871121aa0d345a2896512361f9430b88f50192114c7a18166977b1aa45ddc71116892ed6313834c917b0ce47ed44138e1633021cdc87908c222f45dd8bb5068a0d244558bbd0736104c181439b868a0d2c0778107073622d25dec45911612eee1a98bb5976a2ee60b9887e976b2cdc461814906920d2c5d8c6d51c7d2cde23088bc85830d2c1a481491c7d0aee1a583490a6e0b0440b82bd05761f52160c34b0692212c16082c31c7d10a6188851f08520c0c02884a106f6164c59b486b87ba3c22209c09b10d6104a5d5c34b068e13047be853688c305fc23088a0974b051c36b834b06921e9c3e9886d10ca47ac37c4ba3a19e11048cb496b87ee062a445cda122b50d0679f876f22b60d0483747f9a4fe0e6233dc5232041129633d802f06e2129238bc6730de5118623087290e2e14442328891158a13f429387f90c0e4a5c306888b12d51fe61a5834910fe1fe446488c302921b5c3ea87a710ba21b483791e917292e365598b1b89722e5238bc7171155222e92f842a8fc30e5c1cc8561002e0dda38bc1770e2d1f5e1bb81e28e2f1f84292871721aa118445387e510fe22c444584570fad1f8646487e10ff21b5c0a38b1a8fc305dc46188c90ff20c6c36a834b0692051c43f87e115661f4c3d384ef022e21cc432877b0eee433c5ca906f232e3cd43488291044e2264132888b1cd6224a580c5c1050d23961ba8373002e364a3f2c317063223923f0c14906960d2486b88d28faf03245d147238d6223a2387c24b2269048e1b18b8d0cc235d495385eb02463f622c4c0ef013646fa230c46102ee21fa29ec6610dd217ac6ba44618fae0d1c1a487230a7a1c3c22a8461115622c43f2888b066e2c042c4861706220c3c2258879110a49143f04ba3868e0d247cd81668e4723243eb872317462e9423088aa974b1f5c289854909fa2e8c36b814906960d244558fcb0c0e0c441858f9710f2224c45a8da123652e8e3eb86d702922c6e1a58349213e22143fc8da117b52ace0a4834b069213bc3c1816491a70bc448247d791861f5c4588ba31596222a3ebc7d71186234c1d0853111920c6436a814906960d243d38ab310da1dec90290ba95670bc436a814906960d243d38ab30d3f0c642ad855310da1dec3d78b9502ca1a7c48247d791861f5c3fcc17b10f11f5e3fc87d70a1e1b540a4834b069213bc3e9877710ca2c6c45c47d791a605241a583490daa13bc3bb915b01de0c643c18165022e1f5c3f98345116a12443308145174a1ca43694ba987f219ea469c17f11411fe60a487f906960d243d386d511851fe61a583470ff2130c26081170d22230c0bd814906960d2436a84ef0fa61ddc43288d3174a0514077915b10f12e960418ba491a71b3c330906f2262234a5d2c345068e0f746b88ee08ffb0d2c1a3811d09861ff43c18c4891a705ec0bf88d297470d240a48ba3069610023f2c0c9068e0d2422a844d0fca1e0c7eb4ba38ef63f5a5d0c52b212d0b762e082dc973b21ec0b84b9b9456116451a4b9783da0b2c12882131eb6012c0174b919e7621a44664b8f83da468a428c70d21c111e61a4834b0f4d11de1b18515020e43645c4885108f211dc2c580a911ee17341f44b8d8a2a3fe483780ef10ca45244284b7d8bae118c1f44b4f8c3e301a25ac4b9096a37da46cc04f177d1c5638a88d8956713ac403885292df37dc6ff84b51bf1007600e8b4e91bb)) (q (ReplayFast.packedGroup 6 0xd243ea88790eda205c42e80ef17b214e483786e90136115433085eb215501fe36a800701ce2cdc0a3834b0692256c71f87d510f2138442e80ef128241bc33084a906d202f2009c429000d00363d987ab000e2cdc009800d00fe1c2c41b8bcd0a6d01fe0088b37127625c49588bc0801b1eb4073814706960d2400640138f5e1dbc3d680e7028e0d2c1a485e11186003636a87d4800f001c34f80e7166e051c1a5834911f2003420988f3178e138400987ad0faa1b5403f88f48027001c073801111d60bbc009857711d1004e0038b37001a104c5e3869f123e23e2006c0e7000e2cdc0a3834b069200344798013176223d2006c0e7000e0044475869f166e156c006834b0aa60d1c29b82bb102e20643fb876f0986130479a82910aaa1da4429869c80272cdc009853701ce001c00888eb10321dbc79a80ef0e25004e003869f11f21c3400388f10926239c1858b370a6e001c00888eb0d3e23e424988e701ce0d141a588190ede1fc479a849101de198414082d304710046003817510fd001e59b800705821b5400988c2800f19bc59b80e7028e0d2c1a4801105721b5417e84ef0fa611e43c1877710ca20640ac906f0dd214e404d913302ae17ac003845512ae24d4863871912c243547eb8918857300443378013110a2cda008c0110daa0ae4009897510be19ba15cc011057a1b540098b3701ce13844a882b90ef63cec3b7881702b23d1429c809b01de11548df85588573004436a8013095e0b0c337834702ca312408b84b9125e1aac154838d19350046337801301ce051c1a5834909de1f4c3c1886505720044330906f0a9a312448f892e8a9b039c0a3834906961f4c43282b90022198483784ef0f0619bc00989750a9a3ccc08b8a5a8a9b004c073814706920d2c3e9886505720044330906f178a19ba15cc0e7028e0d241a584ef0eee004c0778879251a0434493401181ce0d241a5814709de1e0c33780130952004415c82ef05ea0bf4559893b124e045c3ae892f189225d423a85292042051416e84d2802312a4073814706920d2c59b87d310ca004c00885eb122a15344ae83631076254423a84e112e91536073814706920d2c59b87d310ca17ac48a84791032004c2a6401181ce2cdc1a4834b028e13bc3bb8159013649e423c88190a7211543e9886500263ecc00889150ab325742a6c84112c900460738b3706920d2c0a384ef0eee056423c88190a72103c455400781ce051c1a4834b166e1f4c432906f08f2206429c84ef0eee05642078f450e8a15742ad80070aa615342ac831900220cfa337c013166e1a7c073814706960d244bc86d505fa21e427787d308f203bc3bb88651032056483786e90a72026c899866102ae17ac22a895f215625ca230c30f0f620dcc92085970ddd004e00981610827039c0a9846103020cb434f88c880272cdc0098413179919b60a181df16ed104e34f80e7028e0d2c1a4841309de1ddc46485e18cfe145c073870b1182474c16482e91e8a03bc25484a70b2613ec38287070bc220a2209c013166e104c270807f05171c74903869f127a1eec1878243121501fe33f84810dc2156c1a2800d000e15341a3870b1182474c6428ca119ce0b2c16485930cda3f0c426828b0e9a1c0c03f82dd16ed104e34f88dd12ed004e59b869f05821c8c0098481166e0b0429b88170fee1b8434f855b0696154c2a683470ffa130434e884f108e19b433f8cbc8027039c59b82c1057a14dc40c876f1e8a1fc440b87f70dc21a7c2ad834b0aa60d1c3f287fd09821a74427875f108e004c8d9841312e5004e2ad83450026001c1a5854d01f219bc24847e58d3e1c8e20989768d3f1f9459b80e706960d2436b81471c7e1a7c45384e311691a7e34f817511321f941a58349166e039c881886d0dae051c71f8691172a1be45e383210e45226646f869e91271a4446f47e58d3e2cdc073834b0692440c40c853908aa1b5c0a387d310ca1f943bb920711263d140ac80ef0136230c83786e9226619842f5927911323ecc0ba88ee9133039c34f920711860c9c3958ba491271a7c90380e706960d24881886d05720bd417e86f9124e1a44343872b0d99004613287c300211fce38e86cd0da21934339876b8b9619c234fc7f3112621fc59b834b0692039c881886d21761b5c0a38e3f05de258c5e7876b0d3d224e59b80e706960d2488188190a721dec43688eb219e465c220893290fb198483547f38fe60cc409688a101ce0d2c1a491030dae051c3e988650fca1ddc3d7886d05de0c6c85d833f1e6a1a4478888932366099445a9131003a230a3f9c0e706960d2488187af11422264177831b15d11f96073814706960d2436b84ee8fbb22dc36585d12396062a3ecc25322491f2618a831706320b0c3e48315062e0c643ec88e916da24323ecd1390d56299c3f247c981ce051c1a2834b069223e448e89310f92105428b91d3252e1f543e785eb12be1f6443e890a8f9345b406991e31ed6175c7d24771a2ae2b3c34086710d5a1b3227cc6d912262b3c185868109e613c430085f709f220a4169865f0e02189c338449381ce46cc07b87710fe6124a20acb3701ce0d2c4b9897709ba1f74485841512be146c30388330f921bb23eec0e706961fa448487c98cc21f24494441581ce0d141a480a317b61dcc3b887dd0fe6105424985eb01ee) (q (ReplayFast.packedGroup 6 0x98a3cec1330f391f960af8733814e1cca3f1c1ed04211f26157866b112d1ef60d591a48f7711d428a8aea8d7311747e9469d83da14a419b862b0b1e1acc35c869c8f7318ac6be479d825200ba10fc9cd06462824064821e8f2709044e4421f939a284c503821f14111c5641486270e291d7638e830f0c122e3c3f4474d8c561e4c86a84f114ce1a9c35087390ce2476229ad2151051105e27183570a6a218420b473b9eda00ac5c4927f17511ce641492928e6702b4017472f81c60484396d01500291c8e30785fd03151c662e186be8e1b0bc485389048e0f0bd40ac47058bd6442a381c465218d1a7e388916e8d3b204c8e3455d8aba1652337c62b066e07b48c18d6c8cdb14e43fd880e8cbf1dbc79b42df83d616ba003c00705bd196e003873a802b001c00a45e1800e1cb22d7c0070fd91656003880a8abf001c2af4577800e1fba2b4c0070e5d157600387388ab7001c39945598b96338a03fc30100fd155633591fa8aa70cd40a6860b060e07b46088d6d1992165405886f32062253a2a6c3e10b8232b229ec5471ded112e30d86f70b5e112a27cc72b06d513de29e86e686cf46b440c434584962e4a16bc60b0d110b060ca8ab685170cd40968b5303620a9c119c813172d087e30f84590fc505f628f87bc81cf1dec3be878d0f3a087a02ac0551482039c0be405581ce26a40b982330e3a0152119c2d71462291416089c11486263c1458a271082205c40c88690ede3cfc8428bd9122a275c04d85eb1ef208cc506428b948a0b044e0898f14860bf402a80e713520534305828b0e56275c50683350b2a08cc29c845508b6286c09185d71472252c8f386290c4a27ac608889a84672064119882085af1c4402a42c180aa1cac1b3405580aa290c1a287b1144e13dc02a8a43068a1f3c28b8a390c12263c29c88190ede46cc56789ea80ab039c4d48055148a0b0487989d685830b042a64055931e0d141608a0d00aa14e412088191042275c119c76f1e7e1d148d6915b20de159c183826513d501561608a0d131e0154513845d14360b5c43690bb0d22236a106c4590c3e49a202ac3450c16263c17e8a310516275c2ca80e713520cd40f682c1141a05343448a1b08b649a429c861710322cac32482331e7e46b48fb85cb0072174483782cb060e08343cc80550cc2442c32f4345868a0b06073817513510a2e4c78325210a187c4368873180e1dbc79f87ab08aa116c8378a1b02ae0a2a073c2c11482039c56589d702fe1532160c2c10e22039a160c2c101ce1b6c0b084f902960c342a989d7066e07b417381ed066e18ac5338f672306196c2e188131eb5154e27c81790a9b090450644f98a620b04073816103020c042b444f788b228c2249c80f06971fec42042c185820d161a58a0c858305e41608a0d1382039c0b0823f13ae2b2c0c042c18582263c4e080e709ee290494a8a2714622f6c7b78840858327041b389c11486039c5188719131e0af479d8fd713ae299c160831f0d5627f2160ca311e763f5c4eb8167017e1ee4166913c81cf291407389d700b228c2149c3270dae052479d886905261e8a15cc72b11be175c328885b0c9e16ec40940e7948a039c15c87eb0581039e52280e705732704160817906cd067e0cf907516c5039e5218a45068a27ac17b82c1061a07b40738a0d057227f484990b90dce1ba451c86610bd6041c248c21308f31e6425442b983da0c9c1978f9d0f5a2b82073c2b901cd104e0f6832f1e9244ec66485950362204a1a2c223141a0bc416081ed061a052c0b0884913fa424c89882b30dd2198443785eb17d63d6c30b82d323050b061a28a0d05820d2e12189c085830d2c521871d0696290c20989eb068a28344c782c11472105628b87ce858303dc8d986150eda0abc16044138696290c1a28161093606021a5c98f068a28341778327082627040f6834b13d6479437d8617082a46b485382c90ace3e743d64415864e1dec3d79197067e02fc1578237065e27f2209c34506cf090c506434b85de0c9c18391ad10da1dec3d786f923320cfc3488117056639ac4fe4345931e0d141a38a4286930c148b04347860a458a1a2c32b05fa461c4e082bd03ce0b0680589fc857b1db442e87c312290ae619581ed10ee3e745138817108228c2145c123147105f60bb89a881cf05f4520402d8ef621b45ca91990d22045c016407f8e563942009c70d0f9d00461b383e2801b11ec0c540078d3e039c59b814706960d240038969001a00444bc86d50faa205c42082b912bd0046006800705150036003869f12e6004400689788023039c59b814706960d2436a88790faa38fc42e848d20dd0036003869f002224f44b980e705de051c1a58349001a1c743b887c9125246cc07b876d0ede1f543d78be70cda0cfa006c71d0829001e0038bbd0026004459b807f057a1a44160800d126a0d1c49b42c1966e24ac1a3892c801b039c17782c1057a1a44009800d166e46bc1578345068e24841618970868f13745d54345858225d449182c38e1613e2160c07f0026003407382fd0daa004459b814706960d2471f87d516661db440b885d20de055c495831515dd0af65dd800680ff2d44003401380262374461401381ce2cdc0a3834b06921b5417e8013057201fc3ea82bb8eda205c42e8bd9226614e215cc0e705fa1b5459b81470696) (ReplayFast.packedGroup 6 0x2a1240dc71d0f6120367cf922102891f96097852b20222c0426947d386f23cc23e8c70b106d107620e8047070d1e1e0b584d68ef31824947470d86361bec85184e3131a27a48f28a3c8e13206441087450e190a660d582988d7304bc80888a10d9e11ec90b842a8c23184451f469d930e28648d989e28d3326148d989e08d2b14c404781808c2326544f891e71495183e4c38a1913c617fe8f38a1e8bb70b2472d436d86da0f92272c30f0cfa1392142c6a9050916ce4bd899b134e479c4d6453b8c1e02ac017452da14e28f2280cf3b0471122612089d4847327347eb8a0884331b6c0f685b281d30c3401787330206057a047c08f01d2067638886a911b503a6047871104720b541a68623176a05cc186869d01b61aa4294819d09aa03a423d85010ba21b420cec30d026604a4399904320b247fc04c881303161e740ce8218884f0ad415989de845f191468140e982e61aa429486db061a052c45084d521e21f9423d847d0e66057c081802f0a12026448180db0e120b9c11784ad01d10a1614284d6867307c410b42858a5a40bc21341e7867217ec30288ed129218d429641138c4617a2047c7eb011d02ce517805913a9023e059808f0226079c5168a2108ba17fc4f88a4b147e138c5b541e78226023c05981e702e617fc1428a3d145626b44f78a1f05d61ae440b83211722280480589da850b0a141e5cf6b0697408c25642858fa60a142ed848905e2424c190853908ba286485c89e286430c6c40b906d10410a16178831b0a6e212c14289fb1286277a0f3c113011e02cc2988a11140a278450382f708ba14e440c8f3f11561b9c23a86610f0e044c0598a07011e281422e853910323cfc45584750a3228444f082f70dce198425386e90bd60c34884815d1eb6213a089c08f0166044c0f38a13149628b451f8a2105e20d5c271845d0a76206c41087d10e8a05cc4d7890503be07841e5428596f6205a0f3c14b0166023c08982850a6211a416f81e71092470216fca3d1456287c1ab84e305bd079e059808f02260a142988469064205cc1a584830bb6079c244c9fb09c627d20f3c2f1020a424c898866117d60b4c24484e308ba28bc29c8059102e079c4ea44899432285c244848d08b237022edca2509c62852241c9a109c6269a1a5c2f1020a413418d9157061a14dc2c290a311aa206434886170bd63cfc56491310cc22fac36782db042e172c053818b0f3a2212190c173011e02cc0898a0b133e2814503832709c611743bc8b4b022e1a4408284d71142051403687e485bf1174773408f81660c3404785190222044c5fe8107207a057c1aa86610136029c3ce8229069644c4190886505be28b21a5ca2b101a28d2190d13110ba21a485d869109ae0f440a24229942227845038a0905ee0d2c373408f8166023c5258a2d147e08a44f890b910ca0b7e3d58291908228da114c08f1426292c17880b302e626bc0a58611146e08a40648a0310922772114ca13063228b451b884110421d14574408f816607e40b9832111820c6c0478a2b13de0bac57087b30f56230a047c3a11182176c18d808f045241ac330913110ba21945cc8f3b10d21eac80591970df6238429c4229934626941a588d2811f0e8446085db0742120c3e982f10636232443a909305221a5434c913124060cfc43785810f5a176479d8293232e061c114808f05bd21d64fb89fb13be27e41a590b88907120c45347d3934e26743e4899a8bb71a4435888a7217621d43a2848313de098c5004483a17621cc3d5853910ea1d144368f3f06361b5c178913124060cfc4698149211a176c3e9848313d20abc4fd48d3934e42e44cd48c1940e22ac43287ab10822822190c0b30642230488887e509e613c44508117119228ac4d68a35175a205c42048c990fa268c4d2845917192306082904d0d22222c85d81f110da21cc79f87ab118228ac461c841146923061268105061a44c490186610bd6406410b80a70f3a23dc0a243218166052c4cf83211092087a190c0b306421a4488887e51142045c4cf8a0713e6282422c8124917308344ed484f940e282442789cd08b22d3a190ca0713e628241908b49108122d65128459145d21f68cc877b1e7e21f489848ab9416284485c89e0914f2d2c2c2832113e51f961868105049a1f92450c4f31c2d21de2f4818a8c23284c5168a3708b248ba2ffcbfd0222429481e44cb85b6307a219c19b1d3a3f8a059c8770d7602cc28e830d0f82040c0a1813d01f6183c2ff80790722132c305861121e210cc2188b7f0c8a1b3a308c6c51a05132e05986bb028604f42ff8877020603ec307807907220e5428e814b099643c43668f2f0c1610ca265c4cb098e1a8c3f7818b0ba21b4c2cc83cc8bff02cc43b86bb020603ec307813d0286135c03d85c31ed61a8c2ff81b5061a3d6a2ffc6110bfe062a307c60f005d21de0b9887701b522665df879907c9225e3408f56910b43c42f4487f80e6135a43cc37b1faa16342c98ad0850b0c345bf828490c31b04140485fa12a232a137c00104dd214e3218216909f0c9456d484d80be0842423c3351739202e23d84d48ffb0e441f087fb8d8a135a2fed0670bfa3f423f7c5e516550d8623a88b711160dbc1b0460f8a123f722fec60f0bfa222a3c2cf3b10d246645ca81170d22135c2e787848fdb04d4735426385d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24240c0870f22ae04bc26b906b21e20e3c33086851026062c0f885e90c2e49a44ca8a0314960bbc1598822801300e4298808f030204bc089890922ae23ec18381d724aa0b7c004813f1fb647447fd80730d5a22cc360843320ba232c2658144827f15a418382d305aa42545c9886d03d61a4445986c510c242ec3258143144204fc25541eba2ae0c1c26b90f1204604fc0f38d03247e207a004c1d70072023c2988181025e23ec0048fdb23a23fec3f280730d8a131c94e905d09562882039c24d060e135c03985091f4a0b9c7db8210801300e4298808f03021c3c18382d300121b144308143036a340a004c039011e14c4169909505aa06048ab812f060e135c8789023027e079c681923f0011079e31f85cb10ed04fe31a9043016e085a09cc1ed066a211c7ed8109228a4412089cbbd030101de23a84d100ee4082001c51508ea000c0c040f388ea40440978ba10b82093418388bd03ce1acc8e880732006142409f819b0226062a001c14d0a561fbc23a810d025e40447c7883b00062e82078c475021a153c09790111742031e16e8144814b2314108408b866a07b4126812f1fb621ec0849145028900e60478039011627844c28a0905ea02945058139102e20643b78f3f251a0564077918b140e02745048a0708b20fac4f080f101de1f7c4348a0b028e22742578713142208a436a89150cca19a43ea85ed0f4a11cc2ca865b08960e1450980f3177a031c4cf41399082281c1078603142102968f391b314221dbc40c88411036281a045c08f0a6206040528461011503ce1f584590899022e142813901e600e405284752212022c40c88210e8a098c214408b908214e422a808b09b228aa045c537108211d4884814705d612041d081f9095e1b5410789f7062a091c1578263177a47948b487ad145a13a43d18aa3210a200c04585df03d50a1609c80f30072029423a808f08c244244c98983156a098c33087b322ba1eac0abc841131104e604785310302023c4c080f30072029423089ef041e279422c85d7177a4a744f840f3811e262c4f380a5007203cc4d281390ef228dc18c82eb146a479437c869110fa045c45089250f5e2b8209cc31905d61af452d89f9022e0abc48840f3811e262c4f38039014a11d40b0846122120a1451a89f9041e0c541578a2322d2103c60040a5811e14c40c08039014a023c254815707e6121c40b881910421f7c3b7874524ba3cd48d98263013603bc4fd80f302721164512448787e6023c01c84a9014a055c420848723661dbc3d782630bae1c7440d91e313ed121e40d8a2487e7023c01c84a9014a055c5de86110bae0fcc40c88210ede1d148d9852d0acd0fce18d88410a7211541f991e7236628ac3b6886922561bea1f9ca3d144a44ac5514157977a26542eb81570eba206c4bf83f1841a26220abc98d177a26544c9866b253a2ad422a8459130604bc4c486b121e2182c35c40a58d2a023c25480a513de1f444f8875d1036272410689e4814b023c4c0814713d200e425481f90daa055c40c876f1e7e497479a9131240603d433384870f4e0fac1f883f3014a1d5441c85f482af0bbc420853913ca11542eb8bbd13e20c6c4a586170df621b43b78f3f02ae44c2254c9e7131628bc8f391b3146a1db43b788690f5e206413189f909521ac451b831b0a721bec22a86170fe51366305852b029a11d46ba83630a2a1fbc87b88b6841f4574107918a895314a438590cc88c30c3c09785fc88a3198455a41398d620cc48b6813922121cc405f90f1114211ec1be838f10861394228872303160b6c30b85e881e704bc38986130a361ec47ab84e50d82404426b814509b2442a01cc08f0a6200e450289e1130a282422d853910321dbc8d98a0b251a03bc79f82f50cfe284458786e7124a198428a84a908d23ea40dd4039811e00e42b4834b08c21c3407982630bc2116c1e589f48bc30f2c4fc40f386320bac0fc87ad0f5e3cec3b78f3302ce497479a91b300b6022407980f10c36116422d80a5114a17843a7461b945e19fc30d470d9342116c4d2446180720d2c22a808f0a561c343d782630f0e19fc38e87cf0fd21184279812f09a6135488490770d8621144fa47878ad20d2c3c3845b0c1e27d423a91088f0f28d44fc91e70d6204e48338a2e8e1b15a41a582eb0ede49748d9870d0cfe28bc22d869c8e1b0d2c2b4876f236614ac0a6861b08b2116c3078a1508ea04bc28a87ef06c1186e79f8a35145e24948998515144515a64c3845b13150d2e4f1845b13cd00e604785311c96023c3c380390ad219fc29c881910421dbc3a291b304c60d2c4d345698f0e14c429c881910421d140c082630ede46cc1a58475221210a65008429214e159c501434b869627ea142c9a5146a479c5178475221227e413192370f6500e60a3899b13ce14e440b881910d21dbc92e8f3500721f444f890850eba272201cc0ef013614e440c8f3f13c627bc89892030cc216042f58039050a11d441d84a91f520852142c9ef0daa00dc44789e303f227a42438663025e38fc14283eb07e202344f880a50e1a1d3c30d8568807314ac27189e9085204bc81089f100724a723c3c98112f614e4410874504c6260c1a5c6b122da0d2c3c3467f88ea145c187867f0e263f447ab9072910b1354268813320850d8683386ad06c121d65818b412366) (ReplayFast.packedGroup 6 0xbac01c452d92121d72274c70b0e991396001805489b71c445da44d98d4a1f62265c32f0ad909262cb824889570bf449244a985de208a247c3191221121e19a894e80df0c1c0374473861e182437a4461800626ea225c2eb10dd022e358808a87f71d8400a40f3864603ca1f9ca5914f90f4e458928e870b0f644de4303944617cc4de41f7940e116450441a7a2ae1a140c5404f87f607da025c1a7009e012c181434394be00e4558405792da0562001c0030602015c195846106850b764c584591311095612a917c85730e144d3413982c60b7417040c792fe01644c540578006015c0ba8475065a112406d83010e560d0c169920f06260b5403f83f307a60ae40a08143018e182c8d1883a818f14c423480c71396273c4e9845b2011031e09c834b0272025c06391a487e727744f887bd14050a8e4ee89af019228da10fc81901673cfc1f940578166242402b40b38006015c180846108920d0c18982d302f205d422583d30282050c26d82810cc2087c15c923f0166135c34882a285730ae446f84550d2249c2059c4610006015c224817507a6050c26d8141090648fc05984d709c61a442b8908c843f292c4ca8fcd0851015e001846100ae06d6180834305aa470a02bc0030602118472881b5043e015c768421f8896000c23081790c2205d42d983011ca206d405984e30c1e175c10f442988522772230c72b0005094e129818a85474a2c15189da88970cb400143d387a639f40e48d1287a7077c1e94449a38206d2219c04706f510ae6e781cf1b5910a651b8fd7135d0fce84d865e879b1ccc0ae90d2872b46cc4ca4385933646cc4bd435b84ca123457b42df8282050c869853a807f104401f42dd8bd62d1a119c253036208ca142c2db01da142213fc47b083501a6034806d212d06f60de84d2845f0e4403d42298e66057409bc13716ad087e3698d03103e020c737421187c20f9c107c047250507e65ba81f9039e076c71541f996f239b20f8cf2b09a1066e099814483231dec79d876f1e7e205c1ad4139864a064460340b190b6123a047c02f0e660262045c88b2426426201cc2f705ea29f2004c3c9077a345a001c531011e00e404580030d2a002450380b10072022c3468a11011e261417e8307141204e44208a13102e2064434876f1e7e42145ec86e91ec6273209cc52b011602c486a81388117066c0458038833702c40048039011e14c44848985139a282c5088a0903d642140cd8a1283d70bf40f5419b906e0602079c0c9245902c601c80b10117023c298808b03010366295812f108d02c60048039060e02c408680d914261eec34390b5109d036601c80b1011e14c407981808163002401c8711033627345098a0900b2267c05880d883d721b42248872833700e438880091426087c427870f133d06663058b2b0c92172c0c5416f8c9e19342e5881282af285409fc459142d044e2798c3a81e30c5418b89ca818f06ac04b4009811e14c40c080c7007207b4183812f049a14ac423819923ea0022063c1570012182c298808f0072000c0c080b10d1200e4298808f03021c3c00480030226055c05881b5025e4a2444b86910c1614ac06386610d0a1b0c44583f71656185c0b7907709a613cc078801701ba10ac22a9269027e292a078c0f123a202120b7c14504f60f32063c6d3167200cc15989f48163182c097824d0a561b1406384d309e6140c058846307ce10c405588f6816304bc29580c709a6140c279870f0c1606d429880b10d8a23ec183816f0336417411791a11f6a10aa0cdc12f1fb601ec169814310c105be097824d060e03c4284808502de400c1378144818f1c3c30581b50a6202c4362824d025e23ec183819b072203c4284802f02de400c05583f904de031c7bd419ba0ee340a0abc0090a62023c01c800301b20602078c24d060e3f6c29d82d51e990366808847b025e135c450860b01b21b3436886850bae172c7d2818b002e2cac1bc863b1e61036609784d721e22284808860b049a02c406c8463222210c4078853a81b311ec305824d02ae15841ca83790a760364055910a82af0a1c0ab8fdb05a64252058c307033202c4084884c82af182c0c58f9f1656005c31e87d2822714c4047811281e302ac06c40098a62023c0c0800901e200e209cc08f0a6206040798038812f27d422e89f6812728b422c8a3680e717042da83e6801314c40478181025e00e4126852b027200e44848531011e044c0c0870f2512002422a809308d2175c8b780730cc21a4404b813fa2624a7479f813f1329024e22a8039011e14c418386430c7a2b247fe819b08d201cc44581f10bd2251442940098012024c2eb86d11166194204bca35145622e45254093811e14c401c81810e1e00240da812f02264a24484925505be0bc40498569012e1a4409f876f1e7e497489891330cc22ce450a413f90da1ebc85d8aef1405025e8ab830709ae1b3436886850b963e940c58813016e0ce2049cf1920123bb44c1809313f5002601c8531011e0604097870f02264a24484852122ae23ec1838009012e135c8358073071e19843428b9b1026062c178913103e2219410b87430f56026c0ac81571315025e2eb812f049a14ac18386c1203204fc7ed8ffb10f210cc3fe83e1111600bc26386df012e143209fc6c105a609fc4308fd5239101ce04785310072)) (q (ReplayFast.packedGroup 6 0x29bc624811d014102e654c8af515c62bcc578869b017100b61a2802c882f092c907420184022b0c4ea42019362105c4cc857305fe2774193820103d61be4271869111be273a2b9c17912fd105e20b89db0ae6221c340851b0bd64a7c3f989b113a21e344e7457382f229b439588050d0215b43918a6f0ae64a7c5358a63064e189c532441795322a1c40288870d02481c28d8a4f0bd62a5454880a3082e4a7c54747fd832e087a3f9c9db240e27522b9ca6d240e29a210fc21f244a15cc4e687fd0fe60c1c40189cb0496483c4ea480389ca443c4ee47f389ca1fcc26e92b1049603e440c8f3f226219845f5897e8ffb00949194573804a087c9128573139a14ec3f789d50fe7139418c84dd21da04744e54573951a0bc429d87110fbe2a5454b92b110421d142b98a8b245646ba3f7c7110ae51f7e26d8aaf069a188c0d3478d8146105e22e84168d7b29bc8878a62843f009429886bd0301080617d81490daa14dc40c876f1e7e2e4c0ac86e9048a092c10089cb063e1e3207cc307043e14da003c05b000e3d1201bc03701f1183e294860e8d2b24243834665823a0492012c0250d2a05d44e6451b8a361992012c0250d2a05d44f047c3a50e41bc52b470583763afc0ed8f148a67206495840258f86009214eca0908b628120d5c5d31e7905c65ec891501361c12012c1750d2a284c34a87df0fde015429983070fb2242450489f31422187c842869b10da21cc79f87ab20de198480c92b1141606ac0868aed241e0914169829d022e05140b8905d004a21040918a068a672824842886d10e63cfc3d587f30e3a28443098915140e17ac9588a0b1716281422d84e10a651fce9588a0b0d0e45bc59c8a048fdf000c2b68a11136e2824842886d1e7e203c50387bb03d6282a3efc17502e6261227bcf3f09ed15de231812281cb0c9436b81e905f2051c29b90a32516235440b88191042186434d85f10f461dbc156857701ca3d123dec86d103209749588ade83df07bc7ee475d847e26fa34ac75d0f7a1a5448489c88d2b1d743de89090e3a206c29a89e50d2a27c23dec75d0f7a272438382c30e3a15b407889cb13ba1a3402a869b13aa13745a547bd8eba1ef4340870705861bb438e856d22de015418b833d047e343c92889b50c061a6c938475d8482272491387d902e60c1c27289db12fe272c3e1875d13b91f66183814d0662092c3fa909521321a2a3aec75d04b91f4e35291ca8fa3048c51047cf8d0e483c94d86cd0da6093c2e586be8f8702f4388905a8f7b08fc4d946bb81de1aea3d8c51b106507fe12382f30f5e07fc3cb826a8f531b5415e8049233645a2252c515094907fe36a87ad0f5e1e8c79f81fe8f4b17ac863479f885e3ecc1b7896a8f0f00243c3413b8036005c09d40098f3e0024380479f876e0f0c1e28d1a8f1f34b492183b11a411e1e6c78d2a8ee701441bb41d19a6a3c840e88e908ee334f494147358b76062a376c51b0c0e49d2313c11d0d36189a188c311165d1836436877b1199094628d871d0c0e1bb43398fcb0592183432b882922d6062a07fc25101fe4282188c059164500be217843106e20fe4017404b8622147c865804a889f187c1f5844e8e2b222419f47078e3a1c8a152c71d054900563cf801487f703f4084802e8313488c5ed40f987f603e20c3c18703121e8a35ac735002910168998405215d1a3e1ab8d608c1f1c4486644a78a1e129a302c7151891104e18384128bdb1744302865088af0bf4480444f88ae113a238c6b5170d11be3478396889b49047dd865085371a6c14d438186561c9444040a18c1e1dea04ec77b0efe1dbc79f87a70e821c1c8fd846f08e2028404e840f0bde17b41c0844c8ec30ad4482475d816621b22cdc2af0b351d562a38ec08e9f006424347019dd23c541df8d2c8d1f1a3c380474da4f611fc4a947018b7a19ee81182348c4f137c5aa400781c6001a10cc14b061a08622aec1170cf512762e8818a87071584313849c87030e041c1855c8b7f1dbc3e145778dae0c9494587a90d261a5c2bb45358cae1f3c3f492150a6a13c43804573a01a15cc2df87528e630c0489e472386161a04567824b22ed0a9615291d28e2b1e0443991808c1f1dbc79f860e8e0319cc380862703151c4e388862b208e43d2387c98d17b626fa079c45901e51c2e18381ed11a2256237ac66122611af689789da8d730b6c16682808aef1cd42bb46b38e3a1a3234ac20d13cd1a264db8bdb130919fe40b881910d23cfc12e89b5101e2802334c80f1325199e34d8b4a854b007430085f70d150a4e36882a7054a172c7e041fd857a0bc4849829303fa2452172c84900df0b9403746658e4220ca32fc6170c4a1bf445b92008c6b11ac3ea42ed85da0bac4d9461ba3da1bf2309d28114210e1651a83851315173631485cc85770bf415d420b85f617cc36a8bdb01461db43b988670f461e3c105460f85fa40d45ec80ef01360a048f88216827f117409f460388ba26e22fec6b111bd17d630f845b180d1786525880f138d16fe2df8fc08bbf1c941828681159e24241b582d322ed06f60de84d08b9b173432745b393162f6c4de4509932a028c4e3408f8a12023a2cdc31f10a109d636a8b3a84df09d413745358e1614d22cac56b0e2915c61e8886a85af1cac16b456d8e3a1dc22a7c72922dd14ee388859a8073) (ReplayFast.packedGroup 6 0x92c0088ac3025a401489a838d00aa42fc8ca82e903621fd40a686610d822d6c361805f010a01d426e847f0422115429c88191e7e1b9c51e405f8106017c03aced11cca076c7914011800a1fd4125812d200a42fc0ba8335029a44d45a98ac3071a051407780fd02120fec423887b03e613f427f826f0132004405d80750da6174426540758176026c02a86c509962094615859d0846017c29b815510321dbc2ec85692485017e27081cc802309e410d4005802203640028297000a004406c817500aa2b0c19a814d0a62017c36986cd0bae13e4019846902d609bc04b87cf03ed017e002801101b22b0c05d833500ea03f4084813d10f6211c0f284fd1d3a02641fd805f0c72156202fc1e50a62015419a86cf06260dec03d846900be0d440ab80978f7a13740ec407b87d20f9431e839319c501d619a9105028a1ae403a405f866a0e642e783970b7a034c11d40058022036402a8ac30a621a1433b807b0282083c8248005012e11a4729838700be1b0c0ab85ae812f175c02fc6d10e3207e2002c07b02861a14824805f158600440a081750502036402a83350d821b1c04b808122fa00143648210800b11541ea87bd10ae1374002409780aa14c4234809704e101ee14080111586036434286770a62148419a814d036603ac07e8109027a09e4139887b108e40cc27f818b05ce172c0f986d10b8201ea075c6850cee1bcc5618335029a44140a2827d025605b407581a300be08ec38c9159208106ce33b8685066a0534363827701fa042409e827904e609ec423903309fe062c17381f307f606cc8d042778d0a14c41408011158603642908335029a44140a2827d02da03ac0d1842c84e31ef426e870483470cd40a6827704e2068c8198fac81b30a040ba83350a6212bc0978fdb0e9a03640698109220a1b64023804508d2017c1c2841d012f07dc04b8b9b113e15a220ecf191dda06ec6e68587209e10741de8fa51e350e1636084d71f3238c20e6c4dd14310046008874d039a0a5e0a18283008a07920e6cac300221d3402a81cd052e138426e8a1903ca41ac8b786c508c646842e7911a852f073414080110e9a05d429b88190ede07941418cf9204e03bc2e7873703b2446c2b4896d1e8907960d1843506261b3a0e6c011021214140b5c335028a441403a40118d0e05d414b805500221374505801b848626fa008c29700221a140d18677066a006c0a1805f02d61bcc042905d21cd05ae14086850d0e198402a8537003602040d1805f04fa206479f881710d20cd40a6816b01a222fc17486e714960974500416b866a450200dc1a30c86409a008c29700aa1a1c00d84e109ba286404180108037042400b801b00320a5c0ba8055050207340b5910511ee011c0228041073207947688f0d1c2639940ed84bf1e461b0c79441e580aa19843608385085e17ac35e89c5048628420e6c109066a0734022805f2281073600b86431da234dc0e681e5208216e479146438d8e3432216c05f00e9004600b846300210a5e19a812f1fb6036408486d9028a1f94688804709e6140c885842d0c860a5c32086d081b3093406c43e386c646248df84fb24fe0f8c0a08083108d1b66041814485031b64185878d049604b485f8c55200a07cc0d883fb05011f3e15980968f7b14e440c876f0e1d1eee58f825d16091e3656181750d021d3402a86ed0f1a024c0fb88b50e3a0c6c26e916f16961a6c04b478d95860154298853910321dbc3c684dd0e1f1c3c512478d8d021c748b784691e311d36295812f049a211c08491bb05050e16231864508de0e1239bc6451a191a263448a068bb3261c92e8a048b5f383478f84b91e3101ee0a1807b07f5132e379824b09961cdc2c582e31e390fd60a48537102e3cec40c832721462d2c8cb9199055a17642d48693097a16bc71f844701220fd2016c2ff00591cf6540910f14e5055687d815480f706cc03d47238b9e233a371c5c309ad11fe26586850cee22b4171858b0de63c72212ce6110310d4693d874d08fe10941a846c99f3233da35fc3af1e111af639e86e28acb40cc45644f985b60b3427c450585b60b348ce41cd9d2a073469b44f9a4a637621c2c00510ad0a0619a814d2066141414043138aca158435f42a380aa0c4c1518025016613e42b68179000603cc1c246698eda21745ed86688c4f43ec5ed44f98ada000c0bc897b132e0f644d642a38166189c1898025032e0a8c516805914450a8e0018ac3252a05e419182ff0e561af436482a300b213e451781eb09c62e544498a1685470a8c0b38a4b032228fa364c32321de14dc76884f901920a8c40b8819068a2dec4fc46bd818e2652313c3130166009431346479e3a062a313c9a302f21eec28d8003065a0bfc4d689970daa07a417d8647135e0c9435e88170c4e21a412290850f46051c52946bd890614da323c32d0e564a7c2eb846311be19843488297250e191c42e861710d21bdc4d74627902e20644348b9314aa421452941bd9f1206f22dfc003130a28441ec89b68ae70bf487790ed0a6e3dbc003419185fa064227cca3500b2292a189c4e524490b562e886c8843f1c443ef42019fae16fc3bd40b994f2016453f40b393920286012821f05fe1ff4100872b121201fc27c800309ca05e416982d506261f3c05c80a101661af452740b381661ef2050ca9b15ca))) (q (q (ReplayFast.packedGroup 6 0x46cc050409f96da006e00d809f018b05d450540b98eba275200dc01b013f027c05c80c52366479c3b788190a6e14e4271845502ea07dc5028a110e3a181c2cf40c582ea00144f040b9813e49bc05780f7056a1852057c005048626ca054c263140502864be823f12fd027e0ba8985048625f201bc25d0eea098a003c2e30bd1001600280070365001617f913d1586095c00282a3006e13740038025134d00de0bc8257000a0a8c29b88191e7e177c01b8007004a02844d7928b0e561a4446f89ad01ca4a1c5288661167100de0038257000a00944cb40078152027c12b8005054602840038ac309ba068a003c0a9013e095c0038105061200dc00280a106460a8c8768537023a206479f823f142227cc42a9286815302a40578257000a0a8c26e853b137d02be0548257000a028419182a321da045c3a980ae8153095c00282a30152137400389bf173e271c88789b48153095c00280a10a6e205c5c889c6813f05e4003c257000a028415180a9000e027c05c84dd018a14ec11f8a7a818b095c00282a309ba138401b80a1095e25b429d8323018a03b48378661047e1a7c58a40c5847e2c9a05cc09f000e02a412b800501420c8c15190ef21da032408b811d0ea608fc583409f832e001a016d29f1431001e054803704ae001405082a3005a03f41448007013e08fc12b80050172028204fc257000a0a8c26e84e1014200dc191896d013e0f64076906f0cc208fc12b80050142031402c8ac3164103165948b1f188a2c6204fc257000a028411f8257000a00dc0508b3100b22c92003c53710323cfc11f800714fa29fc1f986d505f6015e46a85f107e9001e29b823f10323cfc3b78817064643b408c90ef018a03040f4896d00ae001c04f812b16621b548378663021104ae19190ed023243bc06086d703364a2a016c03704ae001415182ff01fa092c907812b09ba263417f824b241e28f40168a3e82570ca412582ff0a6e205c40c9063132a0d1452540fd84ae001415180fd09ba2b0c51f910f13f503f6054803704ae00140508323054643b408e8a011306039450140a9800a02a43f78257000a02a407e80251f7103f6125803704ae001415184af05fe483c07e853725620584569802d14b903f619482ff0496205c40c906315b20d1453040a9806e095c00280a106460a8c25780a90a761c4407e80af09c213740ab8ac715a6297452f916f01da1bd207ec33d023e02be191816c8153095c00280a106460a8c2578ac3039900de12b8005054600940508531006e04140bc917b0eb602a40ec84dd015e05aa01bc5df04ae00140508323054612bc01b86b3058604ac37687070d2203f439e84dd16aa055408e8a7081fb12bc07e92b1015d03f611f80fc815f08fc0578b08806f1a0412b8005054600dc27084dd0d661c748b78ac682d712bc0b58160806f095c00280a106460a8c876811d058604ac383869125162af2003c96d000e49dc9428939006d076619190ed023a27cc11f89b48367095c00280252461068e11f8a0a83371a4c084410f864643bc87680c9023a27e2002cac3000902a645480a881fb205c40c88690ede2f6c3dd8b1c81db21744328f3b0e860594003cf3b0daa05240b38187000d02a6903818080f72a74555825d1549001603d833d000a02a4927407b800a02a403d8179133d034e38890d4815301ec082830901521c443158a6721aa1a9c278815f112a2c32054c0d300f6069c89780a900aa041418480ed01fa043c8bc82d305b6066c29b88171f3a280a069c07b02f2069c0548055020a0c24069871121aa13c40af8b0d05b627cc3158711023a04940fb905b224e1ce207ec0fd033713744fd40fd8a6e27dc33f8a0281db0c64887811d21da137451f40d393e602be18f910f023a2be459440a981a6090c12680d300f60414184856d02f203b45058a1109c628145048493140e14740af80af015223dc0cd40ed820a03f48ab8179034e15b429b881710323cfc50889f31426184c943831f16f62d2c50386611da21a4407686ce81a701ec0d18055034e06cc18c81d901a605b20ecc319039b26d4887811d02c243b20d9c07b02f226da0d1c07b020a09340d3817901fa26dc18481a324de06cc0d8846083671e1440b41b1908226f20d3c1050612052c125832f0aca42d20d1c10f0a3a45e40af82d305b602a4057879d22ce05120b6d0ed023a26d20b5c4dd221e2aea0b0cad509ba2b5a0abcabf09ba2b020aac5370b0a205c541883514ed04ae185871d0d021bc427986ef0d9637843b540d3937e1374271805501a626e208fc9bf136e13741968054821314dc40c8817029243b487782ad0f46016c35a40fda2ae1aa46be862f0c5a228c0d3918f0d9d03b631f86c70ba2172c27c86f30c8d03ae2c083f481c3312402a40d98d621fb2069d1570d52034c6be407b844601ea069d02d114502661218984812f41bc9438a4c80f700147dc405f823a123a022c5cf0dc64102008d041046900165b68173000a092c12b812d200a06c43fa869105120a040ba81610022050c8ca82cd226a2b0c02a805f05062edc022904b20921d4465686d30af60e8422a863d0a72121c23188171032038407688690fee3cfc235807b09ba282c9398a3e80f713042628063023e1da441887a100f61784516407b8dee42ec2d582b70b923b2202fc281000a) (ReplayFast.packedGroup 6 0x3c0de800511be1a4400d81f8847b1cac1cd41f9935a264c4f782f9009646cc26e876d00aa21a41968b95149506f60078179036208f426e8055001e1c94182800511be4a7c2eb87490bfa19543568671253213cc27881bd241a07e211ec23d05e6003c182804b11be1d24348897f251620b44ca423d801e4a5405d8725003600141388127824e27944c084dd01462f6c02a876d065a17f46ae89f116f6277a0d8c00f02f206c4271800504ce08f44f14267801e06c427184dd060a458c00d800f000a1a742418055139e1db41968b91144108f62ff89868363003c0bc800f0e5606c411e82f904ce012e07b804a84cf001429b881913de278c79f8b390cc21f0a11ec1b1000a260429b88191e7e42e44c941b1801e4a540d8812f001e0c148b1823d12fd06c600281279302189c4f2404b884a14da011c2670dcd003e01189b70046003c0d8804b03ee19b2025c04b00462842025c127009602ba112c6ad0da1012e01181271152282c09386790b961c74002804b00eb137403a41b18046003c503415585e6065411240238486003c4dd81b1000a008c55c827d048605541404023824e008c057cbc900a9008e09388a9048626fc05782eb04fa0a5c002812700960c640a484dd256211b4425881710321fc438e912d1cca330433082610046125214bc243001e26ea140c005136509f6121827b8036265a09fc13f0a7109e63d987ab1082269213bc01b04e300144cd422784e227ba0ecc9a704d626b2085c71d0cf2172c35786d0819b1b5c18c8149256211b426e88170faa15fc91490a30b0a43b41f583ed07de016c2d480cc801f003c4db8005024e042c0ec85291106003c00d899f044e2174069850083b3049c0ec800f00aa09cc23b816a84e701549588a0a83b3042c0078127000a206479f888303b2089e4f08a1111560bcc81f86e683b3015440b8f3b000a006c007810b10323cfc0938883133e22ac624891f13e5042e00789b70036003c09380050215059e2ee86210f2220fa085c99f14260d4c085885d10ca1eac29c81d91411042e50889e105e60ffc455928708ee1984502903d00ae0152007c00f0486042a007c24302ce271c00289b3001e20843a28263123e26d20b3c2430036265c0b3810b801e049c29c84770215003e1218127003600144cb89b3137e003c4e38227256201541a9860f138a1f244da4227800a26cc40c8f3f21720d4c4e2400f937e00144d982ed07fe059c29b92b10a72138c1a989c5217221748498b991e760764007416786320014176881706423cec43489b502ce1bec113900b136109c602f8a0084d715d4958423b8636212a112c2b104d5049e00d8fb881ff049c07f421b94ea42e4539421190da1dec40c816d0a6d07ee31a845683e7091c1638c4883cb0c942fa41d99e7621a45d140578dae138402b41cda0160af20d9d22f044e49a2098c131028900760a8801c83470bbc24784b90449066e19180c908b648b20cbcf3b10d205b658d919882af0ad438a415590421d143b0405f855e017a007c3191e66059c02d845f0fce1d5c3b1800e825f43ec8d9412b856a1c6a00dc17500364892072d10b1f1d027e05e8711167d006e5b6801a803b145428683f90949006e0ba809f0036007402a8173025600141a1852b025e408434880e502aa2e6c0fb831b217621b44348f3f0dd20c0c22c89bb13ca26240a390a723be1ea20aac09f0036007402a8173025614ac09790210d22039493985bf140d04ae00d801d07a60152072c9c702e6265404f809301c9027e00d801d00aa04bc04f40a18b161cea04fc14d0a2a11d429583610bf20fdc40a401d82e6027c00e80a1137611644de40a182ea04ac050801d013e006c0aa83d917b61db4434825d08b22e6c15289f882ab090c503412b803a027c04940a1813e0b7400e409988b2262a00ec175025602644e3801b000a26cc17a89b724e614e4348881910420074050412b813225f2072c81d145902660ba8099028e027c00280e50a722064410876f0e8a1a245ed9277250a055451640e593ca278405190f924b902660ba8098813f027c4be89c701ca115400d9297138a048c085c9b90213116c4de40e5803603940ba89b681cb00144d982f50a722064410929701431d144e290a70711027e00d8175021204ac07280a1013e006c09680ff0662039422a81750a2a12bc0858157024605b414e814705e61b5c18d91e521760af434882a7048a1ea43d190a703d2206456e89ce82db211c27d84571032090c0b5410b82160dc48ed8d4682af05d400d92971422115451a845b047e287c0ab89da813f115494b8161024603f401b809f02d72b745024161942200dc50040a1825603940848175095e006c4c28037130604b407f80a108aa15a40abc10102860f8a072c01b000a26041a5873b0c0e0392095c10902ea006c0028539102e206441088690ede1d1412e812b0132051c93b928502aa27cc09680ff1e7e1dbc28a92971422115c27d817114120dc484288471399055617986d7063607ec1c4412b84862782084c1750486284a07ec9f908b627d2072c45513de048c1a540c58a722b7422a87d081731424516409f902e2084434874504ba098c509401b82e6006c062809f0172006e0728bbd003503960028055256220643b780e502ea1a62072c055256220643b7809f004a)) (q (ReplayFast.packedGroup 6 0x4c27290a904d627c2025c25b00aa04e40b88179009505c605989d504d6276a025c25b00aa1b5c0a480f1144a282c51e8b99240644c40d9804b0cc211742018a1920d61a443068a93202503c612d80f100a904e612d8055002628fc4ee8a4b001e09ac95884dd06460c344f8881921da041479f811d140605e485a86f51425043e087800f0a62242438e81b50301043e3f5800e81e34ac45c8881681c3105c4c140bd8ede0bd494682ad0cb5027e02581710345004e009809f16da009204fc09f000a08f418386db0a6202f419b862b0cde30440f68f670c1617ec8c1813911361f8c2e1826f0b1e13c480f40bd813e001411e853122aa08f491980bd002602cc04f800509ca14ec08784dd144a03cc51740bd8fde027e0078713013d028618687331eb5027e04f80130f25027e009823d13c1004e07080130e2202f45a88b6d168a027c05082550ba2095c07884270952198436942558d2225fc14c898281431a4400780a113b60a64500409f847a003c27280a1142209ac04f40e184ce004e0b9800f04aa03843e080131346247c4ce827904c5095607087c10026247c27282eb00be1c4c4fb89cb01e627e2070c25b001e004c38880550142038412a826b134e09ac175805f13f509561758257044f089c4d6401382e6004c00787c10e2608f40fb8539102e3cec12a4013802609ca13bca1104d6282a139c23d04ae09cc40c8f3f115509ce12d827284e31dbc29940138a3e004c00742698f82003a133c23d1f71096e001800e84b31a6450542558472267a129c4e5001d08f6398800e805704040158b8901022ea2119c68b0da1088630f89a483f317e441291590fb907ce28c921a83cf05240f9419385ea095c0c987992552079a0dec6610379047e35486d0801b0d3431184db0a52175c2e8800d023d06ae2b084630355027e04f8a0a81c3411c31180e10d560ccc86288270526174412941ef8052001c39c41e784d24a320dec4dd159906c61b48cac802b005415b4023989204740a482eb055e091c01141af859a338a0cfc31909c22b743848572832b14b40074171832e0652084c4b1080a45a4177814702e204240cac76d10ba2bfc79a417184b2096c7fc412f84b20422093c2f5103231f4410411f8d5222141a64109864a1b5c110401d8db614a423a8a5b025204cc00e84a4805f145401740fd865e41a2073c1af0465006e2e8801a81c315ac1c140a18e3a14d204bc257054501d605581ee80970c5c2bf402d85b60952011c31d01cd006e31c81e6801f006c0078179004602844e2804b005a01d443287430f5621042d94075a0de198494f402d8096006c007802d0046271404b853910323cfc83780751371028600d802d1375025e30189ba8047003c903802280af115429c88190ede3cfc02b402d805a025c0258023003627142bb89b8812f008c00792070096145400d809700aa028408485388143206425589c4812f003c01192070096006c56e8819138a3cfc17e86e700eb19843958b388097003c0bc801b12f900b694a800e8037008c016801b001e05e4025929f11be1984348807507b24a1c42e88651e7621a43a187ab172a4a1429c8455024602e448f832d01c227da03ac023005a003c94f86750d06006c903817900ea247c196859500aa02845008b9b0cc901d6007802d11be1a4400d804b0046481c0bc8a4b064e2e54938886d10d211543b7866924ee4a142c48a2a80af05c422b404b801e008c903802d003605e44c9929f11be1984348928710ba3cec4348b95132a247c19680e1130500b6016801b001e008c0259207143e0f6400289e3142a145439580571442247c19689f500aa31243bd876f1e7e2ab422b8baf02e1015e4f1819f032a0b045568e6513ea21b43bd83cb02da0152025c00f0096006c0168023000a1cac59c8661250e21943d58add00aa0cb429c82f90902067c1e58057064e03b416080fc80af27c41608a0280970014011800f240e27bc395819f032a0b047328a0109c20f2c02a402d805a003c0bc8986805b00b400781790e562ce4330928710ca1eac2b48538805b003c0118179240e264a00dc00f0046006c13b8005033e1cac2eb81951c7a0784736401b8036003c0119207135a2684007817900361cac59c802d0cc2219404b402d80361eac38685388047008c4df8023001e00b40bc828112fa479c4e2402d801e05e40118281004600b4007872500ea137402b89c700aa012c2fe897d009626d48d9916f048e1db43308b7b1ee1015e011800f067a015a03ac53710321dbc8d9897c80af25f408f812e809725f44dc82f509c6012a016c27b0047003c0bc8075001e006c0028127134e28f43958023065a184402b92870cc22ce4016405790ba219479d88690f56465c8678539088228ba011c72b147a26341ec8a2513d20bcc02a80230c22015c46f85d708c61a9c0d580b080af28bc50c8add03360dfc40c89d5214e11bc75e402380ae286401688df0cc21a440114127801e1c841828075003600144d389e9131a052417992950e921c3c05d8a2513aa1db405181e906462e9c3d18247241627ea03ac00f02f206c4007929f037a1cac00285d70162166400d81f900ea0154196823d01760bec94f86610dce21943a1885d10d2237c348872b024e099c5ca839484cf25ec83d89a2824f049c4cd41f98362) (ReplayFast.packedGroup 6 0x3c4853871b13e503c61298161015303ac1298537102e21a479d800f0006004c054809f1626312403d40a98a6e20843a280130152284a075c0eb04a6007c29b881710d209744c140eb84a6007c0098a770a6e205c4108f3b0e8a31241318aa0813f009418083670a6d00e604f803881d3004c52540cd803e264a04fc07f001d00e6066802b013e00e429b8819001e03a40958a10818303441454039819a00ac00f803901822612066c09f00560332074c76f251a3cfc853906f23ee198412f8192819b031429b88191e7e003c0098a131496049c89890a7057e19840c991f68057003c04f8517061e00ac01240c5803e004c4ca40bd8cc20552053c01f1f71027e025853710321dbc04f80a705d60302053c0250096007c12d80550a6e20643b7809f001e07b440b886904ba3cfc00980bd0656029c180821b1f3a46b403dc17500f502f600f8258814f1dbc04f801f004a402c0ba82b8813f007c00980e110e9025e0748019011d007e0a58025001e094c0b98179013e029c05e831b003e266c8548849133a1a6c4aa9270803f029c012800f04a605e404f81ed061a000c009910f018a09a40f98111012e277c343894d241e007c83582d3049e448443140c584a6029c88780250296003c0b98179013e02f402580c5215221244fb80cd13f503161088f3f0dae27bc4f482f10dd21b9c26e80cd01d502f64f0899f1092443c4f940a7804a003c0bc809f04a605cc0a5801313e226bc8548849140604740498124813f027c025817304a602f401b80c5012e2674012800f02e6094c05e82eb0096095c04f80c5012e089c186810703da084479f86e90dce17ac3308490812f003c18681f3014e041c28c802503da025a062c25303b2094c01b831b05d60094062826b02ae27ea062c25305d628f426e80c1856a08ea05ec09f0096003c0b9825304ee03c44cf409f8096094c012800f02e607b41868013149626bc17b826b147e14640bc810703e6284c053805f1406025e19780ff01d2459c098404b832a0092015c609171e11ca012c253009605d405e8097013e030418d80c5001e00ac025802512fe1de44ed81270a722b7422a8123139d031618d800f0056012c012897f13a627443bc8841024e276a060c02b139902f6015801313b9025e04f802b009600944bf80c113a900ae05e809f018a012c012810f0096009417580c5064a003c2728109005609ac0798097024e2a8c56e85390c3e11540918a16812f0c944c5861f210a0794603886d012e261a079c98d145e187c551402b809600940628109001e139430580f3027203e456e92970056287a09cd1ef132503ce272881b01e5042600784e505d60c9436b8139028e03e406085370a7222d43bc8b9b1546479430f86f90212288a09cc3f11315043e19280c71412261430f81e5180e281422a81f70246043a097c12d0551043e0078a1123de031a07cc14705d60c9440b881910421dbc3a2928d025e0cfa079c993018228f2063c00f09ca26140608a0a818b012c0ba80f300960094063809f01da0c5c00784e50dc2095c0098611132a049c06240f38096009404f8013018e02f40768317145a2654093829081db004c50940e180261b8430840c7813e012c012800f09ca031c00987791495031e0098a3f132a030613891b2817b05d4025409f82e6012a04bc45509ed012e02589990096025c05e809f01820c9400784e512f6031c070899f05ae01fc4d0899d09c2199a070c00f0c161394070899b171603e427089a081c3088455140c78096025c05e809f001e13944bd89a3057621a412e899d00fe48ca060c00f09ca25ec4d392b104d607ac40c899b04ba0c1c1a2899c817b003c04b804b016713944bd89ad12121de438e899b134e06f43f4409f8096004c4d740978026012c4d78325012e269c134804b002626bc0bc899f134608344d24097801e139400989af0fd626b418692b109ba09ac40c8b4b13363cfc34d810502f2267485a86f5133d012e00784e50166004c298804b13ba443c08789ca809702cc00784e5012e012c2408149064603cc36b8059221e04e404f80bd018e08444fc8a1700fe0bf4156819f141102f62318123018d027e02580b3012e03cc09c809f001e1394191910f0902030417e80ed20de198405e89e5087e27da05ec2fd0dae0c8c0a482bb030e02f2060c981060e038204fc04b0166025c079813900b2003c2728481013e031c45780bc813f1394887898913ee027c03f8a06817b0bf436b832302920aec79d8869032e46648cb86fb0df214dc46a85730236030430e86190d2620642f780bd0abd04e600784e5221e14c40878a0081e7004c5258995027228b42bb80f28273004c00784e5132a14c415d8f3b1892280c087c07f030102ce02580b3001e0c3428c810702be029c272801313ba443c4e580ff0e6604c447b806b139e2d9c2708e54816702cc12940f3802628dc0cd8a208167003c0bc804b0f8202cc12080f1a21e0c340f980a7020e27cc07f8733026223dc035816b16ce205a059c013145a03cc51b4097801e1de4025c04b021e025c05989d513b6479c4bf4097821e012c04b8059145e043c02580f1012f004c3088a3f132a292c0028307012e06449588c4910320d14501404b801e043c025813909ca42a40b88059146a279c1358a2e8273004c51f8a4b001e)))) (q (q (q (ReplayFast.packedGroup 6 0x4c02a8005207a231c3308a33138626ac5238a291786022c42e88ff13b10016001808f02e605ec01689ed138626ac5238a3b145219ac5e1885d1e76022c00289d88117000c0bd8a4702e626ac01689c314522f0c42e801300aa1ee4524900b0115023e00980ae80131e1c004808f0e020eec777408f878e498a046c2870cf501de0018a0f138601c611f89d8805b05e40098055061a05cc016807700e222cc7ad815d246a3fd2038c077005a05cc009805500e20c3490c8be51fea028484e87e280ef00b40b980da80e304cc43f402d80e200b43f5801300aa0f2c0454071805a004c02a830d0a521aa40388097027a04a4399815f09e6134426d8f9e80e3004c02a80710d5214a43f5817302f604cc03b84d508d6197410c800313da27645078a47135627fc51d8a330daa052415782470cd63f5c3bd87830f2e2cec13686bb145101c63548529026a12b47b58079012d00b6186801300aa01c40f6808d0d62023c4598f5b0142084c056815d005a04a4869402d85a600b2047c1ed002e0e4404088991166084a046c0a50fd6004c02a808d026a022a046c01300aa444403881ed061a43c445080a902be08a41e682d322f9022e001817302f6004c02a89ed141e291c52489ab13fe0bac849804b207e44c2038c17300260154186814b014a029c0468135028204f4094833b0e66057c27a808f00e2133c04585d106d901c60098055011a04d40bd81730fd60294835866100e2027e00189ed013e291a046c173014a05ec04680b38d2202c600189d9149226ac3a38a32811b000c0098055061a0294053817b21e22284054815f04522bec00189d9149228cc30f808c8097000c4f6804b148d02a608180fb011d029e0998081089208ba052c013033a015204bc4d521e2228423e8096811b000c4f68a0f0896292203dcc4d031501c60018ae706222a7a009c1790025017e12791128027000c0bd8a0f0026000c02f807b02e601c40d3817b141e26ac4ff82f1023a0294524808d0cc22fac12282b31ffd0296001805f02f601ec0b989ab141e0c640d389ff023a04140528169017e41340a583370aae3e42052c0030f0221cc389825d149101c6038817b00dd01c602f807b034e05ec370817300e1024e35288fc80bf05ec00189ed02f202940158093000627fc17b817300be26aa052c02b0126000c03d8173135643145248aa905ee055a04fcab513fd02662eb81ab0161024e0018a470132024c0858173000626ac14d89fe813305cc001809916162a7c88780928133000c0858b2c8127000c03d809301322d0c553800305d6431402f8b10813301ec00184e91491024e0018b2d09d22cba03dc17b000627640bc807a811b453c373407b800609045074071800601bc8bd89ab13fe443c524406f8006291a02bc00313d9012e85c8a3a8073000c4d5402b8006283a012c66b080e102424b8554803f000c009c243138500167eb8a328007009400f8003000a0c1c0f6802b029a0cd46648c110aa61bcc7b3823700e23fa406885eb0c1200e4009804b0136432492e8b9b21f1012e0f68307014a1c2a009c01300720c6c015814d004a0cd4001800503da154c00f83071992304437982371fd218242f587d91326260c1598c008073004c001802b004a00142a987d904a6088c0fb8539102e21a412e89f28027007c001802b004a00142a981ed066a05341838cc918221bcc11b8fe90c1217ac00980930a72206479f8039240603a201cc003004a004c1118a128057000c0128223014d003e037841280070094007807b009600ac12980030072205c15d92b115ba27944f4805713c500e6001803913c20c6c1298025001e07b4434825d21761bec4ef86910c2e0cbc80580fd046e4874060899a8097003c00180250a5a27ba01cc003002627c2015c003003e2602001c02b009600e404f808d04a6138426e800f004a01ec129800f0006026418d8037154647940938617217614e4595869108aa182c4a5864d0b9617442eb86c7031628646b789f48133007c06380571409000e0078003147a026450f408d801e009403d802b009600e404f80a904a613840468a15140a0c6c093813e811b0094015804b0072027c05486d705ea051c129821d0bae02cc18d8aa3253a479437c861708aa16a4258864b0bd62454864885d080a1f5421c808d02cd02ce015804b04a61374270809f007202a4059800f05ea281c504884110321dbc79f91f7251a1b9c3cc8c688167094c13b8a190bae22d494e40a9801e009403d825309ba28f417a84e1004a003c0f6801f1422058450f80ff056a068c30a886f016603bc30b812d028a020c243409f8152027c01c802b04a61384025801f0026184451080578a2a0d8c02b81228153027c015825309c2137400780030096004c5a080991679027e0258253007203a401584dd013e003c012807b00260bd407680930a7220640938f3f214e47dc15f86e70cc2064a04fc01f002603845a040398056094c2708039013e003c001801f0132261a04fc25309ba007c4c6409986c604042eb84630102252c6ed83e0807300ac02580cd04a61384062800f003e00944c489870072261403dc3010e9100e600f85d701324a72015c02b00720094009800f000607b40758537102e21a405480f10656027c7ce807a81e3094c0758537102e21a4054825d1032) (ReplayFast.packedGroup 6 0x10c44586ad0bee3e0c16685e90a06134c718880c814b195c414408f8e3a010c327407793ea029415882b315f9015e37080050122010c46b40498dc20014048851300861c7432085cb1f060b240d74005809217dc300871d0466001428980490e3a19042e586711c4a1362002d20b003a01243038695000901265e9801d00861c7432485cb0ba2144c38f8f830ce61b0c16582c9059a062c1538293046e013c7c5404380ae010c2e586790039010e021871d0ca21b8402b8091241618042fb868b0c121c74365804900ed01fe3b88cac80af01fc02b871d011e1bac369408f80ae1c7428988e30da101fe02b80430e3a194202bd09f0c6601fc38f40438c6e1b8402b8091213e010c03fc7270092489202bc0430092482c02b909f2449015e31b8bd30039010e31b871d22de010a024c67d0e2d010e38e8b850e3e11a2017c72908ce175c46b85cd0bda194432f8cad1a7a182c1bd402986ee1d2c1ba402382f2007600e8175005e00ac07982b3018e00a40178043018200ac04880f30046015c1238f6901c2114430a818f01de11e2011c0c7005200bc02180c1012203cc183802b062a0bbc050833f0092026c3d685eb1eb621a401140438e2604e2017c043005200bc2968138808701bc0178043018200a400e80c700560c6c3ec8057025a0cc48f391e501c242ec37d80ff0d22185c153812f00fe008e01180f080ff0b6c3a780e680872d4400e402f82ea0072014c0cd003a05d4121802a80474214062401d803a03b40118181005200e4060821d0166237c054844f018900a60c0803900460304193801d01da031c0a380f106560d24037872b0e92088c4468057019a082c0518bdb0be60b14433876d0ede19840aa86cd01e61a441588130804700740768039018e008c0c081290e620332011c01d01da00e406380f10f721c4c8628055019a0624079401d805e1c4400e80f101a618ac533802909fa1a842c581ef0ba2192200ec0c7005e094403782fd0daa00e4021805700fe00ac0628fd70ef61dbc8d980e1003a247c02a802301e501fe191832d0e62015406280cd1fae07a43bd81e70ede03cc8d9891f01c1010e01787110ade0602017c04300ae00bc07881810072031c94a872b00de03140588fd70d221dec3b78f3f17b246cc04d80e10d9a1b4433086750d06172c8fd858b04021e7c066863b0331010e0c080c7007200bc078851b00de1cac17e836b0086033430580c50bb63f5c04d9246808706040638039005e03c428d806f0e560bf406280b11fae1a443bd820102061b32017c1810446060406380bd241601bc060803900ae0cac3a4872b00fe0b2c16782d1019a210c85f81550eda21748ad8bd9236603bc04d80e10a2a03fc0d081f9011e039401782650a5e10648fd82490085055616682cb06560c9c79d886902ca465c08b80bf054e447483e40bd83020cac01c80c1064e031c07987490e560b3405e8f3b10d205948cb8c49022e02fc02a907d04620e6c30b90230c3502f63a48301019a0244079805701821db43ca915b236603bc07080bd00aa0ac40ea40bd8a2a02f47a0404b82f2012a098c86d0f362d32095c5ed0de605ba048c06f003f007c095817502fa1efc1c08039018e0384078890900ae02448d9412b819a0d1c0bc80c702ea00e4078929501da04a65ed80918eda3cec7eb80c4803f03cc38e8129003e024448486810d1a1ec4066916f01c2495407680bb02aa1a3c054401f80561c74094801f018d04a63da804a803f1c740a9812900ae007c3f484150cc2259c07041298e3a242406686810d1a1ec48b780e101da02ec0aa925501520d5c6ab4127824e04ac09481311a45056e329919682ab03b405180c6829b1f5c0f180512541052e2e585d1012d03de24580f6827f011c815401ba1e21b3c00d86cc827300ac12080f0826304ac1d68d328257049c09483c307563492094c3c7078a1afa093c78f24860f241d98f02824b12d475d41119cf60714056410f9d523b0c2068d5a80670c6c2b384a90f5e198479f80330da5042e36a81470f5a07ec3d741098636445a026c04d127d041e21b84c2820719846a241018b9617442fd863f0d161f7207ec58d0b26194207dc24f2229036606c91c081f30f740238378807f082401f40f7877a3ddc3db4003800613b2079c00313fd03c600189d881db000c51440eb8006139a074c00309d503860018a3a81a3000c58b40cd8006270a063c003132103160018a328183000c52440a980062872053c327068221b43bd8b9502ca1a442ae40a5814a029c05481c51bf612dc75a40af83b6073c71340ad9d3239a40e08ed2815339cc25b8dec814f3b240e28e74814b38cc6ee8e2e80cf019c66d40a1863645a204fc0b71511027637982e3046d025e36e86df031500ce01991bd226102460018afa811f080c10282071a95022e1f580c90daa051c04e8fd6804b1b540a3802480e31b5c0a382bd07b23cec4349199232e2e548678697097a1f54048844702cd009607b846d2172217443287d50e8600940ad404b800600b4009805502f605cc002808b141e270c4d5807100962922038c0030f7201c2025c00306320524523802d138627b40098055047e27640258107207a462c33083cb13fe0abc0ff82628097000c52389ed1476012c335885d2016027a045c353000b000c0b9817b005a)) (q (ReplayFast.packedGroup 6 0x34ec0738d2881df04cc73c40dba542499425340a388e2188c116409b84de0452045c76701d101fe2918fae80e7010c24240718b4a017e0748e29023d01664b780591d6612fc7674059896e049202bc17f003500be368854d00fe083c03940158da61b4409c864e8027006c2918055029e006c293899f0a46015439480131416005408e89f3005e11940fc813b0c9900be0028a110036149c4cf852300aa005408e89f30026282c3e981530e52015c04d80bb17b21db479d802f0471015e00d8a09140e0fac00a80051422149c4cf852514260c9c36b81490a46015402b8bd90eda3cec43487d5232e12f425986fd0882108202bca070036149c4cf852300aa005408e89f30e52004c50584f109f6028c4db8057221a04042fd823280af006c504801314161f4c2928a130a4e267c02c8057043a187c06480db1b2214fc09d4057936e006c394805680b326dc00d8a09140e0fac0098a0b0fa61ca429180550a4a284c293899f081e21c402bc9cd005f14fc0954015800a284400a89e105fa054c00d80131416149c4cf852514260c9c2918055141213ec44e9199206a1dec3c080ef0ede1f6c79f88731b36129c5ec866101361b942f58703140e1a241f5808b081e27340179080802b004c5768a0a8027006c291805508da149c4cf81491412149450980051422015c00a801323321dec3be84010e7e041a009c057000a284400d853f0a82148c02a848100262614236852514261b5c293899f0292282427e811700b21dec3be87830ede100439f8b3b22b62f640a884c1140e03bc04d8691028a3e1405e86d080b3006c293899f0a46015408e89f3022e005429f854100262614236852514261b5c0a48a09232e08e421d832f09de2d4c3bb812b23661a2402c89e0802b015c0028a11003614fc2a0852300aa1204009898508da149450986d70a4e267c0a48a09113a017c038811b023204743d384ef0ef61ddc8cb915b23663afc06180f50029015e00d852300aa12040098985000a284417e853f08da149c4cf852514260c9c36b8149141203cc0aa9199206a1dec3c1848d0ede3cfc59d8bd90dca015c50341558bae001400d853f0a82148c02a8a090a4a284c293899f023a12e44f98747139a153c36886af00fe11fc04c4071803628241f58a07000a14fc2a08a0b0a4601542928a130a4e267c02f8117023a27cc0a88f0100e20aa434890890d4a1d1c0d58099099627320a8c327088a110c25f815a80bf11b4193919916aa1df4348873f0da2130c2eb805e8277006c29180550c2e14945098527133e18144f9854114121f4c09d86910e8e273459f86f28277006c29180550c2e14945098527133e18144f98541141200143e98a1102a2273409d874682a3189431486f3116e0b5209dc01b0a4e267c0a4852300aa282427e850f0c2e273411c80c90ef61dfc3c1876f0e8204ec503843101362f640a7c013130904ee1f582750976114a09cc6550e6904c60a8814f11ed04be11a9224825b0e842e440eb874203aa074c3a101d104a61d0835e824f0e841ae411f87420e2a007c3bf001d04261e0800e820b0ef400741038776003a07fc3b9001d03e61e2800e81e7137c00740f1876a003a076c3b3001d039e1d8800e81cb0ebc00740e1875a003a06cc3ab001d034e1d4800e81a30e9c00740cd874a003a063c3a3001d03161e4800e81830f1c00740bf8786003a05ec58d01f102ce24d801a8163025c46540a9812e1962053c3b7001d0036388800d023d0296810847503e1024e351880a811f4394286407982f6006a03bc4c9099a106a038c5c500f22e02004c00907d2003a037c40f21c500060008fa91f6a10647d7405f86fe003a02cc47f0e52010c82d80930995012e31f8b82807309fc2c5402d87ce049c007402b96a60272011c10f1aae102c6ac401f86a2003a00ec357001d006e016801b01b2012a00dc04b005a087c01180c1003e01bc01582f101e600b400e804b020a016401c805f21261b9c33086b90566123c08481170d22006a02cc1730039012e00e803780260152016c04b0039003e016800f006d015e04d87a48093182c2328e56806f0124068402d82fe02a2007d249001e288456580a8801f003c4dc802d063600dc37c8869057a023a01bc0570d2200b4007831b0dae02a44dc8a17134208fc0a489cf00ee261c15e807103fa3cec434805513ea465c8cc86fb0a4602fc22381170c2e3d7c3ea9023243d00b60028a1e801f003c12b8005143e0bc418d80a9005a261c8f38a1902ee285c4d08059014e273c02a803702ae27d2007c00f13ea02a40bd8987000a287c048c729056600ca007c0a913c60cf40bb89a1001e492a047c98700ef05ec054405782ee02a2024c17f1409010e2798e24800b1b84002809102fe015c02486e1000a024484f80570b9617440bf85130e3a010c2a484fd00ee19c433986f105920b34671922480ef144c38f8f830ce60b3443b40498dc20014048909f0092489202bc6e1000a024438e8177213e126c021885b0da61b4433e80a500ae050403b8055111617dc3244077895e1c6409d90dd2341015e38e86e1000a024436886d30cfa029402b91d5011e11941b9853f02f6427c42d817f02ee126c02180b100aa422438c8077028a48947aa823480ef050c6f4835100ed02c602b86e1000a0244289871d0936) (ReplayFast.packedGroup 6 0x372a033c809001500fe053848b04c207046aa803f1d1501160058809004604140538143095e067406d4023801601b40a0814300f2056c25783d701060f5401c8045004602446da8db91b76102c0338077016a072c32580331b5201d4089857880cf019c03bc43d0065008e022800b07aa00e41eb815b00ee360c033843d004600ca03bc04500160f5c75383d500723aa42be81431b6205046fa80e3095e016c074808b100e0a2441885cf025a169c738404580160f5c0a08143095e01dc05d81e11c0a038c0228e81051a01840454045895e050c0a0800b07ae0f5401c80770176078470280e300da011414480cd1b16016c04540cd87aa0f5c415864a817707846e240778016078403b40b5816a02ec04a81a080ef12bc0a083d701060f5401c8091028601dc0e98da680ef050c257814107ae020c1ea80390122372c6e980771baa102c6cc813100da1664066407780ee1d62066cdd30b060e3c25788111b5e0a3403080e910021ffc7c087632072049a048c48b01ee00f407588011f021d7c094857b0b0e160c70a813d1ccd002e0a08143095e024404180cd07c205cc08681150266122c07b803d01d620047c0875f025215ec2c3800b1c16393c09ec13d20bd002e01e848b01d620047c081290b0e15ec2a587ff1fca1d7c07b811f0016018c80b8de7027b095c0d2413383c2375a08ac091019a0f840b98efb012203341f08173095e03a43ff8fe51dca050425785a5023e018c703410d812203341f08173028612bc06dced51b7e03dc75740cd8282006c04888f7034e141c28184f309ae05fc2da83df015e05d2048c141034e11ec28184f309ae056c02b817f07961c8c04885b50ff605d431d8f55046a174403dc07b244902460668173011f024405f808e8123024406c80a71dc502460488ee8819b05040d384f302fe05d406d80cd020a3c3a001c0db019a372478780031e19012e281804a819b03440668f2281b73b940cd80e71df5025e01c864a81230334781408f81c2039c0828ede80ef3dd4074405196be4682025c17f20ee1e2a01cc0390282012c31f880900e5012e0bc86d30b22005201cc17f02be00e4025802d012201440be847503ae106c047885880a34904858813f03ae01da025c17f0c7e063c0c3844c8073057c0bf80390c7e0f3c025818f0086069c2688fd5026604d408a81648073057c2c985eb02fe00b48c88391012e01440b881630072023c1bd84750a1a178c0c580db028a135408686b7022a05848d040db88ea056c0bf813d026a0e7c06d8b5f19ba39bc8d0408f82fe006409f84c9011d01460af817f031e05d40c380511faa051409a8043023a46820afc0090c7e175c08c405180a23eaa07fc0ff02be03640b4415f9d46033475840ff9d663afc0638ea481c303fc7738ee101c23bba07fc0ff1e02034478a40ff818e03fc784401b82be006a0aac1550035047608e801a835739e400d407380e6006a051c0a300350126024801a81df03bc00d41a7890a006a03fc07f0035036e06d801a8097012c00d41a396e6006a0d0cd510035067e253801a8087010c00d40298052006a0a6c14d003506763aa801a833714f400d41998a9e006a0cbcb7100350656562801a83272b2c00d41919122006a0c7c359003500d601a801a8313395c00d41879706006a0c0d001003505fe291801a82fb143c00d417b8a4a006a0bcc729003505de232801a82eb152400d41738a8e006a0b8c545003505be2a1801a82d7144400d4169814e3a820b3c01b0a460d6436280a4811b16dc046406780ce3fd200fc3e5003d03c6078801a82cb06fc0ef81c682c31e6446c800882bf11f4242415d81c6022a088c4750b16204c886924d012e178c72040af8ba618fc31c804f015102b608880af0159052e062800f1df504060808d36827703e406c80a71a2902ce75a80bd1d41024604880b3195203145b040b381f202fc5b4409182762d92019c03300ae281a019c03313ca02440598a2a812305744fb814b00f22624048801a82bb052c03c898902b6268c01989e502ba421c172860d13a1057603c898902b6268c0a589bb039a48e20a5c14b145900ce0198005145500ce00d815d145a015c503872902f6262415a803282bb056c4d1801b083e00340bd89f700aa26242cd815c8297015c503801b1596052a0aec17f140d00565ae801482b705dc00d40c993f203244e5414b84822742083d079120e005c0838bbe81630c1c17082170c920b6c2e580b0820f092c17086410b72052c2ed8fc116a6217a058d0950161034e0838ef701a634da088c1111c71055e417812c82ab14447de4153851a384a083c10701da003c77240d381a63c320a8c1511dce345c0768ede82a3054400780d31e01054669080cd1a55053e72090888237029c0818d3480431dcc24f8561023600847cf413b994a030465a41399a6a039478541258ac217540d8411d8a46173c5af8484821f043c77880c51df1043e084800f1e4101be08180f91de1008e087806f0045046e2b1836f07f9046608c8ef71e32040c69b411982323bb407c8d1e8233029c0078d3081e72d7482d801481e300b42a380f3023203b40788f22823334a478780c51e1901ee409807a822f119c00d40818106020416f411585420112083cd1f019a34a2080cd3b020a347a07acce919d6033467640f39a6e))) (q (q (ReplayFast.packedGroup 6 0x5fc00081dd1cbd00fe2e3810e807b05e401dc03b1e3234dc0728f0c807700ec07c80ed1e0d00ee69480d91a6100e6080814b1e46042477b40318016394a013c08f01c1008e03c8d108037054409d8151003634640638d228037054407281031dc1001e0c586f3000d002e0058141007e06ac02083db003623dc01c80450076009c01180bd006200f2022cbb71faa02ac0aa40418076009c011800b028200fc0d580bd07963ed4391803d9c3a076c742403b804e008c0058141007e06ac05e8047028612bc01d803d00823ed406e8283008a039c7118e9904c212344f440459d1e076c7104041895e050c0a0800b007e06ac05e8023004e00ec01e84d707b600e403980411d2237bc747857d00c6169408f87cd00e901060208e891be201142a585510d823a640748265091a07d2022c04b17b901062d280e90ffe201c7f28831023e018c6f9857d025900f66d68d951b5e018c03880e680770504005803f0061009e011800b028200fc0d580bd028612bc01e803b1cea36dc6fc8eb31d921c8c07180630b4a0a24013403b8282002c01f801b007a23dc0438023034e141c0d580bd09ae0d540a184af008202cc73b8db91bf620f439180e300c638d41449051030600ec39640418282002c01f8023008200c473940418282002c01f803d07b600e400d88f70046069c283850309e6135c0d58143095e169402287230512013c10784330af601047628dfd1b7a2f7403189468083169403880630082365a027d1430b8605fc1b280a90c4a013a022c4af1bda018c038403d8046002c0a0803f035602f41e587231cea39cc0738e7680470504005803f035602f4011803d008a016c06c80e7033a3b5202dc03d004612bc2d8806500bd011601e85b100ca008c257805f0089012e3e58fa301d1011601e80230016050401f81ab017a011c0a183cb01ce3ed406e80450382379a022c28303520a340e080ad06b6369a01ec00b028200fc0d580bd007a01147da81cf0382393a022c03d0046002c0a0803f035602f40a18045039e382a022c1ab017a12bc030828d039e05746e3403d80460504005803f09ae06ac1aa8143095e36cc05985a7007a0f6c01c80731d6e15f402086c11d710106246815701d500f67da81c51c5d008e005803f004600f4759403f808e01b41e88084807b011c0bf803d010a01a403680bd039e3c2201ec1cf0ae1008e005814106fa06ac05e802300ce37e2011c00b02820df40d580bd0b6201940a184af004600f408f8fb5039e070472e403d851a06a43e590150242038c2154023801605041be81ab017a072c764400b8282056c0058023008a05cc0208077007a00fc0688e13051a3b24320863b1eaa3b2c76680cf1b0900fe01e8141001600fc020807700b60114040828d17f22fdc0258e08810300f40a0800b007e010403b805b008a314c628804b1d6500f603b8041008a05cc011800b0282050c25783d5003623dc043803d1c120a34759403d830a01942d8811f0f8e054c6db8df9007a038c2ad4077808a05cc01f800b1d29012e0b7804a808301140b9803f00163a540228173001605040208e128097012c7204041830a01140b9803f0046002c0a1815b095e018404083cb1ba201dc04189f91eaa0104061899c810718ec7aa82351afe272a040c061030a0114011800b0282050c25783d507be006c47b808700ee36dc0e78dce80ef00f43974067839e383a022c141008a025c40487fb00e5016e6b5828d051e3842022c039028205e432888090c7201ca020cd85039e363201fc1410e460f2c01f8041007201141eb81790ca101161e580730c720f82020c1410e46045c1e5403f82821c8c01f83cb07aa00e41eb864a807f0504018cf6b0e45009e80d811e8047002c0a08143095e3a947018dc301c600c401f87230796008c770802700c63bcc09085ab202a1f2c08f4027807e20ac0134023828200fc39183cb00460f5c1ea882b012d00fe00581b71d4900c67018289051a1c8c73f402380163a9401183d5079648fc2e78e43038239fa011c0270282002c7018d8900b63a940a1807900723b9c0118ef31de201b46e18e03095e010405a8d71010a3bbc2be85a100623bd42638285007e072c73f403f921e173c14f813710c500c603b8b34804f05040058e031b12016c63981431b863a946388079095e00c4020802700723bc405a803f00da35c40428eef0afa019c0228ef5166a168c03bc76900eb20c4096406782e23bda022c141008201b40a184c7050a02142de817f02ea39042f286ff012a3f14318857901020b4c118403f807201040a0807902fe135c0d380730b7613cc2818113016e478404280af07c100c600580231dce009e005819a8047115401c842f004e00ca005c1410286056c257800b00460f2c2e7803f008a36c46fa8e7100620a5483b8eac8063018491f8e2d0306038c03680850082355c01890510eca1da42ad87890112360c06a902f043a01d47554045807e002c0368023010a010401883cb0b9e48fc0a1814102b612bc02280671c36377c6a6818500c2038c14681210eca1da42ad8789011235cc06a902f043a391c03ac5ad0359019e01183cb001600fc2e781db0382202474040459b3e07046d5403f8046002c0a1923f0796173c036808500820114033803f02e641dc368403f820a029c01c81bb007e) (ReplayFast.packedGroup 5 0xe0bc800902ee1b4c00180472149000e00480071ca605e40a180028013001c0bc800d002a002401382ab0da100260ad800d1eaa003400a80071f9e03fc2e885cb028600240e9805d05b2412c18380fb0316204c19c400d82f2001c0069291007500360bc8007004200b2005c5b9025d00260048007006e003400580230079003605b8a8900360134016400b82f2002402480150075002600380370ff2001c01b8009016e0e62004c60b000e41c4948864a800f00240bf8179000a001c0be84750016007400684a3003e003c33a86830da2222c35685e50222192200ec1a302fe174405286c30299003600481790346001c00e8fa9001a08947cf401d802e2cfc1bb400d800e002c00483cb006a03bc82091a0800f068c004800704563eec078800903462394003c009000e002c0bc8038800f002c01886410012000402b81a3006601e400683cb000e00746858ea501da3a842e78d00803b00742088a0b131a028451f4007806217442e580090796015c0149157031609340ad863b0c8201e400680070a06142c2f3811d007e3e9c795808d002e051419d809b02c900fe004817901a5001e003807a806300240bc800b023100a621389f305622782004c5d70016045c0bf802d001200a40a28135099200fc018805300a100fe08b80090b2e0662018c17f022e06040bc81748053045c0058009034612840cc401580ae05e40238015017a03743694015805200c40d18055032a011c0a0836f15da0214035801500b20aa42138012802b050c0bc8043033e1b0c00a4029808e08ac49f83770d0605e4369400f805200fc65a800f18e900fe062810918e100a65b48b65020a2d62010d0710c9d00060008021005203940768f168003000401080291e0a03e409c4029800200846938d2f01b204e2010c001004205cc78980ed1e4d00860b98d3e80030004010811b1a5e003c78b402182e6000469f800f1e4d0006000803f204600840e48e96804300a401080010082037c2db92911f4a3cac00b9165008a01fa014c02102ee00a2022c17f01260fdc24e4029808a00fa010c001008200fc06f80211df200a4022c06f1dd500a63228efe80431f840bf80210052006400b8f9f069e15841b98499029901066638c7b0b1a22ea01fc0011a3a34e42c685b7007e1f141bb403f8b1a2dbc06f92911f4a005c1bc807f0832059a000c03f1a3a34d405f8d2f16de037c00080cb037201042e0908900423e7c00b8028808305ac20c814e800334d405f8d2f0b8e037c811804102fe00040e1404180aa415425c8cf0807f010401f402180423f1a020c0c50b8e01041ce81d0808303140608f1701be)) (q (ReplayFast.packedGroup 4 0x64c919400b82b6003c00589af032609044cc400b82f205243c1800f0daa000c0198007006e0004005899513163d64009400b8002045c021800f0ef6000c019800b002628fc0be8456802705ec0c981970911002e3bd800108da002c008c6610331003e001800100ae004c003811702f2175c0cb800d805e0662005c2fd028e1dbc79f840102b21024372400380060026000811702f2175c07940038002056c0c88005000e045c02b800306c600244d68a4b142227bc15a81d5140205e42eb8125046615ac6564009800600040c88007006e045c0048123132900260038037000600040ad81170012048c4bd4009801200040018363000e00dc08b812313020ad40ea8179130607e40c4400980ae004c0ca400380020014003817901310006004800302ee000449f80191f76056c00b80d70c823ea47c382150b1a18ec02b800b001a0044912400d8fa64894197809c8003001c00480032522191401b81770002027c0694001801200340078003000e4a4431d86410c8a05dc00a8215020e006c00080f500661044680401b8bb608540a182d901620c1c07d401580ae4892007c0030ba2172c0ad8009000e4a4431d8645001e08d40698141227e0cbc015400f9eaa034a006c0070012000c948864500fa034a001c00702f2000c368908901e1) (q (ReplayFast.packedGroup 3 0x28440008a4b032609044ed4001801200140ad89ad0002015c508811702f2175c021800302fa2bac51a89ef04860ad40ea89c514021f4c368812b0d221d1c4ed40038002001c2eb81790006045c00640098012003c005800102f2175c0088f3f0025004617880110dcd004e18d82f110da1dec3d7816d067e07847914009801e002c0018033000e00dc0ad897b0012266c01282b5134e02842b3818d02fa1024085400b82f2002c0ad800f000600cc00380370002045c0098015132a10a42eb819910b6198409589c70172391200ac00118ba312408b817b02ea064c00380c90146403c2e980fd0a99004e0ad8057135e) (ReplayFast.packedGroup 0 0x800700a9000600280570012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29948 : (runProg 6 (evenMask 217) (s29948,get4 s29948 0) p29948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h20 h24 h46 h47 h60 h64 h72 h76 h80 h84 h92 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s29948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3726,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1105,(R (R Z4847 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1925,(R Z6358 u92 92),Z1925,Z1925⟩,⟨(R u120 Z2771 120),(R (R Z7352 u64 64) u92 92),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z3984 u8 8) u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1356 u92 92),Z5177,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2136,Z6560,Z2136,Z2136⟩,⟨(R u124 Z2985 124),Z7591,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z491,Z4332,Z491,Z491⟩,⟨(R u93 Z1528 93),Z5606,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2321 109),Z6808,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3258,(R Z7769 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4755 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1782,Z6036,Z1782,Z1782⟩,⟨(R u49 Z2527 49),(R Z7106 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1152 24),(R (R Z4867 u8 8) u72 72),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1962,(R Z6408 u92 92),Z1962,Z1962⟩,⟨(R Z2810 u56 56),(R Z7494 u108 108),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z265,(R (R Z4007 u8 8) u72 72),Z265,Z265⟩,⟨Z1406,Z5267,Z1406,Z1406⟩,⟨Z2182,(R Z6599 u64 64),Z2182,Z2182⟩,⟨(R u124 Z3026 124),(R Z7688 u92 92),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4443,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1566 29),(R Z5725 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2381,Z6848,Z2381,Z2381⟩,⟨(R u124 Z3303 124),(R Z7818 u108 108),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4774 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1818,Z6084,Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z7206,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R (R Z4889 u8 8) u72 72),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1987,Z6444,Z1987,Z1987⟩,⟨(R u120 Z2878 120),Z7523,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z314,(R (R Z4042 u8 8) u72 72),Z314,Z314⟩,⟨(R u29 Z1475 29),Z5458,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2210 u47 47),(R (R Z6651 u64 64) u108 108),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3079 124),(R Z7706 u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4555,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u80 Z1648 80),Z5852,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u80 Z2471 80),(R Z6880 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3335⟩,⟨⟨(R u20 Z991 20),(R (R Z4807 u8 8) u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1834,Z6148,Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z7249,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1321,Z5101,Z1321,Z1321⟩,⟨Z2067,(R Z6524 u92 92),Z2067,Z2067⟩,⟨Z2946,(R Z7549 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z406,Z4194,Z406,Z406⟩,⟨(R u93 Z1496 93),Z5526,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2247,Z6690,Z2247,Z2247⟩,⟨Z3158,(R Z7734 u108 108),Z3158,Z3158⟩⟩,⟨⟨Z724,(R Z4623 u103 103),Z724,Z724⟩,⟨Z1737,Z5998,Z1737,Z1737⟩,⟨(R u113 Z2506 113),(R Z7000 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3417⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R (R Z4827 u8 8) u72 72),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R Z1865 u108 108),Z6214,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2708 113),Z7311,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3732,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1114,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1114,Z1114⟩,⟨Z1934,Z6368,Z1934,Z1934⟩,⟨(R u120 Z2775 120),(R Z7363 u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3994 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,Z5216,Z1360,Z1360⟩,⟨Z2150,Z6570,Z2150,Z2150⟩,⟨Z2989,Z7606,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z499 76),(R Z4340 u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1532 93),Z5656,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2325 109),(R Z6817 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3263,(R Z7776 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4759 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1788,Z6052,Z1788,Z1788⟩,⟨(R u113 Z2549 113),(R Z7130 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1164,(R (R Z4871 u8 8) u72 72),Z1164,Z1164⟩,⟨Z1969,Z6416,Z1969,Z1969⟩,⟨(R u120 Z2820 120),Z7499,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z282,(R (R Z4012 u8 8) u72 72),Z282,Z282⟩,⟨(R Z1410 u92 92),Z5306,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2186 u108 108),Z6606,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3031 124),(R Z7692 u92 92),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u76 Z542 76),Z4467,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1580 93),Z5737,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2420 109),(R Z6855 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7832 u64 64) u108 108),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z936,(R (R Z4778 u8 8) u72 72),Z936,Z936⟩,⟨Z1822,(R Z6100 u64 64),Z1822,Z1822⟩,⟨(R u49 Z2586 49),(R Z7216 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3845,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1278,(R (R Z4897 u8 8) u72 72),Z1278,Z1278⟩,⟨Z1996,(R Z6498 u92 92),Z1996,Z1996⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7530 u64 64),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z320,(R (R Z4047 u8 8) u72 72),Z320,Z320⟩,⟨(R u93 Z1484 93),(R Z5473 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2230,Z6658,Z2230,Z2230⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7712 u92 92) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4560 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5962,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2482 u108 108),Z6946,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3352⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R (R Z4813 u8 8) u72 72),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1838,Z6156,Z1838,Z1838⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7264 u64 64),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1328,Z5108,Z1328,Z1328⟩,⟨(R (R Z2078 u72 72) u103 103),Z6534,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2964,Z7554,Z2964,Z2964⟩⟩,⟨⟨(R u65 Z440 65),Z4207,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,(R Z5543 u103 103),Z1500,Z1500⟩,⟨(R (R Z2266 u12 12) u60 60),Z6721,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7742,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4647 u103 103),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1752,Z6006,Z1752,Z1752⟩,⟨(R u113 Z2510 113),Z7029,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3428⟩,⟨⟨(R u29 Z1044 29),(R (R Z4831 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u108 108),Z6240,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2731,Z7318,Z2731,Z2731⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1142 u88 88),(R (R Z4857 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z6382,Z1943,Z1943⟩,⟨Z2779,(R Z7381 u108 108),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z3998 u8 8) u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1370,Z5226,Z1370,Z1370⟩,⟨(R Z2157 u46 46),Z6578,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2999,(R Z7613 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z503,Z4386,Z503,Z503⟩,⟨(R u93 Z1536 93),Z5700,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),(R Z6834 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z7789,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4763 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1800,Z6064,Z1800,Z1800⟩,⟨(R u113 Z2553 113),Z7163,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3555⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨(R Z1195 u88 88),(R (R (R Z4877 u8 8) u72 72) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1974,(R Z6424 u108 108),Z1974,Z1974⟩,⟨(R Z2839 u103 103),(R Z7514 u92 92),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z292,(R (R (R Z4019 u8 8) u72 72) u103 103),Z292,Z292⟩,⟨(R u20 Z1415 20),Z5432,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2192,(R Z6626 u64 64),Z2192,Z2192⟩,⟨(R u124 Z3035 124),(R Z7697 u92 92),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4511,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1591 93),Z5752,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,(R Z6862 u64 64),Z2435,Z2435⟩,Z3319⟩,⟨⟨Z980,(R (R Z4799 u8 8) u72 72),Z980,Z980⟩,⟨Z1826,Z6120,Z1826,Z1826⟩,⟨(R u49 Z2591 49),(R Z7238 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1292 93),Z5063,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2002 u47 47),(R (R Z6506 u92 92) u108 108),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7535,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z340,Z4144,Z340,Z340⟩,⟨(R u93 Z1488 93),(R Z5482 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2236 u108 108),(R Z6672 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4583,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5978,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2496 49),(R Z6952 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3373⟩,⟨⟨(R u20 Z999 20),(R (R Z4817 u8 8) u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1848,Z6182,Z1848,Z1848⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7277 u64 64) u108 108),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1342,Z5127,Z1342,Z1342⟩,⟨(R u45 Z2096 45),(R Z6542 u108 108),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2970 u60 60),(R Z7578 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z465,Z4227,Z465,Z465⟩,⟨(R u29 Z1504 29),Z5570,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2313 109),Z6774,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3207,(R Z7749 u108 108),Z3207,Z3207⟩⟩,⟨⟨Z776,Z4667,Z776,Z776⟩,⟨Z1756,Z6014,Z1756,Z1756⟩,⟨(R u113 Z2514 113),(R Z7084 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3454⟩,⟨⟨(R u93 Z1077 93),(R (R Z4837 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1885 45),(R Z6252 u92 92),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2752,Z7326,Z2752,Z2752⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1146,(R (R Z4861 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1951,Z6396,Z1951,Z1951⟩,⟨Z2802,(R Z7490 u92 92),Z2802,Z2802⟩⟩,⟨⟨Z244,(R (R Z4003 u8 8) u72 72),Z244,Z244⟩,⟨Z1382,Z5233,Z1382,Z1382⟩,⟨Z2170,Z6588,Z2170,Z2170⟩,⟨Z3017,Z7620,Z3017,Z3017⟩⟩,⟨⟨Z525,Z4395,Z525,Z525⟩,⟨(R u29 Z1556 29),Z5716,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2362 109),(R Z6841 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u120 Z3299 120),(R (R Z7802 u64 64) u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z926,(R (R Z4770 u8 8) u72 72),Z926,Z926⟩,⟨(R Z1813 u103 103),(R Z6076 u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),Z7182,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1199 u88 88),(R (R Z4883 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1980,Z6432,Z1980,Z1980⟩,⟨(R u120 Z2871 120),(R Z7519 u92 92),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4027 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1468 29),Z5441,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2199,(R Z6634 u108 108),Z2199,Z2199⟩,⟨Z3042,(R Z7702 u92 92),Z3042,Z3042⟩⟩,⟨⟨Z557,Z4545,Z557,Z557⟩,⟨(R u93 Z1595 93),(R Z5767 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z6869,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3325⟩,⟨⟨(R Z985 u84 84),(R (R Z4803 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1830,Z6132,Z1830,Z1830⟩,⟨(R u113 Z2605 113),(R Z7242 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1310,Z5091,Z1310,Z1310⟩,⟨Z2032,(R Z6514 u92 92),Z2032,Z2032⟩,⟨(R u113 Z2933 113),(R Z7539 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4168,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1492 93),Z5508,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2240 u108 108),Z6680,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7726 u64 64) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4596,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1733,Z5990,Z1733,Z1733⟩,⟨(R u49 Z2500 49),(R Z6984 u92 92),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3384⟩,⟨⟨(R u20 Z1003 20),(R (R Z4821 u8 8) u72 72),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1856,Z6198,Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z7285,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3979 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1352,(R Z5140 u103 103),Z1352,Z1352⟩,⟨(R u109 Z2116 109),Z6550,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,(R Z7583 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R Z483 u12 12),Z4251,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1508 29),Z5592,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2317 109),(R Z6799 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7754,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4731,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1762,(R Z6028 u64 64),Z1762,Z1762⟩,⟨(R u113 Z2521 113),Z7089,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3460⟩,⟨⟨Z1095,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1095,Z1095⟩,⟨(R u109 Z1906 109),(R Z6268 u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2763 120),(R (R Z7346 u92 92) u108 108),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3727,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1107 24),(R (R Z4848 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1927,(R Z6360 u92 92),Z1927,Z1927⟩,⟨(R u120 Z2772 120),(R Z7355 u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z3990 u8 8) u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1357 u92 92),Z5182,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2139,(R Z6566 u64 64),Z2139,Z2139⟩,⟨(R u124 Z2986 124),(R Z7596 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u76 Z496 76),Z4334,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1529 93),Z5652,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),(R Z6811 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3259,Z7770,Z3259,Z3259⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4756 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1783,Z6046,Z1783,Z1783⟩,⟨(R u49 Z2528 49),(R Z7118 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1154 24),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1963,Z6410,Z1963,Z1963⟩,⟨(R u120 Z2815 120),Z7495,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z267,(R (R Z4008 u8 8) u72 72),Z267,Z267⟩,⟨(R Z1407 u92 92),(R Z5269 u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2183 u108 108),(R Z6600 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3028 124),(R Z7689 u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z538,Z4447,Z538,Z538⟩,⟨(R u29 Z1567 29),(R Z5727 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),(R Z6849 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u120 Z3304 120),(R (R Z7822 u64 64) u108 108),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4775 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1819,Z6088,Z1819,Z1819⟩,⟨(R u49 Z2577 49),Z7207,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R (R Z4892 u8 8) u72 72),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z1989,(R Z6448 u64 64),Z1989,Z1989⟩,⟨(R u120 Z2880 120),(R Z7524 u108 108),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z315,(R (R Z4043 u8 8) u72 72),Z315,Z315⟩,⟨(R u29 Z1476 29),Z5462,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2211 u47 47),(R (R Z6652 u64 64) u108 108),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 Z3080 124),(R Z7707 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4556,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5868,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u80 Z2476 80),(R Z6882 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3337⟩,⟨⟨(R u20 Z992 20),(R (R Z4808 u8 8) u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1835,Z6150,Z1835,Z1835⟩,⟨(R u113 Z2616 113),(R Z7250 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1322,Z5103,Z1322,Z1322⟩,⟨(R u120 Z2068 120),(R Z6528 u92 92),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2952,(R Z7550 u108 108),Z2952,Z2952⟩⟩,⟨⟨(R u1 Z408 1),Z4196,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1497 93),Z5530,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2253,Z6694,Z2253,Z2253⟩,⟨(R (R Z3179 u46 46) u64 64),Z7735,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z741,(R Z4627 u103 103),Z741,Z741⟩,⟨Z1749,Z6000,Z1749,Z1749⟩,⟨(R u113 Z2507 113),(R Z7009 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3422⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R (R Z4828 u8 8) u72 72),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R Z1866 u108 108),Z6216,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2713 113),Z7312,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1120,(R (R Z4852 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1936,(R Z6376 u108 108),Z1936,Z1936⟩,⟨(R u120 Z2776 120),Z7364,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3995 u8 8) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1363,Z5223,Z1363,Z1363⟩,⟨Z2151,Z6572,Z2151,Z2151⟩,⟨Z2990,Z7607,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z500 76),Z4367,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1533 93),Z5658,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2326 109),(R Z6829 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3291 124),(R Z7777 u108 108),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1789,(R Z6058 u92 92),Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z7131,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3774,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1167,(R (R Z4874 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1971,Z6418,Z1971,Z1971⟩,⟨(R u120 Z2822 120),(R Z7500 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z283,(R (R Z4015 u8 8) u72 72),Z283,Z283⟩,⟨(R Z1411 u92 92),Z5312,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2187,Z6608,Z2187,Z2187⟩,⟨(R u124 Z3032 124),(R Z7693 u92 92),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u76 Z543 76),Z4487,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1581 93),Z5741,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),(R Z6856 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),Z7835,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4779 u8 8) u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1823,Z6108,Z1823,Z1823⟩,⟨(R u49 Z2587 49),Z7217,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3847,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1281 93),(R (R Z4903 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1998 u47 47),(R Z6500 u92 92),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7531,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4048 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1485 93),Z5474,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2232,Z6660,Z2232,Z2232⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z7713 u92 92) u108 108),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4561,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5966,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),(R Z6948 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3355⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R (R Z4814 u8 8) u72 72),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1844,Z6164,Z1844,Z1844⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7266,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1329,Z5109,Z1329,Z1329⟩,⟨Z2083,Z6536,Z2083,Z2083⟩,⟨Z2965,Z7555,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),Z4211,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1501 29),Z5545,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6722,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3202,Z7743,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z755 80),Z4650,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1753,Z6008,Z1753,Z1753⟩,⟨(R u113 Z2511 113),Z7039,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3430⟩,⟨⟨Z1065,(R (R Z4832 u8 8) u72 72),Z1065,Z1065⟩,⟨(R u45 Z1873 45),Z6242,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2734,(R Z7319 u64 64),Z2734,Z2734⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1143 u88 88),(R (R Z4858 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1946 u46 46),Z6384,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2780,(R (R Z7382 u64 64) u108 108),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3999 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1376,(R Z5227 u103 103),Z1376,Z1376⟩,⟨(R Z2158 u46 46),Z6580,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3011,(R Z7614 u108 108),Z3011,Z3011⟩⟩,⟨⟨Z504,Z4388,Z504,Z504⟩,⟨Z1553,Z5707,Z1553,Z1553⟩,⟨(R u109 Z2358 109),(R (R Z6838 u64 64) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3296 124),(R Z7790 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z883,(R (R Z4766 u8 8) u72 72),Z883,Z883⟩,⟨Z1801,Z6066,Z1801,Z1801⟩,⟨(R u113 Z2554 113),Z7165,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1196 u88 88),(R (R (R Z4878 u8 8) u72 72) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,Z6426,Z1975,Z1975⟩,⟨(R u120 Z2867 120),(R (R Z7515 u92 92) u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z293,(R (R (R Z4020 u8 8) u72 72) u103 103),Z293,Z293⟩,⟨(R u20 Z1418 20),Z5433,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2193,(R Z6628 u64 64),Z2193,Z2193⟩,⟨Z3037,(R (R Z7698 u92 92) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z547 76),(R Z4523 u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1592 93),(R Z5753 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R Z6863 u108 108),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,Z3320⟩,⟨⟨Z981,(R (R Z4800 u8 8) u72 72),Z981,Z981⟩,⟨Z1827,(R Z6126 u92 92),Z1827,Z1827⟩,⟨(R u113 Z2602 113),(R Z7239 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3856,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1293 93),(R Z5065 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2003 u47 47),(R (R Z6508 u92 92) u108 108),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2893,Z7536,Z2893,Z2893⟩⟩,⟨⟨Z343,Z4147,Z343,Z343⟩,⟨(R u93 Z1489 93),Z5492,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2237 u108 108),Z6674,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7720 u92 92),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z671,Z4584,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5980,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2497 49),Z6956,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3375⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1850,(R Z6190 u92 92),Z1850,Z1850⟩,⟨(R u120 Z2666 120),Z7278,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1343,Z5131,Z1343,Z1343⟩,⟨Z2107,(R Z6544 u108 108),Z2107,Z2107⟩,⟨(R u124 Z2973 124),(R Z7579 u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z476,Z4231,Z476,Z476⟩,⟨(R u29 Z1505 29),Z5575,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),Z6793,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3208,(R Z7750 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4671,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1759,Z6016,Z1759,Z1759⟩,⟨(R u113 Z2516 113),Z7085,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3455⟩,⟨⟨(R u93 Z1082 93),(R (R Z4838 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1886 45),Z6256,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2754,Z7327,Z2754,Z2754⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1147 u88 88),(R (R Z4862 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1956,(R Z6398 u64 64),Z1956,Z1956⟩,⟨Z2804,Z7491,Z2804,Z2804⟩⟩,⟨⟨Z247,(R (R Z4004 u8 8) u72 72),Z247,Z247⟩,⟨Z1383,Z5234,Z1383,Z1383⟩,⟨Z2171,Z6595,Z2171,Z2171⟩,⟨Z3018,(R Z7622 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z530,Z4415,Z530,Z530⟩,⟨(R u29 Z1557 29),Z5718,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2363 109),Z6842,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3300,(R Z7807 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z927,(R (R Z4771 u8 8) u72 72),Z927,Z927⟩,⟨(R Z1814 u103 103),Z6078,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),Z7202,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1200,(R (R Z4884 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1981,Z6434,Z1981,Z1981⟩,⟨(R u120 Z2872 120),(R Z7520 u92 92),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4028 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1471 29),Z5447,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2203,(R Z6636 u108 108),Z2203,Z2203⟩,⟨Z3043,(R Z7703 u92 92),Z3043,Z3043⟩⟩,⟨⟨Z564,Z4547,Z564,Z564⟩,⟨Z1604,Z5768,Z1604,Z1604⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6873 u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3327⟩,⟨⟨(R Z986 u84 84),(R (R Z4804 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1831,Z6136,Z1831,Z1831⟩,⟨(R u113 Z2612 113),(R Z7243 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3868,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1311,Z5093,Z1311,Z1311⟩,⟨Z2035,(R Z6516 u92 92),Z2035,Z2035⟩,⟨(R u113 Z2934 113),Z7540,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4172,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1493 93),Z5521,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2241,Z6682,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7729 u64 64) u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z696 u46 46),Z4599,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1734,Z5992,Z1734,Z1734⟩,⟨(R u49 Z2502 49),(R Z6987 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3385⟩,⟨⟨(R u20 Z1004 20),(R (R Z4824 u8 8) u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1857,(R Z6206 u108 108),Z1857,Z1857⟩,⟨(R u49 Z2687 49),Z7307,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3672⟩⟩,⟨⟨⟨Z139,(R (R Z3980 u8 8) u72 72),Z139,Z139⟩,⟨Z1353,Z5141,Z1353,Z1353⟩,⟨(R u109 Z2121 109),Z6552,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,(R Z7585 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z486 76),Z4314,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1509 29),Z5593,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2318 109),Z6801,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7758 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4751 u8 8) u72 72),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1763,Z6030,Z1763,Z1763⟩,⟨Z2522,Z7091,Z2522,Z2522⟩,Z3462⟩,⟨⟨(R u24 Z1098 24),(R (R Z4842 u8 8) u72 72),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u109 Z1917 109),Z6272,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2764 120),(R Z7347 u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1108 24),(R (R Z4849 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1928,Z6362,Z1928,Z1928⟩,⟨(R u120 Z2773 120),Z7356,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z3991 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1358,Z5192,Z1358,Z1358⟩,⟨Z2145,(R Z6567 u64 64),Z2145,Z2145⟩,⟨(R u124 Z2987 124),Z7599,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u76 Z497 76),Z4336,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1530 93),Z5654,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2323 109),Z6812,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3260,Z7771,Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4757 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,Z6048,Z1784,Z1784⟩,⟨(R u49 Z2530 49),(R (R Z7121 u92 92) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3769,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1155 24),(R (R Z4869 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1966,Z6412,Z1966,Z1966⟩,⟨(R u120 Z2817 120),Z7496,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4009 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1408 u92 92),Z5301,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2184 u108 108),(R Z6602 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3029 124),(R (R Z7690 u92 92) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u76 Z539 76),Z4452,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1568 29),(R Z5730 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),Z6850,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u120 Z3305 120),(R Z7825 u108 108),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z4776 u8 8) u72 72) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1820,Z6092,Z1820,Z1820⟩,⟨(R u49 Z2578 49),(R Z7208 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3842,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,(R (R Z4893 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1990,(R Z6494 u92 92),Z1990,Z1990⟩,⟨(R u120 Z2883 120),Z7525,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z317,(R (R Z4044 u8 8) u72 72),Z317,Z317⟩,⟨(R u29 Z1477 29),Z5464,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2212 u47 47),Z6654,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3083 124),(R Z7709 u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4557 u103 103),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5954,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2477 80),Z6887,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3339⟩,⟨⟨(R u20 Z993 20),(R (R Z4811 u8 8) u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1836,Z6152,Z1836,Z1836⟩,⟨(R u113 Z2617 113),Z7251,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1323,Z5105,Z1323,Z1323⟩,⟨(R u120 Z2070 120),(R (R Z6530 u64 64) u92 92),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2953,(R (R Z7551 u64 64) u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u1 Z414 1),Z4199,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1498 93),Z5531,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2263 u60 60),(R Z6700 u64 64),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3180 u64 64),(R Z7740 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4643 u103 103),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1750,(R Z6002 u108 108),Z1750,Z1750⟩,⟨(R u113 Z2508 113),(R Z7017 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3424⟩,⟨⟨(R u20 Z1009 20),(R (R Z4829 u8 8) u72 72),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1868 u108 108),Z6224,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2719 113),(R Z7313 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1138,(R (R Z4853 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1937,Z6378,Z1937,Z1937⟩,⟨Z2777,(R Z7376 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z3996 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1368,Z5224,Z1368,Z1368⟩,⟨Z2152,(R Z6574 u108 108),Z2152,Z2152⟩,⟨Z2991,(R Z7611 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z501 76),Z4375,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1534 93),(R Z5664 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2328 109),(R (R Z6832 u92 92) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u120 Z3292 120),(R (R Z7781 u64 64) u108 108),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4761 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1791,(R Z6060 u92 92),Z1791,Z1791⟩,⟨(R u113 Z2551 113),(R Z7152 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1186,(R (R Z4875 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1972,Z6420,Z1972,Z1972⟩,⟨Z2828,(R Z7512 u92 92),Z2828,Z2828⟩⟩,⟨⟨Z290,(R (R Z4016 u8 8) u72 72),Z290,Z290⟩,⟨Z1412,Z5422,Z1412,Z1412⟩,⟨(R Z2188 u108 108),Z6610,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3033 124),(R Z7695 u92 92),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u76 Z544 76),Z4491,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1583 93),Z5745,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2424 109),Z6857,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3317,Z7844,Z3317,Z3317⟩⟩,⟨⟨Z962,(R (R Z4782 u8 8) u72 72),Z962,Z962⟩,⟨Z1824,Z6114,Z1824,Z1824⟩,⟨(R u49 Z2588 49),(R Z7220 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3849,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1286 93),Z5058,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1999 u47 47),(R Z6502 u92 92),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7532 u108 108),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R Z323 u8 8),Z4124,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1486 93),Z5479,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2233,Z6664,Z2233,Z2233⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z7714 u92 92) u108 108),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4564,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5974,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2493 49),Z6949,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3359⟩,⟨⟨(R u20 Z997 20),(R (R Z4815 u8 8) u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1845,(R Z6168 u64 64),Z1845,Z1845⟩,⟨(R u120 Z2660 120),(R Z7271 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1330,Z5113,Z1330,Z1330⟩,⟨(R u45 Z2084 45),Z6538,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2967 u60 60),(R Z7556 u64 64),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z455,Z4216,Z455,Z455⟩,⟨(R u29 Z1502 29),(R Z5551 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6724 u108 108),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3205,(R Z7747 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u80 Z757 80),Z4652,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1754,Z6010,Z1754,Z1754⟩,⟨(R u113 Z2512 113),Z7054,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3451⟩,⟨⟨(R u93 Z1070 93),(R (R Z4833 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1879 45),Z6244,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2742,(R Z7321 u92 92),Z2742,Z2742⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1144 u88 88),(R (R Z4859 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1949 u46 46),Z6386,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2785,Z7383,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4000 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1380,Z5228,Z1380,Z1380⟩,⟨(R Z2159 u46 46),Z6582,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3012,(R (R Z7617 u64 64) u108 108),Z3012,Z3012⟩⟩,⟨⟨Z510,(R Z4390 u103 103),Z510,Z510⟩,⟨(R u29 Z1554 29),Z5710,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),Z6839,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3297 124),(R Z7797 u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4767 u8 8) u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1811,Z6070,Z1811,Z1811⟩,⟨(R u113 Z2555 113),Z7175,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1197 u88 88),(R (R (R Z4881 u8 8) u72 72) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1976,Z6428,Z1976,Z1976⟩,⟨(R u120 Z2868 120),(R Z7516 u92 92),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4023 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u20 Z1424 20),Z5434,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2197,(R Z6630 u108 108),Z2197,Z2197⟩,⟨Z3038,(R Z7699 u92 92),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z548 76),Z4527,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1593 93),Z5755,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R Z6864 u108 108),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,Z3323⟩,⟨⟨(R Z983 u84 84),(R (R Z4801 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1828,(R Z6128 u92 92),Z1828,Z1828⟩,⟨(R u113 Z2603 113),(R Z7240 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3619⟩⟩,⟨⟨⟨Z88,Z3857,Z88,Z88⟩,⟨Z1304,Z5072,Z1304,Z1304⟩,⟨Z2030,(R Z6510 u92 92),Z2030,Z2030⟩,⟨(R u113 Z2921 113),Z7537,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4152,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1490 93),Z5493,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2238 u108 108),Z6676,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7722 u64 64) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z4592 u103 103),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1712,(R Z5986 u92 92),Z1712,Z1712⟩,⟨(R u49 Z2498 49),Z6963,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3378⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R (R Z4819 u8 8) u72 72),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1851,(R Z6192 u92 92),Z1851,Z1851⟩,⟨(R u124 Z2668 124),Z7280,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1350,Z5136,Z1350,Z1350⟩,⟨(R u109 Z2110 109),Z6546,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2975 124),(R (R Z7581 u92 92) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z477,Z4247,Z477,Z477⟩,⟨(R u29 Z1506 29),Z5586,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2315 109),(R Z6795 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3209,(R Z7752 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4687,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1760,(R Z6026 u64 64),Z1760,Z1760⟩,⟨(R u113 Z2518 113),Z7086,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3456⟩,⟨⟨(R u93 Z1083 93),(R (R Z4839 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1894,Z6260,Z1894,Z1894⟩,⟨(R Z2757 u56 56),(R Z7343 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1148,(R (R Z4863 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1957,(R Z6400 u64 64),Z1957,Z1957⟩,⟨Z2805,Z7492,Z2805,Z2805⟩⟩,⟨⟨Z256,(R (R Z4005 u8 8) u72 72),Z256,Z256⟩,⟨Z1386,Z5256,Z1386,Z1386⟩,⟨Z2179,Z6596,Z2179,Z2179⟩,⟨(R Z3021 u60 60),Z7625,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z531,Z4419,Z531,Z531⟩,⟨(R u29 Z1564 29),Z5719,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2364 109),Z6843,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 (R u120 Z3301 120) 124),Z7810,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨Z928,(R (R Z4772 u8 8) u72 72),Z928,Z928⟩,⟨Z1815,Z6080,Z1815,Z1815⟩,⟨Z2574,(R Z7204 u92 92),Z2574,Z2574⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R (R Z4887 u8 8) u72 72),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z1983,Z6436,Z1983,Z1983⟩,⟨(R u120 Z2874 120),(R (R Z7521 u64 64) u92 92),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4031 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1472 29),Z5453,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2205,(R Z6643 u108 108),Z2205,Z2205⟩,⟨Z3044,(R (R Z7704 u64 64) u92 92),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4551,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1606,Z5788,Z1606,Z1606⟩,⟨Z2469,Z6876,Z2469,Z2469⟩,Z3331⟩,⟨⟨Z988,(R (R (R Z4805 u8 8) u72 72) u103 103),Z988,Z988⟩,⟨Z1832,Z6138,Z1832,Z1832⟩,⟨(R u113 Z2613 113),(R Z7245 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1316,Z5095,Z1316,Z1316⟩,⟨Z2041,(R Z6518 u92 92),Z2041,Z2041⟩,⟨(R u113 Z2939 113),(R Z7546 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4184,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1494 93),(R Z5524 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2243,Z6684,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7731 u64 64) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z708 80),Z4615,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1735,Z5994,Z1735,Z1735⟩,⟨(R u49 Z2504 49),(R (R Z6991 u64 64) u92 92),(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3390⟩,⟨⟨(R u20 Z1005 20),(R (R Z4825 u8 8) u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1860,Z6210,Z1860,Z1860⟩,⟨(R u49 Z2693 49),(R Z7309 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3675⟩⟩,⟨⟨⟨Z141,(R (R Z3982 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1354 u92 92),Z5146,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2122 109),Z6554,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2983 124),(R (R Z7587 u64 64) u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u76 Z488 76),Z4316,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1510 29),Z5598,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2319 109),(R Z6805 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3237 u47 47),Z7761,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4753 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1765,Z6032,Z1765,Z1765⟩,⟨(R u49 Z2523 49),Z7093,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3463⟩,⟨⟨(R u24 Z1099 24),(R (R Z4843 u8 8) u72 72),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1920 u103 103),Z6274,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,(R Z7350 u92 92),Z2769,Z2769⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3730,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1111 24),(R (R Z4850 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1931,Z6366,Z1931,Z1931⟩,⟨(R u120 Z2774 120),(R Z7361 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z194,(R (R Z3992 u8 8) u72 72),Z194,Z194⟩,⟨(R Z1359 u92 92),Z5208,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2146,(R Z6568 u64 64),Z2146,Z2146⟩,⟨(R u124 Z2988 124),(R Z7604 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4338 u103 103),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1531 93),(R Z5655 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),Z6813,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3261,(R Z7775 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4758 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1787,Z6050,Z1787,Z1787⟩,⟨(R u49 Z2532 49),(R (R Z7127 u64 64) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3771,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1158 24),(R (R Z4870 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1967,Z6414,Z1967,Z1967⟩,⟨(R u120 Z2818 120),Z7498,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z281,(R (R Z4011 u8 8) u72 72),Z281,Z281⟩,⟨(R Z1409 u92 92),Z5305,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2185 u108 108),(R Z6604 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3030 124),(R Z7691 u92 92),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u76 Z541 76),Z4463,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1569 29),Z5736,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),Z6851,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3306,(R (R Z7826 u64 64) u108 108),Z3306,Z3306⟩⟩,⟨⟨Z934,(R (R Z4777 u8 8) u72 72),Z934,Z934⟩,⟨Z1821,(R Z6099 u64 64),Z1821,Z1821⟩,⟨(R u49 Z2579 49),Z7209,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3843,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1255 29),(R (R Z4896 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1993,(R Z6496 u92 92),Z1993,Z1993⟩,⟨(R u120 Z2887 120),Z7527,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z318,(R (R Z4046 u8 8) u72 72),Z318,Z318⟩,⟨(R u29 Z1483 29),Z5466,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2229,Z6656,Z2229,Z2229⟩,⟨(R u124 Z3089 124),(R (R Z7711 u64 64) u92 92),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4559 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5958,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2481 80),Z6918,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3351⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R (R Z4812 u8 8) u72 72),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1837,Z6154,Z1837,Z1837⟩,⟨Z2628,Z7259,Z2628,Z2628⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1327,(R Z5107 u103 103),Z1327,Z1327⟩,⟨(R u120 Z2073 120),(R (R Z6532 u64 64) u92 92),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2963,Z7552,Z2963,Z2963⟩⟩,⟨⟨(R u1 Z420 1),Z4203,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1499 93),Z5537,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2264 u12 12),(R Z6707 u64 64),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7741 u108 108),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4644 u103 103),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1751,(R Z6004 u108 108),Z1751,Z1751⟩,⟨(R u113 Z2509 113),(R (R Z7021 u64 64) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3427⟩,⟨⟨Z1042,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1042,Z1042⟩,⟨(R Z1869 u108 108),(R Z6231 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2726 113),Z7314,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1140,(R (R Z4854 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1940,Z6380,Z1940,Z1940⟩,⟨Z2778,(R Z7377 u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z3997 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1369,Z5225,Z1369,Z1369⟩,⟨Z2156,(R Z6576 u108 108),Z2156,Z2156⟩,⟨Z2997,(R Z7612 u108 108),Z2997,Z2997⟩⟩,⟨⟨Z502,Z4382,Z502,Z502⟩,⟨(R u93 Z1535 93),Z5666,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),(R Z6833 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3293,(R Z7786 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4762 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1799,Z6062,Z1799,Z1799⟩,⟨(R u113 Z2552 113),(R Z7154 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3797,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1193,Z1193⟩,⟨Z1973,(R Z6422 u108 108),Z1973,Z1973⟩,⟨Z2831,(R Z7513 u92 92),Z2831,Z2831⟩⟩,⟨⟨Z291,(R (R (R Z4017 u8 8) u72 72) u103 103),Z291,Z291⟩,⟨Z1414,(R Z5423 u103 103),Z1414,Z1414⟩,⟨Z2189,Z6614,Z2189,Z2189⟩,⟨(R u124 Z3034 124),(R (R Z7696 u64 64) u92 92),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u76 Z545 76),Z4507,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1590 93),Z5746,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2433 u103 103),Z6858,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3318⟩,⟨⟨Z979,(R (R Z4783 u8 8) u72 72),Z979,Z979⟩,⟨Z1825,Z6118,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z7221,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3852,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1287 93),Z5059,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2001 u47 47),(R Z6504 u92 92),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7533,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R Z325 u8 8),Z4134,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1487 93),Z5480,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2235,Z6668,Z2235,Z2235⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z7716 u92 92) u108 108),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4568,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5976,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2495 49),Z6950,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3372⟩,⟨⟨(R u20 Z998 20),(R (R Z4816 u8 8) u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1847,Z6180,Z1847,Z1847⟩,⟨(R u124 Z2662 124),(R Z7272 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1341,Z5114,Z1341,Z1341⟩,⟨(R u45 Z2095 45),Z6540,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2968 u60 60),Z7559,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z459,Z4219,Z459,Z459⟩,⟨(R u29 Z1503 29),(R Z5560 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R Z6730 u64 64),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3206,(R Z7748 u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u80 Z758 80),Z4656,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1755,Z6012,Z1755,Z1755⟩,⟨(R u113 Z2513 113),Z7082,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3452⟩,⟨⟨(R u93 Z1076 93),(R (R Z4836 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1880 45),(R Z6250 u92 92),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2751,(R Z7325 u108 108),Z2751,Z2751⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z4860 u8 8) u72 72) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1950 u46 46),Z6392,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2787,Z7390,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4002 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1381,Z5229,Z1381,Z1381⟩,⟨(R Z2161 u46 46),Z6584,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3016,Z7618,Z3016,Z3016⟩⟩,⟨⟨Z512,(R Z4392 u103 103),Z512,Z512⟩,⟨(R u29 Z1555 29),Z5712,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),Z6840,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u120 Z3298 120),(R Z7798 u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z908,(R (R Z4769 u8 8) u72 72),Z908,Z908⟩,⟨(R Z1812 u103 103),(R Z6074 u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),(R Z7177 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3814,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1198 u88 88),(R (R (R Z4882 u8 8) u72 72) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1978,Z6430,Z1978,Z1978⟩,⟨(R u120 Z2869 120),(R Z7517 u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4024 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1436 u12 12) u60 60),Z5436,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨Z2198,(R Z6632 u108 108),Z2198,Z2198⟩,⟨Z3041,(R Z7700 u92 92),Z3041,Z3041⟩⟩,⟨⟨Z554,Z4531,Z554,Z554⟩,⟨(R u93 Z1594 93),(R Z5762 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z6868 u64 64) u108 108),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,Z3324⟩,⟨⟨(R Z984 u84 84),(R (R Z4802 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1829,Z6130,Z1829,Z1829⟩,⟨(R u113 Z2604 113),(R (R Z7241 u92 92) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1307,Z5089,Z1307,Z1307⟩,⟨Z2031,(R Z6512 u92 92),Z2031,Z2031⟩,⟨(R u113 Z2927 113),(R Z7538 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4164,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1491 93),Z5498,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2239 u108 108),Z6678,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7725 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4595,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1723,(R Z5988 u92 92),Z1723,Z1723⟩,⟨(R u49 Z2499 49),(R Z6982 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3382⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R (R Z4820 u8 8) u72 72),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1854,Z6196,Z1854,Z1854⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z7282 u64 64),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3978 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1351,Z5137,Z1351,Z1351⟩,⟨(R u109 Z2115 109),Z6548,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2976 124),(R Z7582 u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z478,Z4248,Z478,Z478⟩,⟨(R u29 Z1507 29),Z5591,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2316 109),Z6798,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7753 u64 64) u108 108),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4691,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1761,(R Z6027 u64 64),Z1761,Z1761⟩,⟨(R u113 Z2520 113),(R Z7088 u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3458⟩,⟨⟨(R u93 Z1088 93),(R (R Z4840 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1905 109),(R Z6266 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2762 120),(R Z7344 u92 92),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1149 24),(R (R Z4866 u8 8) u72 72),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1960,(R Z6406 u92 92),Z1960,Z1960⟩,⟨Z2807,Z7493,Z2807,Z2807⟩⟩,⟨⟨Z264,(R (R Z4006 u8 8) u72 72),Z264,Z264⟩,⟨Z1404,Z5263,Z1404,Z1404⟩,⟨Z2180,(R Z6598 u64 64),Z2180,Z2180⟩,⟨(R Z3023 u60 60),(R Z7629 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z533 u12 12),Z4432,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1565 29),Z5724,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2365 109),(R Z6847 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3302 124),(R Z7817 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4773 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1817 u103 103),Z6082,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,Z7205,Z2575,Z2575⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1203 24),(R (R Z4888 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1984,Z6440,Z1984,Z1984⟩,⟨(R u120 Z2877 120),Z7522,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z300,(R (R Z4032 u8 8) u72 72),Z300,Z300⟩,⟨(R u29 Z1473 29),Z5457,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2209,(R (R Z6650 u64 64) u108 108),Z2209,Z2209⟩,⟨Z3051,(R (R Z7705 u92 92) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u76 Z593 76),Z4553,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5842,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2470 80),(R Z6877 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3333⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R (R Z4806 u8 8) u72 72),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1833,Z6146,Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R (R Z7247 u64 64) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1317,Z5100,Z1317,Z1317⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6520 u92 92),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2942,(R Z7547 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R Z352 u103 103),Z4188,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1495 93),Z5525,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2244,(R Z6688 u64 64),Z2244,Z2244⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7733,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z722,Z4619,Z722,Z722⟩,⟨Z1736,Z5996,Z1736,Z1736⟩,⟨(R u49 Z2505 49),(R Z6994 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3413⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R (R Z4826 u8 8) u72 72),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1863,Z6212,Z1863,Z1863⟩,⟨(R u49 Z2694 49),Z7310,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z3983 u8 8) u72 72),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1355 u92 92),Z5147,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2133,Z6556,Z2133,Z2133⟩,⟨(R u124 Z2984 124),(R Z7590 u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u76 Z489 76),Z4318,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1527 93),Z5603,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2320 109),(R Z6807 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3242,(R Z7762 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4754 u8 8) u72 72),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1770,Z6034,Z1770,Z1770⟩,⟨(R u49 Z2525 49),(R Z7100 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3464⟩,⟨⟨Z1102,(R (R Z4844 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨Z2770,(R Z7351 u92 92),Z2770,Z2770⟩,Z3725⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29948 ok29948)
