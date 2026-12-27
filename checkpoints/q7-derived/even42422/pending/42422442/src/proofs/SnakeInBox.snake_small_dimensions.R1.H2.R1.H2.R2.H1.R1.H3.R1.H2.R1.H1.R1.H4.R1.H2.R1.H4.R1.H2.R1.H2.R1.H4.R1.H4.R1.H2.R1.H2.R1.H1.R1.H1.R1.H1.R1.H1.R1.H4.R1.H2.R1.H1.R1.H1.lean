import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s33016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 8781532959386884407304) (lf 57349)) (node (lf 85837127663780156267462668) (lf 13086867532) (lf 1062958370958917680) (lf 85837127663780156267462668)) (node (lf 141300197744825) (lf 954857684640055340) (lf 141300197744825) (lf 141300197744825)) (node (lf 843877) (lf 1071941933398343700) (lf 843877) (lf 843877))) (node (node (lf 9739988966106397196292) (lf 3277173) (lf 82472901722126) (lf 9739988966106397196292)) (node (lf 1400875) (lf 7379472327789397770256) (lf 8707836089169320017990) (lf 1400875)) (node (lf 114912455598217) (lf 123151745384494) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621353597059760200) (lf 1130522264732368932) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 79174434898054) (lf 774708756574732316) (lf 1153051257046138902) (lf 79174434898054)) (node (lf 64325255864341) (lf 864774696439644184) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 116561118134336) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664461493) (lf 138002669535300) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7822230220957683957892) (lf 11543273516) (lf 129756868477016) (lf 7822230220957683957892)) (node (lf 499755) (lf 10469605404) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 140747891343368) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 1099009161364930670) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3440973) (lf 140751448113160) (lf 1597587)) (node (lf 999903581552459918) (lf 138551552344142) (lf 140753863868464) (lf 999903581552459918)) (node (lf 1613893) (lf 8265006130714777223212) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1130522263792844822) (lf 1925283) (lf 1925283))) (node (node (lf 110511187435657) (lf 3473791) (lf 1153022669206519822) (lf 110511187435657)) (node (lf 59926403915789) (lf 100065222246416) (lf 1153056757825585222) (lf 59926403915789)) (node (lf 5302214667) (lf 864790089736650804) (lf 5302214667) (lf 5302214667)) (node (lf 68726792233005) (lf 972868789379727398) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 936828446616682632) (lf 954870333855924252) (lf 108862791794726) (lf 936828446616682632)) (node (lf 9002857885867424759956) (lf 1134990677303214104) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 14227767372) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577773750) (lf 972886381565771846) (lf 16577773750) (lf 16577773750))) (node (node (lf 100615985488019) (lf 376867) (lf 17181884534) (lf 100615985488019)) (node (lf 2056371) (lf 774706002426953758) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 114359612309516) (lf 6510321749) (lf 6510321749)) (node (lf 3473693) (lf 5534689829625983565832) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 78074720927756) (lf 13221568645)) (node (lf 12148121765) (lf 16912449603) (lf 7969885260326791331908) (lf 12148121765)) (node (lf 98531217785703672605851654) (lf 9298113870836938735660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 13154607172) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957921293) (lf 79169938022416) (lf 118757188632596) (lf 24740957921293)) (node (lf 61026184060967) (lf 6346382606463792283672) (lf 9076843038133824847960) (lf 61026184060967)) (node (lf 61029271330887) (lf 7379562420672666271798) (lf 61029271330887) (lf 61029271330887)) (node (lf 7449927759) (lf 107762541953072) (lf 7449927759) (lf 7449927759))) (node (node (lf 46730922074131) (lf 86866519416862) (lf 2097200) (lf 46730922074131)) (node (lf 101717107957927) (lf 7084324429206577840156) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 123159530176596) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445872513900345000124) (lf 138004280246376) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 48929945329673) (lf 12080144436) (lf 114360349753382) (lf 48929945329673)) (node (lf 12953559221) (lf 9297969747952281223198) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 738675560569667598) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 13959757832) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 9002749775282748817420) (lf 2617434119)) (node (lf 1035927981061849222) (lf 7084252365015470014480) (lf 8707908145663846449220) (lf 1035927981061849222)) (node (lf 48933166948361) (lf 1008906378532012078) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 15973179502) (lf 7449927719) (lf 7449927719))) (node (node (lf 774704907479523466) (lf 107212584632344) (lf 13959872534) (lf 774704907479523466)) (node (lf 11215908654132681342992) (lf 774702703892070424) (lf 1153056760509939822) (lf 11215908654132681342992)) (node (lf 7718215763) (lf 9298167919530025418806) (lf 7718215763) (lf 7718215763)) (node (lf 202317388120112) (lf 135250333057072) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 117108525670547) (lf 810742495423397932) (lf 13960265798) (lf 117108525670547)) (node (lf 35737953558553) (lf 98966515908636) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622493337) (lf 85221278351368) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195139) (lf 1098997066737025112) (lf 3195139) (lf 3195139))) (node (node (lf 7969822186296669536392) (lf 107215269249088) (lf 9076897053841562697766) (lf 7969822186296669536392)) (node (lf 4228309023) (lf 10603823134) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348696) (lf 9932333076) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359031) (lf 882780298319101960) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 8560181037701221892104) (lf 1138821)) (node (lf 990895282651873420) (lf 123151745384515) (lf 130855843250224) (lf 990895282651873420)) (node (lf 140750441922748) (lf 810742496027377708) (lf 140750441922748) (lf 140750441922748)) (node (lf 106994141370981130044981282) (lf 16845553686) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740205143287027277830) (lf 3219847) (lf 108861181181966) (lf 9740205143287027277830)) (node (lf 11611234443) (lf 94567664025616) (lf 1153040265150922822) (lf 11611234443)) (node (lf 128107668971721) (lf 123151745400878) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925227) (lf 1130534359360454692) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 107212853067804) (lf 91270471270436) (lf 1187857)) (node (lf 101716973740197) (lf 8265006119719660945432) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530389) (lf 9298167925027583557696) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513980596) (lf 1062957274601717828) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47830836387863) (lf 98966985670702) (lf 129757942218856) (lf 47830836387863)) (node (lf 11584834534455200006170) (lf 10469621788) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810587) (lf 1130484879725854732) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 140753461166107) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 9076770936559321677832) (lf 1409359877)) (node (lf 352291) (lf 14228414548) (lf 1153029269094957112) (lf 352291)) (node (lf 97926681115941660810297348) (lf 94563235102764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1098963531296833558) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 107212852977692) (lf 1107999867072856078) (lf 1138699)) (node (lf 95119232770189) (lf 900799096083251216) (lf 1062977069367787624) (lf 95119232770189)) (node (lf 42336231399437) (lf 109963242962996) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930598572) (lf 1062940781927301158) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1204243) (lf 10940022812) (lf 130853024677926) (lf 1204243)) (node (lf 1499191) (lf 123155503644696) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 15033172044) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056427) (lf 1062958374113345606) (lf 2056427) (lf 2056427))) (node (node (lf 819742003801809042) (lf 138549404860462) (lf 140748494602276) (lf 819742003801809042)) (node (lf 9224227824150015983770) (lf 864777994169073694) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 1062934733606715404) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 7305577260705321746440) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 7969669056758351577100) (lf 11074183301)) (node (lf 99517413499013) (lf 684626311284719632) (lf 1153030369411907652) (lf 99517413499013)) (node (lf 109964519030918) (lf 9298167914032467279916) (lf 109964519030918) (lf 109964519030918)) (node (lf 15906676933) (lf 16845946950) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 107212048089104) (lf 17181081620) (lf 42334217805837)) (node (lf 61026049777679) (lf 702645109854011416) (lf 9003083083436616695896) (lf 61026049777679)) (node (lf 12322848423038629232654) (lf 109963377180726) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040935654) (lf 13959913520) (lf 16040935654) (lf 16040935654))) (node (node (lf 29139004497941) (lf 86867190505502) (lf 129754720993336) (lf 29139004497941)) (node (lf 135802102669479) (lf 94568469331996) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 138553498501216) (lf 1777753) (lf 1777753)) (node (lf 210014640521278) (lf 138004682899566) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 84122774184073) (lf 100060658950198) (lf 1153022670817132582) (lf 84122774184073)) (node (lf 12685058221) (lf 9297978755151535980574) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 828747553117241358) (lf 6510338079) (lf 6510338079)) (node (lf 3162411) (lf 130851011411976) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3260771) (lf 891789696731316236) (lf 10134560903)) (node (lf 12416508041) (lf 9297861653864642740240) (lf 9003074065242245660740) (lf 12416508041)) (node (lf 114912455614661) (lf 105558217064494) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 16510050422) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603766799) (lf 89620398833688) (lf 135249997512726) (lf 25840603766799)) (node (lf 12282405043) (lf 864774695634190360) (lf 12282405043) (lf 12282405043)) (node (lf 1089987672217763986) (lf 954868679756578880) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 16443662547) (lf 1130512370469748792) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525703317) (lf 900827139401121836) (lf 130855172161606) (lf 117108525703317)) (node (lf 106115288719541) (lf 8264961085922410414108) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627771322520) (lf 891797947497889800) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3293443) (lf 140754334449752) (lf 3293443) (lf 3293443))) (node (node (lf 237595) (lf 13087801408) (lf 1107986671322202160) (lf 237595)) (node (lf 516127) (lf 10603839518) (lf 516127) (lf 516127)) (node (lf 123710025179345) (lf 747682760227078164) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277113) (lf 1044909887320358920) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 9076689871766028861448) (lf 1138823)) (node (lf 10551960982613777399830) (lf 138549404860492) (lf 1062968266563715120) (lf 10551960982613777399830)) (node (lf 565315) (lf 9297969755648862617644) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1130504671606538262) (lf 1876163) (lf 1876163))) (node (node (lf 110510650499207) (lf 3441021) (lf 130851414065166) (lf 110510650499207)) (node (lf 26941055131685) (lf 900799095143514128) (lf 1153049061244076102) (lf 26941055131685)) (node (lf 8560262142083443769540) (lf 123151745466414) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 91269867372582) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175837705) (lf 900805692213452828) (lf 13959987236) (lf 26939175837705)) (node (lf 103916265447573) (lf 954846689524023320) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007239381) (lf 116561655005256) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023543) (lf 1098986071620747332) (lf 2023543) (lf 2023543))) (node (node (lf 47832446984211) (lf 109964249595950) (lf 134156257230956) (lf 47832446984211)) (node (lf 1548443) (lf 9298113862040845713436) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 16845471756) (lf 1826971) (lf 1826971)) (node (lf 3457297) (lf 1130538762775740532) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 9076842994153359736840) (lf 2483134469)) (node (lf 1400995) (lf 1135023667417153620) (lf 1044949475108126776) (lf 1400995)) (node (lf 954873085387358340) (lf 11543347244) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047258149) (lf 16845668388) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 878285499884830736) (lf 1153056754067488782) (lf 9597722763)) (node (lf 846771849111306380) (lf 1134986279256686608) (lf 1099008065410072684) (lf 846771849111306380)) (node (lf 12249052438445024641036) (lf 12080218164) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 138554371768492) (lf 1098969578946330662) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 10134659219) (lf 774706001822973982) (lf 13153894448) (lf 10134659219)) (node (lf 65424767508519) (lf 7084261378811794538524) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 14227767374) (lf 65426915254343) (lf 65426915254343)) (node (lf 1711436585126035516) (lf 1098987171132375110) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1253401) (lf 900818886352986164) (lf 8707755005684329529380) (lf 1253401)) (node (lf 4362575901) (lf 86867190333470) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 1130537656284774412) (lf 6241755165) (lf 6241755165)) (node (lf 3522847) (lf 9076464691784659927048) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3490139) (lf 13959790604) (lf 1105927)) (node (lf 10846928735012479320070) (lf 684626313297985552) (lf 1071971073677705284) (lf 10846928735012479320070)) (node (lf 1646665) (lf 954862082686615598) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 14496235547) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049483) (lf 1134986279256612880) (lf 972891878654148628) (lf 95118293049483)) (node (lf 3288719405) (lf 711652307095502872) (lf 1153055659521900632) (lf 3288719405)) (node (lf 100949364644899552838074382) (lf 1135007169977614390) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040935654) (lf 127553751547952) (lf 16040935654) (lf 16040935654))) (node (node (lf 29139004465157) (lf 10603749406) (lf 13960249412) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 85767007617052) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 698136016694919176) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249042656) (lf 138005219770486) (lf 17249042656) (lf 17249042656))) (node (node (lf 119307280507017) (lf 1008906378532118582) (lf 8781541983078813581350) (lf 119307280507017)) (node (lf 16980091053) (lf 8265006123018195828766) (lf 16980091053) (lf 16980091053)) (node (lf 778319) (lf 114359612325902) (lf 778319) (lf 778319)) (node (lf 3506477) (lf 6125057697579801018376) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 8707691942095406694412) (lf 11208351879)) (node (lf 15637880997) (lf 7084261372214724771856) (lf 972891882009591878) (lf 15637880997)) (node (lf 119311039013063) (lf 1008911876090232878) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577847527) (lf 747687708499165220) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863536651) (lf 107212584960024) (lf 114359276011542) (lf 43433863536651)) (node (lf 8929043885775664726162) (lf 1008889885857529880) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 1135012667535753280) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 1130533261190987832) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626117) (lf 94563235029036) (lf 14497218648) (lf 99516339626117)) (node (lf 106115288719513) (lf 864776895597117468) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008925627771322520) (lf 1130531058946473992) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3449251) (lf 1130534363923857512) (lf 3449251) (lf 3449251))) (node (node (lf 1286299) (lf 109956263641155) (lf 972885277557686320) (lf 1286299)) (node (lf 105565935550622) (lf 10603905054) (lf 105565935550622) (lf 105565935550622)) (node (lf 141302345474265) (lf 882790749048438804) (lf 141302345474265) (lf 141302345474265)) (node (lf 3506491) (lf 1107960283043069960) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204363) (lf 3375433) (lf 1062963870396416008) (lf 1204363)) (node (lf 122606218043535) (lf 13086933070) (lf 1071986461069115440) (lf 122606218043535)) (node (lf 1614019) (lf 864785691555921964) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1130512368188047382) (lf 1892547) (lf 1892547))) (node (node (lf 9731907717) (lf 3359103) (lf 1153012773601722382) (lf 9731907717)) (node (lf 33538393350181) (lf 7084360451406527102992) (lf 9003083073541012045894) (lf 33538393350181)) (node (lf 8560262142083443769480) (lf 1135030259721961518) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8389501005) (lf 891803996086911014) (lf 8389501005) (lf 8389501005))) (node (node (lf 114908697059465) (lf 89620667285532) (lf 135250937036836) (lf 114908697059465)) (node (lf 103915996881045) (lf 1134990677303197720) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771093) (lf 5772001356) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577872102) (lf 140750642962500) (lf 16577872102) (lf 16577872102))) (node (node (lf 100615582834835) (lf 10939383854) (lf 135255903092846) (lf 100615582834835)) (node (lf 1564827) (lf 138548935098396) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 828747552983023628) (lf 2056395) (lf 2056395)) (node (lf 3424537) (lf 140754334695542) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 1153051256106614792) (lf 4630814725)) (node (lf 10773348927599370608674) (lf 15033172035) (lf 1153051259327840312) (lf 10773348927599370608674)) (node (lf 1630279) (lf 11543363628) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 2056240) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 878296495001272336) (lf 9932505108) (lf 13624270987)) (node (lf 1062952877763625100) (lf 123154966773776) (lf 1108019662711341172) (lf 1062952877763625100)) (node (lf 12249124504285601103884) (lf 116560312827956) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 909359) (lf 140748629696550) (lf 909359) (lf 909359))) (node (node (lf 14161207443) (lf 810734798842003486) (lf 15570108464) (lf 14161207443)) (node (lf 65425170161703) (lf 86871887822876) (lf 65425170161703) (lf 65425170161703)) (node (lf 47834326425623) (lf 15033172046) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304224653501) (lf 140754334302278) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 31337759301641) (lf 954870335466537012) (lf 8781623046772594769956) (lf 31337759301641)) (node (lf 8389107765) (lf 810734799445983262) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 1130484879860072462) (lf 15101304989) (lf 15101304989)) (node (lf 3260709) (lf 9127198728) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3408225) (lf 17181016076) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 5829873768000938803216) (lf 8560262135479863541828) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 900819985864507438) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 16846225512) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049477) (lf 774708756306296856) (lf 1153052356423565332) (lf 95118293049477)) (node (lf 35737416605713) (lf 8264852997332330070040) (lf 1153055660595642472) (lf 35737416605713)) (node (lf 15034097808) (lf 116560447045686) (lf 15034097808) (lf 15034097808)) (node (lf 7315726385) (lf 130852286480432) (lf 7315726385) (lf 7315726385))) (node (node (lf 86321931657363) (lf 94568939110444) (lf 130855037943876) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 10469359644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 16845438984) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248813248) (lf 1130533263338471512) (lf 17248813248) (lf 17248813248))) (node (node (lf 119309428007049) (lf 1135007169977540662) (lf 1107999868683468838) (lf 119309428007049)) (node (lf 4362592303) (lf 109961766567966) (lf 4362592303) (lf 4362592303)) (node (lf 15034212510) (lf 1071941932995690510) (lf 15034212510) (lf 15034212510)) (node (lf 3506479) (lf 747672308155727880) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 1062963870664851468) (lf 13356032135)) (node (lf 127555698213028) (lf 774698303832293392) (lf 1098992671576195142) (lf 127555698213028)) (node (lf 119310502125705) (lf 109956934729774) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 882795697320525860) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365067) (lf 13087473688) (lf 936857584211116054) (lf 87420906365067)) (node (lf 64325255864371) (lf 98966247473176) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 12885540928) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724936101521842143284) (lf 140754334187576) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 6641530511650192507012) (lf 954870334929666092) (lf 16376266868) (lf 6641530511650192507012)) (node (lf 12416622745) (lf 85767142080540) (lf 12416622745) (lf 12416622745)) (node (lf 761883) (lf 1130534357481406472) (lf 761883) (lf 761883)) (node (lf 3178761) (lf 140754334580840) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 13422362691) (lf 140750642249776) (lf 1286173)) (node (lf 1441187619047702584) (lf 138549069316126) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942040) (lf 138002669142036) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408193) (lf 936856483759947784) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 1153029265873731592) (lf 90119)) (node (lf 846763051944411276) (lf 116553870311491) (lf 140750776483888) (lf 846763051944411276)) (node (lf 141300197728441) (lf 94563771727916) (lf 141300197728441) (lf 141300197728441)) (node (lf 942181) (lf 1098963531162615828) (lf 942181) (lf 942181))) (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 91268994875406) (lf 79791760533807327459983364)) (node (lf 3154485291) (lf 774698305845559312) (lf 8781623065464292442182) (lf 3154485291)) (node (lf 128107668906181) (lf 622638) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 1044925283906158628) (lf 15638257865) (lf 15638257865))) (node (node (lf 86871083442314) (lf 774704902311346204) (lf 1153052356557783062) (lf 86871083442314)) (node (lf 64324987297813) (lf 864774696573861912) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 1008911876090413120) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664330421) (lf 972885282054144068) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822230220957885309060) (lf 13087637548) (lf 130856380121176) (lf 7822230220957885309060)) (node (lf 516139) (lf 1134992876326453276) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 140754333794312) (lf 1810643) (lf 1810643)) (node (lf 3457291) (lf 1130537662861443182) (lf 3457291) (lf 3457291)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 8560262102494514708488) (lf 7158066364012550996100)) (node (lf 1335331) (lf 1008922875703066708) (lf 140753998102576) (lf 1335331)) (node (lf 46734412161093) (lf 105564659515436) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 1044920335768289302) (lf 1990851) (lf 1990851))) (node (node (lf 13490069641) (lf 3506559) (lf 936857583674245134) (lf 13490069641)) (node (lf 90673421238059478307651620) (lf 9297978747454954586128) (lf 1044953874765250648) (lf 90673421238059478307651620)) (node (lf 99740291179273090748661770) (lf 7822284277342989189172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104127639725) (lf 1130522264866586662) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114358941237388) (lf 85767678877724) (lf 13960003622) (lf 114358941237388)) (node (lf 9002839869819446395028) (lf 116558433779736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 1135023662652096588) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805928259766) (lf 1130522267014070342) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 100615985488007) (lf 1335342) (lf 1153012775078117412) (lf 100615985488007)) (node (lf 1400987) (lf 774706003098042398) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 972862741059141644) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 81372987424776) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3539287) (lf 9002650696090946486284) (lf 10000375941)) (node (lf 11611185285) (lf 16913031292) (lf 8560181070686570725444) (lf 11611185285)) (node (lf 98531217821732469624815622) (lf 11543429164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 16845930564) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143965709) (lf 107212048007184) (lf 129752305074196) (lf 42333143965709)) (node (lf 61026184060943) (lf 702645107840745496) (lf 8781713147352444665944) (lf 61026184060943)) (node (lf 52232104501263) (lf 864791189248278582) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927727) (lf 138001863180336) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004465171) (lf 86866653634590) (lf 108863999754296) (lf 29139004465171)) (node (lf 105015777091735) (lf 774704902915325980) (lf 105015777091735) (lf 105015777091735)) (node (lf 103366625961301253300994070) (lf 138552693194836) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445872513899808129212) (lf 138004548681836) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 48932092846101) (lf 13087703092) (lf 1107976775717486630) (lf 48932092846101)) (node (lf 12953559213) (lf 819741998700740638) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 747682759824424974) (lf 6510338135) (lf 6510338135)) (node (lf 3227943) (lf 118756383326216) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764917767) (lf 3539297) (lf 1153011673955860492) (lf 4764917767)) (node (lf 12416508069) (lf 702640711941718032) (lf 8781695121958818873412) (lf 12416508069)) (node (lf 57729259970569) (lf 12214255662) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 16846274670) (lf 7986798663) (lf 7986798663))) (node (node (lf 774704907278172292) (lf 810731500307120152) (lf 118757322850326) (lf 774704907278172292)) (node (lf 1466419) (lf 774702704026288152) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 138550679928886) (lf 5704933395) (lf 5704933395)) (node (lf 7986913395) (lf 138005219033136) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283283) (lf 878300894926897196) (lf 118760544075846) (lf 117110136283283)) (node (lf 35737953542169) (lf 819740899189112860) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311307448473) (lf 137997836484616) (lf 119311307448473) (lf 119311307448473)) (node (lf 3219847) (lf 1130537661385048152) (lf 3219847) (lf 3219847))) (node (node (lf 972878684850667656) (lf 1008911876090257472) (lf 1153056755678101542) (lf 972878684850667656)) (node (lf 516151) (lf 1134993975838081054) (lf 516151) (lf 516151)) (node (lf 193520556818524) (lf 10403086356) (lf 193520556818524) (lf 193520556818524)) (node (lf 3408183) (lf 891787497708060680) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 8707754990291166740488) (lf 1204357)) (node (lf 8117414155484147122316) (lf 123158389325900) (lf 134154378182704) (lf 8117414155484147122316)) (node (lf 140750441922744) (lf 810742496161595436) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892581) (lf 738675561106538518) (lf 1892581) (lf 1892581))) (node (node (lf 9740205143287027277828) (lf 3375485) (lf 13959806990) (lf 9740205143287027277828)) (node (lf 15772000427) (lf 9297933711458680799248) (lf 8707908146763358076998) (lf 15772000427)) (node (lf 119311039013001) (lf 639022) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 1098968479434702884) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 878300893853155356) (lf 11006246948) (lf 9346855575561)) (node (lf 101716973740181) (lf 105563317338136) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470319301) (lf 138551351017536) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513849524) (lf 1130533261996294212) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 47832447000599) (lf 107214463729710) (lf 130857453863016) (lf 47832447000599)) (node (lf 1564861) (lf 1134992876326469660) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 698140415009931276) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 140753461534830) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3408207) (lf 1153040260990173192) (lf 2483101701)) (node (lf 417827) (lf 14227767363) (lf 936857586492817464) (lf 417827)) (node (lf 97926681115943859833552900) (lf 954857684640301100) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 1130538756467507222) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 116561319460899) (lf 8707836058382994440206) (lf 1006739467)) (node (lf 130303739125925) (lf 109960827043856) (lf 1071984268622545000) (lf 130303739125925)) (node (lf 51132458639373) (lf 98961281613876) (lf 51132458639373) (lf 51132458639373)) (node (lf 130307833233580) (lf 1130533259983028262) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1543675923) (lf 10469531676) (lf 135251071254566) (lf 1543675923)) (node (lf 31339772796967) (lf 9298167903037351002136) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834291348) (lf 1135030259721961548) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2072701) (lf 1130533262130511942) (lf 2072701) (lf 2072701))) (node (node (lf 819738705199775878) (lf 138546787147822) (lf 8707691955289546227748) (lf 819738705199775878)) (node (lf 1548349) (lf 900806791724908574) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 1071941932861472780) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 936830095480487944) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 90169349013516) (lf 13221666949)) (node (lf 125905692565637) (lf 6641512492847125954576) (lf 972891881875374148) (lf 125905692565637)) (node (lf 1035937878814244998) (lf 138550008840236) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676901) (lf 1703963) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017446539126980612) (lf 10939924496) (lf 1153011674492731412) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 702645109988229144) (lf 9076870059731589120088) (lf 91277957943850287122169870)) (node (lf 12322920480632667160590) (lf 100061330112566) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040935654) (lf 16846028848) (lf 16040935654) (lf 16040935654))) (node (node (lf 46731190542357) (lf 107212987613214) (lf 135252279214136) (lf 46731190542357)) (node (lf 135802102669463) (lf 9297933718055750565916) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 137998641618964) (lf 53332287348821) (lf 53332287348821)) (node (lf 210014103650366) (lf 134154378502260) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 101715094462613) (lf 100060793167926) (lf 936856485773213734) (lf 101715094462613)) (node (lf 12685058205) (lf 864777994974527518) (lf 12685058205) (lf 12685058205)) (node (lf 6376054863) (lf 882790748645785614) (lf 6376054863) (lf 6376054863)) (node (lf 3375405) (lf 134149546344456) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 114358604922892) (lf 11208302727)) (node (lf 15637880999) (lf 6346391609265000529936) (lf 1153051260133146692) (lf 15637880999)) (node (lf 119310502125765) (lf 105558351282222) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 16846340214) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789811215) (lf 83567984533528) (lf 17181098006) (lf 43432789811215)) (node (lf 12148170899) (lf 83567984361496) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 105558888251456) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 114361558589496) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 94568939356204) (lf 134153707094086) (lf 99516071190661)) (node (lf 12416639157) (lf 100066027552796) (lf 12416639157) (lf 12416639157)) (node (lf 123159866671256) (lf 1130512367248523272) (lf 123159866671256) (lf 123159866671256)) (node (lf 3326211) (lf 1062977065811017832) (lf 3326211) (lf 3326211))) (node (node (lf 253979) (lf 1135012670153392192) (lf 140749836845104) (lf 253979)) (node (lf 12953575607) (lf 1134993975838097438) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490649) (lf 1130494775867523092) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359035) (lf 1062924286098276360) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 1153030365385375752) (lf 1204359)) (node (lf 10551960982613777399822) (lf 138546787221571) (lf 1108004263508508720) (lf 10551960982613777399822)) (node (lf 581699) (lf 819749695953223724) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 882790749182656534) (lf 1876131) (lf 1876131))) (node (node (lf 10268778631) (lf 3473789) (lf 135249460641806) (lf 10268778631)) (node (lf 26941055131661) (lf 79170072068112) (lf 8781713137456840015942) (lf 26941055131661)) (node (lf 7969930299079227113608) (lf 704558) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 137999849750566) (lf 1941613) (lf 1941613))) (node (node (lf 1225005488064806924) (lf 89620667269148) (lf 129753378816036) (lf 1225005488064806924)) (node (lf 101716973625493) (lf 83568655695896) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 13422477384) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986896983) (lf 1130537660042870852) (lf 7986896983) (lf 7986896983))) (node (node (lf 47830836371463) (lf 10939367470) (lf 135255768875116) (lf 47830836371463)) (node (lf 2056381) (lf 1008892084881113116) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 738675560435449868) (lf 1728715) (lf 1728715)) (node (lf 3522835) (lf 140753863868443) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 1153049057083326472) (lf 4630618117)) (node (lf 1466531) (lf 1335382) (lf 1062963873617641528) (lf 1466531)) (node (lf 1026930679425286276) (lf 1135001672419475500) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852630117) (lf 11141341222) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476770955) (lf 878287698908119056) (lf 82473304375316) (lf 11476770955)) (node (lf 1062952877763674276) (lf 9664315408) (lf 140753327751276) (lf 1062952877763674276)) (node (lf 12249124496039062568972) (lf 1135006070465986612) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1957999) (lf 1130537658029604902) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 878296495940796446) (lf 13288128560) (lf 12013707411)) (node (lf 65424767508503) (lf 711654508132024348) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 123151745466446) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088509751603462204) (lf 1130537660177088582) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 13745439023113) (lf 98966985867316) (lf 8781541981979301953572) (lf 13745439023113)) (node (lf 8389140541) (lf 1008893184392413214) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 1107970729880502284) (lf 8389369885) (lf 8389369885)) (node (lf 3178789) (lf 82472499068936) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3539291) (lf 129751768203276) (lf 1006706695)) (node (lf 10847144912193109418018) (lf 7822104113566684741648) (lf 1098992671441977412) (lf 10847144912193109418018)) (node (lf 48933166964805) (lf 98961818288174) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 14496784472) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720901) (lf 1135014318145765392) (lf 1044949472692207636) (lf 86321394720901)) (node (lf 35737416622097) (lf 6641539518842936737816) (lf 1153056759033544792) (lf 35737416622097)) (node (lf 123709085524113) (lf 100061330128950) (lf 123709085524113) (lf 123709085524113)) (node (lf 7449976937) (lf 138004279394352) (lf 7449976937) (lf 7449976937))) (node (node (lf 46731190509573) (lf 13087522846) (lf 118760409858116) (lf 46731190509573)) (node (lf 9076653869361651925142) (lf 85767141834780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348761) (lf 698139315229851656) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249042624) (lf 17181573275) (lf 17249042624) (lf 17249042624))) (node (node (lf 119309428007063) (lf 12215148598) (lf 972891879862108198) (lf 119309428007063)) (node (lf 16980091037) (lf 105563719991326) (lf 16980091037) (lf 16980091037)) (node (lf 6375989279) (lf 972862741193359374) (lf 6375989279) (lf 6375989279)) (node (lf 3359023) (lf 7305649318299359805448) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3260777) (lf 8707754992490189996044) (lf 13355835527)) (node (lf 15637717129) (lf 7379409277394614468624) (lf 1044949476047650886) (lf 15637717129)) (node (lf 128107132035271) (lf 12885426222) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 90170355744804) (lf 16040911047) (lf 16040911047))) (node (node (lf 43433863667727) (lf 1008913529116033048) (lf 972859988790083606) (lf 43433863667727)) (node (lf 1482805) (lf 10200924184) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 954868679756595264) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329169461) (lf 1071957876786708536) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108525670533) (lf 107213927071788) (lf 15570960488) (lf 117108525670533)) (node (lf 12416639129) (lf 7822284264148849655836) (lf 12416639129) (lf 12416639129)) (node (lf 778333) (lf 1062934733338279944) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 1099005862830047336) (lf 3482023) (lf 3482023))) (node (node (lf 1302683) (lf 109964249628744) (lf 1044942872669356080) (lf 1302683)) (node (lf 1581121) (lf 1134993975838162974) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 1130511268542185492) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522875) (lf 140746615554056) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335435) (lf 3244363) (lf 1071971069651173384) (lf 1335435)) (node (lf 855771350710796430) (lf 639043) (lf 140753326932016) (lf 855771350710796430)) (node (lf 1630403) (lf 864785691690139692) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 114359612391446) (lf 1892515) (lf 1892515))) (node (node (lf 110510650499205) (lf 3383707) (lf 1071934784022118414) (lf 110510650499205)) (node (lf 26941055082509) (lf 810727102864588816) (lf 9076870049835984470086) (lf 26941055082509)) (node (lf 8560262142083443753096) (lf 16912449582) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389500973) (lf 1130512369261789222) (lf 8389500973) (lf 8389500973))) (node (node (lf 114908697043081) (lf 85767142006812) (lf 17181212708) (lf 114908697043081)) (node (lf 134702322458773) (lf 954846689524039704) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 639052) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805928259766) (lf 140754334285892) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 87421443301511) (lf 13086867502) (lf 17181818990) (lf 87421443301511)) (node (lf 2056383) (lf 774706000413687838) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 882790748511567884) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 76974940848136) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9003083039456151584776) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 15033983072) (lf 1153052358839484472) (lf 10773348923200854310916)) (node (lf 47834058006599) (lf 1135001672419491884) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 12349300792) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 89619861717008) (lf 101165002326036) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 9298167898639304491024) (lf 140753864622196) (lf 26941189349415)) (node (lf 61028197556295) (lf 12080300084) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 140754334040102) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 819741998096760862) (lf 15838576688) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 774704900902060060) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 1135030259721961550) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104127525053) (lf 118761215713368) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 48929945346057) (lf 1008905279020367907) (lf 1153051257985663012) (lf 48929945346057)) (node (lf 4094009373) (lf 810734799580200990) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 698140415144149006) (lf 16980353237) (lf 16980353237)) (node (lf 3309861) (lf 101164197019656) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3440993) (lf 6789140486433576091660) (lf 1543626759)) (node (lf 12282290311) (lf 6346382602065745772560) (lf 8707836088069808390212) (lf 12282290311)) (node (lf 48933166964745) (lf 100060658843694) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 15838961772) (lf 7047274535) (lf 7047274535))) (node (node (lf 6346382602072256233604) (lf 878296495538143256) (lf 10066722838) (lf 6346382602072256233604)) (node (lf 4362477613) (lf 86871619387416) (lf 1153052362329145452) (lf 4362477613)) (node (lf 123159329702032) (lf 1008906378532274230) (lf 123159329702032) (lf 123159329702032)) (node (lf 202317522370664) (lf 138004682096688) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 99516071190675) (lf 94562496659500) (lf 134153572876356) (lf 99516071190675)) (node (lf 1515577) (lf 1134992876326207516) (lf 1515577) (lf 1515577)) (node (lf 12691760790363645214744) (lf 738675560167014408) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304157438144) (lf 1071975465952673819) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 828746454143238280) (lf 105558217089088) (lf 8707836071577133973542) (lf 828746454143238280)) (node (lf 4362592287) (lf 954849988058906654) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1130534357884059662) (lf 1843297) (lf 1843297)) (node (lf 3522863) (lf 936839991085285384) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 1071971069919608844) (lf 7305658333200028598407)) (node (lf 127554490237064) (lf 6641602564839673528336) (lf 1107999870830952518) (lf 127554490237064)) (node (lf 128106595147913) (lf 13422362670) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 891802896575283236) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 1134996726496591896) (lf 972891878788366358) (lf 87420906365063)) (node (lf 29140480991253) (lf 819738700165857304) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 1135012667535769664) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576213) (lf 891820488761327684) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7822122132367603810436) (lf 1008900885470511148) (lf 16510484598) (lf 7822122132367603810436)) (node (lf 12953526425) (lf 954848888547278876) (lf 12953526425) (lf 12953526425)) (node (lf 778315) (lf 1098963530357309448) (lf 778315) (lf 778315)) (node (lf 3211529) (lf 1071986464089030764) (lf 3211529) (lf 3211529))) (node (node (lf 10478164980977407000588) (lf 13423370312) (lf 114362497417264) (lf 10478164980977407000588)) (node (lf 1441187619047702576) (lf 810742494416715820) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214564942032) (lf 972862741596012564) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473729) (lf 7969876220142187741192) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 936857583271591944) (lf 77978150488493595035746308)) (node (lf 990878240020267148) (lf 116561319460940) (lf 127557308317744) (lf 990878240020267148)) (node (lf 106115624304824) (lf 1008900880973807660) (lf 106115624304824) (lf 106115624304824)) (node (lf 942183) (lf 140754333892628) (lf 942183) (lf 942183))) (node (node (lf 9740205138888510980100) (lf 3449251) (lf 9529851918) (lf 9740205138888510980100)) (node (lf 3154468875) (lf 7822194185559232315408) (lf 9002983994349209714758) (lf 3154468875)) (node (lf 119310502109321) (lf 138546787221550) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241481) (lf 1062939682415673380) (lf 15638241481) (lf 15638241481))) (node (node (lf 86871083442310) (lf 878296495806578716) (lf 9076897045045469675542) (lf 86871083442310)) (node (lf 93089501971846011145191444) (lf 7822284261949826400280) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307530437) (lf 12885606464) (lf 119311307530437) (lf 119311307530437)) (node (lf 134705544077493) (lf 1130522266879852612) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1237015) (lf 1135001672419401772) (lf 135254426697816) (lf 1237015)) (node (lf 516123) (lf 954848888547295260) (lf 516123) (lf 516123)) (node (lf 1810635) (lf 698136016963354636) (lf 1810635) (lf 1810635)) (node (lf 3522827) (lf 1108016360619688046) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1089541) (lf 3490125) (lf 8707836055084459556872) (lf 1089541)) (node (lf 303139) (lf 1008922871206674499) (lf 936856486981173304) (lf 303139)) (node (lf 55531042086981) (lf 900814489246040108) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990819) (lf 1071941933532561430) (lf 1990819) (lf 1990819))) (node (node (lf 13490135177) (lf 3539327) (lf 972891878251495438) (lf 13490135177)) (node (lf 90673421238059478307651596) (lf 864770298393133072) (lf 1071975472529522776) (lf 90673421238059478307651596)) (node (lf 128656485138570) (lf 8265006135112823734324) (lf 128656485138570) (lf 128656485138570)) (node (lf 139104127590573) (lf 1044926383417786406) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114358941237384) (lf 1008895937198424092) (lf 118758396592166) (lf 114358941237384)) (node (lf 9002857884217955877012) (lf 1008889885857857560) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 704588) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2072827) (lf 1044943975603830854) (lf 2072827) (lf 2072827))) (node (node (lf 6715326495144419672198) (lf 548910) (lf 891802890870849572) (lf 6715326495144419672198)) (node (lf 2056363) (lf 94568603549726) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 1130522263121756172) (lf 8389402717) (lf 8389402717)) (node (lf 3522845) (lf 6051198663690790535176) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3178841) (lf 1152999579327774732) (lf 11074117765)) (node (lf 12148056197) (lf 5756068777307456864272) (lf 8707755023276515573828) (lf 12148056197)) (node (lf 98531217821735768159698950) (lf 1135001672419557420) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241445) (lf 13288128539) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217707533) (lf 107212048023568) (lf 130851816718356) (lf 42334217707533)) (node (lf 25841409253391) (lf 7084252369413516525592) (lf 9003074076237361938520) (lf 25841409253391)) (node (lf 61028197523471) (lf 7822284278442500816950) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449731119) (lf 108862053597232) (lf 7449731119) (lf 7449731119))) (node (node (lf 46731190509587) (lf 107212987547678) (lf 13960151096) (lf 46731190509587)) (node (lf 135802505339063) (lf 774704903049543708) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 15033172054) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9335178535360133824700) (lf 130855843250203) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 48932092846089) (lf 1135006073083625524) (lf 140748628820006) (lf 48932092846089)) (node (lf 12953559197) (lf 8264961087021922041886) (lf 12953559197) (lf 12953559197)) (node (lf 6510338127) (lf 1130494775464869902) (lf 6510338127) (lf 6510338127)) (node (lf 3309863) (lf 127552476479496) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3162467) (lf 9002758782482003574796) (lf 4765048839)) (node (lf 11208532105) (lf 7822122127965194256400) (lf 1153049061109858372) (lf 11208532105)) (node (lf 57730333745161) (lf 1135007169977434158) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 16846323828) (lf 7986798631) (lf 7986798631))) (node (node (lf 774704907479523460) (lf 819738699561877528) (lf 129752439291926) (lf 774704907479523460)) (node (lf 3691421747) (lf 94568200896536) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 109964048269376) (lf 16309199059) (lf 16309199059)) (node (lf 7986896947) (lf 882806692436803640) (lf 7986896947) (lf 7986896947))) (node (node (lf 86321931657349) (lf 864785697394393132) (lf 127556637229126) (lf 86321931657349)) (node (lf 1405154423445291032) (lf 7822239228152575868956) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 123709622395033) (lf 828747552714588168) (lf 123709622395033) (lf 123709622395033)) (node (lf 3227907) (lf 1108004265991782488) (lf 3227907) (lf 3227907))) (node (node (lf 972878684850651272) (lf 12886237248) (lf 114361557778480) (lf 972878684850651272)) (node (lf 4228243487) (lf 86867190595614) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818520) (lf 16845537300) (lf 193520556818520) (lf 193520556818520)) (node (lf 3424567) (lf 114358336487432) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 8781541966586139164680) (lf 1335429)) (node (lf 10551816850382935736334) (lf 622659) (lf 135253889826864) (lf 10551816850382935736334)) (node (lf 140750441906360) (lf 7822230229749414133804) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925349) (lf 747682760361295894) (lf 1925349) (lf 1925349))) (node (node (lf 84122371432583) (lf 3391869) (lf 118756785979406) (lf 84122371432583)) (node (lf 1053936882281627786) (lf 819734300642885648) (lf 8781695123058330501190) (lf 1053936882281627786)) (node (lf 128107132035209) (lf 116554004594734) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 1130537657895387172) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854093) (lf 864780749122306076) (lf 107763145932836) (lf 26939175854093)) (node (lf 99517816152213) (lf 9298023787849274884120) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 13422395464) (lf 117112149942421) (lf 117112149942421)) (node (lf 1103514964915290292) (lf 1071964473856475204) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30238650327059) (lf 100066497314862) (lf 135255500439656) (lf 30238650327059)) (node (lf 1548467) (lf 954848888681562140) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 1130485979237498892) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 140754334629998) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 8707908112678497615880) (lf 4630585349)) (node (lf 1351843) (lf 14228676692) (lf 8707755016679445807160) (lf 1351843)) (node (lf 117111478853765) (lf 94563771973676) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 140754333909014) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033287691) (lf 1597475) (lf 1153051256509267982) (lf 5033287691)) (node (lf 130303739125901) (lf 1008885487811264528) (lf 1099005866386817128) (lf 130303739125901)) (node (lf 59928551661581) (lf 954862082686812212) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554371817644) (lf 1071947981182058534) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 3422724115) (lf 13087506460) (lf 17181229094) (lf 3422724115)) (node (lf 65424767508531) (lf 138548666662936) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106587207) (lf 16912449612) (lf 48934106587207) (lf 48934106587207)) (node (lf 1711436585663037500) (lf 1071965573368102982) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 819742003801809030) (lf 138551552344110) (lf 1153022670682914852) (lf 819742003801809030)) (node (lf 4362575925) (lf 86866519244830) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 1130534357749841932) (lf 6241820701) (lf 6241820701)) (node (lf 3473695) (lf 8707529810309797806088) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221798021) (lf 3440987) (lf 9395634188) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 7084234350616960499728) (lf 1044949475913433156) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 864790088797028398) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 1704091) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321394720907) (lf 9664225296) (lf 936856484565254164) (lf 86321394720907)) (node (lf 35737416622125) (lf 85772107743256) (lf 1153052360986968152) (lf 35737416622125)) (node (lf 12322920488879339945998) (lf 1008906378532192310) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1958122) (lf 118757658394672) (lf 1958122) (lf 1958122))) (node (node (lf 46730922074117) (lf 1008893184392585246) (lf 17181376568) (lf 46730922074117)) (node (lf 135801968320663) (lf 819740897712652316) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 2056219) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720439936224313406) (lf 138005085552756) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 119307280507029) (lf 954863182198366262) (lf 936857585284857894) (lf 119307280507029)) (node (lf 16980091061) (lf 864777995108745246) (lf 16980091061) (lf 16980091061)) (node (lf 778327) (lf 1130511268139532302) (lf 778327) (lf 778327)) (node (lf 3391789) (lf 135249057988616) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 1098955282677366796) (lf 13355786375)) (node (lf 15637733513) (lf 711647909048991760) (lf 1153052359644790852) (lf 15637733513)) (node (lf 128106595147973) (lf 954868679756480558) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 2097307) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863553039) (lf 107212584878104) (lf 747680004737122326) (lf 43433863553039)) (node (lf 16308936883) (lf 83568118579224) (lf 16308936883) (lf 16308936883)) (node (lf 48933972369477) (lf 1008911876090331200) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 138002669436984) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108257235077) (lf 94563100811308) (lf 135253218738246) (lf 117108257235077)) (node (lf 101717107974297) (lf 9297978754052024352796) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311240331416) (lf 114359612276744) (lf 119311240331416) (lf 119311240331416)) (node (lf 3350935) (lf 1130533264412213352) (lf 3350935) (lf 3350935))) (node (node (lf 221203) (lf 1135012667535679552) (lf 891820483057057840) (lf 221203)) (node (lf 12953575583) (lf 116558836432926) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490641) (lf 85222083657748) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 1071931485487235080) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 972891877848842248) (lf 1335431)) (node (lf 86441664369572064459407374) (lf 138551552344140) (lf 140751984590896) (lf 86441664369572064459407374)) (node (lf 614467) (lf 100067101294636) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1130511268676403222) (lf 1925351) (lf 1925351))) (node (node (lf 13490004103) (lf 3506557) (lf 17181032462) (lf 13490004103)) (node (lf 59926672416811) (lf 79170608939024) (lf 9003074066341757288518) (lf 59926672416811)) (node (lf 8560226109437932765320) (lf 138546787303470) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742797) (lf 882796796832153638) (lf 7315742797) (lf 7315742797))) (node (node (lf 79724190736521) (lf 85767007789084) (lf 130852890460196) (lf 79724190736521)) (node (lf 134702591025317) (lf 1008889885857775640) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 123158724870216) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986798679) (lf 1107993270875504708) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447049751) (lf 5100822574) (lf 17181802604) (lf 47832447049751)) (node (lf 1564851) (lf 10469687324) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 747682759690207244) (lf 2056403) (lf 2056403)) (node (lf 3277077) (lf 140754334679156) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 8781713103371979554824) (lf 2483200005)) (node (lf 1351717) (lf 704579) (lf 1071971072872398904) (lf 1351717)) (node (lf 8412670170696942895236) (lf 954857684640317484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 16845684774) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 774708755769425936) (lf 90169885884436) (lf 13624254603)) (node (lf 1062944631225090188) (lf 116557896908816) (lf 1108016364176457838) (lf 1062944631225090188)) (node (lf 12249124504285601153036) (lf 1008905279020580916) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 909419) (lf 1107976778201088038) (lf 909419) (lf 909419))) (node (node (lf 14161191059) (lf 89620801241118) (lf 1703984) (lf 14161191059)) (node (lf 30239992635415) (lf 711654508266242076) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 704590) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304224719085) (lf 1107994370387132486) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759301653) (lf 98961147322420) (lf 9002902910864219226148) (lf 31337759301653)) (node (lf 4094074925) (lf 10603577374) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 1130538755796418572) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 90169080578056) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3318163) (lf 130851279847436) (lf 1543577607)) (node (lf 10847144907794593103878) (lf 83572547584016) (lf 1107999870696734788) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 12080021550) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 16846094424) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743109) (lf 702645109250031640) (lf 1107999867475509268) (lf 95117487743109)) (node (lf 4362477615) (lf 711652309108768792) (lf 1153051262549065832) (lf 4362477615)) (node (lf 15034097864) (lf 12214452278) (lf 15034097864) (lf 15034097864)) (node (lf 7449976881) (lf 129752774836272) (lf 7449976881) (lf 7449976881))) (node (node (lf 46732801187861) (lf 1134993975838007326) (lf 127556503011396) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 954848888547033116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106505241) (lf 1130484879457419272) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304157438144) (lf 17181925584) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 119307280490633) (lf 12214362166) (lf 1062963872409681958) (lf 119307280490633)) (node (lf 1564735) (lf 9298023791147809767454) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 1044920335231418382) (lf 778271) (lf 778271)) (node (lf 3408175) (lf 8781388844198808289288) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 9002902897670079692812) (lf 11208417415)) (node (lf 15637880969) (lf 7822131135164449013776) (lf 1062963874557165638) (lf 15637880969)) (node (lf 114912455614601) (lf 1135012667535654958) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 137999715532836) (lf 16040911015) (lf 16040911015))) (node (node (lf 81604190059559036492267526) (lf 10939990040) (lf 1098960780235505686) (lf 81604190059559036492267526)) (node (lf 31339638579237) (lf 1134990677302951960) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610133) (lf 105558888267840) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936101522781667380) (lf 1130534360702631992) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 117110136348821) (lf 954857689941966892) (lf 15839395948) (lf 117110136348821)) (node (lf 12953526453) (lf 105563585773596) (lf 12953526453) (lf 12953526453)) (node (lf 761939) (lf 1130533257969762312) (lf 761939) (lf 761939)) (node (lf 3514795) (lf 1108013062084804712) (lf 3514795) (lf 3514795))) (node (node (lf 1269907) (lf 109964249645128) (lf 1062957271447273520) (lf 1269907)) (node (lf 11806208975238779568176) (lf 123155906297886) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345441489) (lf 891797948303196180) (lf 141302345441489) (lf 141302345441489)) (node (lf 3350935) (lf 936849886690082824) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597579) (lf 3375437) (lf 1098992667415445512) (lf 1597579)) (node (lf 999886538786652302) (lf 1597518) (lf 1108016358136594480) (lf 999886538786652302)) (node (lf 1663171) (lf 7822284272944942678060) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 138002669158422) (lf 1990891) (lf 1990891))) (node (node (lf 13490004101) (lf 3408255) (lf 140747018207246) (lf 13490004101)) (node (lf 59926672416805) (lf 7822230214356251344912) (lf 1153052359779008582) (lf 59926672416805)) (node (lf 5302231115) (lf 100067638165556) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 114360350629926) (lf 7315497005) (lf 7315497005))) (node (node (lf 79724123619464) (lf 107212853329948) (lf 11140464678) (lf 79724123619464)) (node (lf 6936804533563976614036) (lf 83568655712280) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 138546787237964) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577872054) (lf 114362498113606) (lf 16577872054) (lf 16577872054))) (node (node (lf 100615985504407) (lf 123156241842222) (lf 135256305746036) (lf 100615985504407)) (node (lf 1466539) (lf 6641602572536254922782) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 1130511268005314572) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 630578717843881992) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 9076870015751124008968) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 1135030259721961539) (lf 9076897063737167347768) (lf 10773348927598900822020)) (node (lf 56630151028807) (lf 954857684774584364) (lf 56630151028807) (lf 56630151028807)) (node (lf 6778560549) (lf 16845832248) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 107212047761424) (lf 108861583835156) (lf 1155085)) (node (lf 26941189349391) (lf 138548129792016) (lf 140753998839926) (lf 26941189349391)) (node (lf 43435743043599) (lf 123157382692916) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449960495) (lf 101165472088112) (lf 7449960495) (lf 7449960495))) (node (node (lf 1220629) (lf 864777994370547742) (lf 15972810800) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 6641602571436743295004) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232641372183) (lf 16912449614) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445872513900345131228) (lf 138003206504536) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 48932092846103) (lf 1008905279020490804) (lf 1153052357497307172) (lf 48932092846103)) (node (lf 8389107757) (lf 8264952079822667284510) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 1130485979371716622) (lf 14832803997) (lf 14832803997)) (node (lf 3326245) (lf 107761266884616) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3473761) (lf 7231862344203410636812) (lf 2617368583)) (node (lf 15503646887) (lf 702640709794234384) (lf 8781623064364780814404) (lf 15503646887)) (node (lf 57729259986953) (lf 100060793061422) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 16846258284) (lf 7986864231) (lf 7986864231))) (node (node (lf 702640716170477700) (lf 83565971005464) (lf 101165136543766) (lf 702640716170477700)) (node (lf 3288702993) (lf 774702701878804504) (lf 1153055660864077932) (lf 3288702993)) (node (lf 123159329702032) (lf 12214517814) (lf 123159329702032) (lf 123159329702032)) (node (lf 202317522370608) (lf 134150821412912) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 117108257235091) (lf 107213926809644) (lf 135253084520516) (lf 117108257235091)) (node (lf 35737953558581) (lf 7084360458003596869660) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438467608) (lf 747682759421771784) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162371) (lf 1071975468972752984) (lf 3162371) (lf 3162371))) (node (node (lf 972861642219094152) (lf 107215269232704) (lf 1153051258119880742) (lf 972861642219094152)) (node (lf 532543) (lf 86867190579230) (lf 532543) (lf 532543)) (node (lf 1585320401457348696) (lf 1098963530759962638) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244337) (lf 8781397851398063046664) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3457393) (lf 1107999866938638348) (lf 1122313)) (node (lf 127555698213000) (lf 6715389541134645952528) (lf 140751448621126) (lf 127555698213000)) (node (lf 119311039013061) (lf 116553870311470) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870068535266164902) (lf 1130512369127571492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 711647915559436422) (lf 734173611149213724) (lf 1044949472826425366) (lf 711647915559436422)) (node (lf 31339638464533) (lf 8264961083723387158552) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 954868679890862144) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576181) (lf 1130512371275055172) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7822230220957885309074) (lf 1008900880973979692) (lf 2097360) (lf 7822230220957885309074)) (node (lf 864792845495992472) (lf 85767678951452) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 680011) (lf 1130537656016338952) (lf 680011) (lf 680011)) (node (lf 3260681) (lf 1130534364192292972) (lf 3260681) (lf 3260681))) (node (node (lf 10478164998020038606868) (lf 1135017070347386952) (lf 972886377069330480) (lf 10478164998020038606868)) (node (lf 1441187619047669808) (lf 864785690750468140) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1153045214564909264) (lf 1130522263658627092) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506497) (lf 8560172030501967134728) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 1106053) (lf 3260741) (lf 7969885227341442498568) (lf 1106053)) (node (lf 990895282651873428) (lf 123156241842252) (lf 129756331606064) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 11543101484) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843843) (lf 10403102742) (lf 843843) (lf 843843))) (node (node (lf 9740205143286557491204) (lf 3187075) (lf 107761669537806) (lf 9740205143286557491204)) (node (lf 90068884478223274941366282) (lf 8264916043329066860560) (lf 9076770970644182138950) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 5772001326) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 1071946881670430756) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 86871016292486) (lf 89620667023388) (lf 1153056754604359702) (lf 86871016292486)) (node (lf 93091568025198314593337364) (lf 864774697110732824) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771155) (lf 123158187999296) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135041812513980628) (lf 1044942876092203076) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 30238650343447) (lf 1135014320024813612) (lf 17181638744) (lf 30238650343447)) (node (lf 352283) (lf 85767678967836) (lf 352283) (lf 352283)) (node (lf 2056413) (lf 698139315498287116) (lf 2056413) (lf 2056413)) (node (lf 3178765) (lf 1130538762373087342) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3539277) (lf 8781623031379431981064) (lf 872488965)) (node (lf 319523) (lf 1008922877850550356) (lf 8707746009480191049784) (lf 319523)) (node (lf 97926681079912863791333380) (lf 109962706092076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 1130534358420930582) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379382255801213173892) (lf 107212584542232) (lf 1062963870799069198) (lf 7379382255801213173892)) (node (lf 90673421238057828838834188) (lf 105562780467216) (lf 1108004269548552280) (lf 90673421238057828838834188)) (node (lf 59928551710789) (lf 105565196386356) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554371817700) (lf 1130531060959739942) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 114358941221000) (lf 1008913529384468508) (lf 129753513033766) (lf 114358941221000)) (node (lf 9002857885867424645268) (lf 10201251864) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 138546787303500) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056435) (lf 1130531063107223622) (lf 2056435) (lf 2056435))) (node (node (lf 711652314142883974) (lf 1597486) (lf 1098968476816900132) (lf 711652314142883974)) (node (lf 2056347) (lf 9297933719155262193694) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 1044920335097200652) (lf 6510321693) (lf 6510321693)) (node (lf 3359007) (lf 6124985639985762959368) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 1153002877862707212) (lf 13221601413)) (node (lf 15369412773) (lf 5829855753602429288464) (lf 8781541999571487998020) (lf 15369412773)) (node (lf 126457260597442) (lf 123156845821996) (lf 126457260597442) (lf 126457260597442)) (node (lf 16443613413) (lf 13288824902) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932933) (lf 954870333050617872) (lf 135249863294996) (lf 42333143932933)) (node (lf 34637770711055) (lf 7379400274593406222360) (lf 1153051261475323992) (lf 34637770711055)) (node (lf 12322920488879339946054) (lf 105565330604086) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040935654) (lf 138001997414448) (lf 16040935654) (lf 16040935654))) (node (node (lf 15944596496389) (lf 954849988058832926) (lf 118759604551736) (lf 15944596496389)) (node (lf 101717107859607) (lf 774704903586414620) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 16912449622) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 210014640652382) (lf 130855843618926) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10330573028832560988180) (lf 900819985864613942) (lf 8707691956389057855526) (lf 10330573028832560988180)) (node (lf 16980123837) (lf 100066161770526) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 85221681004558) (lf 794719) (lf 794719)) (node (lf 3326247) (lf 129751499767816) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3228003) (lf 1153012773467504652) (lf 9597689991)) (node (lf 15637733541) (lf 85771570872336) (lf 8781713136357328388164) (lf 15637733541)) (node (lf 12101460469257547055112) (lf 900825483422728238) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 6912794663) (lf 16509747227) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 900803493190197272) (lf 130851950936086) (lf 1171471)) (node (lf 7717969971) (lf 9297933715856727310360) (lf 7717969971) (lf 7717969971)) (node (lf 14295916691) (lf 105558351380544) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 891813891691561016) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339658901) (lf 864785690951942188) (lf 129755660517446) (lf 99516339658901)) (node (lf 1405158271937331224) (lf 819740899860201500) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 123159866671304) (lf 882790748243132424) (lf 123159866671304) (lf 123159866671304)) (node (lf 3260675) (lf 1130538760896692312) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 12885450816) (lf 1062950674377408560) (lf 1269787)) (node (lf 516143) (lf 1008893184392675358) (lf 516143) (lf 516143)) (node (lf 193520556802136) (lf 738675560972320788) (lf 193520556802136) (lf 193520556802136)) (node (lf 3211577) (lf 972852292208689160) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 9002902895471056437256) (lf 1597573)) (node (lf 10551960965571011592206) (lf 1597516) (lf 1044953867785797680) (lf 10551960965571011592206)) (node (lf 1597507) (lf 98967589650476) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 85222217875478) (lf 1990885) (lf 1990885))) (node (node (lf 9731907719) (lf 3416479) (lf 129751902421006) (lf 9731907719)) (node (lf 1417261) (lf 864770297587679248) (lf 9076843028238220197958) (lf 1417261)) (node (lf 128107668906121) (lf 14227767342) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 140754334023716) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854089) (lf 864776894858919964) (lf 108862657576996) (lf 26939175854089)) (node (lf 103916265447589) (lf 83568118824984) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319253) (lf 13422411848) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135041811574325428) (lf 1130534361507938372) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47830836371475) (lf 105564055535662) (lf 17181769832) (lf 47830836371475)) (node (lf 1548459) (lf 116558702215196) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 10403020812) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 1108019656671526939) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 8781695088973470040072) (lf 1409392645)) (node (lf 1368227) (lf 1135023662652096579) (lf 1153030368606601272) (lf 1368227)) (node (lf 1026937276696404162) (lf 1008900880974053420) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047258181) (lf 11007123492) (lf 7047258181) (lf 7047258181))) (node (node (lf 80396297311661228071944203) (lf 1335363) (lf 1153052356020912142) (lf 80396297311661228071944203)) (node (lf 130303739076749) (lf 9664299024) (lf 1071986467645800556) (lf 130303739076749)) (node (lf 12249124504285601153092) (lf 1008905279020564532) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1135037413930598572) (lf 1130534359494672422) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 82814444134824463330082835) (lf 1134992876326379548) (lf 12348489776) (lf 82814444134824463330082835)) (node (lf 31339772698647) (lf 6346391615862070296604) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587159) (lf 116554004594766) (lf 48934106587159) (lf 48934106587159)) (node (lf 1711436585662906428) (lf 1130534361642156102) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 819742003734659206) (lf 819754099167117364) (lf 8781532974780047196196) (lf 819742003734659206)) (node (lf 4362575917) (lf 86866653462558) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 1098963530625744908) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 8781316786604770230280) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7231862348606289805445) (lf 3473755) (lf 108861046964236) (lf 7231862348606289805445)) (node (lf 1368103) (lf 7379382255796850196496) (lf 1062963874422947908) (lf 1368103)) (node (lf 126457193447558) (lf 98961281417262) (lf 126457193447558) (lf 126457193447558)) (node (lf 16443547813) (lf 2056400) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743115) (lf 13087408144) (lf 936857584076898324) (lf 95117487743115)) (node (lf 26941189365777) (lf 9297861658262689251352) (lf 9076897081329353392216) (lf 26941189365777)) (node (lf 12322920488879339913230) (lf 12214435894) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1958118) (lf 138003205521456) (lf 1958118) (lf 1958118))) (node (node (lf 46732801155093) (lf 10940039198) (lf 108864805060676) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 864776894657445916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603545) (lf 698134917183275016) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224555201) (lf 135253890130038) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 101715094462601) (lf 107214598225974) (lf 7969885243834116915238) (lf 101715094462601)) (node (lf 12684992669) (lf 864777995645616158) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 891797947900542990) (lf 6376054815) (lf 6376054815)) (node (lf 3457325) (lf 17180983304) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134610055) (lf 3178857) (lf 140746883989516) (lf 10134610055)) (node (lf 12416491657) (lf 6641539514444890226704) (lf 1153055658179723332) (lf 12416491657)) (node (lf 110514274869385) (lf 105558888153134) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 2097403) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603750411) (lf 954870333587488792) (lf 828744798566744086) (lf 25840603750411)) (node (lf 12282388627) (lf 83568655450136) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158341) (lf 12885524544) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 1130531062167699512) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136316053) (lf 107213927055404) (lf 17181491270) (lf 117110136316053)) (node (lf 12953526455) (lf 864776895462899740) (lf 12953526455) (lf 12953526455)) (node (lf 123159866572952) (lf 1130522262853320712) (lf 123159866572952) (lf 123159866572952)) (node (lf 3416479) (lf 1071984265065775208) (lf 3416479) (lf 3416479))) (node (node (lf 221195) (lf 1135014321366990912) (lf 114362363183152) (lf 221195)) (node (lf 12819292319) (lf 1008893184392740894) (lf 12819292319) (lf 12819292319)) (node (lf 123709890961617) (lf 137998641790996) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473723) (lf 1098953083654111240) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1044949471886901256) (lf 1597575)) (node (lf 105014031999119) (lf 116561319460942) (lf 140753058463792) (lf 105014031999119)) (node (lf 680003) (lf 9297978762848117375020) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 891797948437413910) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432581) (lf 3539325) (lf 1153011674090078222) (lf 84122371432581)) (node (lf 24741897609229) (lf 9664053264) (lf 1153051260267364422) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 15033172014) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693645) (lf 1130511269750145062) (lf 7315693645) (lf 7315693645))) (node (node (lf 114908697059469) (lf 107212853313564) (lf 134151425392676) (lf 114908697059469)) (node (lf 134702591025301) (lf 10201169944) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 138551887888456) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 1130538759554515012) (lf 7986667575) (lf 7986667575))) (node (node (lf 87421443301523) (lf 13086851118) (lf 134156391448686) (lf 87421443301523)) (node (lf 1564843) (lf 123155772080156) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 85221546786828) (lf 1728667) (lf 1728667)) (node (lf 3326229) (lf 140753998405750) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 9003074032256896827400) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 1597526) (lf 8707836081472738623544) (lf 10773132750418740527108)) (node (lf 1026937276495052932) (lf 94563771990060) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693605) (lf 1269808) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 774698305241579536) (lf 91269397528596) (lf 11476787339)) (node (lf 1062952877763674252) (lf 9664380944) (lf 140753461969006) (lf 1062952877763674252)) (node (lf 100344827939107644646129676) (lf 12080234548) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909391) (lf 1130538757541249062) (lf 909391) (lf 909391))) (node (node (lf 12013723795) (lf 107212987285534) (lf 14496235568) (lf 12013723795)) (node (lf 34638307581975) (lf 7822131141761518780444) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426781003847) (lf 138546787303502) (lf 65426781003847) (lf 65426781003847)) (node (lf 141304224653533) (lf 1130538759688732742) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 48929945346069) (lf 107214463926324) (lf 8707836070477622345764) (lf 48929945346069)) (node (lf 4094074909) (lf 7084360459103108497438) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 698139315632504846) (lf 16980386013) (lf 16980386013)) (node (lf 3227941) (lf 91268592222216) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 135249326424076) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 9297843639466133225488) (lf 140751448604740) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 864791188308672558) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 15570526312) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293082253) (lf 878287699444989976) (lf 1153051256911921172) (lf 95118293082253)) (node (lf 3288719377) (lf 711652309242986520) (lf 1153052362060709992) (lf 3288719377)) (node (lf 14027391120) (lf 954863182332723254) (lf 14027391120) (lf 14027391120)) (node (lf 7449944113) (lf 138004547862576) (lf 7449944113) (lf 7449944113))) (node (node (lf 83418980840614172431630340) (lf 1135014319085289502) (lf 129755526299716) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 85767678705692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 10402988040) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304157438144) (lf 1044953871208480856) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 119309428007061) (lf 13087719478) (lf 1071971071664439334) (lf 119309428007061)) (node (lf 4362592311) (lf 900806791993557022) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 1062934733740933134) (lf 15101321375) (lf 15101321375)) (node (lf 3457327) (lf 9002749773083725561864) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 972891878117277708) (lf 13355901063)) (node (lf 101166211170440) (lf 86871082516496) (lf 1071971073811923014) (lf 101166211170440)) (node (lf 128107668906183) (lf 109956397858862) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 828752501791981604) (lf 16577781959) (lf 16577781959))) (node (node (lf 81605370723237347941498886) (lf 10201096216) (lf 1107967979624464406) (lf 81605370723237347941498886)) (node (lf 31339638579221) (lf 7084360455804573614104) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 1008911876090347584) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 1130538758749208632) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136283269) (lf 954857684640227372) (lf 15973613678) (lf 117110136283269)) (node (lf 106115288703129) (lf 109961632350236) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 1071941932593037320) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 1130538761970434152) (lf 3547567) (lf 3547567))) (node (node (lf 1269899) (lf 954873085252239432) (lf 1071964470836232240) (lf 1269899)) (node (lf 11806208975238779568176) (lf 9298167906335885885470) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1013431976714764496) (lf 114359612375060) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375425) (lf 7305793433487435923464) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335443) (lf 3391821) (lf 1107999866670202888) (lf 1335443)) (node (lf 999903581552459926) (lf 138546787237955) (lf 140753461166128) (lf 999903581552459926)) (node (lf 1728707) (lf 864785692227010604) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 972862741730230294) (lf 1925315) (lf 1925315))) (node (node (lf 10268844169) (lf 3441023) (lf 8707691943194918322190) (lf 10268844169)) (node (lf 59926672416781) (lf 98965710602256) (lf 9076897071433748742214) (lf 59926672416781)) (node (lf 5167996939) (lf 864790089602433076) (lf 5167996939) (lf 5167996939)) (node (lf 68726792429613) (lf 138002669289510) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 936828446616682632) (lf 954848888547205148) (lf 107763280150566) (lf 936828446616682632)) (node (lf 9002857885867424759972) (lf 10201186328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 1008922871206674508) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928259766) (lf 138002669551686) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 100615582834823) (lf 123151745310766) (lf 17181868148) (lf 100615582834823)) (node (lf 1466523) (lf 7084324430306089467934) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 891797947766325260) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 78074452492296) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3473751) (lf 1153052355618258952) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 16912769148) (lf 936857587298123844) (lf 88255274414894044026257412)) (node (lf 43435608825863) (lf 116559775957036) (lf 43435608825863) (lf 43435608825863)) (node (lf 15906709733) (lf 13153894427) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932939) (lf 878307490117713936) (lf 13959856148) (lf 42333143932939)) (node (lf 26941189316623) (lf 5829873772398985314328) (lf 8707908156658962727000) (lf 26941189316623)) (node (lf 61028197556239) (lf 138550545711156) (lf 61028197556239) (lf 61028197556239)) (node (lf 61030076637231) (lf 138001057775664) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 15944596496403) (lf 900806791725080606) (lf 16509747248) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 6715389547731715719196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 14227783764) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345131196) (lf 127557308735592) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31337759285257) (lf 12080930868) (lf 828753594659766310) (lf 31337759285257)) (node (lf 8389107741) (lf 98966650126366) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 10403037198) (lf 16980353181) (lf 16980353181)) (node (lf 3162407) (lf 108860778528776) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3490145) (lf 7305649320498383061004) (lf 4764852231)) (node (lf 15503515783) (lf 6641530507245635469328) (lf 1153040265016705092) (lf 15503515783)) (node (lf 57730333745221) (lf 100061329932334) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 15972810779) (lf 7449927751) (lf 7449927751))) (node (node (lf 774698310208405636) (lf 89620398587928) (lf 108861718052886) (lf 774698310208405636)) (node (lf 4362477585) (lf 7084324427007554584600) (lf 1153055660998295662) (lf 4362477585)) (node (lf 5839167571) (lf 123157516910646) (lf 5839167571) (lf 5839167571)) (node (lf 202317522337840) (lf 138005084799024) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 99516339626131) (lf 810742501865848876) (lf 17181474884) (lf 99516339626131)) (node (lf 31339772813337) (lf 810733699934355484) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622493385) (lf 1130494775062216712) (lf 123709622493385) (lf 123709622493385)) (node (lf 3187075) (lf 1130534362850115672) (lf 3187075) (lf 3187075))) (node (node (lf 972878684850667668) (lf 105558351306816) (lf 1153052357631524902) (lf 972878684850667668)) (node (lf 4228309039) (lf 1008893184392658974) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 1107970730014720014) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424565) (lf 9002758780282980319240) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13745036271623) (lf 3482023) (lf 1153040261258608652) (lf 13745036271623)) (node (lf 127555698196616) (lf 7084324422609508073488) (lf 8560262136579375169606) (lf 127555698196616)) (node (lf 128107132035269) (lf 5771984942) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 972867689868099620) (lf 1908841) (lf 1908841))) (node (node (lf 711647915559436422) (lf 711654507528044572) (lf 1098992668354969622) (lf 711647915559436422)) (node (lf 64325255864357) (lf 100065759117336) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974708232082422267924) (lf 8265096213702441074752) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664461525) (lf 114362363895876) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7822230218758660702340) (lf 11544059948) (lf 127557845188696) (lf 7822230218758660702340)) (node (lf 516157) (lf 1008892084881031196) (lf 516157) (lf 516157)) (node (lf 12765570287955020955674) (lf 1130538755527983112) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3293449) (lf 1130537662727225452) (lf 3293449) (lf 3293449))) (node (node (lf 10478164998020038606860) (lf 5235114051) (lf 1044943972181000240) (lf 10478164998020038606860)) (node (lf 1441187618913452080) (lf 94563100639276) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1153045214430691536) (lf 1044920335634071572) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3522881) (lf 8707745983091911983112) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p33016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21d4a1cc0870eff21543bf54378cee0d5e036844c86ab0d541ca8356a79308949e45431844e50c23c7c8830f1d50d60058007034950ce00381a6a863196c0308256888f106c223432780e6112a191c327071a0c8aa17c47f0c861a1aa16c3b3075a0ebc60841ad835a42ec0e09146835b06fc0e290c0835306b400981a8a857467c88d8303219150a61ed85c92769509ea1390c1228e06d48715427a84e42ec0de90b2a84f070c0db90dc8e1f04c40bc470b8b6a157c2fb46b18e1e183c38546ad8d62183435654258b5e03149dd86a1054a508e44987cf90fe1f3aa10c7530bf9507e32c8680911b1944126450d8a1a16723eac2cb111a223c3ea541d8162036aa0dc6e70e1108861c8838b0bae0882130c3ef04c1506609881a6a823207c447882a8faf1f5c16547cda8221f3211dc22500620a8411d5417826205faa0ac17506411c8605880de8e3b1c7430b8720a827481c90486d324095046447889ca66307cc998859c8bff1adc5f445fd8bfe16042fe540f914a1fce1c488010fe51f9619f889f110a1f92104c1f1041150362eb85f6a81707dc0f880dca81302c407f5407861605e2a02c2310512008a9f4c05927d1500e97d837b02f150061988256a7ff199c220c41308814ff620980650885403e02b8065201d220643b8880a7f70ba41d453f987220e8c15853f7845e19d431353f58f7e1de29f9c13909d14fc613782b0a7df02143dac7b527db22243bd47dd91061f729f5c7bf10dd4fa6209844127cf02149f2c80d110e1de29f1c013003203fa9f0c4f927bf224441ac88510694f7620c8485008210d2376c6270e4e1bb42ce53db89061a1a11fc22526a608fa9ecc3d907ed1dbe446876f27af21642f044278822109a9eac88710194f4e112823aa7a301a405353cf8cd21a1a9e5c72727954f363c587b6a7971ba42ce53c985fa18c401a823ca78f18bc22f8680a78b4144086908aa7871c0c3a053c1826205ea072c49d0b4612c2070c0e10012039298ec3ef26394ed69da85e0a77f07ac1f280f304254e9e1ec93a6a77b1bfc37d8626a7770ef43508730a7730ecc2d285c3276f178c9dac3fb0973217c43087fc843f07cc10f44b3896615dc25c440d8b5e1a64986418383d2178427a81fc82fb05f40058182881710341c5840a8ec7012c2184761800a1d8c3b0536b80ee4daa9d9c5e327631d2c9d7d2ff10ad1e664428798a75b190c217536780b204449b39132a75718c411d538588364e129b3c41b0222015c028936722394ea628c856a8a37142c28d859ca74f0ecc1fd47e7a7161f9a9d2c019034d4e8e1e683d104994e869758b81018a2d229cfc1310355112620d8448a73b1064116804d00454e6e275855aa7331924217539788da4e1a9cac649086d4e4e9c78680a723376c6ec859ca71f4e2c438538d8ca20134219480990aa20229c5c8890f6911262388448a71311cc9c3c66d26fd4e16238844ca70704cc1d447bd80920c6c0bf476d8eda1ef23cbc76d0f2d02ee0fb80ba908f21dc4235381883611229bfc41b08954dde20d9376a6df090c01147778f62178c3bb88628f4f4dbc3d3537d89924dee3b987aca627192c355482da62620b29bcc68d0d8d4dde33d844aa6eb08bc130537382620692977c5b925dd4dc61e78206a6df226c42b416182e60584011536d82ba05b401142078b7a081a9b5c677089f106c2275359a6b2178a9b4c41b26cf19ec2275365845e19ec1305363878a10223c5c8830f154d861e38408a6ab07c49aa4829913620a23cac8770f294d7e37387068e871c943a1535d9112201241cc89b10714d6e3af88588ee71dcc4165359a61221629abc8391136222a420c86110811dc63b8883ca69b07c49a65355878a08229a9c80910aa1eea9a6c5bf26994d46402888910e14d3e0f981f701fd4d361e98208a69721e436e53498fbe22144485347a3121b548c553458cd61a1a9a1c61726831874363533f8c16183436348998eea225243cc899113621e243ec77310f94cae1dd932aa67b4bfc445533b8ba21adc3a3533986f6101299bc37725f14cd6118823307514bd635b92f48f934c9c1fc479d8ff21d7e447879c850f1d7c3e48286a66709041e482b0a66304e410f532f883a107c2ce530b89be1512370d30b0dc14cb616f83faa65716cc34d8730a65307a42d981fca64f4c243fc53258796059c1ff532386e6078a990c5b30e5d4c7e0b781e4a63b07cc0ce821ea637190434353198c9a10d298bc7b30f7f221c3df530381e64c0a367d2f107f91b3636686150d9d4c0e35d9090820b03ac9814103820600440825315914a0fdc3ffc7770ffd1f6e3bb87da90cb1d7c43286088faf1f5c3a5531390fe22823ebc8a110fe1f5a3e9c2cb10f2226c3e953118262008a987c1f304414c3636e8731261721ec984c88f11194c1e3fb930591361e9a981c5d303d61adc1f4874b04264c0645187af90c21eba97fc89b11314bf605e82b6a5f70dd497cc3c108094bde1e482b2a5eb0f742e8874b25e70fec978c89911361fda977c3cf04111e8e2e285c917d11dd63ba87a2a5db41e483586d520f54bae9758c3101862a22975c0c101922aba974c5c50bc5081e0f88169040d0ffe0f8820687fb0ffc1bf83fca5cf07a42d383b103f94b960f585c907b60842971c0a503c9179e16a86bb0dbd17962f385730bc9) (ReplayFast.packedGroup 6 0xab434880b2a9ff14dca7ec5e10f262162a46c05f291e0b0ca4654fb85d20c72a7cc51f086d53de30a86a6816702cc14654f587da10222aed4610a621572a79c5b70e7953c61c78208a9df0c5c29054ed8ce6113aa75c5b50a45514632c84410c5e5142a74c62f0d01539e437941ea9cb1a3443354e3865206aa0b1c1630275538631c84288ecb062c22140f78eca03daa6fc3c507fd53761f6821a8abb204c423855ca9b70fbc10d5443865e510aa6ccc87032a3172a49c66b29251e3e177813a8ecb1e3c3b254d785b64bd2407c80f088153362eb821ca633147c98c54bd80da4e02a54c0412903190c2194e7d9cf639f42ce546380ba52a2a2bc65b04a9510e9ff943da8ae51a2a1dc63f0d0d0bde14982f70f05223e44793fea84b19242195407819a008a9edd33f279d4f0e1f793ab8bae4c3a9b4c66926f1226e2dc8204911f205c3e38254800b1e5400241838b4e060a444d32f26d1221e22e943a910b196ca5e451d8ce21472441c65f28c52116032884490ff0ef4a12486d88b2528a435c053295121a602b946490cf1064a21486180ca520242fc41328792036032880c90ab04cca034853844a4eaa428c7252785213e32193da83fb07a40fe420d83d60832109c1eb042508e61128238846f089411b423d844a08f20ffc1e903fd08060f4820083f707a40fd442b882210aa10ac1eb042908460f58210841f07ac1074259844e0962128c22704a1110e209844284ab089c12a4253844e094a222c4130889200622f94cc825f200409740af900202ba3d8c8010f611e9640087a48fdb21843f6482590c2217a3fac86110491dae3fa876a8f031fd43c0476990aa1da240ac85510291d9e43f8766904721fc411479190fe1e423efc8850fbd1e4e44787928f07223c3c1481f911e207a3f7c89b0fdd1f8644d87e08947220c251478991121e223aec8870eb918264368608909b21ac304484b90d21822424c8670c1115fe429857e903721342bf47f1909e15fa3f7c8490afd1fb6428857e8f27212c2bf44a39036128a1c4c7f107111e163f783888f071fb41c4412f8f2604ba057c785015d1d9e3c180ae800b1d9c00247658eca00123aec75d00091da63b480048ed71dac002544b8e6a191ca25548b83e2522aa6ac673088d523e02f948ea8b3075ca2c54d38b725032a34c06528d151f622d947c864f106c1934261845e0982446c22d111908ee31b823aa7e7107c9f953ff80ca4ffa9dfc5d3277d1d8e20c8762889301dc22453a3845a4e8a9ccc41927314e5620c9394a75b10649d6538580ee4e12977c1f125dd04ee0fa813a851b08c414644a5883a1292101c1f1040508160f88204841707c4105424d845a0932218c419086110de20c84368e831c943a0473f8e4a1cfa39ec7250e790bc611982f089d3107c274421d83e6087210dc1f304351d163928744a6430efc9904433883210ca217c419085d534633b844ca6cb01e49b2538d88324e32a67c39d072e0d42a5fc197004521de07c80228573117ca5f42578cb6089c43b8256856b0ad41c782b8a883117ca2054cd806e5102a65c01901b5532603694c78ce64dfaa1bc479083650daa62c68d0d4d530e3249488a9830bcc0bf47c78fea1f1aa5fc037278e4d44a20483d8afe20f42a254bd811621de9f586808fd30024080436790ee1fa41b354bb8c5e507a407c761101d52e642c8833911e20caa20c4110c5e51021fac79d07e952b620994aca6d34f2c9f9859ca68301e49b4451da6821c62286c51d0a1952de11382c904a910a62088428a96b18b434054b3844e095aa31c227291e0b24a3154b182160212a38c64728e152be01481c1010d52b62998442a89b089ca2654ab8afe20f641e8885109952a632d9464a94f01cc22754a582220212a51c62d283d5286346949f8e6a1a9aa4ec66d08a24dfaa4dc07728d55266284859c889b106c03b844ca92f19b41abc41b06ad4ece2e393b28f1b221c3c654678c86145ca3347eb91361fac1c454798cda51e2a4ac3c9064951961139464a9271b9c38c48458a662112a48c63f0111523e32f84c5088121162098667291e203619794688a57075401e80a688f7203444388450ab5112e20d866d08f6112a293c5270b0614aaa43c065290d10d620c8434a91f515c221548d81ee20463c78810a91716f410254898832011c2194311862e1464386430b86220c2c1d45487a8c2515c045c2270115521618b817ca907186430d8022a903104c19d943d28d2515ea2b8814a8ff106c31f804708da10caa3cc64328f151f602c9460a8f71cd43a95401844e015c045c6652801022634686aa80030224000808aa8f311b43435477882200b4214547583964e7aa39c6690d95519e20c9466a8e31b9c39a8706a7db1d7c3d44805a7da2012a37c02d289151b611386650676095aa35c66d083611dc22554678096519aa34c2270cce095aa33c4830869519615f8254a8c72054a2b8254a8c3104c33185310885517e43a8680a8bb145c0bd545ba6ba203aa2cc0070026146418b817ea8af21543e254558c561a02a29c67126821c8aa28c681289f4f54437544d85820952a25c6a90c3a1c1aa24c4110c7213c421454478d6e2acaa22c07926ed510e373864d0c4d51062798428a87f193428a93dca633106498c5431867650c2a1ec6630a7e110aa1dd41f00b2)) (q (ReplayFast.packedGroup 6 0x2142b3fc0c903fd59f60b7837903c159ee2d287c90e6159e62d395b6acef4d340219634aceb171c0f485a70f2559ce12e827aac9f0c6cb2756718b465852b35c28301da59aab37c6170c161c32b36c3ef033a086a41fc4c90ee620fab35c2cf07ce1b143eb566987de068c10d56678b4e5964b32d35b0bc1598e2e296618b4e5964b2fd35b0bc55976109965b8f4e1782b2cc3bb018207fab2bd24d202e115c93956558d1e1292b29c3d30e81586e2df961aac6b16fcb1a5647875e0b34b235651813e049ab27c64f049958de2df9636ac9b0dcc12d8276ac9705a4a4556278796589ab24c5a327771dbc9dd564785060a92b22c6b12441590e0b48522ac8316a4a9944ed89da1fbab1fc645049958f616d869d2c2558ee2dc9324ac73227c3a4563782ce58d61e983feac4b16dcb125633817a080ab18c283059e21fab17c3c52a0558b61e38742ac1f0f1c3a78408842b17541f4871704292246b078890ac571ae4b14c3e90baa1d2a08fc09f023d589e0b382028fb703cc165c2cb0fb61332aeac13d2ba9556632395590d5558963a78742ac4716bc3985373868e01d49b947d985a2573a10ac1950e9a4c0410a47af85961ebc3ec42fb8782101a100c2fb0401588625a857b0bb9587e327864b0e89587614182d105491cce35085af0e65586e1e98742ac3316bc9dd561787a6081ab0ac49d0969584e1ee96118d6e17449a5560f906a13f2b06c7691099582e1ee8748ac13191c35355e58ba25792a81c3eb2a05581e1dc86f30e5d571e420854490f74d2c36e857b2b8e21eaafec0d52bf958162e983e92bc9580e120831cac0319bc34355ff8d721d2aafec0cf004557ee1208276abf30ba419055f78c9210d2afac25b069d57ce9938730abe3565425755ef893a12baaf6c8790db557ae2dc92ef07fe010c068815900450c1e1dc83070e5d57a63268432abc70f3caf155e789ce04eaaf2c6b70e95578e2dc958eabc3174c0798214abbf0efc2d986930e6157760b38320abb70904aec873505655766120831eabaf035c9a655d58de20c82ae9c0d70405574624e84ccab9f1ae49a555cd812609faae5c4d70bf9572641285dca6974d2c3a555c7903e12d2ae2d37b0999570e2eb931c8547508c151540f8e2e0b94a0755c1a602084aadfc677088d56f641684c6ab77174424e95b2ab731b143a555b7829207f29a4c6150d0d0c1e9a48306ab6b0dd420555b38e9620b426655b1827a07f2ad7c17507fd56b63fa88a28fdb1fb445155ab906a13e2a07d40f0e9956a6283859cab4f16e4a6f55a58e2e1d22ad1c58b0a41568617287eaaa6354c4257559f876a16a4064959d82aa0802acdc5610b6a17e2accc37b08151f6e3ed882eab2f208c3d048419082228aacac7f51129564e252859cab23224c41184b4ab1f035c104558d86de1012ac5c2b12b130a2c35355878a4a1484ac2c04b284955b6024956cab07191c384861d0d4d56061f5836925f155fe2dc9354aafb16e4104557b80ee4e02203c3eb06e2101aa60c2130f5b044c3c887aca7cb015c22d8667010e4f9422152698c7a545a3c2c1c928310d96a9382ff06c91d9e320864324d10cde029810f01010cd60df95150f6a000214cc131039a010ca604291844a104c3bd877927161efc9ea93d328d21104221829905220cdc19a81910f0a1d842508766a62301bc98855798cce0952abbd51702224fbaabac2d515e555ce3bf800085e304cc178557180e25262ab7c5190f7955b609a8178aad700ac08893ef2a9555a60e29367810e4d9c000556780e6531aa20c029295e2014a205565808a049aa70c4f729c1558e9ae8057044e00b431787610852109c25085a9099a55863b987f0aabf194423e9488aabb196c340555b8cb64f1aaacc61d0e191f2e1e28404858f18c4015865b00a61dec3bc938b0f7e214c11e886b28ae52cc17283b5058a0b1c3f587cb054908de17e8236aa831944aa055578f8a11443bf8084aaab1ed411e47e38c7a1f8aaa9c12501c155462288686aa9f20ec2a0554d808e10c2aa5c6312a2d5526328804d086d551e3c187f907f10a3614683a8aa8b00b404355438c3a183438654b1804e014ca585541809a10d23cac7950479517e3bf945eaa7f11a4a44553d8c5e54d2a9dc5170ec554e631e9506aa6f190c23f9488a633012c98c55358852109c2d484df2a6712d4a98c8230fe154be31d9516aa3b190ca8e544d8cc25132a96c079272d54ae3308868aa4f0bfca9355298c7a109aa8fc66d2a3d548e33080270216548aa93c63b0479549617483528fcf19b419343658fce0d923cac79502ad29ce2798a72aa470b240429521a7ea0952a8fc473064d54762368432aa37009c085808380a6523c9f280828f0f1d743c380caa7a307449e8551980ce04540588100aa2f00c414d93d2aa2b00dc17e823caa27018419794b2aa2320d440d550f8072115411e938b10e2507aa86c58b0bed542e01c863d2a0e0bf4405876d0479542603286672899541e279842894e718f49e993530851293e5548a4f031229caa82c3c3080a4f261cb82b688f752b4299847aa7274f243189392889701b422547958f2a1ee2a60c51902fd1f8e01c8429047a13aca60433f8fc60cfaa71c7bf020251a400c94e2a93319d49ba4877826221dca0c45138a265262a56c0632959540e1b88404aa03) (ReplayFast.packedGroup 6 0x4e2c3bf823d2d020bcc0d881bb0382362c6c3804b0e1d3ad60fb81f5273a364c31886d7283e36ac6cf8da11d6311a4a634de98c923ad47588de89d6b07dc0fa939d0c921b5c0448e869d6318c4aa5938f1ef537a6ab586d700b21aac6f4868d1e590ae671b82b9000538a671486750ce23ad2714cf850cf23ab26f4c44f0ce619dc7c2465780b2110a15cc2b90ef61dfc9ae88750cae4f1a15cc2b91d7218bc6f4935d10e21b5c9e38f7b283e194c32d8e29089e367c7968f351d3252c41a495711b9d38a69bc8ef29bd300b43178421100210a4a2484eb1c764dcc0889367010a06c4714805703e23ac4a428de89c534dcc088808500b24d9c0dd81b103ea07dc11782631c5237d40278f969c5307c40f98e28a6e707c46c38daf062e05f40d881cb010e01546c54e29a6e605f418b8e2885733ae46a78d650572196c6ae82631ab6552c3dd88090cad0ae6019862f03ea07c434082b910e2354c9ae938b0852512493484eb1af6356c18b804903013ae631781f503e23ae434082b910e221d49ae938b0efe3e2c6a78d53006649a421494491ab613ac6bd80490636060275cc6530caa51c43bd93791d7151c69ae86569f2f106c0114f8b805a07149b396809d7335dc6d5802d2ad1195e32d86570caa194c317867f2d063ae49bc8d769d7300b4a37842909d63ae49bc8f809d73191c75c8f8529423e5a75cc6470dce51c47c58eb92d0f1a349fb56838a92520c4fd54ef89e62482a41c4190836125aa2fc1f503e216242cb817b29de05e2a1ac62f0c623b040268e729ef7195c3404f6b8e6a0e8c1c8944b0d6209241584f298c9211f42194e8580b2375e0e280869b5307d40fb9482981b18fc244868681031ed404040039c6e000c72d495d88e2531a499c055036602023c4c0ab021a032a001c39107460adc499895d0006355c3c480411c820a7c742496b9c8e115472b47899a9e010401f803d1e521b646d3878912d6517c618496b8cd2123498d47899b0e364c6cd83910b120e7c2cb8daf064a14a46d440039b1e000c36c8e568007044414f895d126600941c883a3056e07c41cf8789046a089431b95170f661eec3bf896b1ed6000c20980592aee020422b8eff1e96012c1928df706062cf460480bf027e1d72001c96b0c6e545c3dd877f0f6608943348111053e01f4012839107460adc00184511bae02047bd81212ace30327bdc02503e22a0c52d88b728be02fc025875d027e37da6ebc0531bad000e31b95170f761dfc3db878b02220a7cabb94b10006032ca2f8dd11e3a11b4ab34f6b8f1218dca8b87bb0efe2574499802503ee07cc9c48f6b2aee52c402c81071b9d3dae4b5866908a2303422b845b1ed650bc7814f6b8cd2213c78c8ea98bea1352606c391053e0e8c15b8c0d109e3bec742c4ad186130367988235072216241cf85971e42118477d804b064a37d4292830309ea30324b5c96b053e0e441d182b71861380e78e845b1e7525ae31b802512d6012c701845108fe11b4abb80591e39380e31b95170f761dfc9d68515186637dc79d81c126ce0cdc22d8dd79ba2559c78e4c338cd250ba4b5c4ad0c8218dc334945f0d0e1144239957700b23bea3c4c95d0cd2044414f8933004a0e441d182b703ea16242cb81f70f1225ac9ce80490c8a09141388c33186212b4a2f8ee51d2a37c40df805701021de43df808b1e2a1b9c38686870912148a619c589072207c42cb87450a52375c6048b43186630ac37981551c05375e2568ee51e2237c41808699182125ae14f839107460adc6188669095a39e4a1791108f13099cb478dd702220a7c49980251b824444055896b0ef61e2406584ad1cf211fc742496b80a60094042896b066d3a1603e811d09ad375e133826b1ced36a627b8303181927ce1a39434932f07d40f981b1037e06cc73b8e0b068e06924b5c1bf038a06e46f38e7f1c16012ca4d8e7908ae39ea4b4c0572899257636a8e60926707d40fb968912ba08b44f98023126625a414f86d51b5525a60f88da91ef625a475482c1132e0324484496984ce1b5c7b549339cb60e441d182b712ba27ccb44893292bb5a241c883a3056e25ac79481f503ee07cc4ae968312663dec74282c1058600c47548dd7045e03f4011810912d124ce4ae81f703e6041c0fa81f71daa08bc011841912655a0e4ae81f703e636ac16181071b093ca679496831b513ca614d829f1d093b5676a82c3057e3ab276ac59b0b2216242cb8dc305824e424b5c39107460adc76a8d971ce60a840fa81f712d612b47648ec10832008c11786131e5210ca4f9cd971daa0e441d182b703ea07c40fb822d273a008c760841b095a18d40198ec512de245c06088c32d2227cc21380a3101635843c09686ad23115422b8ed104e63582b47c1f703e6041ab46d3f501095a260fa81f72d12008cb45c6190c3e1b1ab44c61b0c421b1ab42c3db07f125ae0fa81f712d625bc011545f9b4212b477f493383e625cc4b7893301e6372c2568d849e5311fc240827a9e1304649a7446f88de11b413d4d7380b21964317945f010925a64b48f6b08323c2431e803308363ca41368d7308ae5a124b4c8b908363ca420c8f0908aa214c4b487bb01461dfc6b9968780b20212b42c0592aed25760fa81f712ba25640115683853a364ab40c1f703e6000419b810901fe3612428c5bb079a))) (q (q (ReplayFast.packedGroup 6 0x36062298f569af74d4c2134d5d8dae36aa15cc2b91b1d354e2cd85910b12165c6cf829b1cf9353e6ea82bf1d49314673882bf1b810b8673894631d050ae614d8e2e846f1844170404f9c6e07dc0f9804f1a9e35b478e93731e323d1c11b8e9d020e0b040908dd1098a2a4a11bc04f1ada353c78e80591af638dc9b98da105723cfc0fa81f7045e3604888829b04d63bac11b8d530046106477f845718a1354e02c8d5d0096115c77f42379dd637dc6a98081810208da6aec29b010a55dc3bd863d27163bfc11b8d5c9b03013c15c82671e7d35ee0fa81f72c9e4e743ee4d7786f209da6b2c63f279d353e15c8e571a9e09aca4e8d649ad33cec2308efe9acb013c7a98d65270e11dc2c4939703ee07d420d8d4f045e008c0128e370006165c6b48d991b36368c7c5877b26ba51246d787351ed6560c0bb85229ad335949c38477272e353c0278e371dfe3bac79d8f8b0ef64e2c93482672221359e15886aa9a9f353c6b2c04f1ad9354604293f52899353e6a7804f1b41353e6a7949d1aa135760258df69aa737dc0df8eea9aa338dc02793731a9e000c31f841b074607d41c881f71aa21a3435582b1045a4dba6a8c0271d3a015c04287790f7e51347a34d4f809e0ae479f404f8572013c72b48bd83ea07c4024831303ae05e2027cf191c6e000c1d183910c7e013c15888bd1a9e35dc6ae8d531ad25544387968f1aa135761218da89ab736547568e990e1e370a6a9c22d03ea07dc20d936e917b0e441d1804f05623c6471b968f04ce3b54758822d03ea07dc1218023023a22f23eec027005a366a3dbce4108ae391a173c39107321012143cd5305aa0b4453f404f80060b9c143863f1e3238dc0fa81f10b12165c0fb86ab0c3e188430a80230fba1edc606852104d609c4027968f1d623b546ad837506f605f26add68f1c6e04746a9ca7905b62a3a3dbc0030fba07dc0fa863f0d56187c3108023004a185417382871e3238dc3db80490d0e114424484732d1e3ac46ae8d5b0ef61de49ae93d51aca354c6f48f029acb3cc47c0948f1bb9356e0428d5b00b23b9a6aec0010ef64d746ae8d9b1aa636ba6aecd5d1aa63c3477d951b1b9535767988f812a3637726a9d4e128de37ea3dbc0030b120e443ee81f703ea18fc355861f0c42008c01282e7050e38dc0f8839f0b2e013c18f87b7091214840be81b108a212246a98d931cf239fc7459367100a51ba6a9cf97091211cc6a98d5b0ef64e2ca938f1124d236ba3eed68f0fb9356e042800100b207147904d539b323b9c7728e7700b2314631e95768fbb04743db84890b22000c35687350b1217e426c47b780061a2631f93490d550b9e31f86ab0c2a50ba143cf191a9e000c71b82870d59032e9e680ca850f359c6bb828704e2099c6ae82c11b021cd46b2822d1ace16242cb8d7b05ce01241228d530a5213dc1808c5085cf18fc0fa81f700460b8630f86aa850f35dc31f8d5b2d265a443558689050e356c14d826b1b0235946ad8391073e1cd46bd831f05fe303a143cd5b0c7a0a6c11284111aee079c0f881f31aba0b04330926917362cec3d987b704ee030c05f87bf10ca1f741ad82e1050e094c17383db0762551ab49cd5b0ca619bc3368d5d1ad20b040329269262e0952b48d2690c7a00cc3dd88092aa2109ab44d68908b6115c78156899df61184790564f8056009c6c955718092593a78cc2b91e32395a9f3c05927ce51f278cd36900050ae600183a303ea0e440fb82b92ae25a2478c939d0562526278cc451298e5a44232846308ba3c62b48cd6908aa359ab44cd6d057255c4228845d298e3c72b41cd6d08c63bfab40c9331bed55c615c84511c6e55c4b40845d1ae619fca465681ad0238daab8c2b91c6e55c4b40c6d71aed55c60fb81f5273a38dc23195698dae3c3215cce370572517e36b8e60a71f041c08e53858dae3d7275cc05300aa374c9c28dba9ae71b5c79642b9857239349c78d731aae38dca2f8111004e000c75c895d26f219d474c80572d1e02146e787790f7e21aa75cc2b9271e35cc0fb81f5273a19fc7908eb9298d51c633986c69e333c0c4ae8efa9ae7000c3468d571c6e0ae4726938f28be044401381f703ea4e743258059010a1dfc43a8d73283e18b4788949f1e3135ce6ab8e37057239349c7945f0222009c6b9545f83ee07d49ce8e3700061a4c6d18d9b005a52846d5895d28e2517c6cf865900b24f9c32b54a18dae38daa2fc02d12ba51c4a2f8d9ea71f393471b8d570572000c34983a307220ac436b938f1b46364c6d5802b12ba367c32c805928e202143bc93d50cae517c6cd94998c920222a2fc0590cb2079c9f480850b961decb47935d1b0a12f4a9e538f9c6e1b5c7268d5705724e3ca2f80592ad638ba9c7ce37271e2574730538fa71e39faa46d37704f5521623e8515085d51c6084934f1d61517e33f859b0b2216242cb8e7d2ad61b5c02b80551e5a3a6470b9499068e09fa9c7d56b00a65a3c6e95373822236827cbc1111b1d3ac608781111b091c3e055810d098a523215cce3703ea07dc15c870f1a9e359c9ce8d5b2a961b5c9c58d7710e207dc0fa939d1ab618c4a0f8d691d6235b2387c70f1c813ae600184971d6b19cc9bc4de98a9206c40e281c11dca37c4024945e8e1f38dc00183a303ea0e440f881f7273a0ac46f48d930c6200ac75a887110ea) (ReplayFast.packedGroup 6 0x3e5c79a470f809e000c028818d00f601c40378e5b0d1a130c43380071b1e19640738027010a4fa43bd87790f7e4f5470386590886172c2098e5b0d1a1acc0f3885f295a14e4387946903223e5c7b295631e523c52387c6b31cb638a49bc44c39cb61a34001807b00de01c40c684c30e1e219e7928ea51c4621847cb8f748e1f063403d84c3000601bc0288007009e1c3c3e2877f102a021400087dd004e00a40d88d9f1b16361c4588659295a368a387c18d00f6130c72d868d000601bc0388f970e1e3a6470b94311e691c3e001807b00de01c474e8e1b10c23d3a261cf3f08ba3c7203dc18d1d0601ec7928dcf1d8a367c72d84bd29621de43df94631d324f946b944bd88a2118c9c68efa80f706340018051000e013c387845d0cb201ec03a84bd004e02149f487790efe4f5443a88671b8e130c36b8dd8898701d46dd86b30985219e00180751cb6131426193e51c49130e32c8051049e396c00a885f295a38a4a5d886709864de47ae4867849e38a472d8eff1e8e3d3c346886729463d2a261c24f1c52001c72d8f2926f23c3225ec65908ba396c0f38d851b1652a43bd877926ba4f542208443295a12f42618da31b423ca43ee953d1b3501ee32c845d000601440038e5b00f61f740138d971b0a365443588830f8a36ac6d088150d1a3ca42218f971b4614c46d9407b80fa000c03d845d00a2013c72d859b0b2216242cb81f3010a1de43df8d5b1b8e370ca26946927220ca434681a91d7a3e5c6ef4ebd810a1de43df93e70116374c0e98dc89ab711740018051009e02143bc93d50f7e01f403d8e5b03e6523c6ad8ed91d221a34a3483291f2e06a477093e701163b340e98ebc9ab71174a3186cd1ab5375631784268e1f000c0288007009e396c7688da71baa009ca9180850ef21efc3878e2300ea3a947b9c66710d11c3e7688dd51b4e000c0c6807d030a01ec72d80072a461c3c9f28f6e9d0706340018051009e396cb278dfb010a1dec9c58e831e4a3b146a988531cf53a0e001807d04f6097c02780512c9e396c0c68dfb010a1de49ea8e831e0e546c32a956b1ab93c1e9bc8e5a9d07000c03e827b04be01d402780512c9e396c0c68dfb010a1de49ea877b271600547688e831b4e375471192692aee1c3c42f8f070c763dbc7ba94e51ee537ee9fc8003000e37eca4c845d2a473d5c79f54999e4a118c77d94991ae53d5e22e845b08ae3d5c7948f06aa373704a478e868cab37ec7628dc71da23b6432a94d9898a4fa20c6c00300fa01e40c6827a9c2711a4a124dff9da2118c76048bd8cc2513412a82c91b8d0636001807300f201dc028804f00fa396c13e818d1d6a24cc45e8ed91d823a446e38ed11b2e118ca9148bd917a37fc6ec86d71ba937fea5487790f7e37a4435952b1edd37a67528d4f8dae3ab2499c469271922f6228938d0fba53646a784631bd23a5470988bd10d637c43e2877f1265353ea6c87dd1b4e388c7528d4f1e0e02ac2308dfea9b337542318dca831b000c03c807300ee0144003804f1d9253646e8845100fa396c79f968308ca386c6d08e9d2bee3cec01380ab057e145c0c68df70ef224ca6ffc18d1eae1de445e89331bfd536602880791ed701dc0398dd11c36368474e94a9004e02ac15f8f6aa95352c46c7545da6b21cc29f7ce9d057e37429f2c67526f14e6e6ad8e909c17220437b48138c92106473f8465045e166c0fa85910b12165c0fb804b0f1a008c73e80750cb2382c0dd8533295a204c423939b086d4f363ac8740a73b502c001537385921314a6c8baea6df001c01d80029acf07d40fb8d66a6a70e442c486ad0d56191c3a0534983ea07dc30f862100453e5e33886ca9f17121ca544f818382221a3cac63b06061e527b5c18d0ef1094615f81b9065e0cdc9fa82509ea71934a424f21a62e4f4a78cc45708811e360fa81f7045e01e4011475d8c7a00e4303d3ef27a50636113878d0f7e095412880f50c0e06343ae4f098aca111a781cda926fd3b962ea82129d63001c0834e7780e2041a738cec91e8e513474e409d9e5a3894756809d1eb938ee2d983bf0e61387e98383f89bf73b4422e8ec49bd3118c2328f0293234bac53348bf8aaa062470f48b183ea07c4a2e4005800a055a422d35129690ae622d8844813b06ec29993e4809f000c71b8d8f021a04446df80671aad000e001804f1c9a38dc6c7810d1bd1000e02789910146027471b83a303ea0e440fb8003004608b415882b91169000e726804f132211d40018daf014a028c24684511c6e0e8c1c881f1116222cc6c78e411cae391c31788bf056237ec06488b8917f0e441cc826504de38cc2028e3b00ca22fc1b082569bf738bc7208d7b807218f46bd92689bd33c246df4ddd880a0a1a4c8c04f1322393404c84d69b0337746c0845508be3c826eecefb1e0e11647814d819b023c924c8c1f503ee26446b3c6110c26008a4c8c003009e0e8c0fa839103ee3774011861f132209cc6b3499183ee07d46ee80230c3e000c35581f703ea3774011841b1b52000c0278e4d1b5e38dc1d18391056209946fd89911df63a549bc8f0d1e120b046f48dca9bf74de420d8f251d4a3dbc78482c11baa37a6262899a9323106c6f48f091daa264422a8d729bd336a49bc4ddd80060e8c1c8822d0c42359a6d7c649008212042194d9389e228b24b5c96b1c81)) (q (ReplayFast.packedGroup 6 0x214043810f0a3e07046e9481381fa396c03d88130b124da443548838cce223a435c025000e5a3c6e8886980ae093c08780850ef2219e3df8e708b13001c001863f09121622409c0070006011c31f84510986162660686150d56035426b44c39dfe115c78e40fd800e000c03d8e5b01fa0b1ca358043008e3bfc6fb80471ad2015c022802509861dec9ae91112a723cea261d4af1e7503f603d8007271201ec07e8e33098609ac0038003008e010c0228588900318f4a8a459b8b36292c0a58a5e8b3705540a78a448b133bfc6fb91111dd6542c79d44c3800e51aa163c66d0c7e0646239868681fb001ca4e807b80fa396c03d80fd08a2530c6ff8e5708ba118cb418efb0322001c022948c8323106c72d81f103ee1e34a0580e31d2a045c14782af0cb6372c73c886900564c5c429418d845a011401140fd9cae01ec03e8e5b03e207dc07e841b03220094016802b00521e340c680e30b3622c20c8c0fd100201ec07e819108360b1c3c680472ad23b02163c07b01fa06441638e5b0986166c7a386d71d91130e7608e950b12015c7608dcb021e130c042459b8c9254fa261cec11daa166a163ce5b017a079c0f881f7000e014403c807301c6502c40982af0212384c73c80851d2a0b1c6e5419181fa01ec72d81f103ee130c0c8800700a201cc75a940b01c6042414782af010a1d747398c510b35204e76488131d39064607e88010321204e6e8810f2d1a21aa400ceb51cb5064626180fd083601ec03e81911d22015c400804504f520060fa81f103ee502c01180e3021208b4147875d1ce506462c48ed50322014c2cd870f821e02122cdc7790f7e515c6f4458981ce064636b8190898703f403d84c31c6e166c03c810f0b11166e20d878d008a010c03c968f0a3e166c7648655821e37422cdc10903e22574070828f0b36014c08794411d99166e6e08a731ba5147e6f6810f1b6d130e03d80fd08361e34021867b1cb6130c6f686d726f23802261c0fd08361e3403d80450c5e01e403e81f10a3e1dec9ae938b0852538440084c32d1e166c8888853051e554a2cdce5b12ba39fc7b088530c8e0a3c04444c380f2106c3c680450c5e130c03e81f126ca09fc1b9859b1ce63b24766823d08e20554563459b80f21b5c9c28f4708e24dda28fc67b00f2021400081c12d1e147a2c4d4a10321147e0298eb91ba106462cd85910b12165c9c881911e8d130e4cb814f04790b8602b8e32831b39e46f8864b055e0934189827c81fb01ec72d818d0d1a130c07e8025005a00ac01488671cb607c40fb865501c60abc8888e791bce192421b8f290a3e39fc4098e8b05c24fac43640fd83e207dc07e870f02120372387c0fd1cb607c40fb888300b202143bd938b01c61c3c14788530ca91c3e02c80850ef21efc3bd938b26ba396c34680bd03e216242cb81f701c60a3c15788530e1e44441708e79045e19d420c8649086e3ca43538813277a1492441ce5b03e207dc78e940b022e038c6e7828f055e014c73d80850f6a214a07ece5b0d1a220c0228043000e0a3c06a80fd2716214c71740fd81fa07d40f9877b010a021c08781b1269e069c6db81b31b7503f60fb81f300b2014c07e8dce910701140218047017a07c40f980e10212220c3bd80850002016402b805503623bec6fa8e7b1d32385c317833513e63b9a441ce5b2716220c6f88e790c6208f435583030c8e3c42441d35d1cb61c3c6fa94e11e62191c355470f83ce016432c808527d21de49ea8d4f0885130e72d81f103ee3b1402c870f098602143bd935d2716220c0718047008650d47608ded085253842758edd28964d4a441ce5b051e0abc4298e72898707c40fb84c28e1f01640f881f702121c3c01280dc8e1f04240f881f701ba042432c80bd03ce07c40238045286a3b0473980e1051e214c3d987bb27aa20242208443084e12742e5953c831b01ec0c6810911063b1476c80592816009432c80bd03ce07c402380451d8239cc070828f10a61ecc3dd93d510121c3a441c1090b3616442c48597021e1b5c9c8940b000e4d3a387c4410886130425d953c831b01ec0c688831ae6396c0f881f700b219649f480850ef61de49ae938b27aa110c36b8d510e1e214c14780e29a9f172c3178d4f084d35462e580bd03ce011c0228f0d1d0e18bca948d4f893a54d232ac1f103ee195406e80e3022e22c615791109107396c012802b0dae1c3a433c59b03e216442c4859703ee12f473e470f83e207dc25e8e868cab07c40fb84bd1b8106360c6807b1cb607c40fb870f0caa130e01284c28e1f01c47648191822e4d3a0c6c07b031a015ca2f8ec51db2220c0c88dc6898700ac73984bd855e038a0c8c1f31d92045c081418d9a9e3a4203dc00300f601c4261818d1bd23a420c6c00300f601c42618e5b031a12f43878191004e35746cb41918cb6000c028804f010a1de43df945703220b0476286bb27d1064600180510cb6013c04287790f7e52cc9ea877b00e201bc073800700fa396c0f381f31e5a389404e841327d2110c2e585390322040c0938f292ac63c32387c00300a2013c7688da71d4a3dbc0138d50897b000c0038dfb097a548c79244bd88ba12f2261c18d0006001c72d84c30e1e37ec7ab84bd1e491c3e03d8e5b0d1a000c0378071031a014402788670e1e367c74c8e17004e02143bc87bf2862) (q (ReplayFast.packedGroup 6 0xfd4b3f4d518b620fe43ce967e9a9f4e34a6182b098a30824b3b80de981b0ffc10480b102c12ebe0b9820a958f0fa43a44aa9877e16cc3af930903fa57549904a958b9a5692441c5b111052a462e385e094f30f3caf54a7381ae589a52fc5c30b4e1782527cda51b461672525c39707160aca4cbc3cb040d0016055802f000922fe2e78189042122f62f093af0e9122c62a5930a911f12742d4857e910f16cc0ff4883818607fa434c24104fd219e38b8d12907f0114157824c9027191cb4347e3805a18bc44386590c5e507c016887110de4d749ea84290a9e195a107c5d326fa083a130c261043d1f762e584df107e150a3dbc02b0c62221a3c6c05728ad19569ae938b0fc5180602594f8890f121ca4b4589807218f4214451f80d204c40e481aa898306240c58bc6831b07d40fb818c897b1cd42fa875085c3363c0858dbe83cf0c0c11e40fd8c92521204ec06f035d01ee0378106809f01ec0278d56812b0dec13b406b9c82394c2298e46809f013c9b7808f000612f4726404fa6de4e7404a80fd1cb6079c001804f00da01ac0338069013a0b8428f8ec51c1e3b3426085331551147e07e81e70006013c035806705c2027403680691cb607cc260851f0126293a28fce0d057e36ea260cd811b5e1302170c06903e62a4454a8a6d012622fc524409d83ce000c72d8d65013a09cc170409d80d601b47628e9111620272170c00300da019c035804f1daa147c5488a95152610ec6a941e7a6de502a07ec1e701fa01b423c936f1e05048605381d904f103f603d8d571c9a4dbc09080fd1cb636bc25e82e1000618042c48e368c03019c6df458980d625ac71982bf011e2a42261c0651105048603d8d570242025400144c1a7de3b22090c03b0146502a07ec07b01fa123c6ab40fd9cb618fcb008e5b0c7e4f3c72d863f00f6048407e81e700ce3b5426084c3011e147e02783a3072229e413982b08987013c1c88399051e023c13a8ddc898303f400381e703e207dc260828f011e036a260ce5b01fa001c02881e7097a530c0478e5b03e207dc06d82af22223bfc0c888670f6512f608d940a83cf01ec6ab4191807218f49e940fd80f6396c00180fd007616246b640fd9cb618fc07e41219ac23b1474888b1013a000c01d80fd9b521a1a04ecec500ca3b640f9806700d2371c45e8e0f098a0b243e28baf102a024c222818915d901ee72d809d00f603f43378451287503f672d807b013a11446b28e5b01fa02740c8807b097a130471b81e705820482260ce9908ae3a547948e9c897b5a2419a8e028243396c07e809d0322079c228807b00fa12f426194c328ce000c0278051098204840378e710f8a1dfc28f80270052361a28fd6811c3513060f98103152637442628f1c897b396c07e809d032201ec19a87b685c30424a05804e83cf3cb422b845b1e1a3d1c7948f5c832302742288e5b00f619b4a1d409d9cb601ec31f81e7013a19b40c841e783ce027604e8e4683cf079c07e807b1cb6106c3c6947f098212f49a7810905c2390420d81f703ea008c11681f101c60a3c30044bd883603f43c684bd00ae014c6e144bd883603f43c68e3709824d240f3807b1cb651fc33686cb097913060f3807b1cb651fc20d80fd0f1a38dc0288073097a19b49bc44bd8caa3bfc738802d2d19079e04e8e3701fa000c0278051002e3c743c68f6a813b02740f387dd2c9e552403d81e7013a009c0148d870fba519c6d18059009e593c1388d99038a00043bc93d528c236cc335877d108e1efc72d80031c6e13ac2ad85331b1601bc03a9379111d079e04e802b1c5e396c07e81f103ee12f204ec05901fa01ec72d81f103ee027440981e7066a502c08b80e302120a3c15780850ef24f54a8d875d1b96523c78641e79026027402c8e3701fa01ec28f81e70caa02143bc93d51ba2523c7a341e784ce08bc05e81f503ee07cc03894090046042420c8059010a1de49ea877b26ba079c7a38eff2222197ca94863d27d2110c24e84c12a69147e02c81f310d2040c08480850ef21efc28f48699ba221a474e481380f64da472d46018eba38ba04ece5b00f64da44098059009e02143bc93d50f7e000c71b807b013a223c03a89970c02197c6d5957704ce546a4cbc059010a1de49ea93e90886265c71285331e8e12247ae4997898a37446dd84890a66374a04ec059009e02143bc93d50f7e000c038806f1162110c04e944d1d3a383424485331d410276001807103e6040c037843900fa027424481269163197c3338eac9027396c03d8d6500b2013c04287790f7e38dc31f88132c02223e21c939b1daa55e2409c059009e02143bc87bf000601c428fce61289a38ca19ac47f284903f671b8007000601140218047004a01ec72d80fd1026223c458899704d60cd402c8a4b0a3e06fc52f808713e61de49ea951a94bf3c346e5810f0105147e003800300860094700851f1b6e197ca6c4a4b9de63724435c65f10d527ce40081bf28721eea19acefb1bea39ec6e78ee70c7a043c19a4997800e5a3a458c66f000e000c0239689181a130a447c07b102619bc7834813902603f472d807b26d2001c00180471d2a3a6422b80251d5a5a3c32f8dc310d7043ca6c481381fa001c001804700f6396c127805710265a249b4968f1daa21ac3bc87bf289a09543338f2c90d7001c0018043004a) (ReplayFast.packedGroup 6 0xbd439655af85924712ad2c3b30e61568631d93d2ab2b3f9c7f484591fc51bb633b86ecab1f0a0c1da8782ab1b1b14ae855838d9a19f2abcd6352cee05faa7ac3c529e930be6178d2b0d3a3122617c699185d55a62b192e2aac70f441d45553860a1ea2aa8c1cb043d551e89d913d0da644e2a9ec693056954e61ef95a0a91f0efca474ed187ba3b423f2c3e30e9a1c5c0c587e4aa6b0424707552b876254a616f92f4aa47006400580dc860f1bcc2d5814f060d546e1f5958c8e9b17343a65515a94222646ca4dff877e37faa87c363270a368a6ffc89d114a0c146ff5507845a08bc13c54f9992e042436684d929c20b5c90454e585ae44f2a70c6b90d6e3222a6cc03b01b952fe30586c8a6730fb499c428182920d7c14054bb83161daaa58c3ed295f0f0c20454a98b62585274ac66d0c4d356eb0e8e951ab54ca6373966f0e350c161df83049d0f0f7c35c85cd281d1dae1f187170fca2a520a8c14302a21daa3f9c35f19bd1cb63f988970e591f7e74388928f3f191415a43058ebe4c24994830126410a066d1879b0f3e1e943f587df112e0a0418254a1876e16b40aa81fca93b1fe4a4cc3d707f1525e01e8178860b0c1439882350d260acaa47d30b1132377a6f4c3e11bd152363058708a90b0f8caf2547f8ebe07f237cc6410e111bd666f87171a89180e37c86030de951be1ee95e4a8d7004400380dea8cb17541f48210a8bf0f3438185bb0e893b961f48ee4a8af11446cc4e8b9d16341aa28c6ad232951060c5818717dd3b46768874aa84758a41f485d52b810a9ea1182a68e9b1c5c3a641a383460684011543b800e04029c8d3911ac950e6349873ea86b0ebc1fd4e7f818a1a742d4887a8f571c0c73f41c78f561e640e34a0b940e282c011541d8b9a1c5c54a854f09be062cae34ee19dc2325c6238da71a7150561f78350a8130f9c07686c50ba212741654f1587de3c526fac2e91be91ebe14187ae854b3a54152424582d609129fcc3dd07f54fbe03781a4a7d7011ca0e53e9a64e0fea9f3d409000e50729e2d32726414be61f692f88f5f1aec3d753a78eea228a9b3c3ed266d3bee0c281c69dc33b849b382df1df54e6e0768112a7230c5cb1a53858f3a0fe226ec4dd22f921ee16b83e70d7221ea9bec5bf2c6a0c5c3a253778ba256ca9b7c5ad0762052c0fe53679a0e3b861e48ee106ea10141ba83c9072a0e5caed840aa6a70f241248f2c8e030f2438086a50e7d4d2606181faa6170efc4415269877e4ca2770cee11a0e44761ba8f758ea2102a766c3e90baa3b34b144f6b8d6e466a7b2c45520093d86174834e82e30f240b880d90405389671282b09ebb222c97f8a949eaf447484282c922793d3e383831e9e970e741584f478b9e0fa454a81951d993cfe1f28f189e7746048c186d322fd3cd61e4824902e20c72798c06903553cb601d82b0888b1aec2224f2587da4bea78ec4510d013c6635c8e47260258a278ac1a32be93b867708d489e2317346db4ee185be3b82786c54f26153c1e14582b29e070bac098831c9dff0e74192472f87661cba77dc75922813bce05e8eeb84820ad23d6ce0d01d61eb2122c24506453b9e1d888829dc30ecc97a8d389dbb1744adc4ed9808e148a76ac3db1c193b466ff88a49d9b4c041084ec9846639ea762c899110d3b06394828b0751391e2ea8e469d7b066ca5f4ead85a63ab275cc1972bcd3ab608190849d4b16cc3984ea187ca084a74cc5b3077e3a640fe4e9dac3256547004e9991324c8274ac7cf0f41388e98780b11c453a460af817100453a2e66f836116513a1e06188232c293a163ce83fa9d074c1c1fd4e7f8796505273ed307042538062d786a11c012c961ec83db17652b66592819515b1336e1ce838f063d2f160ad802295fb2bf466d8189178930be34d8c2e9cf70bac01147afa77e0f943d74e79808e126a739c3ff0412010c06f487f85b221fa738c24104f5395e9e291349ca7106420d84909c8f03a41094e338c1e182c38f4e2987524cd414586269c4b0a240804e23843e4c3c03781009c37011c21b4e17803206aa707c4d922f9383607585d304250c2618483a890971bdc440884a9c070b4c9d34c0d8b7a3032700c0c52c29374e3508dd29bff1ffc1fc4dfb8ac6590a43fc3b32c3221fc44b83831bef1ffc1fd4df587de0ea26f8c7cf2c8d37b60c281de9b030f2c6c04de9832a173c1084de78d321b846efc6992c453776123827e9bb316ccb2c4dd7a65616cc44c96589ba703141524dd18fea1f426e7c3cb07fd1f661f387d88fc711543f1425180ae09426e5c3b32cf5372602b8dd69b8f116c7424dc388b64f9a6e0c63d2a1d36fe22a94509b7719342174db787ce57fa458c5c3116136ce3168f7a83cf18ec0f34dab80b23c626d4c0932c99369e2e8966a9b4b0f2caee4da3876e56da6d0c02726cd367e1e495d883df00dca8341ed80ba5192097c1ed025d02be0f780ae894710542514d9b8776356a563c5d5158d2a561f18a94910f0efc4434d99807254a26cbc0652af11d9e31f87669b2b16acb034d8b88c251ba6c3c03729c11e1603487848e670ef43994d85879e563a6c0c5bd2b5d217e031885e9ae70fb49d54d6d878a081a41fc64b107d180632686009ad30f1cb124d658b7e594a446c04d11193586b0293af25d135762d185e29ab716c4b3f4d538b62))))) (q (q (q (ReplayFast.packedGroup 6 0x1efc39494e918b23714a3182c128e2376a6e2c7291b8a0b0ca388eae98b3094c62c8e9f88ea3a7aa74c26504de0e841cd835100d253a405280a31c2e0402a74c26504de0e841cd835119913e46132827310de3e447698e930cb61a04a2a862f1dae3b0c6d78eca9f2309cc132826f10de221472c4eab8c161c62709c7290e4e08b420c86510c4d221601f87290e4e08b4442841b1d56194431386730db21b5c7be8e131e913aae20d87290e4e08b475586270ca619cca748ef18dae3c3a776c6d71ef93aae325864f1dda196c36c8eaa9ddb1b64a5a8f7e910b5c6c776971f1de25c74a5a86d9110a3cac77e8f332ab63c8c79c84bd1e3d2216a5a86d9110a3c2c78987290d8e3c6c7808671097a3c5ca438f04910b0194a5a86d90c5e556c442851d23263d9c7a88f99097a3e42778c7290e4a1b6499f86a71de15c7e32c865b1d355c7674d97111d2d3bb601f87290e4e08b420c86510c4e19c477686d91d5636bc74f4eedae3a3bb436c971f290e3cac6d78f1eae3f464c6d78f509ddb3bdc7bd862b1dd95c7636c8f3d090a10cab8dd71b0dae3cbab8dc6d70db23df4b888f0f1b5e3d22776cef11b5e3bb279ecf591b5e3cf2261c2c109855c66317862d1e255c5e33381ed2e2b4c5c0c856f9878e5be2b89c29d27a509861a38260885b1a642164ab18d3a1a6c55857118c5e1154a0f570f878a080ab86c6690cea09eab85c6b927655c261ed85c9276d1ebe07987ae83071fe43fe875f261220940c19320abeb175c1f6821e8f8700b431a8428847f18f411f46f7853a57d2302c6050ded1e2e08484d68f1307b43c4878b0f85529601394a4ae0f00ac042570580ae02129fec66727f95c0e17f92529d0b3a14973567facfe582ab80c5b50a415bfe7f084531fc508fe11f842aadfb59940fd56fb878e1cfaa5cd4b90bbd5be63a78740a7db4fb410854bb85ca52eab7bc2db28695bd61e19502ade70ecc16d869b2be650d21fbc2db07ed5bc61ae83f6addf19b422348919b2a1bcc44856ed876e07f2b75c3e72d55401e803846308ba47b29a4c5b1269137ee2de8dfa9b8f00ac6e3424586f2091275cc15d1d713b761f38edc83cf00d40f35679876e59e2b74c3a3009e1a4c1c882b6a9c700ac888429180ca0a42a2ec06f29c5503e1f1940e90ef01bc43b4d538776354a216c5a528b9058e216816300455b861d896e0adcf0f9c49b53b18b8e4ec42f056e595ca154c62156e38022001c071486790ce3322b70d38503fd49fe321927eadbf2264b0c56dd87b622fa97ecaa9110e0e7497e4ea181d23a82b6dc3f107515a96008800701b5576633d8626a0831724b2f4f9f90b2178a7cdd5d91f363e7c0889040a0475a948455007a3e6115c8ff4ffba4823fec8039022adb33fa47f084551fc55b5e2c985850a495b561e68744acff59fc45156d3895a44c2b68c5c707ba4edab67c13502f55b1e11696c6ad9b16fc3a256cb87ba4eca05bc0b70751058e2738162a497118c9254df583e637d26a8c3bb1aa15b2674883fea4ff011c21a5259876207fa920d24124b2115c93f56c784620aca803c455200d490622e846324815b162d185a119d131f62d185a118f95b0e2d285a114614fe61d993f8ad831a4c02756bfad7e2d041698b3aad7f0b641678b4ead7b4e3421787630c9a0c8ab5dc5bf269a02c462856b98c8610d2b5bc7171a095ad61d883af16915aceb598b050aa633f2b59c5590a962c1ab58c5a70b4616845bd56af97da152c5f856ad8b46168450256ab8b8e22f2b48d69122691c1629185250e0a10cab54c1852d2555a61bc816f2ad15a7e116969ead4f030c597416385d6058ab52d135021e3f02ad4c5a50b4e168c5c145118a2256a2714c3c91c512e462d285a70b422e42b51ccef1846366c5ba56a1814604925e2c04317895a7e1178276ad3b1d7c6cd5271a4e24a8c22e9014ad37192470d4f9b821e04347cd569987620ebc1d98b4aad2f422c828810b1f815a569b2827aad271724b2d82109cfb03140608b32861f0f6c73e4309861e0c22b27d64f164e152c5915691a0a204447e0568f873a0e3c1925659acb23412b46c61709d15a262d285a317c55a0e2d285a31a5933c62d285a319e139ee99a8e7b07515a060368124a2530b0c15f9128acff20942f1567b8c2e182c3834f4f845a08cc7a753e987664fa43974d77848235da7a7c6250c263d3ab35c5c907b659762f187a70425348e2d285a30b42348ab2cc54b1a01594e2e483db2cb9593e2a985591a7d59362e185409c2f004470b4f0384823c0ab21c5bd1b095896a5093ed1bd108361f281eb041954f66cd879d28693a9631186110e191f36b0e87cd1b6d356e04f81248fc3032434e8d5a867b0efc3af9309110e3a9405e953c858b36dc99e8dde841b4c143f087eb041a0b1419e5623a67a1cc2b03c2e52b1d2bf6103870c95b32b6457e55ff8c9e1c224f9c02d13e557d604387b527a557ae03781a6abbb192c126409da7c60272a20d3e327dd2b66a208ad8abb703640b28202abb341347dc810b210950ee004943aabab09e413b80a50d0d57062e880ed2b1956761db85ad2b3956e62dd8520ab6f039cb3655b38e3a488a98ad31515294c9e1d9835d1b2a3a1e99393d89c8f02f443d4baf85063a1a3a6c5bd079e03645d7472d87c61d3217ac3e71c8d0a5e1da829705fe) (ReplayFast.packedGroup 6 0x557c0e68df8908b21146da885f1b192116422885f1ece557c7a84c59810e02140d881bf03720424088810f0dda1c8c422ce212abe3872391ce17035604040988db88ddb36249cf8d8c8b330e9c25a87290e4e194420c93f704c63afc36b8ef4896b0e9c1318ea7096a0e9c13185990dda1c8c7ca46ed80b21c9c392864f0dda0c6c4228dc50ef64d7438384eb126521163f1802d08ba196402c81bf1a965c446df887110de4d749ea89331baa195c2d484df09fa12742e595108ddb1c9c39295fe8b3312d4789864f074e3b0c39386d91e161b5c787968b2d0d12d6721859908ba016401689331baa13bca51886f10ea1dfc042845d0cb201649ea84410cae172c2d48d4d1c72044424e87ef103a1b6425a459988ba196442243a7874e38d2261c83f024d0e9e1298d590986358c6af83a70f7e21bc2cc845d0dda316436c87c50efe015ca5287290e4a35fc6d98db11b3a3dfa6bfcd5f074e1efc437859908ba015c26186ed18b21b5c36c87c50efe52946bf8d8b0e3a19c41b58eed107e36b26c5c7290e4a464c6ce8db49aff1ca43638ef71f0d3166b888ec28ddb357c2cc845d074e1efc43784c31ac61bb4a518ede8ddb130c6af83a70f8a1dfc3df886f0b3211746b18057294a1b6462c886d1b621bb441f8f7e98b3357c261941f0c5a3d8c3768c591e9916661d387bf10de1f049ae8d5f098635fc2cc8d631b9a3b0c7678d8b1dbd3736b8c955d08ca118c36b8e18926718bc23194768b331c9c3928dcd0b3224ca6e6c65b1e3a4e326bfcd5f1afe384c6e6847d271937367658f1f0ce636f636b8f489aff130c6b183a70f7e21bc6af865b1afd367632582af0d5d35feb8c8d7f08c61a026bfcec31dfa3abc77843a780ae357c1d3845108c611749c68ec31dfa51347578f0e98b3223402683a507263162499c62d1e9a24cc79943a789861c9c39285991abe0e9c6bf8dbd00ae130c6af83a71c7221d43bf94a5289a518c32d94b3065237346ce80b11bb650c470a806f02020424a3a8085005237ca6edcf0f0e523e5c78b4dbd9abe0e9c71c8d7f10ea1dfc3c6802d05ae5c126bfd7192ab9358e39387250b310e9e71c8057289a0e9c3668f488ddb19443948725062a09043578f7e8b330c54aff43a79abe196ca318057289a0e9c43788750efe529436693d50ca2376c6d6955f2a7e045c0588f5f1e5e0404a56806f1c4d0e9e02b944d1c26194402684191abe130c13882530e52166439383a70b1e161c392822d0db2358c33886ed1efa3cbc7948f5f0d5e21b473895ff1f05358e7098d7f0ce6358a6bfce13126619f26b1d5831c25357e26182711cb13166aaf8f29056d130e261825304f9130e6af8ea704a60e6c1d084c30cd61a0c334835118b21c8c6648d130e2e3e6262cc3a107360d4411686451d2a3164aa08d631b7a3cda6b1c45b0e4601341d2839307423da47aa94670a2a0cd4a9b8321056e223262cc7231b063ce2261c22d0c8a3a546af8ea70e521c9c1cd83a11c26189c2618e9b1dee0d4462c8f368987358c22b8ef709860e841cd835118b21c8c75d44c39dc63adcb4584c31f0d35c6a1e93fc9ac71c9c6b187191e2d358e7748e969abf3a7c7538253045a35c43228eef1abe358c1cd83a10cd619a41a88d7f1c2235e2777c7290e4e189c7778d7f1def1c9c38c4eef9abe3ba61cd83a10e220cc41a889d69d2b1ca4393841b1d2937f60e281bf1bf93ace336827c9d4f1c8c77c44c38d6e130a74fc2530cfe09f271ec65b00ae21bc43a87bf27aa1dfca3484430316371270ccf231e0a3d7c3398e129b8b118caa24dbd9d8e3a6c7088f2e9b073c6c22b8d8298b30cc44eb472387260e6c33bc725080a1d4a129c26504de1c8c12983a107360d3c38e42538e4619dc129845104de09941c9839b0e4a38f462c8dbd1b8a386479c85f5080a1d5a70cc4551c8531661d0839b069e221462c8f231dd23a6c70c8f37065e14d466e4e3d84a61144a5e4e2b8dae398a391c25308a255ec3914e1186620b04631472384a61c8c33b4deb88aa39226e2cf1f08aa3c026dec03f0ca210ca62cc4591d9e1b6479e4885910a115422c8f04910b3c8c22f8efc8e4739242288455271a390a33bc2731cb1094e13986770e46094c79347238cee09cc7c887bf04ca3a9c769806528d251341948e3d28a63dc2129c27304ca09bc33b8ed308363e443df8eef1d4e1ca42cc83a70b1e161c1168eaf1ee2198416082530e460cc43768f768e473dc4769864b0daa3db233bcf910f7e09bc132872907360e8471c8885069e37ac32d94631b8a31643938e111b7a019c74f8e2b0cee38640328723289a19c471346778cee387423a83269d3f3884198948704a6386416094ed1c4d3716a31865b1b8a38446de8e9f1c560cc4a3482531c320b0423c95671c4d3a7ea1b8e1900ca5134a298e269b8b196c3948c5980c2544ca18944d1dea3e5c77b488584ca09bc71c888510e24d7462c86530cb63714b8f4c599f2231646f58e3d0f7e52cc194871c9c7b09bc71e8f910f7e022c7354deb84ca38d26e2c3a1073609941378dc506a2106c3948727045a384c3138e970c9e3acc6c3851f1bd5371674f94d098b331649b582651b8931661328c591b8b39240328e3498b309941378c591b8a38d2757c72928e1371671e83311cd531661d0839b04ca09bc1a88f911c72)) (q (ReplayFast.packedGroup 6 0x3c9ce49cf8d6e49dc95292b5290e475a4d6c6b72469252e7748a4285c34d3c1708d5691a7134c05184929193187c30c86c71192390451086b71d3e2862464ce4114421adc20d841911e2124c30f86190d8e1844007801d0d4e28549579251095a41ec46480a301b9232634e898729a6578c4a588d289233cdc4e788c90c3e184420d8419092227d435389ad13ba27bc34c8e5b13c2187c30c86c70d6e4b6c7be8ece935b37cc1ee8e41142a288424e86b726ee03b44d64df39c82234a6c7c1f31e3d27d646489cf0832106c2488d8f0d6e27d26c7c9e1118a0b7c50088c50e4a003c8a08ecf03e2502c6c780c3123927d630f84190836124430c86c70e4a28624e7c41b083223c4269849091e33c4c30f861911e21c944fa86c70d6e273c50cd19b1cc23b3a4e7cf131da523c67898e4113f9232646488f10815255e34c869b12dd252e34c8a2112ae127435b83e901d64dda478c8c911e2252c202839907363b3a4a5c39107263b3a478cf131ca52326789841b0832232424889fa9193106c01084191e6e125c269837b06de37cc00b801d2bea03fc38e8f5111e2273c4a588c914323c0407590809ea3106c47c84c11e9b36e48714e0b9c1647f279bcf1313f53cce90091a5054241a2789cf131e6e116479984510c32184420c868722a93cde20c8f330836453a799cf1308a6117c20d8ec322c93cbe14e81909e4f0a74b8b4f1f8bae167278bc58107fd3c4e7898ec322fd3c4e78b84191e253c5e20d91629e2711548a94f05a3e2115c8fe4f01830e062c4a54effa482116c232846124853bf622984591ff908fe01c823e9deb106420f95b8937313dc18189b89de3117c8044eefa2a6458c22b8fc29ddb28142ac88ec9dd313c44964e419c82187c30c841b0af645c48b086c722ee3a548bd853110893b4e30f86190d8e27d472ec6b722ed394e72989fa9c83397403584f11c82187c30c8ed31d9e27d43638f6a9da7397403589f51d3f187c30c8ed29cbb13c4720861f0c32397448b8a010b723a7c769c6c70d6e398a72ec72b09e2390430f86110d4e1a6472e4ec7874a094c1594e9f8c3e186436384d30836005c20e841f003a3b3c2ce916f2336175c26280ff212939768ca8e5d1d9d39060f8892c80d7106c20c806a89e3106c20c84f11d3e01ae7208ed31d8e15ec0354ed38836392422a8ec31cb13b1e763841d083e3b3c76985eb0be21672769c41b1d8636c2767c41d083e17b42f9859c9d8f390420d916f08a615ec8c34ec5a62e549a761c4511d7f186430886869d37118c7b24e978792090477f9332913322649344e4d85d20f24b014e17adbe366a70ac2df07f9293e114822b0f05231e2d995f11c7513c674d8a3b09e215ee70a8e4d1c9e39e48be44f193f6231c2699171149e385c0fc8021001e27ec463841b0832134c24980a102f615ec00b84f111de503485f81b7034e4382527ce170af63a5c2788a2c918f385c2bd8a4f1d2e13c44634e97a2e217cc8c34a4f949e3a5a75bc0eb1dc93a5e70b88c7918e2812527c00f03f2007406e857b09e23a5c20e841f149e41dc2f6907e918f523c4634e1793f63a7c2af8e169d4f0f04554c2e906d22aa274fca3b1d37283c2bd8e9b10b21d7c9848887095a38ea74dc5b31d3115ee7208a3b0af6283a74cce210bc53a5e74b88ce8af70efc2d9842d1bbe1a642bd95f09d2f030c5074e419d2e384c20c85ed0be6390c720932e9d2f10648a84e958c32188c38c4e798be217ac9974e719c421782713c3dd07f138862e28a1c9133226471d4e178832107c2da8e170a4638763788e19827a3a6270bc419083e5c0270ac5f51cda17d42f485ef1cde4cba279cec51c7513c627884f31d31384e20c915e9c2300ec73c44b588c618bc25a46f78c6e1bda705d2130a7e43ca6fec60b0c2a1aaa6fcc0551bf11d963df93d50eca52ca303c0590056181a6fcc02b0372021a6f9c1cf1e6137ae80396d89bb70ef434d85a50e6137561e28c0c9b9b570c38e4db19b6245c26dccdb921be14d48b64db98a6614c48744db58a4657a42924db38c6e5c4a6d8d17308b245826d6c5b50bed36762058405078e1d426c8c68d297e1a9a6c6c0390851362e2db96f89b1313acaa44d7f821251723e4c3bf0f9238ea6b1cf2f1f0e14c47af4d5f9d8e3b8c2988ece9a9b157caa44d4b85821e3262cd44926a24f1a4aec6990d3630c241ec11b041111ee2988eb6837b06f423d46578652147a25dc4bb0fdd12d6438886f10ea4d749ea877f0cb200b4a3b84b50cae36ac21384df0b9612742d4883c8cf3016401481bf010d0d26393867906921c6a422c6b714311f1e2fa87250ea11c8e72c8deb0832390a376c6e31c15166603c895c874f089c371833b0c121f1c12c415182a21822129c3a704a512d602a81b91b890e9e11683a7096a192c33d82670b323b4c76b87290da61b1c76d4599845a0e9c25a864b0cf61ca42cc86d90dae1b1c7be425384a6392225ac7290e4e106caec425384a6356425a8599874e099c72c44b5874e1ca4393865908ba12d420c865127ee1664394872528aa1bb436b86a71ef91bb639487250d4e3b5a2ccc599074e12d4709867904be097471c845d10de4f5443a877f0dda51f473546ed80b231640138029108a06143918001036206ac37681311bfa557c6fc47238212043c3918d911caa) (q (ReplayFast.packedGroup 6 0x6aa461c36f1b3922e6516854b146d203e06f880f05c21362459c9d72d55203e4078e532b31203e04f8017001e00741e3880f2672038c9c7448f9486270c3798a2c846f131484540df81be08dc8ba40df81be123c349968b0db2504a06fc0df1d7d123eb4588c32555037e30f86110836003c20c801d0d56123c24a80a301be22e445986d311871b5490248b3ad1641ec904829f116522e6b4592af25521b5c90348b3ad161064928800f003a25bc25680a301be41ea247c48f0832106c24982732222187c30886ab2d16003c00e80a301be4bb44c182a10536481a247c927091e187c30886ab12ae003c00e80df269a003c00e80df0c3e1844355968b2d22230c45c88b301924bb2493c2e11c26261c2df8926930f261c729c2e10ea1261e30f86110d56261c30f86110d565becb1685bb2b6a3a92709c00f003a038c7094e2d91f215645164e13891e049a6f9c2e107260e6c3928751081136361f386c501da4dda513c00f003a045c06f4a158ede1cc2170ca150e9e0b8250ac0ff0042005c00e8a270bde363450a83c329621024083840b07d604940ec81a51be5285651385b7142a03fa6c6ca270b72007400780dd01fe17bc00b801d02023632513ca2705c2384c1f5960e9c27186431187191c0b275c8bd4a2785c235a4349872501fe17a45134df38c32188c38c83c308120fac4eb8df293371ae435b899a9be7005c30c9375003a041cb45841b25c24a8488390b126e6478a4ebc9d70e2e28da6c9d33d2c31363e2d584df029e22426c6ce57119d361ea558f0c91e358a4b73874a91c323c4470473b8832107c0b4873a82830504b3c4d8387864ce2628d6232c5128c61ed96f6944f013c997495792ae45d250ac61f0c221aa42f78987a566255e4ab89870d3a2852510c3d907f523ce30f86110d56517c47949278c3e18441e995d72c6a1aac3a2892727511c8e20d872294330dfc6ef4a0587760a7c0ff47e187761f824fbc8ef0bc527d612983a507260aca4f7c41b0832029424949e1883610648d08fcf22be45bc0168dc293bb028426a49cf87b60ec499648d38b4e234a4dcd6dd260e5a124dbc41b083245448b0845522e526b62d383b12e110c8e20c832322bd24862d385a11241262e22e8ff8928b10ec26349378aa6596cb6e4927a64a081c752490b89720fe2484d69d10b12416050812491e726dc4b18d9b121523c64849679131523be2e285c91289234e2ef935b2cf122ae2d385a3122d22a647c8553146d203e6b683c50b7e58dc752880f0e89229e24e959090bf0074628483d8042003c1e780d72c8605fc101480f8c3e1844aeb86aa900f1ae489e479d87a61c2239fc6ab2c35082e1e9820a8e7716f4294434f87820d3a190c3cd06411bb620c841f0e0616ec29446bf88ae3f12301c3770815148605081e489e3106420f85bb0a450e863ce81fc869f0ba41b48320827f0ba41b483eb069d029e053813f1c2613dc4fb8323883645bc7618455231d054e1208322828f05340a580c911b505166cd8141a6b6179209fc021001e05ec86440a787420084007817b0282432405385b70a92167c0a684f10d7e179442c875f1b3604fc0a28153029613dc45388db0a420f44a1c413f89e215242f288590ebe366c228872b115623bc4bc8147027e05241e8873f0d2614846c38603100d1afe05385b709e2114439584190bca495c42c84f71b0e1d7c47788072cf2180e440860289e3289c0a588f2829b28140a588ec8283029c1d085b70042003c0bd859f083222a449088d7124e245c278873f0d26432427b814d0282495c290c419083649242288549081e122424585e524ca400c42c865900b2207c257849d093e203a278c611001e00749d183d10e760f3448280e31216053c86590d70542411a1d0c41922be0084007817b09e20e8449044f18042003c0bd84f114620e8627b90c884b30f9c9d840a7814e39b499740a787420e4c1298521014e096435f82531d1e106478d841f1c0a14a44dc46bf84a63a3c0eb8ef905fe270a12cc32503ae0c7a053c4191e36094c1c983a10042003c05384eb09ee38140bf831f0c46186438c8f99146e1c5c1b589d6814f28b420c8f1b04a63a3c31c839307421864311841f0a52029c179831f04b211446c68719100e1bb47cc425993f6106c79c84191e3611546c182751ef1029e010800f02f2270c1298e8f044a106478d863908363ce430f8619081e008400b862305fe3be405384511b1a1c6440188091f321efc9ea86630dc6217c4268e2d03560d1c1948ebb00ca09649ff86bf0da23e32053c9fb08363ce420c8393002e003c6c18f55107a029a290c4191e36107c2908d931ed123262e3960a918b052cb7e4491a75e177220ec7a5111d0b867208a4281ff03fc24886190c22106c20c88d30d0d03fe46788c5092223c424680fe821716dc392841d083e363a07fc8c9118a187c30c86c7126e277430f86190d8e1c9417085b7002e107420f801d0b3a4d342eb80ff135a3f2482a810b212126b635b891d1402030c82c49378e4a0b842db800f083a107ca05859d0bae450400e801701fe0b5c4cd89370d6e03ac84842e1802e003c767940b05c1231630f861911921b1c2db84910c22106c20c85fd0e9e1a1c249827504da503474a89ad13c22514462899b07ba3c624d6cf130836273c4d649dd802e) (ReplayFast.packedGroup 6 0xa747be46118c7e1a9a278c7270cd61c62262c13526620e2c1ff44bb8762169c82081fe883f0d8c4dc41fb829607ea17ace03260e0bd220dc2df276d0e3e1ce838f0639106600780d3280d103e86e8fbb036642ea0c7d6d3209901aeb59806a831b003c0c6800281bf002ca19406b99fe340c2a78b08804304f4973401d9dba4c049df400f80d6254c51b800f003a28ec41e89fb0aa2037c010965281bf287407989a6801f007451d800f0832107c06f96ad1bf622aa06fc83d003a28ec03588ef0bc6215c97f88c9260a131497280df0a6a28da06fc01d031e037c407418f907a007451d806b11de12ec2f1885725fe5b2c2a4848b09121314422883d003a28ecb2983dd2d26016c0f588c90cba037c3ac806b11de106c20784190e26063c29f853b115a4924948901329fa1ad4317802d015a5832262c06b12a512ee41e801d147601ac00789ef0a9212ecb2989528977037c00e8759098a287225cc53f22c503fe16c943480d7003c03584b91476158407f44b98976169c25c8722897712ec49644b9897612e449644bb897601aa25cc54903f2252c41e806b09e204f49738a1d091f1e6c085d2ff28dd01ae085806b147624840078611091e0fbc98e819d0b0224b451d8921091e20f445c86190c461c6406f84b906b60d4ca92838d1d4a4f32308c10b1295123e41e83dd117222ca085c00f021658dc0358ea511e63592085c06b01be003c30c86110c461c643aa87072342467c4eb848f05d20db46d2406b8dda3904085806b13f91bb6376800e8e7720d441046ed8aca03fa25dcd81001e184431182070f3a1cea11bc5cd09be16842ee885725fe20e43a487470a820e1425d400f801e007451d400f9152003a00bd177046e4582007c0df13d2005c46786ed1486003c51685a10e472a4442b92ff134e3b7450e46ed87ba171c2d283b3276a0b4c4d3400f801e24b41ee87230e7e270c1d683f90ffa209454880218b46283a007c0df03f223c400788f910b21d7c4f4894b09724b9c39f813d0dd9003e2a4894b0042003c2788ef50e0605e247cc5a71ce112e62d38a9109720e7a478c8f911e2052c51648f1907a38b42d392e70ebe2164738472382ea1bb22bdc3ad06c60fe2262d68b083649f426292b68647594ca1482c32761005e00b89fb064628ec07f8619002e1844343841b08321c8c4db896b0bde17a499743238bb615ec06f8759064515ee00b89fa873f0ec4713401d8af603fa00bc0a31d2a23c400b8109083610641cf8917003a125a48bc48913c2461a478c01711e51cfe06f88f913d20d8c4e1461fa28a06fc85f439f81be029e3ac917c803b037c00b845108361064244875922be45bc7e7802d122d005e00e86190042005c31180ff09a6029c392810b034e1c6430f8e79073e0e641a98e048c3f134c053801d0c3e184447895e30e7d23c62db86190c4603fc38c8021002e042c0d3841b083212542af8451001e05ec47887411d4a45ec4eb835505d2099c18e48f18c32188c38c86110836003c20c838d07164e8c1a989d722da45747e691192296431c02c89f2814f134c8be80df0ea5007606f801d014e23cc0858752814f23c4228841b014e45f4244916f1f9e106448b802d22bd245e02c8109083202143bd935d0ad6457c2758933231d029e00e88f10c22188c269855f0bae042c2fd87070b72029c95d401d91e20074b45919b22fa12248c786d722810076478841b0832245c51d84d3003a125248bc0df0bb61d6200ec489024a005c00e810691e31144a41826b04e223c2479c0df0eb123c607f810901be20f43ac841b083245048af916f225a3f3c88d806505b61d7241ec0df13d1203e3ac918685c3039c40740df81be0b8451d883d11de178c42b92ff133623c206fc8f301be0b8451d859f0b4e168c6c2891691c314fc899483d907a0b8451d8e2107da037c1e184051156178c42b885925fe1d7c6db837b06ea238242fc751296120f61f680df11e60f0c202861f0c22217caeb86a701be23cc06b8eeb1079247635b95d091e70b84b4584d91cba2872476c2d707ce573a2ecc3eb0bb1236e2e38db691af0f9cb8548c5a13a56bc90f485f87da035c6c2970f0b025542407d1291ead156606b82b0829b171c2f141478786546a06fc14705c228ec40780df029a252c2d3855910ae216497f875f10be236cb3c89630dda04f44b981fd06fe579242fc2e1147605342d38147101e037c2ac88590ebe252c2d383bb03fa04f427885491b3623cc0a088ec8ab30b8474c8a3a829b037c496414781be203c1708a3b029a3bb4007801d01c6187c30886ab004205ec20c8559028e430ca779156828f187c30886ab0ab2430c8298147019225e22acc85f0ab21a744bc485f8d3a236a0a6c2e11476388406f800f003a038c30f86110d56248440785df10b21d7c42f814d118a236c46b8d9b11d9231635b88c4829b0084007817b2d16106482a9159218a12b40a68916918b248448e8a01142e25cc06488c490bf15ac8c045d986d2549206fc0df0c3e18643088017078a17644b785bf0d561d14752885f2c6a55c418b934d023656049ba827690bf0f144b785bf10bd25be170895713060b8451d85d92d8627dc42c93091bb6290a4abc75129e9249e1f488be8bb3037c0f88df30b7a4cbc4079355144e0b8401080170bb20fb4a6e8d9d06de)))) (q (q (ReplayFast.packedGroup 6 0x28a604a8753228127164f59053136727145e2904a860f0b94183472f8b4a1cba4c3d3c507f125961d8938526dd25660c285429227171c3a548e991be59e448348b5922623a4b3c89b2841716fc10546d18da2256416d898e8da30b4416a8964812b1b441ba8625012a0fac30d871b1aea1b441f6838b045e08cc116831d116a5a7c51483319ad6261c19890ee930f0cec4c391be9ad747a44c390f69453005400f81c9034922d63688d6b012a0e2c119822d063e28a445a895905ba22ea45ac2d105ae22d26bac09507d6274a368c0950da20fb44a746d193461b4404a83eb13a602541ea89bf03d635d2368c09507aa17543d482130c42186c11786d105c135e636280f3042935d6172958f12fd35be2e48ea092bf061c87540db8d66231416182c12131025604a8725072610243a8897f25f6184c04a87250c42095c354895f0c26189439287090b1e161c7bf8ed701b6157c16e85f709a6232a6b5c3752a0d358e269870a812b003411880150466006c04a83c712020ea407180029453186c98d837501465a7a508cdb91c152626717829d1c6d02564bf809512bf1a6c34e8a108df31be4150829f234d1be6830829d20d9036e51f80db137d02560278095266911ee8d591e7053641c206dc6f31451025604a83c50782358c310822f001a1894116801b2a0e257c37c847b01b6045489d91492226449c8c8908f05fe0afc4c44d63878a0f04006801f0806500c4df86130c4a1c24116942a812b0f141e0822f001a007c1168277012a500c49488f5137e188430981490d52430a04ac22f045a02524afc62108f6189411690532292444c4f586f912be0bfc8c84d5f846208cc1e196c72d820ea26acc3ed078e4cd2689c22f002a007c11981a7282a06aa3e3c7c71ddd0cf61ae833c9a07188430983cf19ff1a9cb634c77813e5a7a19ec33d2939044e0758112989f1734b05833d1139270e2e78189138530967d590cf08ae4332606c18528c930262d4849d2a652fee1db950e978b0a74826490183e21c941e9933485fb0bf44df48d992be23640a48900861f0c3c1fe49eb938a444c14d913a938b0a8414f910a91f723ec4e2836313d52ac633694a695072ac4541869915152e7677e8ff681bb004400380dc94f30fb4b074a5f9c3e084250ac011000e2852521c5ab0f2528ee1ec82cd2a7928de1ed82d31d063a82267c5cb0876133a516c5a32e11289e0c485532d25287635089e8942f0b349ec4a158bae22b407d821c941f19049af47a79d6e1e9c9744a018aa617824fec3c50b7255f44f783fe92c7170c4b149fb8aa6297a4fbc5a7152127ce798800b27a127beafa89791ae527a61d995f307f51dbe2d0876f1b290e861d883a1073d27861ee83ad0b66543a4ebc5d72756003c10f49c387b6071e0e3821093734c149df49b787ba5aaa4d3c4d30bf9266e01580571e4252ca4c3c333065e470a198d0f7066243b24c1c071020125e60588043001d25ce1c58208902716dc2eb83d307fe55f4b3b93ab043e02c400746af90261a3437d86ae8e1f014c387496f80e64e024b5d46327ea0cda4b1c5a10bc100169348005110d254e26f85c30a85083e075849d041d1c8608b87209297011cb4d8437125b19343a249218d1e245e05a84a4801f003c98848f9801e37520b1c00f02c523ce00796c891e3003c71448ef801e3b22467c00f1cf522e60078bc49167003c74841a3801e068a456c00f1d7922ae0078c0c9027003c40948a9801e29e2448c00f26d905860078160910b003cafe4877801e21da422c00f280920f600793bc8c4f003c3134023801e008a407d37f0c2a1292302c62d0c0a52d23e3c7c71f7e114c7de47c788c2116c8a7479d884e590421447498b4a171c50a473f97f6302c0798b9c8e0f137c2d588908cef0104218467191164bfc76e46558262072401e86548c230d74a4c455d8aba1a6c34c8c088abb32cc34e8c1084af39bc1cd8257072619da23dc63f0d51095e12b847b1cb10d2602c845b0ab9095e23d82530692095c03e827a874b015cb83425784ae38e47578e2a84af39bc3088e3904ae1cfc1d287c7110a36bc36c8f2a874b38e43088e6f08b20e943e382531d020a7438343a59cde184433883a50f8e2212383cf3d110919c6621843b1871095e71c83490ce2392471a87270e4a0194689871704ae3324314870706d61c22338ce6b1dee1b5c3388e62869309a41a48d588e7f35ac22c87c71add0d267378611288a0d24232845d0f8e3c8a1a4ce6f0c220d243e382531c6239ac7248e550c6251f4a278f7a8e47094c73a470784a618c43168e8c8c23184471c46eda88a09ea1d2c253074a0e4c15894c31d8d184623d8e590c2236f43928d908c33094c71846119e861b647a0847b84d639bc394847b0cda186430887c7285e1a1c13a863f1c721c1c391873f08c21bb47af473f9e1e1b5478547239c6a398c1608c7a8e0f35e436a8d748c3319b436546118e521c943088ecb0c323d22376c6d51eb1186636a8f4289e30b0433080572a425c1a23dce6f08f61f1c727447b8e5251cc73784f11c9209d439287290c2218641ad87530c461ad41b7837506f611ea30cc253074a0e4c1598edb1af23d7c6b1861908b6309235ac6b70d72321a23dcd5f08761ad4160847b1d451ad65768c5d2976313a311c6b90d6e31da30cc2531d12) (ReplayFast.packedGroup 6 0x1b6436b91931d6a4662090c057007645b4090918d049e5134a3191992126559c148c46922f5093e01587c10f7e4e2c4ce954b1b66114411ad0572986464a090c03b28f245b207ec2bf007645b407e8db3232608d48c6812122f508d602b84630f1a1efc4ce412180760b1c8b640fd857e015c3d987bb0f7e1dfc12a870f0ca61144223403b80ca00ec09082351f9a115c22d917b22ba4614a9b905718664664a2686d50f82464c9c580fd2a5e467211ac12108a200ec333823522ba00e4229917b230a263c13a914b049e1f049c58db30322549c8c9828f233a37f498d424f83da544c84990e900ce1fa49e842359f1600ea090c03b0cce019411a81211f9a45ec4c7848d049e45746d7953723260ad482b89b304762a043d987bf05ae0952127c03b02423f348bd848d0872263432b82752295048601d806522f6048482b8309022218dc278919326d24662090c02b007654dc8ae863d02421de43d9870f1b664f4c8499193051e1c82090c0650f7e51343669198807701948c68631024200ec7e68309052245ea01dd18d02421b5c733917b0076552c3d987bb0db21efc9ea88092326518c9ff93fd1b5e172c8ae8d7b0b1212ac25495d109be5582090d18d0cce08d4127845108ba115422c8fcd22f645748c2898f00760104090954b00ce1ecc84987bf03d900ee8c68235049e415c148845108ba115422c8fcd22ba46144c7803b02420374a35954d0b7a0f3c28b83fe8523415c318866700ca399c4cc8fcd005626743df8f732126045c058810100de43a43b28291010d267601586310ef21ecc04282dd27a5266631894e713271efca8c94632125263e333811b0232415c849829b006207b4b8b87c122ba4e2c7c588532319195e32b90c71002542c3dd91851012162427581d10ad9195e33380650caa1f0432b94b2931b45b413a90e90c7a399c8a5880d28860cbc3e08d7126ba4e2c29c853d0b123664797951718111c8639081170d5a59dc0704989a18e1954438497f838206ec863897921d125ce003938092cb0f4cb66495f843a086c2c0897292a7145cb4d49198016001c0d54341868e0d0409d490d83ea2214b74452f8a5e1e4a485c989009d241e1118d0291f7152c4a9441f875a107a0fdc5ad03f523ce22d8efc8f5f0b443d748e980ae5292465c35f2975204e4808812917711d4a64488784a63a3a14bc2a1052d201e1da8bae8d8f1734a0743ab879623ca19ec3bd1ba50c26018957685f3094c18442cb87b215cc2bb84cd059620bc1c08df68467242c2f042319372215a111c3d1044608c411982f8857725fc118823305760f0cb638693009e201c17cc1a51095036e06d90af057e477a15dc97f046208b419e96c7056a4bdc1d583d1079e27944df80bd125205444d182d307b2232c363835b057631dc47d42bb83d202f4117822d110e1e6c3d2889726420be417f87eb0576442219ec97f0d26279445d81a5067922ee349804f046208cc425833d867a0b544b288ba90971c94ab1433d88020f244df82d5045a08c42ac8151125226a44ce8e3b067a22544c6877511d20dcc6b54807878610023eac9bf06c623d2363c00d002a007c00d96e111fa169c505433d87620cf22acc3cf0ab11006310861319fd032e01880cb27a50b862698565281906961c581a513c2188430d86c707de1b243ea82e11466212c89e88070801212e1ea838b046208b436882b1017a0b544af42e18c42186c4f086c9034a08bc118822d131e2464170913d21221b44158811722ed1f56310861b13c21b240d287d51232243489e95d70da11f56310861b13c21b2451987d5120e212c16a913c8fab27840d286210c2618942df95d70da21aac897874526fa2bf41be46c78716188430d86c7045e005400d81070faa24d617089d28fab005400d81070c42186c36381a513c208c41168999080224d489e96290da22274aeb82b12d8e207c4c987d5017a1a4ca544a3386b635aa4afc99311fb16c4b7044018d6e26620d2c72511be06944f084011ad5237e6af8094834b0f1c20488fd07d6188430d86c9045e44b48cd81a5058245020d2c015003e24d44c69599034a257c46f46cf85aa1b3cb1549e193c2232a514c5c72cbd27864d186210c361b2435c94e493a7420c84882c12109261e1d88e8492cb0b7c16b898e929f0edc44149198d72263a47ec1f30e4a3562457c5f522810b268459123059245da425c6b9120d1f5648388fd2606246238ac2830d761f549954223ad825b1a0c9c5d7043d054649483b10c36088c312871913a60f744578a3f14661734514815111ea25944f0839f0f92261c3fb863325fe1d2cb05868b0e2a1c4c42541518b9a28fc2d988af07ba0ec411195c3129e5a1452f87c9130e0e84b7087f7030a064c319930525fe35d41098ac72c5226fc05587150e261a2c0a84a29947e08bc119835b06aa0d440c28d1307160fbc514894f137e554c1084a29846608b451449d39252274c1cf8c4f8fee4bfc6c849d3845a28fc51989d3152a0d8438b889d1b5a313c3af8dd912fd36b61ad88f518ee232a6c8ca33152a274a6bac22f046608b41b68f61071628a618e816f1e9d0ff6514835b046608b409e8325079a442c1fe87f90ebe4c244948a3f110e38ec150897e945308cc116831f079a28a26b5c61b2a0e184cb4f80a30d0d2f166d685b52b45)) (q (ReplayFast.packedGroup 6 0x51748b6400f801e45b402990e900ee4e248bd4053801e45b405b912b004e4574016917b2a3e00c689f82512125003e0419119016e44ac02b802722ba00b47348e6b101a51a48748329001e205c3c08dc90062021c0429185218e06c40848049026255bc8ce863928ee13ac0bf830d0632014c054d093021e44fa029c06f00a65102007c0b7225651a41958d97101a020c88c93fd27fe003c8c99369233225a489f400f8b96015c013915d005a089c73386350f86109c26f85a9093a003c40d877b0ee237242a2400f893a172c874822d004e45742088e6709be10942d4881b0ee215140f790c701fa01243b080a901e2003c84940fd89c604bc4474083810602de013915d0cde09b4133826b1f9a446489f914b005a02dc228845708c245b48c2917b2936547c874909303720cdc3bd938b2a4e4c6c8ce40b7816e431c013915d04ce446431e826d1f9a09ac8a5913f045e03f48b680590612415c0de877b271604448bd41bd804e4574016870f1bf206f2088c02722ba099c88c863d227e09b47e680fd22da01641849057005a36cc0c89193051e5244390919910d6424a07ec02722ba09b47e6802d04d6452c89f8267223203f43bd935d271616246d981912a4e13ac8c9828f233a512c8d040fd804e45741368fcd005a44fc38782c6816f009c8ae826d1f9a00b4135914b227e099c88c81bf10021eec3bf8337212600c415f916c8063115c33c4027804e3f34018918d016e09b489540b7806246340138fcd009b09cc11a403180621204013c027231a03f4874804d22da01dc9cb404d809a009c8c680b7223209c48a58e69009603f48748267225604c4a339185038a08b4735845b0222424c0378979001e415c05c8da10ef21efca348329035e08642869548822302dc88c8027231a0134133912b28ce461422d82712296071489f8f73021e55cc3e240fd809a009c8c69467230a02dc88c8271229603f48b682b904ce44aa07ec04d004e4634025951c816f020c0268027231a519c8c2804b2a3a45b4300919d095618ec0158dc705fe5552013c04d0062044489580b722da45ec23e9185004e44643db81c50376452c07e90e8804f0444013912a822304443bf8875006211440268601233a18b4aae4111846a00c4228913f11d2415c0268111062620fc8c986d9227d0446088867f00fa09f20ded0e912f2424a088c0270cfe01f413f4027a27e02dc8b680590cb208bc0188451009a098c8a581bd20ae009c088824f010906f68b686590062114413790e9052246146c481bc852301344a9847e84df01344bc9093021e09bc8c285172a9109be8b686590062114402681c50002093e3bf860110ea0406a5a919c816f0a44018c04d00964c648ce862d016e04040188fcd271a44640159527271621c412795f723261b4c8cc826f283e45b403c94c684df119422e918522da16648bd424fa71a446405b804d263246740188fcd0056549c9c588710f72220417f84eb0a2e1814232918480630404018812184ca4462018c24f230a040405b804d26324674316826f009a4c648ce82ff2a4e08e401890572986048489f426fa71621c443684f0849f54ec0264235849e4462080c0b706b619fc9c68278816f013498c919d0c5a452c05b9119045a5504275851704de098c8c2913f1f9a44ac232955d0dae21bc439887523321efc423877f28c623a484990572ace25e44bf8db90ab502de8a5804d049e44aca9d82691f9a00ac89f80b7009a461407e90e900aa06ecab586f7046903f609881cb00ea0d1c0d540b7810609a47e6845d09e1020e127912a809b013489f4081a88a44aa029c101042e02da026c04d010603f432b404d80a6424c040804d22da46348bd84690dae19cc8cc404d9f9a45ec040918d01fa4464243847f218e00a40268081231a3ca47c09184890f02048c680fd22321b5c8cc86510c5a18ac8ce91930d1a1a9c39a91a088d311a419340fd80a6424c04084870eca464c7e6803b2256463407e916d08ba01648bd956b20ae02c408b898281fb00ec895918d01fa19ec9bc4487a31a11fc6d7917a80a7121c02984819f9a020e240917a80a7121c2288083223200ec8958081231a431c01a80530e1e55ac3c6877b20ae464c9c586492d36214c0f3828f233a1abc07e478d81021d9636c918c890f020c88c8081231a1d947e680530db2464ca6190572ad6121c36b845d000e4664a63916c8ecb010424344f1a88a45b2243c6d9284a464a23fc6d92325020e8638651010600bc01490571f9a45ec24094888107020c7e6917b09024e32041c651009a02048c690c7021e020c0df914b04c644aca3187c50efe5c14228843281074e34041829122d9020e9c6845112d644ac08786d90106464c9f291988103431c2789093227e02048b684871f9a00a4a96912b007644649cb807721d2094431b4081a27e431c8bd953708fe415c3b2912b271a020488c476588fe00ec32bd38d223118de138914a89e313c488c917b08fe4e32278d0c7049e44ac89f917b2a6e547c82b808122d912ae135914a81030a6c01a826d1f9a044402c826b229602040e281bf230a519c863424f807644fa090c29d232503f636b9198807700ec8b680fd1f9a01b48bd88bb23324e2436b918c81fb093c8c6812122ba00ac01d916d01fa0b1e84982bfaa3e45ea127c03b22da) (q (ReplayFast.packedGroup 6 0x12c440e88290ba21322302c411082610544aa85998b5e1a6435b85d10aff12bc2bbd411098d132e35b84ca8aeb104420a8a1f13fe250c34c822d118e246a2adc54512a1132e2088413082a08b46b9892f01ce16bc34c84cb282212ba2a3c6b726ed151650d85d508261054b0286b72b79143620b84150b62030ca9944818b9e07ac20b84150a9e290c2404503882e104c38b8546842307ac20b84150afe1ec410844ff87665a12240c83b090113c616f85af0d3227a2277ca03122a0efc20b84150b561fbc4458ddf1419078605081e0898b1a6471d44bd8b5e283225ac5cf0957120442187b1124d11fe2088d8b0de211fc09e95a71229121ead5881a8903105c20981890a850f061e093fa88ff13fc2ba850286770cec4cd42f985520be2234c36b2bf1113e16a89ac86430ba41904427861215dc6c6442585fa4d6c4a7414d8b5e053220cc415082e1e4a200c40106be0d84653440195f20d7458543fd8b6e1d121fbc22329e202ea1e6c15904450eae65e8d410de6352219ec06508a65184a2d85888673175c0d1821e866f0ebc1fb432b8f46178a18cc19d2cda076c07c80fb02a10c360f884c50b390c261f386c527650bf62d1814c859f0f4cb5d42cb875e5b42163c283059e502215fc2cf050638046e8833c85770b6c4d642b9879e0822151c7fd104a171c2d285e28523575c6fe961a84df51bc35b95ec801b00344864251801a25e2127c00d142908d600689d6845f00344f7422d801a27f2111c00d0831086600688f882c700340b141ef801a0eaa0e4c00d117106f600688b2834700340d141a5801a22b20b0c00d115505460068890825f00340b04121801a2212088c00d11510406006887681ef003441e40cb801a189a011c00d00450256030946c803f080c102838b0037160410f401587ce1f5a006c00d002a1884309890700361aa43a9822d232a450488d829d0575006e0d28900802b241c04a400d801a02541e182230801003649489e5022204bc00a801b0e4a048471b80cb02a208b4885800d003e05e417e90b881970ec409083fb0ff21d7c111800d003e032c0bc90b911b254f407b40cb82420ec41fd87f90ebe450411181010e6a032c1fe8e848203088c006801f045a517c0bd81012172496447a814b13d625d2090c725045a0aec485812102a30f340d2933482431f5415d83b107f235443fc875f01ed006e0978121002b2794006801b02a2088c0718151002a000c1118725001a007c11681a5266a1b441e69141209a05e439c89eb11b242e2097c1110c36184c117822d2baa0d6c1b989e512520ec462783f8824308b43aa8a3f2282446c15d829b053a13ca088c121012a0442090c11104460a3c1ea861b0c2608bc006801f0c4a237c97d83c3080a0dbca01870905761c6c6f78edf0e463a4c7718303067226ba088c3dd13c903f634d80fc821f1aec07982cb2cd504062d385ad144503f62d2930c819724944bd8d53140d02ae05580ca81ef22d450340f1877a586435082a2816f16944f440a981e62aca040c0490a4d018e12488ee805b01dc227402780b602ac07b400f801e4634013915d005a118c7e6917b08aa45b445d91990dae44fa016c02d227d014e32c8daa80773c5c10f402d805a44ac007918d0dae466433a803b26f2464a01dc00f0ec900b6013915d001e4634317955d00c63f34013915d001e46348bd8053005a45b4238918500764464116805710de21d43df877f28c63714474909312fe415a016c0631f9a015c007918d004e457401680531cce10e43f18497010221bc43a8e3d096a1efc3bf90e92296518c04281d31afe424a040c00f231a196c031802722f6014c21c84970db2464c8d084bd0201018e029800f231a009c8ae8063225645ec24591852ab645ec007918d00c644ac32d913f004e45744378081132600cc82b4063801e463402980630cb245b423a917a80c744fc029802722ba003c8c680630dae1b648cc919322f64684346848b230a31648ce8647293d0206013915d001e4634317887126ba10a4275886f27aa014c2458475230a45b462c81ef295a467486390e90392195409887bd2231018e013915d00720482029c081227e21d43bf886f0f7e018c8b6802722ba014c7e6802d001e463438790932ace0c9c8cc867b1a9644aa031c02722ba014c7e6800f231a1f8cb88918510e24d7449984eb00c50206013915d001e4634317941f0d0202048b64083a88a09f2040c00f231a196c040406380b221d43bf8dc5036215b2029d13f001e4634041916d0cb2014c895802722ba099413491192296018cb8893931311018e132911921d2018c007918d0cb2009c8ae86d9007218bc73397111b7e21c4437935d27164f546cc85892a96110c24e84df0b961e72041c08100a7009c8ae800f231a44fc02990930c5e518c3df886f2ab9014e8bd811909ad013630e86aa806307444f9400f801e3f3405b804d2255003e05b912b046a18dc05b912b00ae009c8ae802d1cce020c88c8031001e1f043e2935d0efe20546e48087230a06c40df81b9218e43a4098949b2ade45b48ce93fd27fe18e42e5842728ee12742d484ef1b0d00c6013915d005a02dc895845708c245b48c2917b2936547c01890e8801f02dc8958057004e4574016800f1006202c3c08dc9010e02148c281b10372042405490e92936) (ReplayFast.packedGroup 6 0x25c42c6c0e52b5a3b722a2c411082a15122bbc411082a24c42a289408ad35c3c06980cd12a2156e0d2847e8997006c26584b30036132c2e7855b10ae177a2adc5cf03d6105c20a87ee88d711ac21844cb8996173c0f581f90822105c20a8a3d144a2824b1a85a9027a1882265c5cf03d607e42088417082a132c992962714e6167c05e87ef103a101c4be84c914111536208841512ce13244ed44cb8b9e07ac265848783f2289424389bc89a303ec2684503acda1204268c0f90045132e2d28406896b16ac31544878822105c20a85ab0de6121a259c5a11455006e00d88f687ef12041f785bd04364c3c0d0858d04460fdc255448181f659a2203c417082a08660f594fc82e7170c20b84132c9a12d43b883852c71006e49584b303120d3c2e184810036279c0b98a2b12a2062c0c28a4113aa0864a6d41738822105c20a85a5076653f40b984071c7e39440da85171bc108661e9963502c201cc2654173882e1054119838529f9006e1e28189030a006c1ff85bd027f11fc4a3401b8312170c20884150036251c4a085bd0b46119c9aa401b830a062400d818b29ba04fc10c8a2a80370f140b98043128e08241f6801a827f0614009807300e2132c0bf813f1399132e2088413229e145c8b144c98d4212da259c34f0b86104c20b85430ee2216c2f085a3141912ae097948a89030d3c24085a10b9a105c20a94fc890313ac203c1f90822104c7288e45080e38fa23fc3ed0036537a233c0bd0962207c9eb4419a97213ea203c46b0ad10d3e0fc8a3885f7104420b84150d0107e626484ab0822105c51a85cd080e07a42d684cb106207e417d854d0d1a12d427d84f9030a1c5c09e81550de257d449d834f12710bee2e684191076132425584b3127e57d40c2868d0a06153c4e395c311cd07e651a85cd0956101c2d681e908321ea4265879b0ab6132425983e9117e07e44738de92942271c17d89b083f3101c1f48a350b9a12ac2d681e908321ea445f84cb106220640fc84c90822105c209854d08ce1a3425a84fb00fa06140ca8711027a05542bb81db06ee2702203c47f146a17342ad84c9095612cc26885d90c4e27c448a854d0b7208b42038941090223aa313c47f146a173426484ab0966104420b862703d618b440e8821107220d431a85b9045a537c49f813d0a9a13ea31ac4c9095612cc20b8413122223fc2a689592be918b62ad84c90822105425784b10d4202f4abf8903296223fa313c47f146a156c2648411082a132c40e84af09621a4c35080bd2afe240c1e193c9295d17662648411082a284c497957f045a02f44aa84b103d6132c40e44d1946a173426484ab09d612cc2088417082a35a4349939909a215344f88e3f2a6113462648d8b0de235a434985cd0956104420b8413082a13e441888371072132c411854303d612bc0c295f5128111fe51a85d9095616ac2d485cd0992104c20a89ff122a284c116847f1282265441880f30d8a20a426845d9895616a4259854d13e1156e51a855b1256173425581e90b5a106444e8db71349156e26481f90b7208b4a6f813d146a13242ad84ab0bb216ac2598411082e10544fc89510a9a07ac31045d989921d3c5204407899212ac20884170826537c1e2813d080e13ec4188839099615040f58717127515de26484ab11aa23940aa85d911c5132e20b84150b9a1fba25ac4170826189a255ca35099215dc26584b50ab628ac2598d6d13f218b44a884ab11ed15de25a892a899712d426584c88ab717342ea8923045a252225ac55b096a1324afa95c3030a28d44ea85cd0a061dc444f8a94896b13240f484b313f228d447b86350b9a12d44a895f514f2061452085b30aed1a362e685768d0316a4258873b09f519e69cc8f530e79196e5018d6d11d5195e2db874f0bf1132626489e68aef105c20985768993132450642118422195629a8ac68ca3095c2ce4637888e4e043058007086518d651a862d8aaa23da315c411082e365437993e08c4f1064aa7450d86521432312c71d001d1886a8884fa899313241ed86248c371bc44b244c98c3618841ee84c912351886310895110260f54312c4c9143518865208411082a1a642d783b32be2377a30dc3b1134a0b5497a8a1a8c2725cc21843f587620d8c1fa8da28aff0b541d9857e8c0b1adca37889d1e8a1e4a2ccc5b70ea515fe35d840c8967286c25983dd0991143638e8717001d1326af2882d099113be16993d8896712cc466855b13ce35cc0738a79082a13bc4d58a1f0d8a0f9c9bb44ef89de174450d44ef8a1a0efc4f384d30ab6175c53c870b0afe07e40f48417082a1fbc277888b1bbd15fe2d985ad145d15de20c883b0a85143628689e68a8b58643508893104612da286c54512a2132e116892a8993174420984150d6e131a259c545099216dc265874f1ad21a4c53c89411286174425981e90a1912ce25985d10822104c20a85990d6e16a42bf44b38ba21044209841526aa02f435b8577096516662a288ff123e175c2bac55f0bf1132e2a28413082a276c4ef893d0ba21adc263882b0ee6228426585b1121e204c1ea95e48997207c2088415083212c40f480bd269a243a264c4110826105426489ed13b616644ef44c9882e104c20a857509922504509822d0ba21adc48a84c703d216ccab044c98822104c20a86051ae6132c07385b10186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdac12082e91bea0e3c78a8f350512057c011473385ae324a0a9c16702a50536985935b029900ee0cb815900751c8e1db81fe8e4301a40d745bd956e040c36685bd0d6a426a377c6ef09d11c6e1df85b30d321f7c6ef47119dba34d2387c38b1c451c2621184b08a031bc428046638cc632ea37bc3cf2bb51b4699e8d948cc71bcc69f462d8c5a198a360c75f25f91abe1f687ca8b7b16f45d880ed17c9030606080c501862d1a060cc2d01822df2354c6990d3630b2346c6cd0d6a45da013c0271a8d15a612092f686131b3435a913c857f3b745c3402786120afc2b4401b8036009a002c01b00090e9e00d83a68d03006c424466380362132304c01b0c11196e00d88648c5b006c3b4462b80361d8215fc62b1a4a2adc6498d35057e310a315c62d1a4a2adc6498ee70f421e4406182d30c5518d69788edc8c5b2adc6498e030fee4bfc3168edd1a3118b61698e030ff61e4431684cb170d18b697780bd0c574e6c69a462786c233722efc0ed0d760e022b4c5690bbd1886a6581a68bbf2adc5ca948f1a490e0634c82d7081a1b741c0837f0fa515a62b48d050bbe2adc0828d348bbf0c24abf80bd17ba2f942ecc6990b5e585440e882325fe224c50c95e48b7b03a40758c868b5b55343b1889a8b1b457c2bcc5f522a515de1e5846a8ad30c241168d048ab716cc6d1454d8b8a34d22a2c6c10e8e198c26345438b46150616c82ca86130c246a244cbab8220b476e44c98b8a2c7207ec3bd01f90c266a385a519260c2469a44bd877210b225dc5c70bc621643af88d716ae59e4629410d897626b4086966a896f593c2b59136896b310c70b8d2489675604629447f91ae2ec2235c5b92afa0ffc02183ef067202c49d544678d8a56ea20cc3eb06de1f2a20bc5d3093a4efc07986c52b8910562b5918688270f7416a92f31b6d10461ee83af1dba0b3497942fb8b4a0bea203c2d507b24eda1a7c6c52d950a8e35b96ca821f0b5408740ef80b603bc3af930905450bee9ac96188547006c1df85b324d207fc6ef812b005e1e1a10cc8571ab9084615193f883f324246ae41e18ac6078200dc34f0b8e006c2d38417082a59d47cf413f89a24c3a00dc1f9147224ac00d813f05f50816111934c82e7190431f8964827f006c0b98a41146a154c09f41738b4a006c2e38a350aa6152c1088205080e196c10c817313b5101e2d28a3504220bec9b8964b017a15144c042fb946a152c51542199406250446080e5840e592c1c6838b01a6033407242118aa623da102c417082a07ac3f683e9042105ce1d983dd0b8e169420d4165879e574a00dc01b146904feb0b88f6803f58641668e86803724ac1a7801b003e04fc0b296350b86104420b813d02d2081420c8a0282cb006c00f813f2c6a04f40b4934d017a0bec515413f880e12f40b2813f069e170c0b988c1082210542ee964910b2086445b41738b8612f4208841502e6276c2ee964910b2259c10cc81f079e58cc25841738b86105c20a83b329fa0e1420d413f869e0594b878d6d080e12f409f84bd02e6170c20b8415082608644a04413a9be1604209841508fe0fb4987818501ce1f744ff41738b8605ccb87413f8b8602f420884170826105450184b1103a20e43f7854303d6061409f4165880e059c0b481f908ce05a40b284bd0822105c20984150b8653f47288e3f08d63912233c4b51449101e0fc8411082e23445098a3d0b86168c203813d02d21064517440783f228f42d185c30822105420385df10b2207c25880c5130a0f3c101440783f228f42d185c302e7104420a8466803f006c0fc801f1ada585c9b882072c960e341c580d3019a03940b984bd1426168c51e4173817a07e42088417082a05cc51e8a09129a25f40f585cf0d421fbc40e84b682e7170c2038172890f06640cf822282e715dc4aa40e59d7213440d2821a803f006c265801f2c6a59dc0ac8205090e05ccb1a934d027a02f42088417082613ec41888371072208cb2684b3128203944a144b3ac6a05649a680bd2cee10442818717139203944e54487ac6a056409e967703f2104420b8413144a253427d85031062274441c85cd0e2e1502102c1f9096628942d48a08803f07e400f859f0ae615e46919325090e28f200fc1f90822105c209801f027a05940ac820512aa28f4517850309f6276441888390e2e5932102c01f02b2059409e8411082e105410284fb106220dc41c88230ab602f406b854d12821324498454d81ae033405e81f909a20694a6e85770a9a15a4504455b82ce07e42ad84b5896a26f22adc15902ca104c47d818512a213e6268895e840b07e45128173928e140c4e6871702e5007e0fc8417082608145128a2f128e280c2e184f90406007c1e7818512ee150c9ab961889f3034c066855b0aed08160fc8205147a28244a684f901a603342b4855b13c513e60fc8411082e589c10189bd079e1bcc4be84f927be1cca2b4c1f90822105405e80d712fa1a844cf84b71ba2591a102c4110ad216b44aa8a13040a02f44d5858d143d08162098415040a080c00f85810716061498780e70fba287a2d6c5c3082e104c2bb962704060f3c2d6883b0a86061400f84b5127116b6208841710664c2427c86f3136a58644b045778b8602f406b85770b5a276c4b6899513fe05cc14186c5059a1c5c00a95b7139116b6208854512b6) (ReplayFast.packedGroup 6 0x216497f8829070a2f324a7c4b30b8e168c20c8d5d11ae215c42c92ff1052253c1c28a9518b9253e2e38d5d10ae4bfc2d188d7129d24ce1f5893292e31c0cafc44b3896625c42d185c312ef154c2f0885910ae20a497f88db070a31aa4b9cb89070b127435b933b2bca131c29b83850f2525c62a989730b46170c2f0885725fe236c54a882912c631740f4849d0d6e25c499d49738b46170c2a985e110ae20a497f897712e62e224bbc5a30b86154c2f088590ebe368c2d185c30bc2215c97f88db12eb560462a44b38b4612cc46b8c6e8967171c2d184b31aba235c42b92ff129f253ca428c868967171c2d188d7172a357442c875f0b46368c259414192b6177442b882925fe56040a08973893a4cecaf286b7070a25c6a7f84c68a3f087428f811c92db5adc663496b8bb633d44b583a700d6039c1fb496b8b4612424b3c717046d258e54a8b4d12c33b745c44415abae590c3aa841492bf2db417d8b3e92b70fa4513495590ae254e97f895198e63b7467c494f98be3b7466947f59dba335225ac5a3096a27ec42c875f1b361fd4b518ea7189512d625a8d46929b1b145c449498d8a2fa24a3d529161d250e35b8ecc92832c0c5268e9d16190a9634e82db054924fe349967119f124f63a88e0e9223296c6d18a7a921724444854383876610b2152c3af2a7a0e0c152481b8bb61d4440d493b8d3230ea49cc5c517d524de21195ee92674d8caeb87509263358465b492f9ac230e23facda31b36303a07ec6bb05a203f2210c421092d1f4634e87f50fa25872495d60515d91f6e168828307ca127435d87da8feb168c41287f52c410f06b1a8725078a07c41f583c1106a55e2494d5d717010a966cd80c90549249604c827a92470f9cb03491f8b4e2e0248dc4271a35243e64d9619180d17962f288590ebe243a48aca7d2c922a8a488c9111696109460849118ebe4c2c5a4490f9b365924534490d818a5a9a485ca89157a385c5334909938a301a0a0cbbb166a050456b4907a26a45dc160912292073ee485c81b321b52406b71811c91ff1a6434e8ba691f744dc89282c12305092e090873d056e0ad414588450496032a47cc6b70d72322a47bcd61191523d646b8c8e8faf17146ae473b80961f5a05dc8450175119e1e7873a874f0f9c233406180c20e9a105c2df0415054e1bc815291df152c4b146318c6208f21e0c3eb07810ce61f7833891d70ebca6b48e98c7e4d12473c54f1b1d1c56168871491cb0f6c52f42378a9608da1d3c665074d060e1df81828f2b00d43ca48e38b9e24da00ac0e70029237e2d283b3046523662d383b1046523566cd8c1a91a31a64ad248cd803a346a462c12b0035230616a80b78d3202da45fc5c517d122e6144828b0949020606a82b5271a020245bc361073d22d61ad86c091670f641669434869f168c1a748ad8d761b72455c8590ebe5a8a454c14b19451b7634e86dc912300f408e488f875e285a00fc3b3003d12462488edc8dbb0b4436e48858d722a4a105c2d705ba2ff2022c24d0092011410546c1a6121b02054c0a914ed00fe01f803d071e4d4a054c0a9152d1b06aef86c09103168c46b48778d720962439d38d1a9e0aca437c1730d0d0cee332833a81b7036c46240ed81da322c0758bb490db0dec13e47378e6e1a8cac9486b8d6e2bb23cfc63f0f3d0e761ce813b10891b2e9bc86ca8587176c26c81030d9a0b0a432c33318b90b0e89a908b22ee0b0c429c6b71915213689a91730dae45da424c2431e591f5ea1293190e891b2e3eb86ca908f4d944234437892612640238685086d211e75987fb84fa1fec13b484391ae31522dec5bd165920f68ba86d522ed20ee0dc8fa2835b06b47d18fbb03863f0a41cc60b29ed20dea09883725521b5c95748378daa1b64955483583ea4e0a418d58b056903661208cdb266502ee01180d9017503b607680e917d12086232845f1ff12036406918e846308c4974481b8bb6383a40cc2d31441205e42c875f29422fb2086c5a702191e363c68bf8902b169c2d08b72901b11548b748018b8e59fa3fdc6450d0d1fa62d387e38b462e023efc041284913762ed84dc8d7f1f7c3f184550d7d1f8e8b284631f7d1f7e8a7915508ba3ef22cdc59b14ca294c0a48a9c8fbb12642498643086d1f5e14582b68fab182c21b47d3879e0ffa3e5c5c92cb91f16327827a8f871a8c3ded54312c91ee605c84a488031ee42008cc68f73100457f836319391ede6538d0b0de634023d8cab5157a1bcc54f47a985d20d622bdc3dd0af51e8eb2b8e9b131648fa3d0c2fd17c118461d6861081b3034406c479d8bb6029a276c5a10b462f6a257c49d09da12ba3c6cbed0de62efa338c6711b291e062e2876e8eef0ac415a863f2b1116f63798b2286bf132c590430786be0c1a25dc76d0c1111fe1468ab709761d1c2e385e310ae16f423f47338b921ddc6b744bb8612360c146868d061256d425d468d804e0c243a7868c897712ec5ca45bda60a35bc64944bb8b4e12ec46b8aee809b183c026428d8f022adc39985bc82670064099828c8f0f593c6a24781861208b4346c4d90d191da6a378d34861f03ac18743099a0a2adc16f83088a0314044b243f58b620fd2060c0e10182416206cc0d900451d963af885925d234d23b0d3a9230d029e26c80a68e8f169c2d18b7c8e7b1a9435180ca8e77)) (q (ReplayFast.packedGroup 6 0xf061e08b01158a131444592ff15d23c4458343c187660fe41e044158b9a104a1fcc3b307ba16bc34c8ddf13d2222c16a92ff28de2bb21fbc94714a10f0657584130ba22c3a1c2c6990b5e0f7427889e905aa2922190cb0d159e0ec457a84130ba22c82108c5af11a107be2d295a48317062c5af814f16f5062e0a4814b195900861fb85530316084401085db0eb20c82010c1ef04220084675874708cd08460108211082a3492108c3f7083207be010891f070a215c97f88db0042320a059c5bf269a575c0978481019a0f04a8080b303de1ef20c5c021031616946938d232b520fe42ed8d811966232c668812f1279062e0108d2508d200841c2885725fe236c64283850aa621649848211031511a60108d25070a215c97f8a95095610640108d25070a215c97f88590aa611a4696930911b608446344469804234941c2885725fe2a5423484ab91b6316a234c02107f234941c288590ebe11a45c18da32b0232ca234c38510b24c2442b92ff0bb61d44a5888db1bb62ffa233c2a31a310fe601083f90b4a5a2469381891d9a1adc68e421187ba0844ad286d52761062e0108cee829b2a540c5814c882b143466743f987ee00841c28857260a249c5f043f7804234920dec8d516e1068e661843b198105860c587171e1904be24083f701f20584255812f071a034c11181a32bcd05c61e780d7037a05c21c2c5c314010a1e16d97088417082c143437f85b62e6a1b4c3d91181096e1bf888283f70ba41b587aa82e305c46c282030b02057c268851e837b035c1e781710572080c240858702be21146fa405381ae0dac1209333071e0a240de808f04b657ea010c053070a00840fd83f90b46150460385a30a820da21fcc5a307e6042418488010e2e0fe44408c6287f30fcc08483090b46238c1fc84150e4a119c5da441587f20fcc084830907ba326c16f93b887f3176c1698d81096d07ee029802105fa21643af8ee711022d62010c05303f6168c2a98a9110c61ffc1ee96f700a600841c1cc0706d30d3c61c41fb8042014c0fd85c706d2310c1d786271c4d07ee1c2805303f60f2c2d185db07061fe43fe9309104a2a4462196191a8e1e1c0ba870308d10e0e1c18c9283f7324c2d1834f03f61ff44128a91172a28ecb724383869e07ee4598c368043014c01081fb0706168c2a989b70e2e318c2d1857a87072adcaeb85c706d2168c46b8c5f116e2d5a0fdc0210e4a0e1402985a30706154c4ad8a9110ae4bfc0fd846711b62ed20fdc5a30706154c548885910ae4bfc1f988db0bb61d644288b5903f6323a1c1c8811925030606088a28043014c01085c70b46145c2a989b70e2e0e0c4bb402180a60fcc1c280210612168c2a98a9110b20f742e384b480430e142ed805307e6145c2a9841505d213742d185531522218c3ff88590ebe0ba41e4857b07f20d6c120831d00422d6a2bdc55310ed13762a984dc8a2f171c1c185a3054634da26ec5a309b912d61748abd261212d21fcc3dd073e0fe41d98b5a89bb2a4442c930907ba171c25ac3b30e5e08cc378835b1b3d0e1602983850b46210a1c2c5c70af60da63fe80c1904a3572035ca7f1b362982029c06b01820c242d185c70aa6176c2f0885725fe21644148759230e13742b5845109d645f41c2848908e211f4245918f22de457c7e780530c5e516ca3b40c180d6176c060828d0aa6206c2df82fd10b61e641b494df269a04f426c91710ade15ac9d4851708a213ac6c0896522f2454441f91110b1200e4405876d03220a3c16795271df653721b4c5a311ae0a344ad8bb4864335943b09634829b1c5cae34141ab022a82060c06b029a03041908141096a0da42a985a30b8e178442b882925fe25cc42c43698b46171c2a985e110ae4bfc54a9661182a154c2d185c70bc2598442c81fb0ebe4d2409e8425078e303c61f836912e112d62d185c70aa6178442b92ff152a2164533875f078e1c942a985c711a6366c53d8a7d06d20ba46fa81fb150a1c0ca2f831f0d224c4a0fdc8330ebe154c2d184df029607ecb3a84a909f5053603580c10b46171c2a985e110ae4bfc54a83210bca05344af80c1064256042e385530b46178442c890b2c922e620a6c5a30b8e154c2f0885725fe2a540a69661096a305a2f2c5a30bc221643af89150bca244452d8ea715150c8606085c70aa6168c2ee885725fe2a5419086dd91ae318a190c0c10dba25842e385530b46177442b882925fe216419088d7070a2d4a190c5c70aa6168c2ee88590ebe030c9a4842503f604f4421836906421c0c47a49618b46235c54b46dd8182171c2a985a30bba215c97f8a950dba168c4b0896b029a25de46b8c6492d7235c5a6496191ae2a3236ec0c10dba171c2a985a30bba258446b8b5892c321643af885725fe171c441814d06fe1d2c4abc6b919351b761e185c70aa6168c2ee885912ae2af455486dc92af235c52e494f8bba215c97f896116b11b762a985c714ce234c54f41418182168c2e385530bc2215c97f8a9512b62f1c06085a30b8e154c0a040c1956e1a3423f80c08967176c4ab406b8966168c2e3894f12d601ac2a985dd10ae216497f8829070a2a54661406b98de171c2d185db11b61ae445088a310fa209436e85dd183e590c035496b929e171c25985a312f225dc2e3896b18dd25e62e385a31a0a154c4ad85dd10ae) (q (ReplayFast.packedGroup 6 0x1d6442888db0fd22e3c45188250bba152c5ca415782ae1f84b1b812d17022dac5c486c5172a206c38b8b77046e55a45c7415787e6176c3ac885102ae0e040108b272c9e15ac57f871d0e2e4b4a0abc5c72d6a104a096c5c70762104a06cc12d0f3a05c40e481572b5203645c4834f170103661d983c907b2056c06c824882b702f40ff96e10ebe0d6c42c815b0a9227da0efc963057d056e06780d5034a077c0f1808d02b5072669e834f1a5905c6096879d039205c40108ac9069e2b2a0e4c5c7076204b41e481c900422c7c76e86c5113a22d47684321869e2c720e4c02116320d3c590412d8f3a0c840968157a64a589c06980cd039104b61909699025a30e41a78c30825b22cc3fb92ff05060b341ec841112261af43618b890fee4bfc46485c70ff21d7c0d881e90b4e261c92c8a4f0fd600bc09686e51a7a4fa44f481830c66055c3cb860886430c846c08021115a008469188b30ffa20942088a911636152c58e4321896e00845648acf06422b0225bc021096e22b6570834f15c512de51d84b69123008457948838b8a101a3cec3f30f39210e61f8557184d21061668a849043008452a47f38e2e2a5442088b08eeb010c44842a783365372100c5b3076a03241539619111622543f5877504010cfe17283df2b1e0cfa3f2c3e52bc10a9e35080c9054e5862396c66b20291c060058007035d19ae41084aa874301bc9d2807a86bf430485981bb1f450c7e80b927108b24012025c04b0865026e0048eb08123026c048802284f3210c6a2416182c22104396422b83823eda059c6f50742560411581b10eb2220c1d080b31cda214438082e907a20a3c392824106d6446ca7d914d063e1bf4300915f03221ecc3df835f072e23c412e94cf0cd609e21afc3d105660ac439e80d50ca609749e0835f22590e8665e83a104561fcc1d0822b192e337c6a282e50d721f921d0c0b307420f44a8d43f5917216721d0cd07045602cc6948cbd192e0f6416a95d707ea2e5a1cec5b117f5092615a82b704920e5c14481a5043e086c2c580fb02b60e720ccc19f03320482115c0b307a20e8411582b8839306942c18581043e08741ca80fb09a2072409d4883abae02ca0b0c5cd02c11f86b36819d09020db43f0487b813e076a363c3b505061b1a435d6e301c6054476c415d85de0574af3485b911a09fa3e7c92311391ebe04f93228167311c05987cf078e08aea8186f481671bd43d787cf016608aa3d7c7af188d08ae694822b172d1f3e3e78d0685270a4c3f548438aaa34523d7cbf5192e1ebc69c47cf9a521f3c62343818b7e04bc240815f07011f3e34e82db0f9d01161e985bf2c3e0112416cda90512056a40dc72d100320b428b46f58e3a1bd400746c78d8a1b1a3f6c15103b91f8607c809f02b6076a27cc09f06e60c6200ad31d2cda170400a40bb81ae134427c819b01750e861d08d068fb7137c3f6872c8f9f584c69c47cd87ba4c52095c1eb02551eae07385468f331d641c04787824204721d0c75922820b543668f6b191104ae2ea83b107ba0e7c76887f90d6e293c2ea83b10b620f741cf96e111ca0e843fb80c702564c1400d82128ec31ae416a921e8e8f0eacb2247098ba605ae079958c82b7056c0b580228703586caac8d6484570e0469c4229845208ac3f5462f87723142313c71715fd17962db874f0bf516262d78c508ae71a842b996188af73d74b0c45739be2224a2a3c49d0a8d154e35c8c508a3f16a424e87088a2f172c24e8944883b137c20e44f38ba61f6a1c7c5b50a49036606c869306b61f2206cc2412666036470e838e89e30abc13d415f8796373c0af8223041112de2088b0e864316bc19043c1818a1a7425b87cc870316c434e80c91b36565cb0a42b996520ae41e083810e9e52c42788b1687032c5c1c0822d09e22bac56a8b0f0f5e2b82278cadb15e6105c58f44dd91da12de2b9887a896b16c492c446987a21a94320874487831b3423483c1227912ae92692a308c2405a234d5751615119e9bf83272d010fe6593850d15fd0fde7fd8eff17390e165628b0502aa2bda1afd51321d50ae65948b1705722cb41af8699070a55fc11680bd15ca0ef4b0c888b11264bfc3e7961d12562b421c2c3851582586444592ff15863b745654385898a385c44592ff15ba3b74571438195e62b943f08acc86bf2c5c59686990b5e0e141af83812afe08b405e8a4710f62b421c0cb2d070a0d7c1fb86b914aa523c1c08abf01ce35ca1fbca49291e2b0a1afcb2d0d3216bc1c2835f2afe02f452a887b15e50f0635c886a86bf0d7c5618f3f14890d7ea47835e870b2c5caf18b2d070a0f045618abf07ce1ae46b98acb01ce56ea1e0c4c511164bfc41483c11dba2c7a1e0cad11ae62bb407385d112390e1659695e302120d7c561841715950d7e2ea8699077e131427982c51116225406388dd260a4bfc3ba94651dca58144629268800b04ac0024321859a0f6450e42b986420ae4595835f161a578c1c2435f86be2c621c2cae711d62c821afca5706be2bd215cc32107820e145848b01149a16bc34c83f70b720ae47238ae887ef250456f4385870a0f0619083c116122c04af18adf2c32224c43e95e315be2ba44568b0287830c841e08b152bc62b844758b0e87830f742d796f30d3227a416a8af12bc62b72190c3c106410e161d9838507ed) (ReplayFast.packedGroup 6 0x1244060c5c3096d00ee5ca8d35188607a43e740158076005412c8c8f1b4e34c200ac03b002a2ad201dc015018203c414680d90a96171c2d0876f0076326a078c0c1002a0b3c146966d0a96171c2d085dd10ae4bfc54a8c630922335201dc4911a79007e5598a970ce22af200ac0c1025a005400f80f1191e00ec6908c3f1a861b94698403b87da0f1401d9677040a134415340f1acb25b14636849119e5007e06c801f01e21c440608015003e03c42d0812d0a9612443578cf881e3324c38980d8803f168400a80c12c6a59dc9a68159019a140c26881a529ba596400f896d2dd5007e63784fb18ad005606c812d002a323c31a8d23003e1a042488c34803f34fc14182cd065a34c43f08cd8802b04b43c080150d02104461c40158f02036409688e5059a0a0c31a86b1003e0e7c69a86c5002a337200fc3f30bb61d5414182cd07b216842a5832d111e124469e86f3003e15cc0788f93052d223e6678d1b0fc31b1400a478181b218d464987138a96322c3c08c9a8c6b0fcc06088e50b0b176c3cc44fb92ce31aa208c5a109210e7e166835d264e223c31a8d36865b0b34149c3ad0f99077e4728c0e818313ec0ef80c104b2598c69785c70e26599a12ccc01084e30d2060c1df01822ad20efc1df0b42036451494a083ff0f741d881e910ae216443192ff0ebe1ffc46481ff073e50d4196829283bf104406c85a10182171c12c85850796077c2f088592612365446d89151695077e2e385a10796178442b92ff03be258c5ab42598b42298c52e86c507960962208c3dd01b20eb41f985a10182171c15f96bf276d0afe52d8a6308222972060c0d909f6169c1db88f3263a06742e080c106e223c42a485e10fc22162060c8f309f6030415f8c3d1a5e32342088cfc857f0afc4888ce8857f169c647819d121a30d436282bf04b124362088d3091e713ec0f480d9018223cc66b8c3d1a5e1f3c64648f38182143466c44fb818213ec0608b552cda039c5c283a716f513ee5b2850d171903062d080d9018252843af885911de04b427d890d1a490afe2a487ae81831684479812d16ae2df406082be923b597ca504585968216145a7491594d22d6c6d38b8a922307a44728ca3183a33cc63683a70d8e039cb368cc48f9b0d743e6490d8d021b0c64944fb89f6177442c875f2b3e30dc2488c0289f731fc2488d188953055426f854b03d2177442b88590fde1d7c419959d09f612a464184911a35242eb3680e719d631bc1d38cf48f9f1f3c76e48f38b8e23ca47ac2830d8a0e9c00a82cd16dd23ce2a5894e8e23351c6ca888b25fe1c42478c19d0f5d23ae3a8959891b70f1ca8147078a961c1a3f9c283059a253400a40fd85aa03f234fc8db28de2d4a0cac1950fe502b63a4869f01592396179879c91c7027cb3e48dd87b6218c3ff96f691b3169c5a448d590ae216497f930911aa58645e18a9517b923565e48a9517e5234e0f281db0a925aa2468c6a9188923369748c38854b0a945f048cb8f4e2e22462cb392cc62fa2460cd611565006e6b0946500363b921e5c3cb17291a063408c428e27152c1e596631a611a062a58c3e8a77243473e8ba0897f5abc2a58f4719b101ae0358aa48947003c870853f22c102b60f585e110ae4c1442c83e927625aac7729465149e1a2c32e87130a761a04a7e84bf015a128a45ec7a71a7922de09e81fc916b4f8caf548b18d325852444c5a70b462b22441d47f10b10fde7fd83f71dfe23cc778483b836a20ea0fec3bb0b4e07f243dc6830d0a032a3f5c2f30fd521462df888912c91fae010815301b22b6c3f4c01d163d1f863af95b110f51e76360888102a51cbe59786c387ce081a360c153119a03645f0455384a2078a27fcd210aae34321c4c01d19f10b8e2d385a1166d0a566f692e48433025c01141ef8d360ef42a9418385aa0b445cf4153800a315202dc09f2bf5001636180d9176a31cc448879d02a6301c0c1805b16b20ecc4d085c90b4a06c46418219260a59ac2f188630f4a0014972418380b62d641e485c90b4a060c27f835b0d823e7a0a9c8910f3a016c5ac8e171905016e02d8997191d016e02d854b1925016e1d983db0b9207ac2d294290bc2237c42c88250ebe4c2439781ef0de2054c5ac805b140a301a0a9c35b1b4a0b8c1c4829502a6301a02dc3c907b617242d285e111b222d442c400580b600140fe479d912203645da8c9b2c6e2d642d388f68d8756040e44249820a322a07ec2db1675036606c80fd049231549b38c72849303f444841658c2e523207ec6c3049205946c1879d181e0f9c10380fd0f2e32ca3cec3e71816081c6554797878e4ce2372cd931db91abe1bd86ae8d87059406c8ca68493059412446bd877a303a319d3f528d108de4b6800e840f0b4411b416582ca036410386098b4e235a103d367040d0f2e2a58b8e840f2dd40b38dcf0b024c74b1b8cf10796081c2e383e72cb225b445e45859b4e2dc22a6c71716d514b62138cf889931c5c55044b7893a12da0b2c0d902c912deb3a852d098d05960108f251615036625b80d918a902ee0b28d850dee05642c280ba896f036465b834f19610e062d383b1110509260108af8846f171c35c869d2695036606c879d11221f840e4cc9302e31434631415b8132049a0abc5c3099104b62e1854c81b31e7406c81572bae0fcc2ed85c7025a)))) (q (q (ReplayFast.packedGroup 6 0x5561038b58823f03f400a88e5177e2fc42e185a316722fb4b32959e81fb03f400a803b17c258bc6928d21032a333a07ec03b002a239407e8b91021a172436083b5023e2e042f0951510ae216469f93050ebe4c241828de90e6233645028371225d047e2e48b911732350cb3294a0821b2efc5f68bf116722fe40aa870681ff04c40d740fd8076005447283c7170232c46908be11a4a540cb128cce815b2d8c5be880716a100ee0568c23015a00ec2ed80fd2c2e33bc356875b0d3a465207ec0fd015a596207ec015015a00ec07f961719de33c407e40ff821a02b407f96c5002a03f607e85e110b24c24b0c8d0a821b00ec07f80ad2d8a005407e85e110b2207c419934d017a58d409e8d051a02137c27e86f1127e259207fc0ad19dd03f62e185c9179d02b608680ff01fa02b42d1810f95121ccc603410d815a30c207fc0fd015a03fc61888e5285a17242168c4a81ff00ec07e80ad11ca0114b0b9635269a0f3461885a301fe0eb404683db0b92176c34096532d2608cc073818506b604940f185670912573207fc0ad03bd03f605681bc81e30f5cb7840ad875e00542e380ad05b203c451b8a2d190503c61ee80ff0ffa20943d040ad875e02b41188aaf0b460a1a056c015075e00ec08681692c2e522c07883db015a03f469286a1021e15243a440fdac2e351a056c0150076585c0b4948b01e2171cb4183db02d202b407e9619021e22542a495c881fb585c07e8c9a815b05a4a459617075e34b428680ad199e343424380a10ac60772087d6190d42222c6e5930506b60a52086c8e50bb6043408f87550d62467c3318d46821b005408785c7021a047e47285850075043e2e384ed2d5e178443187ff11662ed207ec3db075e22cc07e8322821b348c46e85e1146203f610c87f681e302f45fc8be12c321a8444988232ce22fa2062c10519f101ae65b8d951a6100ee00a806b018a047c2d3803b01ce0fa43e540c596ea01ae035803b018a039c2d3966a818b01ac0de8015021e03245f0406b807606742e480e707b6084c98287f700d62cec00e8b4480d722cc5ac403b802a03f401d85c7018a169c0fc85e310b21d7c035822901e103165308b3116e22dbc2d187a68077005407e82970076172408680c5040a2a22062c8e5018a29ea01dc5a7117e00ec29d965f24b100ee45f85a711ca29bc01d8a6a852f0a5c15f82a516f2150c5a242a58fc61e9a14bca59165e0a9c2a04231802a29da114c5a70f4d08162d3803a83f32e7c5e6966314e107861188c74823f2e7c5e58d9b0ebe21643eb8bcc815b1544056410f854e2ce410292588077178c42c88630ffe1d7c92c92e703d200ea07ec11f021e172407e81e1183222ac6ae41e18b9207e4677401ba60a07ac1f482290035047e07e8b74821f0a5c07ec1e1021e03f415d83b10b4e17242ed82a510ae216443193050ebe1ffc97292e724b25a140c2811e854b35749748c2881fb172447282a516862cf407e8d5c854b172451887fd104a35745c041e1833a06f400a82a4823f0d6c09e80bd03c2135408f42a78b4e168c59940fd875a0f6c43187ff01fa0fea0dec0151749043e0878d01021e0a5c40a81bd11ca172448e8ca6852f00545e9425982a608c46504219a60a4bfc32a9464837b2dd4087c1bd0432096414b82a7186a043c60042a78b4e52843af885911990a5e0de82bb0431096647282bb181d08665a481bd043209645c296b125d1096610c85a125d22e2210cc3db10c61ffc07e9434840b1d7c42c87a0837b00540de82e3033a205c9748be88403060c1bf41ff8b8a17720dec8e5177d067600a8b3882bb02f4391412da7422642078c1bd19cd03963469361004d0316b3085a715362a64064965f096900ee1da83dd05960bdc7134015807600542ed80c52c2e35b43ab8e0e818b00ec07085db09b203149759050818b039401d85db09b203845a482dd1702031483540e580760384533803b151200ec55785db09b2032434e90791bfa4de4a23907a812f48cc14e91e48077005407281ff007603c404b80d9073e332c6098b67192607a41f38200812f03c401d81ff002a0394102966d0902067409680f907ba05740a88023012e0c640ee835b0a92237a102cccb1826385c5b340f1807607fc00a85c301e2086412c82972cda12040ce820501f205740a88023012e07742a4964918450a5e60a96190d420324445889325fe208c3fa967118b9096600a803b09f2333a10cc0f10076005412c829709f23052078c1ff007600540728219065a03945ba820512c500ee00a80e501e2036401d8c9281e307fc2d2872b002a03942e180d905ca0ee41f18a95113a22849848773054e07a43c18383121e58640788c388707320c1418c3084030a0c100432d913a4c24153cb812c322d220ffc01503fe0cb41538383073f081448543839996304c3618c5e865b07fc00a85c3054e0cb42d383832cda12040ce820501f205740a88023012e07742a489550bb90e0e6678c150d86318a196c2a703fe0054072832d2cda08145b880e7168223d45a7432d969a2cfc3618b62854f07fc00a821904b20e0c14bca3b09f2072212ccc3119060a0c166888e843300540728b4916b21fcc5b54205acda12040ce837101f2057410c831883ff0054072850d172a07fc68287971a8d07fe62185a70b8e07fc2f140f18d8a) (ReplayFast.packedGroup 6 0x4bc1fc402f800a02dc0028021161603040028021005e044c0a98aeb16262b8445982cd0ffa20944778b11025e04320a9c0050042054c1908aee82a7168c060800500422bcc2e180050bc6218c3ff81528183044cb2180c082270084002802f0042044c0028b0a8227001408980050042055c57983ad080d054e01088b311590436580829315f502b600283ed0fd612cc1e287252c6a575cabc8835015a1a443de40c1800a1fac010802f018200842ed964f0ad61d5435885bd25a1030600287eb0bb6575c3cc401b800a006a05dc0051121006e0108891164e044c010801b159902de0108ada807703eca6e80690249006e0108157162e2c7c362849100363b72017c7eb01b22b4a00dc89d11421dcc06040058036172401d85a70bb600141f287cb0bc6039c0798859037a1d7c05e872311ca32da002c015000a5bd400d803b0b4e176c0a98c8b18c6320c1f087d70f962164073875f02ba06f2002c02f000a00ec00d844f071100be00d819702a6007465b401b8f3a00ec1db801500360434b7a80a10b4e07a42e380b7005e2fa45e38be112920b941ef8491093a3b741d38549113a2284073881f0f061dcc43e811d057a131c36f80bd087219fc21084b0816f171c00a801b021a5bd41e180a10076169c5da8c6307da02ec1728c93080a03e407d84a906b6323c05b876a821b00ec08682f3000a03645f4838117a5043608681978076169c0cb81cf12a233e444e88a111461b143b9882503fe33bc0608d04839f065c01d83b70b8e00ec2d38406832f00ec2d38c8b054631ca05bc185016d050e0d2807a821b03645df401b803631ec4408d0c803700ec00d802f0c12169c47b8bb4805f360c00a401b8076169c084810d0036235c0a9401b8b8e169c2f188590ebe215c1db81970e465bb401781430035065e5e98413176904362ed8759032e0364086803a832f03648be966d12de04648b78fcf08ae117422d915f231e461c9c69467275a1454a15410d8b4e171c2f1885710c64bfc3ff89510c221b7205dc3c307da1014a6e819b032e073c3c340b78ac61fb201dc0b7021a00ea05bc0b7002a575c05d81df83be2d6205dc929002902de00a95d717022ce400a803b2bae176c5ac8b89074e039ca6e81bd0336065c090403b802a00ec05d8d8514e6575c2cf80b703ea172412c8cef097a078467d41f5976e2f545e585c7097902de01d801501ae36142cf80b70bb659ac07381bc816f00ec00a8d850b3e575c53980bb03ea0eb45f08bb507b20b5420380b7127107d60a98bc106d22ee201dcb750fc607d42e3803b1ab907d61518b7883bf105c5c441bd823a2774091419d8a8e2d4a0aad2f101e100ee2e3803a829b0b5414941458b9a0532099d5e3126503c61d680f080b70de402d411f8a9219aa089c021111100161798004804306c4010410f8e4a1cda056c1f50265023623e8678808b17442a2403b90ae4bfc34f8db7169d005601d8045002a35b446c808d002a24ba00dc8d7003502360de8015815a00542e49661011a169c46040ad8076023400a80451ada299c0828b88811b00ec2ed88eb013e00ec1bd8015008a35b447285db078e3674a8d83d5011a169c1dd81fd11a6152409e811e811b02340f58155015902360a9820716bd0056046803b008a35b400a85c714ee598459c408d807601146b688e50bb656641bd81130ac64b8c0b687511b3a0f1c2dd83eb011a043a089c09f00760dec0228d6d002a23942ed8d9d07d6211c087888d054e08143e38549042607240a2872e821f027c13f82770cde4dd40388900811b55c4aee8744808b023461f804502261684046810e808b01140ef81130b9207ac046819d0b42312c6188d950d32222c4498823095e30e20cec76f18950116472803b011a067410c8549008a210a10cc1130b92168404685dd10ae4bfc6db8c0683bf02340ef419d811a044c0ef85c90b4224740468b48822700545d2808d811a067408981051a6102360468ab50227005447285a10226088c10c823104663654445889525fe209412f85c90bc5097e01d80152c5e2f1c1f185ff122508ce2d088bd17f108c665f8bbf0b920bec65842298c3613f2089c21904520b74111934d017a168400a832b10ba1e440898733191508a610c88e5002a088c11483b5176a0f045f04229a69a02f42d082dd177e0cac42e8791022632da111c2190b42088c2e496611195088e10c801511890866046801514ee1684460421390ee2eb20cacd5b01fb154c0f2408d81fa152401d808d032a2394086804586f658d40ac934d0446011405081e300ea09da046c0fd11ca13fc34e808d0d621ab410984ff0d3a171c3ec8c8e8427155c68b8ca90de64642046c03b032a2394022808c840b2f5c4408baa83fb169c2e488d303c604f40c293ed03f907e69828c0c832b06740ca80fd00760054b5883cb03f234fc2a88d110a9212fc10c83710f3622dc29041f98a961d94a50419d81fa0054b57419591ca00545df96b11261047e2e488830bc104362ed88ea811b4d34b1a83cd011a0dec13b827f04be21ba07ec03b01fa168c0ce810d0b92047cb1793bb1a8e350c0ca8ce2821b00ec0ce80fd0b460054472810d2c5e23540ff8be8833b03f408f85c7033a0ed49a680bd0b461a743e885dd10b2207cb388c8a833b1a743ec8152823f047c07e814507d2)) (q (ReplayFast.packedGroup 6 0x1469c4293800a2fda143d67b2635097e24c8d4d092909663a995a70ea10456058811529b1092621d9276825f174c09742378d3a1ab492740cb8e4e1ca4065423384820f24999882d29f508c60028ee08453001437a4223800a2e5a10cc47b053a0a7c82d4205825607f20efc07329d905566dc84b9001d04ae095815503be2e546a383dd1bfe1da20efc12b02aa077c10285cd075a104c64d42058b9a0eb420983dd1bfe51bc64541df97320eb45ac85cd058a2e020aac12b197e3154658814d8afe32da095c12b16c232ec1d885cd08263152095c005016604240a681550ac2077c5f88b951a6a349420b812b06b608120efc005016615841d681df0431081635b8ecd030a027c0f141df83d617341ee86cd03be104c6458c830d6e579424e85b11d9a08148c1421987ba2fa45f086b72bca151c45080e70ee6145c5ec84d3120907d6090812682ab0eb40aa8bf10baa104c64941558b9a0eb40aa81eb03be104c6478c832942107464541df83be2e020aac3dd17da2ce45f481f52bc9053600283dd016616dc12795c305c205346498d3519ba0b540aa95e4829b4e0438e86cd07ba086410d8cd5029a322a10dc6b72bca10ec450929b0ee61c5c28b8cce843333240a68c7a840b14bc44e41bd988630e461386b710025792035c3db07f61fdc3fc930526123b540358d3c8347579445287ff066d047e396811f249612aa0cdc5d5061d05c60028d14803f007c1464159800a1d1a074c00519bd03160628bd281a3001462340c1800a2fd200fc01f018258ec62a80c1003e0344b1d8cb1099632da068d63b153d030600f8071012700147708ab880e3001465e401f803e06f404995c302e1007e00f80d100e2024c0de95c3018205a407482d3108102d634d86991855007e0688093016a06f4ae1801e81a3024c05a81bd2b8608b4038872b05e61c744b680d1018205a435887b7198a30746798f8f0d8d034604981bd045a02d46ca8953111503062dc85d711361c3c1ff4071812602d40de85b9045a570c2eb872b05e60f3c08893710dee0ffc008819b018201c403980d1003e2ad416980e98526336200fc0e905a6007a074c01f264e333c2658cd4803f1cac00f40d18e3a1ac43db896d23c2441494f8533259e15940eb81a3065e48f205ac09301a208b4ae180b501d231cc1d682df0f9a318a068c005192e02d607481bd043202d40688c4b1a5a0b1c69e40d185a64dc42e68d2d1a86081469e40b5812658d40ac934d2c2e0f4c39285b90bae07c406882cf1ce6533405a859d10a2013602684e881a358d40ac934d2c2e0f4c39282d307b216e4ae185d705e607c43e180d1094a167427486e907fa1a4c149961119a908660de80932b861c741168236840b137c2d495c12812127441583870f2506f600294f901d1021e228808681d32a5c07481ff0126570c0a68aa081d3024c0ff822d154d024e0748205176a024c5f69371174a369c5f4409381d2173404981bd07ba365444592ff0bfe1d2a102ca7701d306f41ee80930b9e081410c93712c9602f40748c0710fe320a074c0e905a6530210cc2f5191e365444593051daa322a075c00501d603a46444207800a325a0dec207037a0864049957f017a320c2ec8c8a843331cc103c20701260ee42e682c517c1081e79f8093040a29c45368d6d14ea17343688db6840b2a5c04985cf07720b1455741bd83fe067e00294f88127067c0498c9a833f06f41d684148127024c5da8249152d024e0de820504320b4c1039617075a0a4c5f68bc709be3c4444e88a510661ffc277835b01262e9473f8be08127585c5f69635027a0f4cabe80bd02222f840cf809309ba16a40f186930a9208a210cca77040f081c55784171565081e0748eac840b00140de8bf5075a173c51b81fe837b073c0de82051936081c0e781bd040a34b4109c4cb1a79081e0e781bd157a08163a79598837b00140e781bd15762fdc64c86b901d2085420c8ce0837b00146b681ff192e00145fa80051a5207acb1a813d269a02f42e6820509be16a4b1584dd113a1a4c41981bd0f2508160028d4083ff001455c41fd800a341a0f0c2f12db5073e5e98aa718e603a435c82d702061b3484d41bd894e14020b5c00519ed03660028d4880431ae4102401b820a32da00ac50d178d0016010801b03c20054002847e803705ac579801b002a0f0c0b595030391006e0de801b039e05ac0fe80d916b2109464141cf82d62a5a0dec16b039e06f457941cf803605ac63e85c30bc6215c97f85db09b21b340fe80d922ee07fc0e782058d6e31aa0ffc88528de2a3a0f0c16b15e5073e2e383dd039d05ae010816b084e2c7c0f08015078605ac084847f084e1434a818cd482d708140f080150786001423f950302d507860ff852d03fa03640f087fd104a0bf448d41ff83fe08140028aaf069e2aca0ffc1ff00362932102c01b104107fe0028aa683fb006c16141f5a74e52820f0c3ad1031073e1d6841a837b4dc400a40edaa72222a054c0ed015106963378354832f15345ca416b8a1a2a820aed0a9214a14c4851415780d2069a0a9cde919a904be0b5937b0fc9044e1c280b7115104369c0957b00e6086a060c1a5043902ee30594a6816f05240a78b72815b52f49c0802f80e6047200dc01b000a00843f480ba803700140108adb005e0014010801b015a) (q (ReplayFast.packedGroup 6 0xc1406c447b830e03a223cc4c10c4d113e36a9134887f0264ab2442da3264ad436a920c884f09fcb008276884b052460741958c1e3aaa050c565082202840ca44218b6e02ca20ec3b90d79106e3958cb70aba32c435b858882271984a5b40b7822602dc5ae41498292053c5c74419885e4e64496431d86ea0c7220acc311a5a375c5c0422ba24a08ac85b432ba44a48ac22b8ff4860b02cc0ff4249875e1b3412440c9819202cc11bc3af046d0afe1b58e4c819302cc06c80c907da230a064c415045a0324182832b0af60afa064c415052a4cac44592ff0192521419140c98b6603241d3441581a202cc42f44118142134c09340ef8d7258ac766942301de22721c4cbd3071231ca18fc31f24e2119422d9272846f1b3411b4407a3163f24225916887f711e4a5e43f99b72270a1fad1831f9206ec87343e78a4a4e541fe43e58b0654321f0c01909490f7e2db846887b343947e381b321850f5e1eb91170c7244321ebc63d0c76456a1e6c5d505890d7e6a6938c838b071487141b786be06dc0d981c121c506de7e181b71f650e9e34c88a709890e0e32683fc87031344a66436187460fd2161c49d118d043608682c305aa0e02170c0b30ea1093e17a82d506d1092690f810d07021d84161410d85a20b6c15240f1813e043436680f1075e03c405982378eae466a086c0f102c20fb408684d5024e0ebc36692772036115c22e92512556011ca404145a5261b6494640f182c2051406382d501e21ae411b8d351e22228443e86de846f51bc43c85e68437086cb7f8fe684373c14230845b23d905c6aca817123fa11948ff417188b6117490741458216031c35c814502c305840b8810b19c906f62fe85990bed05860b880c705aa1b34311913c81e3042c06380f10d72051667c95c30216331c677881b1a0903c607895c3018e1b3435c82d519aa1c7469a8717243903c606383d905aa093cae1867f0d9a05142b0871d270251bc45287ff113a207cb098693043633746928d3f01e258f40de851f1de632ea0a2c0c705aa584c34983d9013e093cae186cd0e3a4e0410d83f71a4a05149c6963d037a039c52593aa821735cc0738a79018e042c0d1822d07da1ae41f38145046e3c442a3889d1a5a34849848d9519624cdcac082b902c2333a0a2cd350a8e3492085cd7301ce29e411680c7021652c4124823707ce0e9c6968b810e2a30c2085ca79045a031c1248237018e08b453c824907da043408595c31b9a031c1168a791ae6039c12483ed021a1b340a242499a8e2e5469a83bf0ba20b14692414587ce086c0a242379a7a2e242e683bf058a346a085c6cd1ae6039c06386bb02160f9c0a2c5471a19042e21d82490bea0ae42aa9282818f031c08595f507da05140d182e10d9a04345798c8b192631ec2aa843b0d6e08dc2fa928285c3042c53c94b10d5a326c1c186cd19161adc96d4145818e0ae46498c8f09be153c0a2810b14f2326c63188e712e9042e0858c8f191631cc06382b9034651bc4508773113e1dc42e886b7192631ec2aa843b099e131c073857d12b2533211bc6b70d9a55ec12441a38bae358a085cc730216031c57783dd046e2d5caf18c0305c2068c64342e186c20d8c62f857718a508de0638aef26de1e6c97f946f190d044621182368217322c26f8c73018e172c3668c830b52127415c854f02161adca37889d0f263d6c2fa8f888217320c24e85a90d9a172c26f860518e5031e64180c72b86318a063c6cd19160f8c06383cd0f5635ca063c49d0ba21adc1f1810b0b5251bcb1e889d261208440638e5f0fb5031e085824f1806325408885b716ae0b840638c78879b1adc0858c6f093a17442d4881b0fb6319c2698f448217042c1e6824f2b861c7436693811916324c63183e304350f3663d810b8bae134c3858c8e818f0ec4211849d0b6207a4085881d0a3e57bc06380bf0d2a1a5caf286b70ba222744508793149e1dcc27084e3098e10f421f862c8597123c9b742c7858e02cc16543cb8b6a15d205ac0b518810eee3708e3a87071a6c34c8bfe836b436488181b524750cbe2078fb3037e42ca174c8ff17421a6c5f142cd950635a4197869d059508ce6f18d570366381a116c419045a08a20ccc199046508c6167805383620e0c1ad81fd06c601c411881ff00a607f41b18071046207fc05980d10eaa081c166914080a702cc06c82e91b3e0f2412080530de253ec70c8222875302cc3ad406387920ea4467806301aa0eea1e3d16f1f9e115c8af43c188ae473215dc69905750eee1c68f4a876f111ca228eb2874b0a949df816a867f116c01583a50c76370c303877b0ef24e2c3df823d1b2e0cfca3443b589ea1e52002c005164909e60028278875f0014a7040b3800a02ca15cc00505710eae00283aa869300141a4439f800a2b621c3c005185d0e0e0028e8a87030014602437f800a2eca1b4c00519310d3e0028d2a866f0014694432f800a2ab2196c00518c10cae0028b68864700146664321800a347a18cc0051a650c3e0028bee860b00145c942fd800a2f7a17dc00517790bde0028bd085eb001468442f1800a33b2171c00513750b660028cae85a7001465242cf800a2ca2165c005150d0b1e0028c488587001461042bf800a2dfa15ec0051a750aee0028c80854f001464842a5800a31c2151c00517cd0a5e0028cb4852b) (ReplayFast.packedGroup 6 0x46c9f8400d801a027c08741219b620582087c0b302760034af1842107a202640518383021e50342fe83e50a462f1437f87030e6a525c3668137024209d441b41218d9a52f40b08db104e64d1413689350392533c159410f801a028c09d814b01661b340c583d101320e0c047842122fa1cd408784a9024205ec158418b801a0f44159817b84e621320a5c00d011e026421080b307a21c94144884509ce0d842f585d70e86041ca8081228277062c42683d10166578c00682b90842052c0c580a30832503404c8469268a09d4136817b06aa1e1405194bd027605820bdc1a9284e07240bd81371269062e006814b267e023c05194c702c24f3c6d8414b801a028c2b6410f816617ac349804f0e4a1424289810f1242050e05c81228277050c0c5814b1a622fb409d8d3e8317433c8688453219906060be96cf06c24cca0a1cb9516722e2409dc189128501e603c813b05aa315209dcc4d176e328420b8c9e80f30d8c1c4400d80f2003408f813b1562049209dc079001a124c07ec7c702c10036006812480a30cac0b0400d80f202cc210872500a215842af896f090e11a43438615001a01bc1d085d701f2085c09384a526620482006c42100f2121c23480b300a2157c34386150e4a04ec00680fd0bae03e410f8127094a0e5409085132bcd03f62b080fd057104ee05980510ac20ae407d80fd8d9a45dc870805b8bfe062435a4051816610841e8872501fa04dc028813b00b61d143a086930d4617ac02784a5024e167415686ef1095016e210807901fa014409d810700e6121c2348e7700f602cc09b809b2bc6583c02d81810e1a59bc37386eb0d0e0d642b2837d0285016e24395e300b6159415c817b2926003c3d4896d03920b54481405b82c257ec02d94590572309487081b31f810146028813b819e049a028c0fd026e026c073807901660424147807b020e39dc028807302761d3c6b48127055e56642b68451031504ee1f8813b033a35dc05995e302f60afa0cec42100f2121c2348109051e1c34b3786e70d0e0d542288271031745447e0875d222104ee2108079090e11a41cc83950166578c1e8828f1b161d143a086930bd60fc4093810f017a0abc13b83732d9e0c941f88329090e19fc1ea835b068a0dcc15c813b08a2062c13483d7001e42dc859833b2169062e05b818b11fa067413786cf17d104ee24381610d0e124432983c0826f006412540fd816610841e8872503e629e42eb80f901f6049c2fd812101aa0ce407e8137072a085c09d8745055e043c09a832502860df42b280f08287076c15c8401081d04ee21083d10e6a0acc327813b27960904386413b8b26129409d831b2a8504de0f980b3109604dc0c940fd872e22e4998407980f2050c28a80fc80f301e409242a981661d3c205407980f203f6093842107a2252a03cc0b30842503403c80fd28be1c0c351809b284a367c43482ed10f503f6059807901fa1084a06809b055103f607e8126855302cc210940d00f2578c09380cf057206b40bc824b8026041a03cc127024a01e41e8814301aa108405983e507ce09443a282ad1296033ca068693009e362caf186cd020e01cc125816f025600843d7871d12da4ad2125c0b30d9a04f41ad95e30572215442583f1068a0fd401086b507f217fa0a1c42107a21d14349804f0e8202cc2f58127019e252c282810e80f310841e880790a2a252c09340798c9a10841e88127019e03544a586010866142c38186fb00f207740a1812480f3126c1be8481063e01e4131824b024201dc161424b8f1e0bbc1a182a880f30f4413d967300f20d04125449b81661d3c4d342a989020c7c13d807705520634425448187a209c443d86a31e0d047e08f849b02c105de0bb8480895745d48b986d922690f06888863b0956472c1e08fda8957266ca5997151ff112a62738528870750941c18432812710842db8092894f0584406915e893337ac0b0443b8876058205bc1b1016d12562648ab685373ccc14d905f053a41ca14dc29b053e46c2248d27924a6115c80e431f89320c7c0b0448f8d7e0582243c4950f460582211c3f702c1107e21181608837030ca5443a7a2821b648c7432f87e6107c18441619a1e05845ec801d18f50586197816115550cbe6878d0d099631ea161c1b705710aee207883b065d09a67d48fa11f4e21847d84229a68209ac134849904520d1c38e8867001d08a61358269063d07be0938125019e39da0a6c2bb06d104462d983a680d75bd4114401b80d62a7c0a6801b0f1901ae0a6878d197e0eac03595e3083a106a035c3ab00d632e465f8b61022207bc57c817d029642fa088c4d3196e32c4654869908460b0a035ccbf197216ac1d587b7029a1e340358af9091e1ec465886990422224c4118487025616e46c28110890f134c65b8937195104466078cb1197250842b28ca90b5a0442035c7b7029a1e341ed8cbf076632e42d583ab0362121cb798c0f2bc601ac54f448795f2121c5b041ef996e053465f86630f1a315465f8cb90b5635e464e96f503de303a0a6cc55196205341168b6103d20eac65f86631ae6039c65b8cb909be32fc2d5849d0b961fc43b9958c829b32c43db814d197d123e65f83b300d70b7c035448799721edc9b787a5112e32fc2628cb089031c0cb4740a189a60282031c00d00c503ae07580c088ff))))) (q (q (q (ReplayFast.packedGroup 6 0x3ef212ac2550aca0c6c12a856505b9095618a825505bb01ac16e80d084ab0c5419d840b0bea09540ca93450a3a213212ac3150676102c2fa8109003e09540e4951b07d65bd419f838d06a209b418e41c985ae072219fc109003e540c1f5838d07860d441a9944503a20424b48902327d6121a19dc37b062905de1bd817710d90ce692a927b036e407a195d173043a4542192c1031f350c76084969127ce408a0bbc27f288a05da18dc2df03f9095612a831585be0b5c63942559b0608ee16b82dd180d030eb778315226607840d68fe10c8654dc7ce823b27320cd434488e90d0e1d347f888390a6200346928b9501862ada11dd13303c20c548858feb03c206b47f095371f3a190c6198fed0cbe4d143438ff10cde14c47ec823b00ca1ecc3df93d5088a095218acfe503c247ea185c0410866182c1ab42ef81661d6c8d442eda97a25bc09242cd8e3a06c46a382c388f2003a15fd01b2556080493b42bb9f76451c0dd90dc81bf037cb528620819f0d3c0678292856f0e9417b42b1870e5142156c23122990aae3a795ca85130a248b2917f035a4552151d151043645c2030c68b00c10a2614481cb0436453a144d163036a454a137d08d211206b4843425b84b63832134c5b51b6909968f991ff035a483a131d1f1039647b2042c45101090976228842884971144221400188a20002115c451088105862308160843b118c0b0421b88be058210bc55502c1080622e816083c3116c0b041cb88b205820dbc45702c106d622a8160835b114c0b0419d887a05820c9c46502c1062e34982cc816f02dc1c24137890604da0adc5af1161044e06a815a80bb0174089410b82160322063c0c70191024e04996d4830717343ed4181a97a5bbc08f41798c86012a0b8c16104364eb40b84177aa82121a0bac18304022ea20b6c68d061258b401341558ba20a8a09dc1551e9904de15c85612759043e54f81751569033e27982bc80c70abc355403d954e0d8c54f400d816600342698063297a018c04f83d10842003405980cf0bea1d042f480630236578c392810f0a3200f2087c0b300c6003408c80cf026e10841e885f50e861a8c3a0811b2dd217a43928511094a0064034850706c20ac4132810f05721b3406d8853036904de059800d019e134c2b640cf87a202cc006806309a6033c0b086cd11f2460c8ac845322d100f601e8180819f01041c1406980d23cc49e181a680c702cc031800d09a60edc21083d1016600342698063019e04d439d80fc826b07940d682b8819f018c059800d08420f4439285f50bd21d0c3a086930d46013c05c859d0a224f2c9f984e9026a076c15d82b880c702cc00684d308420f4439280630e8a1d0434986a30d4a17b42fa804f01721674067841901ee5a340a540f7826a04e40bd40cf816600341e8842100c61d042f687450d26013c39286a3017216742fa80f709a6578c27384e5019e21cc293813702da04ec158416d862655b209dc4d310e60584af180d502f20c2c09d957b0f8d04ee1c0836b07e104de349804f02de05b40e58381036d033e21083d100c61d14059800d0e8217b4349804f0e4a1a8c05c859d09ca1cf426985f501ee0e5ca8082ab023a02b406794250e7605dc04d8193030a04dc07882b8826f1b341ad84d302c204240d8837d04ba04dc35a855511f6031a09bc22b232e460c7e491691cbe0cfc88a40cf89a617d407e406381ee02cc00684d302c210841e8872500c604dc0ce818b0df61c0c06785d70bda1d0c09d9501023a02b404d83830f8d04ee2eb84d302c221cc29182170276078210bc09b0ee907862eb85912bc605e40dbc37303c1033e09b819d03161c0c03180b3001a134caf1842107a21c941b088730a46033c34986a30e6a013cacd859d094a002400c8178819f04dc2108063033a062c059800d09a60f44392836110e6148c38180f702c2578c15b82b304e2033c06a83f7088e4e04abd95bf29aa185400984a502f216743d7812b12da00847c2419d8166003421083d10e4a1a943278743056617b41b0418b884202cc00684d307a21064031814b2cde0c5c0c580fc82970584343844707ed04de059800d09a61c942c585930b2e04dc28d8dba826f04dc00680b300c6134c07e4137826e003405986e900c6134ca22819d02961c320cec50f031755ec0bdc1dd0585052e21084690f8904de00680b307a204dc0318317062a0acc15a8397022e4eac1bc82bf057206a40db41378b16018c05984210e6a17e2083c6cd004225b496540b99242129405c811c80c710841e8800d016617d43a18693009e3d4c2f484d302c21c940318397051222e41b095010a224f2c9f9811d043e041c03983c680c710841e8800d016617d43a186a51ea617a407b84d30e4a058403182b1015a09c435f40638d26013c08b892100c608742ce851127964fca031c693009e033c490859d0a224f2c2b684e90e1a004c1b683f100c503de059800d09a6578c21083d11ad20aa4b0786a5072e21cc08780f701aa2484157837b2c1e0fac1cc83951b1629e40b082b9026e06a40db831702f204ee00993810f8d04de6c587250bd2167428893cb2d9e0c7438640f787a200340598d8b0552583c1cb810f07d635a435186cd14f2134caf182b1023a0c5409b809b06f609c413182b902f24fbc0db871d015a15b433e80f6821f) (ReplayFast.packedGroup 6 0x24ca7983df0bea0a4410581190236027c04a821900f20ae2110c6850c7e190c030827903ce182c1ab80b3044248b491381ad246e17d491c42218c7e079c13687530442477490d82c1267e4b6a148d1f5240206b490842218d0a18fc321864503ce09b4305835723ba49ac94b91bb0442365a11fd25b236e4a04855971723b508668e3922d244e46ac8f3909f04325c5a059c1ff0166027c11f875b046248e211fc0b31ee9079e34284d5047e17d40f38685288a190c14883951f9d0a462a4858c847f1a140f39445047d079e030868503cd09e6342878a847f190c11f8fc30b1a06dc8b1423f85ba05840f0914e844300e476241e78c161fea08bc11703c205849244117a02606b480140c3836e4a2204acd7304420ff43a940618d0a5bbc0308643012a453a030c64304ea02547de82790d0a078411f8643018602542bc80610daa1a143218645018602540f3811727b646ba08bc64300560a746d987b30f7e365c7b982d703fe421c08b879f01a108fe04a82750c863ef431f8643012a455c04a86450c8644343218061012a079c0158db30f661efc4b4933f24d9079e135911e812b1a1404a81b704d644843428095036e0184322823f068245a40f3931712d108fe31f8685073202520f3cf2f221d025613a8fbf0d0a06b404a81e704ea09ac7db409590061ecc04a806104ea191431f86850c520b8411f80391e5e10ac81284eb03ae15b211fc2751f69079e342864504ea018403281ad012a1efca26933f1faa00e4061806104ea18fc3428629267e409c81a81d71e5e1eec40482e1085613ac2b885f5207d0256030826b04ea191431f86410d0a079c01b809505223f7c81b8db3201e1ecc3df944d267e40ea0f3cfa91f4e3e947d68065007236cc3d987bf289a4cfc7d7409583ce13dc061806104ea191431f86851fa6402c181829d012a08fa0f3c4f7006e018413582750c8a18a4170842b1006202c3df876d03ce3f44032944d267e3f52170c6850186025604a84d68187030c322911100c209d432183630d0a18fc1cf8db30f661efc170439f873e493a170c06104d609d4321868505c21a14321806104d6103c4b4933f07cd103e8e581b723990f9e1f3925085c33fe499f83a081871a14b774061a26a018413a86450d0a030c89b40618d0a0b8499f951f1d5201841fac3af243d0b86342864304ea0b842fa834e86831a149ed42e184ea190c34284db05c20d3a164c34123f90186457949b04d618fc32086850c52481c90590f12b7e48349ed91c1059201849044315862a2a9c16a8a9687430e848028fdb2a12406a1d0c1b707ce25a48e6433d9fca06dc8fd4339889e45da166c5f30ca109e613a86430c7e1a141d0409584d609d431f86410d0a182c13c80b329e6025419c85f5088e0b3219cc27508ce0e7a04ac60b0c1e1c640b9800d083e190c256869d0d2a025419e833920fa5b8c9c3433d8c8218fc05994f30c8a182c2fa8447267e0cf436a80c324250cf696581ad25350256320863f016653cc32286430c160fd436a840f012a44442fa8447267e46e40d691b2812b1994059860b0c5208940c887b30f7e025432d86e3083217d4223933f25920cf494c4419a1fe11341e3440f8c16111c99f841887eb02cc305910b044a06443d983f523823f642fa8161036e111c8e743f58f7e182c3148665012a196c371920b21ea3fbc2fa844d02c206dc942427984d61914321863f0c821a14305860f0c5209e43a9871907ea1a7434a840f2216488491191c5044a064437186650975103e34c8d0b05aa326a1fac2752dde0e321cfd275036e40621c0cfc1036e4582166c381201606b481242798d0a042c1bd836f057206a4166856f04f20e7c26a90fa859b0dec085836f03520ae4342826b04ea1914321863f0c825bbc307860b0e3e183431486c9059a103c1e342cd87421a644ab83f50bea0b3488144199fba06dc8e8440fa22210b411286e322ea1a7434a81910f66196c332865d23ad0fe61bc812a852346d40db8fd682b70d142fa8288829716e46c283f926aa042c05e814b081e30dc6168ba3188a056cad69604829716e49aa94df1b0a1d3c6b48d8b05520a4432386010d561874188849b0bfa046c0a5440f8b72361435686cd0d6a351c354921905a2324a1fccd051a4a16e46c28c432c7a34d21fbc5651562124a1f8c1b725210f9e0db927682a7054c69a43d1832a4d121e3d279203a06dc92943c1a4ba491c0f09000876f1cd4ac343a5874a0edc0e5820120490ede805819325010e9681692bf03c24a2a1d0cfc722ae0e660db9166872f3f3c8af8395836e45ba1c6d039252e06dc9354107a3ba42b496d929726e64402010c71d004225b4083903d03c24a6a1c4c389204a3ffc10d902c87130e2492d819324c10e2610e8161257d0e164ae8d3c87070e0c8059025035a3ffa1c1c38124b60784922438182c206dc940436d86b249821b1d11129c600e47fc436184023f02195c32b1f810c6e7e181cb1f7d0bd67e2831b1f850a8e151917282d702cc17a84c5111620a4384816a86b3086c0d6928a86a7032423d80c086a3035c3bb434fa3f2480c0db8ff2868b45848a881b522e50d0e81081b724f90d067f381b723e10cfe0f081ad1fc10996132826384c606d410d91fc86770294b48431da002086c817431b84363ef216ecfbf035a)) (q (ReplayFast.packedGroup 6 0x3641e2827106a20e1c3568071014e44ea038c37506de032406080d100e203a420e833703d60a0c076961881b3088c029800504160efc06c806b040e0d6c064819f03fe0dbc1ba80c100e20b3c074835305ca156c106879a81b3088c103867f033e0c140a680d101b21a6c1dd414d85a20342053c19f060a0b1c1688368800b029c12480a7033e0c14002824f22810016029835b01920534349816b044638ec4459305056e032400287c882d718fc138828a829b067c0ff814d01ae09c415a414d814e05ac8ca914105aa05320b5c2230192067c0ff82a505ee05ac1784243833e0c143a8405384da03cc194826f26d2067c182875703fe09dc13c82af0486049c08e8207066a547c14d8053075e477c81f929d011618cc000429ba47647ac16091c884f309b413c428b833e0c140ff86a70516156214cc19f03fe0ea4156429187524652137c19f060a3dd41378279833e0c140ff83a9056109be13695fb066e067c0ff83a90192082c2d78699040e477490d82d505820bdc31782d284db067c1828f74847f0b2419f81611fc505360cf830502990866261827a803b007415e42158cda119a0fec0d72ca103ce0cf83050eae07f407986cd0ec20cb2079c19f060a1d5c0fe80c901e608641d782d5054e08541bf40f3819208fc18c830f01e60a9a11fc1fd01921c5c11f82d51e8e0dfa11fc19f060a1d5cad9420b833e11fa0e3c099041503260cf80c903fd07160c991fe827b09dc13e80492c7d03ae03e82bb0372071202dc0eb0212383c9a680eb2c3624841168109078a10241f583d508164e442df87412c6a191c00f82b900b603ac084801f045a0f1420483eb038e16fc3a096352ae24d342fe828d035251ac38e813d270204ea0e3c0eb2c3616fc1e287410c8e042411695350d4655fcad3801f0572018c205960f27220f541f5892100b60aac2fe828d035204f638e813b08ea11ccb4a405b8d9a0d6c09e810903e2152428c829906224ca49e585c10bd20a3411f805b038e17fa11fd2bd08f2440a075c22d0212040c3a7822d0d9a0ebc075909084731ab41c391908443552415a86492989086636683f4814f0ea4053421786e600e40d2c3d1034a1a1a088d46703b503d6180801a817f027c26b405f955e2acc022c3bf1bbe224c43e8823111620a497f86990b6207a424e96050d6e1744088933b008a3b74ae895ef0fde1b6c26380bf036a14dc02f80f51022092a105c047024d02ce38e80b28317480c0da91f8830f062c3569192829f15942b096bc816712540074097812e17d40594141a4ca0fc4819412f956605040ff963b0572053c0c38aaf025e2a5a0a7c22d14ed021e2dc839b072608d41ff40638c96018a01bc03710e221d49ae938b0efe097411e814f010d07b60f081cb035a3ee489c8f8b226106760ce848d27b5079e01c8686833b22ec0519157231206d48b3418f80560212059d24f255206d493a4097812e0d641b681cb2489025e92d92bf036a4a02045d26d253a06dc81f4065a2ae06b48b340398166190c3428039288a09b4030c38122a101761f3901a80731914059911100c2190c31f86410d0a182c04b9233249e4ac48ea80392a4e1ecc3df806506ae0c9c853933f00b9019603080b30c7e025c9198641256219148888643249e00e4a9387b30f7e475493a8065011651340c74097833a02cc34296ef012d017602e901b246a5004adf92b4812f191488880610c8618fc32081e70f824e2c04b91ee83cf018404541c3881e3f6a045d1e5238247ec032946901160ca4719920c833b18a4320863f0c860184059864522220a740ce87b30f7e182c342827706ae4cfc48386d524ee365c8eb419d812e08e4b819224831f4cfc9574175867a47ba0b9c34324ad025e01c8191012e549c905829d256102d636a929d23be46f49368f27215d02ce019868509ad02ae36a92cd253a06b493640958daa466a03cd1f9240606b490a403380f2079c32286430c7e046c3cf8033138a063c61840338066079c08d879f013e01e403086450c7e1a1404a82a9070e17d415c89c50daa4f6c0599182812b00cc0f3811b0f3e023c04f811900f2182c342835704da1914321863f0c820ea42fa80950572271461880ab012605cc5a493db02ea0fa413791290e7e0e745fe40ab98620ae42fa80ab0af202ce10b8c4281570ba415c84ad083e02d429388d12832085c0c490488067079c04f811900f2182c342835704da01843228643081600cc11891eb24520864917403383ce018408d879f023201e4305868506ae09b413c86450c8618fc320862929e602cc0e1820b0066442c837909d095a0a840554033843206748d19063212e199c256829f00661e220cec2ff053a08e4618893b0f6612b40ce87bf20ce07b48224219a39246b479390a084170a6c61884ad209d070ea79811b226249240e1829d053e41720e1cc31127610ec46840b38df230c493784ad20ca410c83a906d1e4e418203cc60b0d0a079c1ab827900c218fc32080b300f24a543b381ad258a17d496e40798d0a18fc321806104f2079c3058357016601e40e1840b0bea4f6ca2392c3252606b493341c38c82362c13680610c8a190c31f81190236027c205879f043255fc15c85f5138a44ec11f8b490386226462540798d0a190431f86430c8a018413c81e704da182c1ab80b30442) (q (ReplayFast.packedGroup 6 0x6cc09b4169890e54ec9cc9425046614140048168807f05840108149007e0a7c1a241439242050cb2a41618042052431b94bd01075bbc19540218042020c0b5883903ce06040b08357023d058626b8181010605ac41c81e70d5a0d5c0b04181810605ac41c81e700420a22041c0210106079c155866d01ad020e041802109ae0a8a041c02101820a7c041835702b5020e14f80c1004200740c0832705420474041937f288a1ab4b71827b2c6a0c4c41f4021a71a5614a12864929861f7c156817b0016001c15d82af053e0304492937f068e00840d542bb82d6100c41886ac855f135c15742b7a41e3f9c10091fc856340a49608201250d0abe9cc8199040e09dc1db42adab0a1f7c09a42a985520bd2155c29f09ad0a8614f82a10fbe052415542a18d26013c060829f029203bc05c800102c2008400e938d2732561432494c30a16109c13d817b068e0a820b0c327288a13c408e40c9819247cc90781611fd10aae0608357051106060c0831e84a70bd41548193043a094a154d17f02c24552153c31b032608048b142a5a316460c0c98fc8807f071ca124023879200fc781802285433a5c1be429f8182079a0c0c63703010a760db902685374a0c1e08161201905160a286d70daa4a2a14cc21b0dae499a14ac2d1152d00d601a836484d3346c69e948f1711096e20d881d104e4c143d2825a82d359542ce412b84da02c4092404982560124068412baaf60082024c021013e078c1bc837b02d2182c33d804b04f60e24024824d001a080c09582951a1505a62238021813e00749c6827f06f20dcc1bd82690ec6012c0b4812b267e0082134c09f003a4e3413f837301a203c400e938d04f601d407bc701035e10c407b826882e305c414bc3a51e761b6436a928d03c240ba14ac69919dd035e06b91708527056c0ac40a78436029a000c2cd0001021e0438000812f025c000414b82960002148c3f70001056e0ad8000829f053c000426984d20002145d4eb000104de09b800080d301a40004283871e0002050c0a1000109f653c800084f30d7c000427787ca0002137c3cb0001068e0d18000837b06f4000426d8822000212fc25f0001099e2f2800084b3163400042538af20002127c46b0001092632b800084870ff4000423f9026000211ac235000108be11780008473569c0004237abea0002118d60f0001088e6b9800084433c24000420d9ad20002105d57d00010826ae58000840f50840004205ab860002101d5e3000107fe44d800083fb534c00041efa81a00020f5c5eb000107762f4800083af1584000419f8abe00020ccc5b5000106462b28000830f175c000416b8e9e00020b3c4d3000105662fe800082ab17ec000414d8bf200020a4c5f5000104ce2f98000821b17c400040f38bde0002077c5ed000103b62dc800081d316dc00040d7a2c206b48a840d1813e0772067d161039645ca064c0c923e208747f340c98326086c7f040c19bfa003441c40b98d1e02e2053c8bb061647d436991f680ff19fc79d838903261b4c18e4071915e0002036c3fb03be0492035d457100a063a02fc71719c5014e533805f1579006e029806b0036095a01bc495030d006e00087250aca122c2af84710912134c23e86b1057205f400d8de504a6166c03f8e430c32392472c83d7006e196478e401b8e4a1ac46be8d550292006a029c05300d70bcc00085f5110e095c238848908fa3ce47bc8dc11e35014e00080530abe095a029c053003e161c10483ff0086163c1cd8725282e087c358828d057239943c681891c11014e00084d304ad007624b8422800b4bbc000c207000203240cf8305003a0a4a000c053000a067c0ff806d00e2088c099964300d60ee41e6800106460c1c190406b80d601b416c8417052d01c6036806b000a0a3c0cf807105c603ba038c06d0002156c3cd92ff2c5501b6064806b05f60bf41dc8155058900be339802f26fd01ae036806b000206c414c406d80d60dac079406b833e0c1488e402f80da00ba022d341090d0016068800505a2081a002c207033e03440648305019e034414a83bd0d76103419b4001859e0114000819f03fe0c140358005070e1ab41d4921b25b61b5c96a400580d60014022819f03fe29ccb218001033e07fc18283a907561ac40ac92d90dae4b7a035c0050002067c0ff830500d60f3c06b96430d9607f404f84d50406088433a8673092e075c13e406b833e0c143568387008a0a440ff4045800a067c15c8305008a059c12c8602808b067c1828005057201ac6b686b1075608e2002c19f0416088c14a8045066d0006000800504d609b2000c00504d60a64002866f03ce03040538071033e0c141b880e900d60fcc19481b1070e1ab48f38feb00020d9c3be40e9840e01ac0a640a7833e0304002826700e207fc13580e9021a03b424487af014e066410240ed833e07fc06481ee81d30014135819f03fe0ea41338071036219bc1778ff323d600ac000877b2716549c91080e923f2213c90a80ed08da488c1a4920281db00e40608005033e0c140ff834d141e238ca0d40e983220a3c12440d9859208fc19f91ec8183090cacc80f2814f067c0ff8305079e0d42002c005033e07fc051809f04ea00e418286870cd21d44103829b081608c2038c19f013e07fa029c19f060a08da002c19f03fe0c140298005040e) (ReplayFast.packedGroup 6 0x551c0a281cb268d001e00181670002010499f84328007059c001815b02ce006c9ed80068037059c33781e6800f059c0008003002e004c0038273056a2422003c0470001000e000811902ce000c003801b005e01e40f3866f0042036c063402182ce00cc017800104ea095c047809903ce18540ee81d7009e04640cc8021034e0f8401e402183ce19bc30581a5020d006e0b380c103ce059c253400780060004034819c80070e9c03f8693000204640b380d500f2079c139866f016a01c2000c1670046000400380090292000c1a786d50115000e0b380230002001c004800303ce03040a4838c8013036401080170035001e00981670159000e02880018046059c000860b0c8619240248031029200ba000c023002604740198167009610cc004800700021ee440796550c2a000c0a481e7005f044c06a80c280075b5c98d80308003004c0b38433000e000c0258033005e04d40bd800101e20dcc07b400182ce012c01980130866001c001802f001605ec0118199034e061c08580c700020534285801701021ae489e82d505a2308a018c2a500620e92017c19903ba1414000402382ce4f6c0178013023a059c99f808900464e34219970d000e017404d402382ce007424c80230292018a019c167012e4f6c01980c102ce079c04b4033812e029c04a8149012e19fc0b38033085e02ac00d807d00ca101c36a916680cb019436a9159035a460a032c0652301006e1c186d5003502ae0a48167226607b489b4095a28202548ca407980f202ac94b926b035a4b1a053c0130896547c08e4097812e029c07980c9029200bc08940c982ce03cc019842f01fa52f406440fd81e6029c04b802f268d03ce0b38033085e0a24053809702ce00cc217814901e6044c07e806380c640b493081b72515044e06a92d481fb05240b38033085e029c1d3819c81e7025c89c40a7812e059c00b918e812f059c019842f0046005c06080890092062c36b80f28113531400680888047059c04b80a7033a0e240a4802f0045029e0b386d9014e00bc0c540a782ce05240178262812f059c04b80d50da61b640a491f704363cea04bc1670186052404b83891e760a6405340c3a5b61b5c90d4033818600cc8c7933f018600cc06a860b02ce03f436b921b273201240c540fda67e030c01980d50c16059c96d9399009203ce93681b52539035606a86d30db2487a06ad2d70daa485a061d33f0c16059c0a480170092030c0f38f3b012e099436a86d9028a06b493140c3a75a19dc0b8407f82ce4f6a034c0c126f100be0098167005d019e03381e10389019e7f181cb1fd101760c3827b04fe09849ba40518026059c056848e808f046449a401382ce004c0ee804702360144b7780fc80a3004c0ee80470236059c0284013808e046c0b3801301e603f4b77805185ea0aa410e819322a5004e0b38013122e1854028814903ce011c08d8167231e3f3c10e915e80a3245c30a811b008e059c02881e70039014648b86150093059c223401b85360f040d6829c8027004c023811b02ce079c33680fd02920e5a009c0510036165c2ca80470236059c02482b900ba05242478449088e4e0430b801309d2144c1d383d880c71b640a0405d808e046c0b3825302990126028801b02ce0124023811b02ce052402e86170442008a02ec1d7008e046c0b384e900264e042474023a2de008c0da82012005014602880c102ce079a028c1670182011c08d8447091d006e0b38001009e1a4c0b38001003605341c881f103ee07cc023811b02ce014400682432dc6038c021817b0a4604d402e81e72cde0dac380405d831a1bb400e405183e207dc02880e30ea60e441d182b3008e046c0b382e70d9a01fc138804f01921b547b74051809e07cc08d80d500860ba40bd818512860e1200dc1670002052473640018002167400d814c808f059ca44954d271a011ca61860d0332245c02e81dd0a0a01442ce801b8726006a028c1f107220e8c0288d6680bb059c31b811b054e046c0b395370c6e3f148bf81e122c9014615996e280631acc79d82970da647fc0f08fe8804740cc0db92648043045c92f80c32055005e12b86930042052408681eb002e008ca12803101820a7c027844d090e050c01ec1d10b3a04e40334031802e55ec011801700424f44a128149090e4f6c34481e70cde0a3c30a883902d61cd41e3817500621f049c5818100c609c4120969100a200f403482b88063070c02e83a112d23fe2011c01700420524011816b0d5a20e40f3844d022600c42438649298a23e415f4031828e00c2089c021004605ac35681490225008e00b957b0042052400b8069000e002409b87df068a18fc9a2868903ce19bc13a8839228a008c39c8401299e212209bd16100d23f041c0820122a245cc13c93990a2a1a240f3866f222245e41478653224618ec48c8329133501a60eb81d127320cac8a8949b0701019e03484d102ad00fe1f781a1027d005e0b0802103d604340a48257007e005c033813727b605a4119c8f900b906061b195a1222105a6a1d9424826f05a424382b903ae4e62033c0170fbe058401f815b0042019c295810d0d12079c13987d31072045439c8e24802f0584010814921c204dc3ef83450c7e4d149ed81e70cde09d40078935002e0d544329144826f45841c08fc122a20804a9d9173217e)))) (q (q (ReplayFast.packedGroup 6 0x82016c271063d009e00182b88047000402a40218042071ca1284aa8043022c1a2401d8e3a0b0a00dc187007d005e1e1837506de34b46678b8119620efc2d983e305ca07a41404013802e027c0008125002609b400d831f023e384403480170026000400d809f0256049418f8073023e09dc0ac8003008205449a08283294e51ec0b2802108dd006e00b809f0002004c095827704da000c00d8199040e585c006886a8037005c000809f0026006c068826d0086049455887dc8037005c04c82710072004c1bc8373013e0004092806f04da09440ac8003037a1d4c38e81872c6a0a440d783f92d3604a44b6842d26861c3400b81b12222435495383b52571005e0eb8191005a005c00081272a9a009a00bc01d005a064400b802f002e007401681910046005c00e801b01d2064401681d7011a022200bc017032200e400e81d3005a075c0189541084d00c60c880308037000c3a9801a806300b4013402f8292008eabd8064803700bc018802d0322075c00d93ad02e5006e018801d03a60734016819103ae121c00d814f004500c600e81912af5008e02e86b101ea015a00ec1d7032200b4011803900620f44b778217003900c60008051004d008e011802f8322022a011c191004600b60e8802c8013002401781e303b606440198149004e00c4a338064806706442a48fcf22fa54ec12c8397043a5bbc8c7402f86b60dcc01780b3002a385416f819b0fee4c140a9402f8006073a004c0a5297a027c26b802d005e0f44004402f8006027c016813b061100b60c8809f297a00b40a4802f068a0f4400184a3061100be0c8809f005a05240ec81d503ae4f74a1f90e1297a000c1849541036244440178195001d00be29f90bd228600d48b5402d814a02fc001809f061205640eb8191005e00dc0168032806f0fec0ac403382b206441a2401d8006018c184400386f6000c2054015802a2fc2001c01d000606440eb816b029200cc309803703a20194b5c828724fe0914a1d96970f6245e201bc00303ae06440a480330c260074346803727ba065425140378006075c0c8837b029200cc309811100c900ce00181490322009c1fd80030322052401381d1003a1a341a2802d87a2128a013c08300c1008e0188064803b000c0c8800103ae027c0bb8125007a1f9c9ed8232802f064426b4009a97a0482001c003013e002400e82052a060f0c54494470d9a0a5400b401d8006027c00480b2802f040c04e401191f244f2004c0090006027c1bd840b0d1a05ac00f952301c204541e182232a061c740e4872114224d941988ce3199e523c5b5400986f6102c00480172a0a004411d904c8023000c04f801f025900260528003801221b404d801d0012000c1bd8d8310b5000e011801100060dec97181e300ea03fa011c37b030e004400481e503c6102c09880ef035e01dc18f40038012004ca22809500060724011401d801200749a0886c8013002413b8001003e162c12480270cfe00b41e195030e3a00cc029402d8012162c12482770002007c07080270cfe029c0298033040a0c92004c009002308141b888db0132007ca8183c301c20c940294009805a029c33f959902d60dec01c809903ca078c173801f0d1a04c40048683019600cc01b8d83011e06bc09980ef002203742ce96552a0900ce00f81c9001e065c02f83bf1bce0282004d3db00660022053c71d06e2540c0f281e307860d34ac0813c805b19b41bd802d03c50276054909a81370ddc04c88f901360272050c717199d0276366822301524242020d5690081026e9b381028083075c00984d70332075c0098209002e517c0b7820704ee0ddc382828b00824c7a04cc0a10025025e0a5828c812b0c241248026811f028400f808f013a0fb420283c301c20cec01bc16b006d023e050868d0322088c04781e5026206bc03b819104460284054815c811f02940d4408b8002135a044d57b091d02065f095c1176901fe000917c80f35a6c0cf94c280e315b40158e1b0c16091c6ee827b06d601d49ba40238e3a132401182b0806b0ccc01a40698faa529a031c0b3001e09540314031832200c40414067824e048c0ff820b013203e41c5823480cb45841b0917280c7238486d403f87de00fc10f405d9fea48ac10092308037434c00d90ce80af4ab48b582011f9501560c3815480a300040e384348057028c015804f80023f02015c1910572067c000802b087e012c02782710c3d013e0158001024a013c00081df106d012e000812502fa080cb1f824d0176097a015c02b008f000489a402b80020494093804703220424025804302021b64888802b00aa016487e847721f1012e0c882b9008e0144000812502121b640259111067245cc015826b03be015c02c912080a30004092810922220ce401581df00b2433a015c02b1b661ed40c7404f8002097a025c1bf2289012605b82db0849011e0009174807b071ca40403382f204d2018c1d70c2500be24286768047008c80881cb2061008e0f08193251d006e1008faa8027006ca5e80130002033c00091708027006c7c5801280430034a2f888c8037004c00081c7000e520418f40138026000400382928027000410a80d6800f0004176400380ce0ada000c01302ce02b4000816700063e2c0208daf0866001c99f802e800f00040018f8b1b5e05240038f3b02ce) (ReplayFast.packedGroup 5 0xc0c390e1116a408c00080130006061c45a8785028e08e406f8e568027000400981870d9a0c5447c809c802700040c3810280232fa4a958b38801b061c53b400b81423492003c6cd002100060148007000201f40928ab10049001e006800b000201f40938125016200640038013063e047c039969b02c60862009c00100fa049c00c8079090e01b4426400d800201f40938019001a004c03c8044802700049a0831e801b002c00982b9001a09ac075400b800201f409381250162002c03d4019800200c40938125003245c47e08035037607048708251217d006600084ab001b001c23b80248017042c005800d021a01fa006c187000206f2005c00103de001c00c802b006600040f780070016006c00c802b0286004c01681a302fa008c15c8021001a05ac017837d0802012485d402182161d4a00cc001004600b40c381f30042006400582eb0062049c071800d079200dc3a983ed25f208bc9988ec105f25254b0489f4806f00840058019005a0004018812701c602e445c8568804300cc01b80210f721854a538024806f001c01c80230346061c0f987530e4a024c2ce86fd09d100ce01b80328073004c00082372b0200ec0d540378002001c01080f901f602440fa40338002050c00381a3030e07cc3568725009a1672017c1f3030e1c942ce8013005a001c0d1817d0272028c481402d830e001c00080ed03fa019c06680d30146021c09280fb09a2057c18680b90055009601280298062013a012c02f000e004c000807d005a00dc0cf8127004a00a4243807900e100a61358271000201f409381252246199c113806f017a039c02c800700260424a71808500521dec3bc83290f7e4f540d58d97049608ac09485cb0c56128414280af105e13343598906804b00940194037804a0004870802d000201f418f802f000e00dc01c8199086e049a01cc013000207bc0d44037800208a4194834b006e09c4a7140378002042401491d31b864762014c059000e0424014403380024382016c0130572009400090e100fa0004092812704a2187a012c001004a00d40dc91448053555ca34402580fa0004019802529c600a4016807d000e067c0038013000242fc189804a806700cc01ac013057100ce00081bb22e201f40008127036600bc00090bf017a001c0cf8059021202143bd938b26ba004c0008043006600ac0be817f0d265a6c41f80970252392c8a891110a7a14e431e806b044a09742d4862b093e54ca019c00700020bcc18b8313222218c411e863d0c764ab424192528063028c0034021800e0004b504007800e00840f380c127b6000441e8046805f00048b040218002)) (q (ReplayFast.packedGroup 4 0x8e453b810f07720f3454b40158002004e55b8001001a000c15c8053157a2ad409788e7153d00360008aa70002005455a800d153e0064a2f869307ba0fcc18a961115650036000800d15420d741d683f3152e0c549ec80130fed0036000800d07ba0064557820507de0ae411f839d14cd00360008a770baa003453383b108262a5a006c001002a2ad400c800d0572007454f81fb156e3d1c550401580022acc00a8001155e29dc20b8a96802b000400f82b9156e008400d80148043000400c83d3049e5074550401b8596006a00fc001155e16a41f9800d040a299c5509447156607a424e818306110076000832e80370004533401980022abc55e82111116004e97f946f1565003e00080b2801b000400f400b8002004c00583eb001a0392005c00d1a6a00042c0800d02da1a4c04b8ab7030e18940cb800b04b62fc2006c001001e004c013800d0312250c559400d8002003c006401580022aca007c187001e077428680210032189438e801b0276005466a8439041e028200cc01d0031008600c80130006061c1b781a88033003c077840b0025003e00c801b001e07ac009840b003b0dbc009400f802600640138189030e2fa400e800f0a3a397200ec0190a6a45c200dc0130006061c00e40198026000c0c380190352438200cc0010026) (q (ReplayFast.packedGroup 3 0x5794450877301010036005800f001a4d3405e82df07b61eb4009cf3f1915003e0058007018a002c02d800e800f00040098315000d004e13e800f804e001600580051a36003c0828be0801f002c006800519de08b41f684150786005c202400d801600146968d1b076654a2002c00d001600141098c9a800b002c34c800f191658c461c8005017a1372007c00b1d3a177c6038005017a1762006c00b04d2003400585df0e362d62006c00b04d212746c68c9a80170004557800d001605ac00a400b801a003c1f582310016000400c826f00250066005800d0032022c1334019800200345578015802a13ac0298abd045a) (ReplayFast.packedGroup 2 0x2c003800100122f4c5f4800315b6001410686930ba223b45da400980160414009800a8003002c000800d07e60024008800f1712273c3fb93052dba0c22008c00b001a001c0084009801600340038011001600040068007001e2e2458f89cf001207e43fb400f820a002a006c00b001e001c0068be907ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33016 : (runProg 6 (evenMask 217) (s33016,get4 s33016 0) p33016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h40 h56 h60 h63 h64 h80 h84 h87 h88 h102 h103 h107 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s33016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,Z6844,(R u1 Z3 1)⟩,⟨Z696,(R (R Z4592 u102 102) u103 103),(R Z7655 u88 88),Z696⟩,⟨Z1639,(R Z5424 u87 87),Z1639,Z1639⟩,⟨(R u49 Z2490 49),Z6218,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3847,(R (R Z7053 u16 16) u80 80),(R Z162 u20 20)⟩,⟨Z1042,Z4803,Z7777,Z1042⟩,⟨Z1857,(R (R Z5554 u87 87) u102 102),Z1857,Z1857⟩,⟨(R (R Z2652 u20 20) u60 60),Z6376,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z4130,(R Z7391 u64 64),(R (R Z349 u87 87) u103 103)⟩,⟨Z1323,(R Z5003 u102 102),Z1323,Z1323⟩,⟨Z2161,(R (R Z5735 u60 60) u124 124),Z2161,Z2161⟩,⟨Z2990,(R Z6540 u40 40),Z2990,Z2990⟩⟩,⟨⟨Z510,(R (R Z4359 u60 60) u124 124),(R (R Z7469 u16 16) u80 80),Z510⟩,⟨(R u29 Z1470 29),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),(R Z6026 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3359,Z6690,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,(R (R Z6862 u40 40) u64 64),(R u65 Z32 65)⟩,⟨(R Z774 u80 80),(R Z4644 u103 103),(R (R Z7686 u64 64) u88 88),(R Z774 u80 80)⟩,⟨Z1712,Z5459,Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z6268,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z185,Z3884,(R Z7127 u64 64),Z185⟩,⟨Z1114,(R (R Z4846 u60 60) u124 124),(R Z7796 u64 64),Z1114⟩,⟨(R u45 Z1886 45),(R Z5600 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2754,Z6422,Z2754,Z2754⟩⟩,⟨⟨(R Z402 u88 88),Z4164,(R (R Z7414 u16 16) u80 80),(R Z402 u88 88)⟩,⟨Z1356,(R Z5034 u103 103),Z1356,Z1356⟩,⟨Z2183,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2183,Z2183⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),Z6574,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z550,(R (R (R Z4409 u60 60) u87 87) u124 124),(R (R (R Z7488 u16 16) u64 64) u80 80),Z550⟩,⟨(R u93 Z1495 93),(R Z5213 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),(R Z6070 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3455,Z6748,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R (R Z6886 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u84 Z920 84),(R (R Z4723 u60 60) u124 124),Z7734,(R u84 Z920 84)⟩,⟨Z1788,Z5492,Z1788,Z1788⟩,⟨(R u113 Z2550 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z261,(R Z4015 u102 102),(R (R Z7195 u16 16) u80 80),Z261⟩,⟨Z1155,Z4906,Z7821,Z1155⟩,⟨Z1994,Z5653,Z1994,Z1994⟩,⟨(R u63 Z2804 63),(R Z6454 u88 88),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z463,(R Z4219 u102 102),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z463⟩,⟨Z1388,Z5091,Z1388,Z1388⟩,⟨Z2210,(R (R Z5844 u60 60) u124 124),Z2210,Z2210⟩,⟨Z3207,(R Z6608 u40 40),Z3207,Z3207⟩⟩,⟨⟨Z580,(R (R Z4459 u60 60) u124 124),(R (R Z7570 u40 40) u88 88),Z580⟩,⟨(R u93 Z1527 93),Z5245,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,Z6114,Z2382,Z2382⟩,⟨Z3500,(R (R (R Z6785 u16 16) u40 40) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,Z6956,(R u1 Z102 1)⟩,⟨(R Z988 u87 87),Z4757,Z7754,(R Z988 u87 87)⟩,⟨Z1833,(R Z5527 u87 87),Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4068 u87 87),(R (R (R Z7299 u16 16) u40 40) u80 80),(R Z297 u102 102)⟩,⟨(R Z1222 u20 20),(R Z4957 u102 102),(R Z7851 u64 64),(R Z1222 u20 20)⟩,⟨(R u45 Z2089 45),Z5700,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),(R Z6486 u88 88),(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨Z492,Z4319,(R (R (R Z7453 u16 16) u40 40) u80 80),Z492⟩,⟨Z1419,(R (R Z5124 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2281,(R Z5982 u88 88),Z2281,Z2281⟩,⟨Z3319,Z6642,Z3319,Z3319⟩⟩,⟨⟨Z615,(R Z4524 u103 103),Z7630,Z615⟩,⟨(R u29 Z1565 29),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6173 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3572,(R Z6819 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z6850,(R u65 Z20 65)⟩,⟨(R Z721 u80 80),(R Z4603 u102 102),(R (R Z7663 u40 40) u88 88),(R Z721 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5434 u102 102),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3868,(R (R Z7073 u16 16) u80 80),(R Z166 u20 20)⟩,⟨(R u93 Z1076 93),(R (R Z4810 u60 60) u124 124),(R Z7781 u64 64),(R u93 Z1076 93)⟩,⟨Z1861,(R (R Z5561 u87 87) u103 103),Z1861,Z1861⟩,⟨Z2681,Z6388,Z2681,Z2681⟩⟩,⟨⟨Z353,(R Z4136 u87 87),(R (R Z7398 u16 16) u80 80),Z353⟩,⟨Z1335,Z5007,Z1335,Z1335⟩,⟨Z2166,Z5745,Z2166,Z2166⟩,⟨(R Z2994 u124 124),Z6550,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z519,(R Z4370 u87 87),(R (R Z7474 u16 16) u80 80),Z519⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5169 u60 60) u103 103) u124 124),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2317 109),Z6036,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,(R Z6697 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,Z6867,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4662 u60 60) u124 124),(R Z7696 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1736,(R (R Z5473 u102 102) u103 103),Z1736,Z1736⟩,⟨Z2522,Z6282,Z2522,Z2522⟩⟩,⟨⟨Z194,Z3902,(R Z7150 u40 40),Z194⟩,⟨Z1127,(R Z4862 u107 107),(R Z7803 u40 40),Z1127⟩,⟨Z1931,(R (R Z5614 u60 60) u124 124),Z1931,Z1931⟩,⟨(R Z2782 u120 120),Z6430,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z406,(R (R Z4178 u60 60) u124 124),(R (R Z7419 u16 16) u80 80),Z406⟩,⟨Z1360,(R (R Z5048 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2187,(R (R (R Z5808 u60 60) u102 102) u124 124),Z2187,Z2187⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6582,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z561 u107 107),(R Z4414 u87 87),(R (R Z7511 u64 64) u88 88),(R Z561 u107 107)⟩,⟨(R u93 Z1499 93),(R Z5224 u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z6082,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3462,Z6755,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,Z6925,(R u65 Z69 65)⟩,⟨Z926,(R Z4737 u87 87),(R Z7740 u64 64),Z926⟩,⟨(R (R Z1813 u103 103) u107 107),Z5501,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2554 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z267,(R Z4028 u107 107),(R (R (R Z7201 u16 16) u64 64) u80 80),Z267⟩,⟨Z1167,(R Z4912 u102 102),Z7827,Z1167⟩,⟨(R Z1999 u40 40),(R (R Z5669 u60 60) u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R Z6462 u40 40) u88 88),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z471,(R Z4231 u107 107),(R (R Z7439 u16 16) u80 80),Z471⟩,⟨Z1395,(R (R Z5099 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2242,(R (R Z5866 u60 60) u124 124),Z2242,Z2242⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6616 u40 40),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z593,(R Z4479 u102 102),(R Z7587 u64 64),Z593⟩,⟨(R u93 Z1531 93),Z5256,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),Z6126,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3517,(R (R Z6789 u16 16) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,(R Z6973 u88 88),(R u65 Z116 65)⟩,⟨(R u84 Z1023 84),Z4766,Z7760,(R u84 Z1023 84)⟩,⟨Z1845,(R (R Z5533 u87 87) u102 102),Z1845,Z1845⟩,⟨(R u113 Z2602 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z308,(R Z4086 u102 102),(R (R Z7305 u16 16) u80 80),Z308⟩,⟨(R u93 Z1281 93),(R Z4968 u87 87),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2133 u107 107),(R Z5718 u102 102),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u113 Z2927 113),Z6500,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z498,Z4332,(R (R Z7457 u16 16) u80 80),Z498⟩,⟨Z1440,Z5133,Z1440,Z1440⟩,⟨(R Z2290 u107 107),Z5994,(R Z2290 u107 107),(R Z2290 u107 107)⟩,⟨Z3325,(R Z6652 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4544 u60 60) u124 124),(R Z7641 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2466,Z6182,Z2466,Z2466⟩,⟨Z3585,(R Z6823 u88 88),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,Z6854,(R u65 Z24 65)⟩,⟨(R Z747 u16 16),(R Z4614 u102 102),(R Z7668 u88 88),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5441,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z6252,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z174,Z3876,(R (R Z7078 u16 16) u80 80),Z174⟩,⟨Z1096,(R Z4816 u87 87),(R Z7786 u64 64),Z1096⟩,⟨Z1865,(R (R Z5572 u87 87) u107 107),Z1865,Z1865⟩,⟨(R u113 Z2714 113),(R Z6402 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z365,Z4151,(R (R (R Z7403 u16 16) u40 40) u80 80),Z365⟩,⟨Z1345,(R Z5022 u102 102),Z1345,Z1345⟩,⟨Z2174,(R (R Z5771 u60 60) u124 124),Z2174,Z2174⟩,⟨Z2999,Z6558,Z2999,Z2999⟩⟩,⟨⟨Z528,(R Z4384 u87 87),(R (R Z7480 u16 16) u80 80),Z528⟩,⟨(R u93 Z1487 93),Z5176,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3395,Z6704,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,Z6872,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4668,(R Z7706 u40 40),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1760 u102 102),(R (R (R Z5478 u60 60) u102 102) u124 124),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2526 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3976,(R Z7172 u64 64),(R u65 Z221 65)⟩,⟨(R Z1142 u88 88),(R Z4874 u102 102),(R Z7809 u40 40),(R Z1142 u88 88)⟩,⟨(R Z1946 u40 40),(R (R (R Z5622 u60 60) u102 102) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2786 u102 102) u120 120),Z6438,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4195,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z434 65)⟩,⟨Z1369,Z5062,Z1369,Z1369⟩,⟨Z2197,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2197,Z2197⟩,⟨(R (R Z3182 u61 61) u64 64),Z6590,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z565,Z4431,Z7534,Z565⟩,⟨(R u29 Z1503 29),(R (R Z5229 u87 87) u107 107),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),Z6092,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3467,Z6762,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R (R (R Z6938 u16 16) u40 40) u80 80),Z88⟩,⟨(R Z957 u20 20),(R Z4742 u102 102),(R Z7744 u40 40),(R Z957 u20 20)⟩,⟨Z1818,(R Z5514 u87 87),Z1818,Z1818⟩,⟨(R u113 Z2558 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z281,Z4043,(R Z7265 u40 40),Z281⟩,⟨(R u56 Z1205 56),(R Z4923 u87 87),(R Z7831 u64 64),(R u56 Z1205 56)⟩,⟨Z2003,(R Z5678 u102 102),Z2003,Z2003⟩,⟨(R (R (R Z2839 u87 87) u103 103) u127 127),(R Z6470 u88 88),(R (R (R Z2839 u87 87) u103 103) u127 127),(R (R (R Z2839 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z476,(R (R Z4243 u60 60) u124 124),(R (R (R Z7445 u16 16) u40 40) u80 80),Z476⟩,⟨Z1408,(R (R Z5106 u87 87) u102 102),Z1408,Z1408⟩,⟨Z2247,Z5958,Z2247,Z2247⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z6624 u40 40),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z600,Z4495,Z7601,Z600⟩,⟨(R u93 Z1535 93),Z5263,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6138 u40 40),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3533,Z6793,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,Z6987,(R u65 Z126 65)⟩,⟨(R u84 Z1030 84),Z4773,(R Z7769 u40 40),(R u84 Z1030 84)⟩,⟨Z1849,(R Z5537 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2612 113),Z6350,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z316,(R Z4100 u107 107),(R (R Z7335 u40 40) u88 88),Z316⟩,⟨Z1304,(R Z4974 u87 87),Z1304,Z1304⟩,⟨Z2150,(R Z5723 u102 102),Z2150,Z2150⟩,⟨Z2946,Z6516,Z2946,Z2946⟩⟩,⟨⟨Z502,(R Z4339 u103 103),(R (R (R Z7461 u16 16) u40 40) u80 80),Z502⟩,⟨Z1445,(R Z5140 u103 103),Z1445,Z1445⟩,⟨(R Z2294 u124 124),Z6008,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3333,Z6660,Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4555 u102 102),(R Z7645 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5300 u60 60) u107 107) u124 124),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2473,Z6194,Z2473,Z2473⟩,⟨Z3595,(R Z6827 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3652,(R Z6858 u40 40),(R u65 Z28 65)⟩,⟨Z768,(R (R Z4628 u103 103) u107 107),(R Z7678 u88 88),Z768⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5455 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z6260,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3880,(R Z7106 u64 64),(R u84 Z179 84)⟩,⟨Z1106,Z4827,Z7791,Z1106⟩,⟨Z1869,(R Z5579 u87 87),Z1869,Z1869⟩,⟨(R u56 Z2748 56),Z6414,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z386,(R Z4158 u103 103),(R (R Z7409 u16 16) u80 80),Z386⟩,⟨Z1350,(R Z5027 u102 102),Z1350,Z1350⟩,⟨Z2178,(R (R (R Z5790 u102 102) u103 103) u107 107),Z2178,Z2178⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R Z6566 u64 64),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z541,(R (R Z4390 u87 87) u103 103),(R (R Z7484 u16 16) u80 80),Z541⟩,⟨(R u93 Z1491 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),Z6058,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3434,(R Z6712 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R Z6877 u64 64),(R u1 Z45 1)⟩,⟨(R Z905 u20 20),(R (R Z4699 u60 60) u124 124),(R Z7726 u64 64),(R Z905 u20 20)⟩,⟨Z1765,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2530 49),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3992,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),(R (R Z4895 u60 60) u124 124),(R Z7815 u40 40),(R Z1147 u88 88)⟩,⟨(R Z1950 u40 40),(R (R Z5635 u60 60) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z6446 u64 64),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4203,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z447 65)⟩,⟨Z1378,(R (R Z5070 u60 60) u124 124),Z1378,Z1378⟩,⟨Z2204,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2204,Z2204⟩,⟨Z3199,(R Z6600 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z573,Z4444,Z7548,Z573⟩,⟨(R u29 Z1507 29),(R Z5238 u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),Z6104,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3493,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z962,Z4751,Z7748,Z962⟩,⟨Z1826,(R Z5522 u87 87),Z1826,Z1826⟩,⟨(R u49 Z2578 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z290,Z4062,(R Z7289 u64 64),Z290⟩,⟨Z1215,Z4932,(R Z7841 u64 64),Z1215⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R Z5690 u60 60) u124 124),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2853 56),(R Z6478 u88 88),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z486,(R Z4314 u87 87),(R (R Z7449 u16 16) u80 80),Z486⟩,⟨Z1412,(R (R (R Z5112 u60 60) u87 87) u124 124),Z1412,Z1412⟩,⟨Z2255,(R (R Z5972 u16 16) u80 80),Z2255,Z2255⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6636,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z611,Z4507,(R Z7610 u40 40),Z611⟩,⟨(R u29 Z1555 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2433 u103 103) u107 107) u127 127),Z6154,(R (R (R Z2433 u103 103) u107 107) u127 127),(R (R (R Z2433 u103 103) u107 107) u127 127)⟩,⟨Z3542,(R Z6806 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R Z7011 u40 40),(R u65 Z130 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4799 u87 87),(R Z7773 u40 40),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1853,(R (R Z5545 u87 87) u107 107),Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z6362,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z328,(R (R Z4112 u60 60) u124 124),(R Z7362 u40 40),Z328⟩,⟨Z1311,(R (R Z4988 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2157,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2157,Z2157⟩,⟨(R Z2972 u60 60),(R Z6532 u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z506,Z4344,(R (R (R Z7465 u16 16) u40 40) u80 80),Z506⟩,⟨(R u84 Z1453 84),(R (R Z5157 u102 102) u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2301 45),Z6016,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3351,(R Z6672 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z671,(R (R Z4579 u60 60) u124 124),(R (R Z7651 u64 64) u88 88),Z671⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5310 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2484 u80 80),(R Z6204 u40 40),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3615,(R Z6840 u40 40),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R Z6847 u64 64),(R u1 Z8 1)⟩,⟨(R Z718 u80 80),(R Z4595 u102 102),(R (R Z7659 u64 64) u88 88),(R Z718 u80 80)⟩,⟨Z1645,(R (R Z5425 u87 87) u107 107),Z1645,Z1645⟩,⟨(R u49 Z2492 49),Z6222,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z163,Z3854,(R (R Z7069 u16 16) u80 80),Z163⟩,⟨(R u29 Z1044 29),(R Z4804 u102 102),Z7778,(R u29 Z1044 29)⟩,⟨Z1858,(R (R (R (R Z5556 u60 60) u87 87) u102 102) u124 124),Z1858,Z1858⟩,⟨(R u84 Z2664 84),Z6378,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z4131,(R Z7394 u64 64),(R (R Z350 u87 87) u103 103)⟩,⟨Z1327,(R Z5004 u103 103),Z1327,Z1327⟩,⟨Z2162,(R Z5738 u107 107),Z2162,Z2162⟩,⟨Z2991,Z6542,Z2991,Z2991⟩⟩,⟨⟨Z511,(R (R Z4360 u60 60) u124 124),(R (R Z7470 u16 16) u80 80),Z511⟩,⟨(R u29 Z1474 29),(R Z5163 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),(R Z6028 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3366,Z6692,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,Z6863,(R u65 Z34 65)⟩,⟨Z830,Z4654,(R (R Z7687 u64 64) u88 88),Z830⟩,⟨Z1723,(R (R Z5461 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2518 113),Z6270,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3885,(R Z7137 u40 40),(R u84 Z186 84)⟩,⟨Z1117,Z4847,(R Z7797 u40 40),Z1117⟩,⟨Z1894,Z5601,Z1894,Z1894⟩,⟨Z2769,Z6424,Z2769,Z2769⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4167 u107 107),(R (R (R Z7415 u16 16) u40 40) u80 80),(R (R Z403 u80 80) u88 88)⟩,⟨Z1357,(R (R Z5039 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2184,(R Z5800 u102 102),Z2184,Z2184⟩,⟨(R (R Z3051 u107 107) u127 127),Z6576,(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨Z555,(R (R (R Z4410 u60 60) u87 87) u124 124),(R Z7500 u64 64),Z555⟩,⟨(R u93 Z1496 93),(R Z5216 u107 107),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),Z6074,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3456,(R (R Z6749 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,Z6898,(R u65 Z66 65)⟩,⟨(R u84 Z921 84),(R (R Z4724 u60 60) u124 124),Z7735,(R u84 Z921 84)⟩,⟨Z1789,(R (R (R Z5496 u60 60) u107 107) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2551 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z262,(R Z4016 u102 102),(R (R Z7197 u16 16) u80 80),Z262⟩,⟨Z1158,(R Z4907 u87 87),Z7823,Z1158⟩,⟨Z1995,(R Z5655 u103 103),Z1995,Z1995⟩,⟨(R u63 Z2805 63),(R Z6456 u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z465,(R Z4223 u103 103),(R (R Z7435 u16 16) u80 80),Z465⟩,⟨Z1392,(R Z5093 u102 102),Z1392,Z1392⟩,⟨Z2211,(R (R Z5850 u60 60) u124 124),Z2211,Z2211⟩,⟨Z3208,(R Z6612 u40 40),Z3208,Z3208⟩⟩,⟨⟨Z581,(R (R Z4460 u60 60) u124 124),(R Z7576 u88 88),Z581⟩,⟨(R u93 Z1528 93),(R Z5249 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),Z6118,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3501,(R (R Z6786 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3764,(R Z6958 u64 64),(R u1 Z103 1)⟩,⟨(R u84 Z1017 84),(R Z4760 u103 103),Z7755,(R u84 Z1017 84)⟩,⟨Z1834,(R (R (R Z5529 u60 60) u87 87) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2589 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4071,(R (R Z7300 u16 16) u80 80),(R Z298 u102 102)⟩,⟨Z1254,(R Z4958 u103 103),Z1254,Z1254⟩,⟨(R u45 Z2090 45),(R (R Z5705 u60 60) u124 124),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u49 Z2895 49),(R Z6488 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z495,Z4320,(R (R Z7454 u16 16) u80 80),Z495⟩,⟨Z1425,(R Z5129 u102 102),Z1425,Z1425⟩,⟨Z2283,(R Z5984 u88 88),Z2283,Z2283⟩,⟨Z3320,Z6644,Z3320,Z3320⟩⟩,⟨⟨(R Z616 u80 80),Z4535,(R Z7632 u64 64),(R Z616 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5283 u102 102),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6174 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3574,(R Z6820 u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z6851,(R u65 Z21 65)⟩,⟨Z722,(R Z4604 u102 102),(R (R Z7664 u40 40) u88 88),Z722⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5435 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),Z6238,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3873,(R (R (R Z7074 u16 16) u40 40) u80 80),(R Z167 u20 20)⟩,⟨(R u93 Z1077 93),Z4811,Z7782,(R u93 Z1077 93)⟩,⟨Z1862,(R (R (R (R Z5563 u60 60) u87 87) u103 103) u124 124),Z1862,Z1862⟩,⟨(R u49 Z2682 49),Z6390,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,Z4140,(R (R (R Z7399 u16 16) u80 80) u88 88),Z354⟩,⟨Z1336,(R (R Z5009 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2170,(R (R Z5750 u60 60) u124 124),Z2170,Z2170⟩,⟨(R Z2995 u124 124),Z6552,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z522,(R Z4372 u87 87),(R (R Z7475 u16 16) u80 80),Z522⟩,⟨(R u93 Z1484 93),(R Z5170 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z6038,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3375,(R Z6698 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3682,(R Z6868 u64 64),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4663 u60 60) u124 124),(R Z7697 u40 40),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1737,(R Z5474 u102 102),Z1737,Z1737⟩,⟨(R u49 Z2523 49),Z6288,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3946,Z7153,(R u1 Z195 1)⟩,⟨Z1128,(R (R Z4865 u60 60) u124 124),(R Z7804 u40 40),Z1128⟩,⟨Z1942,(R (R Z5617 u102 102) u103 103),Z1942,Z1942⟩,⟨(R (R Z2783 u102 102) u120 120),Z6432,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4179 u60 60) u124 124),(R (R Z7421 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1362,Z5049,Z1362,Z1362⟩,⟨Z2188,(R Z5809 u102 102),Z2188,Z2188⟩,⟨Z3158,Z6584,Z3158,Z3158⟩⟩,⟨⟨(R Z562 u107 107),(R Z4415 u87 87),Z7517,(R Z562 u107 107)⟩,⟨Z1500,(R Z5225 u87 87),Z1500,Z1500⟩,⟨(R u45 Z2335 45),Z6086,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3463,(R Z6756 u40 40),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R (R Z6932 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z928,Z4738,(R Z7741 u40 40),Z928⟩,⟨(R Z1814 u103 103),(R (R Z5506 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2555 113),(R (R (R Z6317 u16 16) u40 40) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z270,(R (R Z4038 u60 60) u124 124),(R Z7214 u64 64),Z270⟩,⟨Z1172,(R Z4913 u103 103),Z7828,Z1172⟩,⟨(R Z2000 u40 40),(R (R Z5674 u102 102) u107 107),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R Z6464 u40 40) u88 88),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z472,(R Z4232 u107 107),(R (R Z7442 u16 16) u80 80),Z472⟩,⟨Z1396,Z5100,Z1396,Z1396⟩,⟨Z2243,Z5886,Z2243,Z2243⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6618 u40 40),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z594,(R Z4483 u103 103),(R Z7589 u40 40),Z594⟩,⟨(R u93 Z1532 93),(R Z5259 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2393 45),Z6130,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3527,(R (R Z6790 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R (R Z6974 u40 40) u88 88),(R u65 Z117 65)⟩,⟨(R u84 Z1024 84),Z4769,(R Z7762 u64 64),(R u84 Z1024 84)⟩,⟨Z1846,(R (R Z5534 u87 87) u103 103),Z1846,Z1846⟩,⟨(R u113 Z2603 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z309,(R Z4087 u102 102),(R (R (R Z7306 u16 16) u64 64) u80 80),Z309⟩,⟨(R u93 Z1286 93),(R (R Z4970 u87 87) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,(R (R Z5719 u102 102) u107 107),Z2136,Z2136⟩,⟨(R u113 Z2928 113),(R Z6502 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,(R Z4334 u102 102),(R (R Z7458 u16 16) u80 80),Z499⟩,⟨(R u84 Z1441 84),(R (R Z5135 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R Z2291 u107 107) u124 124),Z5996,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨Z3327,Z6654,Z3327,Z3327⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4546,(R (R Z7642 u64 64) u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1580 93),(R Z5290 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2467,Z6184,Z2467,Z2467⟩,⟨Z3589,(R Z6824 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R Z6855 u64 64),(R u65 Z25 65)⟩,⟨(R Z748 u16 16),(R Z4615 u102 102),(R Z7671 u88 88),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5448 u107 107),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6254,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3877,(R (R Z7080 u16 16) u80 80),(R u84 Z175 84)⟩,⟨Z1098,(R (R Z4818 u87 87) u103 103),Z7787,Z1098⟩,⟨Z1866,(R (R (R (R Z5574 u60 60) u87 87) u107 107) u124 124),Z1866,Z1866⟩,⟨Z2734,(R Z6404 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4154 u102 102),(R (R Z7406 u16 16) u80 80),(R (R Z377 u16 16) u40 40)⟩,⟨Z1347,(R (R Z5023 u102 102) u107 107),Z1347,Z1347⟩,⟨Z2175,(R (R (R Z5776 u60 60) u107 107) u124 124),Z2175,Z2175⟩,⟨(R u63 Z3011 63),Z6560,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z530,(R (R Z4386 u87 87) u102 102),(R (R Z7481 u16 16) u80 80),Z530⟩,⟨(R u93 Z1488 93),(R Z5178 u107 107),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z6046,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3410,(R Z6705 u64 64),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R Z6873 u64 64),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4682 u60 60) u107 107) u124 124),(R Z7707 u40 40),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1761 u102 102),(R Z5479 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2527 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3980,(R (R Z7173 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z4880 u60 60) u103 103) u124 124),(R (R Z7811 u40 40) u64 64),(R Z1143 u88 88)⟩,⟨(R Z1947 u40 40),(R Z5623 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2787,Z6440,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z4196,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z440 65)⟩,⟨Z1370,(R Z5064 u102 102),Z1370,Z1370⟩,⟨Z2198,(R (R Z5823 u103 103) u107 107),Z2198,Z2198⟩,⟨(R Z3183 u61 61),Z6592,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z567,(R Z4434 u102 102),Z7535,Z567⟩,⟨(R u29 Z1504 29),(R Z5230 u87 87),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2339 45),Z6094,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3488,(R (R Z6764 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3741,(R (R Z6941 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z958 u20 20),Z4744,(R Z7745 u40 40),(R Z958 u20 20)⟩,⟨Z1820,(R (R Z5515 u87 87) u107 107),Z1820,Z1820⟩,⟨Z2575,(R (R Z6322 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z284,Z4044,(R Z7266 u40 40),Z284⟩,⟨Z1209,Z4924,(R Z7832 u64 64),Z1209⟩,⟨Z2074,(R (R Z5681 u103 103) u107 107),Z2074,Z2074⟩,⟨(R u56 Z2841 56),(R Z6472 u88 88),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z477,(R (R Z4244 u60 60) u124 124),(R (R Z7446 u16 16) u80 80),Z477⟩,⟨Z1409,(R (R Z5107 u87 87) u103 103),Z1409,Z1409⟩,⟨Z2249,Z5962,Z2249,Z2249⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z6626 u40 40) u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z601,(R (R Z4502 u60 60) u124 124),(R Z7605 u40 40),Z601⟩,⟨(R u93 Z1536 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2397 45),Z6142,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3536,Z6797,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3797,Z7004,(R u65 Z127 65)⟩,⟨(R u84 Z1031 84),Z4774,(R Z7770 u40 40),(R u84 Z1031 84)⟩,⟨Z1850,(R (R (R Z5539 u60 60) u87 87) u124 124),Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R Z6354 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z320,Z4104,(R Z7336 u88 88),Z320⟩,⟨Z1307,(R (R (R Z4976 u60 60) u87 87) u124 124),Z1307,Z1307⟩,⟨Z2151,(R Z5725 u103 103),Z2151,Z2151⟩,⟨Z2965,Z6518,Z2965,Z2965⟩⟩,⟨⟨Z503,(R Z4340 u103 103),(R (R (R Z7462 u16 16) u40 40) u80 80),Z503⟩,⟨(R u84 Z1447 84),Z5141,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2297 45),Z6010,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3335,Z6662,Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4556 u102 102),(R Z7646 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,(R Z5301 u107 107),Z1606,Z1606⟩,⟨Z2475,Z6196,Z2475,Z2475⟩,⟨Z3596,(R (R Z6828 u64 64) u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3665,(R Z6859 u40 40),(R u65 Z29 65)⟩,⟨(R Z771 u80 80),(R (R (R Z4639 u60 60) u103 103) u124 124),(R (R Z7681 u64 64) u88 88),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5456 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6262 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z180,Z3881,(R Z7114 u88 88),Z180⟩,⟨Z1107,(R Z4829 u102 102),Z7792,Z1107⟩,⟨Z1870,(R (R (R Z5584 u60 60) u87 87) u124 124),Z1870,Z1870⟩,⟨(R u56 Z2749 56),Z6416,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z392,(R Z4159 u103 103),(R (R (R Z7410 u16 16) u64 64) u80 80),Z392⟩,⟨Z1353,(R Z5029 u103 103),Z1353,Z1353⟩,⟨Z2179,(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),Z2179,Z2179⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6568 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z543,(R (R Z4392 u87 87) u103 103),(R (R (R Z7485 u16 16) u64 64) u80 80),Z543⟩,⟨(R u93 Z1492 93),(R Z5208 u87 87),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),Z6062,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R (R Z6716 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,Z6878,(R u65 Z62 65)⟩,⟨(R Z906 u20 20),(R (R Z4700 u60 60) u124 124),(R Z7729 u64 64),(R Z906 u20 20)⟩,⟨Z1770,(R Z5486 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2531 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,(R Z3994 u87 87),(R (R Z7191 u16 16) u80 80),Z244⟩,⟨Z1149,Z4896,(R (R Z7816 u40 40) u64 64),Z1149⟩,⟨Z1989,(R (R (R Z5640 u60 60) u107 107) u124 124),Z1989,Z1989⟩,⟨(R u56 Z2797 56),(R Z6448 u64 64),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z455,Z4207,(R (R (R Z7429 u16 16) u80 80) u88 88),Z455⟩,⟨Z1380,(R Z5088 u87 87),Z1380,Z1380⟩,⟨Z2205,(R Z5830 u103 103),Z2205,Z2205⟩,⟨Z3204,(R Z6602 u40 40),Z3204,Z3204⟩⟩,⟨⟨Z574,Z4449,(R Z7560 u64 64),Z574⟩,⟨(R u29 Z1508 29),(R Z5239 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2361 109),Z6106,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3495,(R (R Z6782 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3760,Z6948,(R u1 Z99 1)⟩,⟨(R u84 Z970 84),Z4753,Z7749,(R u84 Z970 84)⟩,⟨Z1827,(R (R Z5523 u87 87) u102 102),Z1827,Z1827⟩,⟨(R u49 Z2579 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z294,Z4064,(R (R (R Z7295 u16 16) u80 80) u88 88),Z294⟩,⟨(R u56 Z1216 56),(R (R Z4934 u60 60) u124 124),(R Z7845 u64 64),(R u56 Z1216 56)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5693 u107 107),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z6480 u88 88),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z488,(R Z4315 u87 87),(R (R Z7450 u16 16) u80 80),Z488⟩,⟨Z1413,(R Z5113 u87 87),Z1413,Z1413⟩,⟨(R Z2266 u60 60),Z5974,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3316 u120 120) u124 124),Z6637,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4519 u102 102),Z7613,(R Z612 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5278 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z6156,Z2435,Z2435⟩,⟨Z3543,(R Z6810 u40 40),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z139,Z3827,(R Z7012 u40 40),Z139⟩,⟨(R (R u84 Z1038 84) u88 88),Z4800,(R Z7774 u40 40),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1854,(R (R (R Z5548 u60 60) u87 87) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z6366,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,Z4114,(R Z7370 u40 40),Z331⟩,⟨Z1315,(R Z4993 u102 102),Z1315,Z1315⟩,⟨Z2158,(R Z5730 u103 103),Z2158,Z2158⟩,⟨Z2978,Z6534,Z2978,Z2978⟩⟩,⟨⟨Z507,Z4350,(R (R (R Z7466 u16 16) u40 40) u80 80),Z507⟩,⟨(R u84 Z1456 84),(R Z5158 u102 102),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2303 45),Z6018,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3352,Z6674,Z3352,Z3352⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4580 u60 60) u124 124),(R (R Z7652 u40 40) u88 88),(R Z693 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5418 u87 87),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2485 u80 80),Z6206,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3617,Z6841,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R Z6848 u40 40),(R u1 Z18 1)⟩,⟨(R Z719 u80 80),(R Z4596 u102 102),(R (R Z7661 u40 40) u88 88),(R Z719 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5426 u87 87),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2496 49),(R Z6232 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3861,(R (R (R Z7070 u16 16) u80 80) u88 88),(R Z164 u20 20)⟩,⟨(R u29 Z1056 29),Z4806,Z7779,(R u29 Z1056 29)⟩,⟨Z1859,(R (R Z5557 u87 87) u102 102),Z1859,Z1859⟩,⟨(R u84 Z2670 84),Z6382,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z4132,Z7395,(R (R Z351 u87 87) u103 103)⟩,⟨Z1328,Z5005,Z1328,Z1328⟩,⟨Z2164,(R (R (R Z5740 u60 60) u107 107) u124 124),Z2164,Z2164⟩,⟨Z2992,Z6544,Z2992,Z2992⟩⟩,⟨⟨Z512,Z4363,(R (R Z7472 u16 16) u80 80),Z512⟩,⟨(R u29 Z1475 29),(R Z5165 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2315 109),Z6030,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3370,Z6694,Z3370,Z3370⟩⟩⟩,⟨⟨⟨Z35,Z3677,Z6864,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),Z4655,(R Z7689 u40 40),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1729,(R Z5467 u107 107),Z1729,Z1729⟩,⟨(R u113 Z2519 113),Z6278,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3886,(R Z7145 u40 40),(R u84 Z187 84)⟩,⟨Z1119,(R Z4850 u102 102),(R Z7799 u40 40),Z1119⟩,⟨(R (R Z1920 u102 102) u103 103),Z5603,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2778,Z6426,Z2778,Z2778⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4170,(R (R Z7416 u16 16) u80 80),(R (R Z404 u80 80) u88 88)⟩,⟨Z1358,(R Z5042 u107 107),Z1358,Z1358⟩,⟨Z2185,(R (R (R (R Z5804 u60 60) u102 102) u107 107) u124 124),Z2185,Z2185⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6578,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z559,(R (R (R Z4411 u60 60) u87 87) u124 124),(R Z7503 u88 88),Z559⟩,⟨(R u93 Z1497 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z6076,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3458,Z6750,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,(R Z6900 u64 64),(R u65 Z67 65)⟩,⟨(R u84 Z923 84),Z4733,Z7736,(R u84 Z923 84)⟩,⟨Z1791,(R Z5497 u107 107),Z1791,Z1791⟩,⟨(R u113 Z2552 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z263,(R Z4020 u103 103),(R (R Z7198 u16 16) u80 80),Z263⟩,⟨Z1160,Z4910,Z7824,Z1160⟩,⟨Z1996,Z5656,Z1996,Z1996⟩,⟨(R u63 Z2807 63),(R Z6458 u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z466,(R Z4224 u103 103),(R (R (R Z7436 u16 16) u40 40) u80 80),Z466⟩,⟨Z1393,(R Z5094 u103 103),Z1393,Z1393⟩,⟨Z2212,(R (R (R Z5854 u60 60) u107 107) u124 124),Z2212,Z2212⟩,⟨Z3209,(R Z6613 u40 40),Z3209,Z3209⟩⟩,⟨⟨Z585,Z4462,(R (R Z7577 u64 64) u88 88),Z585⟩,⟨(R u93 Z1529 93),Z5253,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2384 45),Z6120,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3505,(R (R Z6787 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,Z6968,(R u1 Z104 1)⟩,⟨(R u84 Z1018 84),Z4761,(R Z7758 u64 64),(R u84 Z1018 84)⟩,⟨Z1838,(R Z5530 u87 87),Z1838,Z1838⟩,⟨(R u49 Z2590 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z299 u102 102),Z4075,(R (R Z7302 u16 16) u80 80),(R Z299 u102 102)⟩,⟨(R u29 Z1255 29),(R (R Z4963 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),(R (R Z5714 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2908 49),Z6494,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z496,Z4326,(R (R Z7455 u16 16) u80 80),Z496⟩,⟨(R (R Z1437 u20 20) u60 60),Z5131,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2286,Z5986,Z2286,Z2286⟩,⟨Z3321,Z6646,Z3321,Z3321⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4542 u60 60) u124 124),(R (R Z7635 u40 40) u88 88),(R Z617 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5286 u103 103) u107 107),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6176 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3575,(R (R Z6821 u40 40) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,Z6852,(R u65 Z22 65)⟩,⟨(R Z745 u16 16),(R (R (R Z4611 u60 60) u102 102) u124 124),(R (R Z7665 u40 40) u88 88),(R Z745 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5436,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),Z6242,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z172,Z3874,(R (R Z7075 u16 16) u80 80),Z172⟩,⟨(R Z1091 u87 87),(R Z4814 u87 87),Z7783,(R Z1091 u87 87)⟩,⟨Z1863,(R (R Z5566 u87 87) u107 107),Z1863,Z1863⟩,⟨(R u113 Z2708 113),Z6392,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z356,Z4146,(R (R Z7401 u16 16) u80 80),Z356⟩,⟨Z1341,Z5010,Z1341,Z1341⟩,⟨Z2171,(R (R (R Z5758 u60 60) u102 102) u124 124),Z2171,Z2171⟩,⟨(R Z2996 u124 124),Z6554,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z524,(R Z4374 u87 87),(R (R Z7477 u16 16) u80 80),Z524⟩,⟨(R u93 Z1485 93),(R Z5172 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z6040,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,(R Z6700 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,Z6869,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4664 u60 60) u124 124),Z7700,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1753,(R (R Z5475 u102 102) u107 107),Z1753,Z1753⟩,⟨(R u49 Z2524 49),(R Z6292 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z3962 u60 60) u124 124),(R Z7166 u64 64),(R u1 Z207 1)⟩,⟨Z1131,(R Z4871 u102 102),(R Z7805 u40 40),Z1131⟩,⟨Z1943,(R Z5618 u102 102),Z1943,Z1943⟩,⟨(R (R Z2784 u102 102) u120 120),Z6434,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4180 u60 60) u124 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z414 1)⟩,⟨Z1364,(R (R Z5054 u60 60) u124 124),Z1364,Z1364⟩,⟨Z2191,(R (R (R Z5814 u60 60) u102 102) u124 124),Z2191,Z2191⟩,⟨(R (R Z3180 u61 61) u64 64),Z6586,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z563 u107 107),(R Z4416 u87 87),(R Z7521 u64 64),(R Z563 u107 107)⟩,⟨(R u29 Z1501 29),(R (R Z5226 u87 87) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z6088,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3464,Z6759,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,(R (R (R Z6934 u16 16) u80 80) u88 88),(R u65 Z71 65)⟩,⟨Z934,Z4740,(R Z7742 u40 40),Z934⟩,⟨(R Z1815 u107 107),(R Z5510 u87 87),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2556 113),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z275,(R (R Z4039 u60 60) u124 124),(R Z7249 u40 40),Z275⟩,⟨Z1203,(R (R Z4918 u60 60) u124 124),(R Z7829 u64 64),Z1203⟩,⟨(R Z2001 u40 40),(R Z5675 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R Z6466 u88 88),(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z474,Z4235,(R (R (R Z7443 u16 16) u64 64) u80 80),Z474⟩,⟨Z1406,(R Z5103 u87 87),Z1406,Z1406⟩,⟨Z2244,(R (R Z5894 u16 16) u80 80),Z2244,Z2244⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6620 u40 40),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z595,Z4487,(R Z7597 u40 40),Z595⟩,⟨(R u93 Z1533 93),(R Z5260 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6132,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3528,(R (R Z6791 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R Z6979 u88 88),(R u65 Z118 65)⟩,⟨(R u84 Z1025 84),(R Z4770 u87 87),(R Z7765 u64 64),(R u84 Z1025 84)⟩,⟨Z1847,(R Z5535 u87 87),Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z310,(R Z4088 u102 102),(R Z7320 u88 88),Z310⟩,⟨(R u93 Z1287 93),(R (R Z4971 u87 87) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2138,(R Z5720 u102 102),Z2138,Z2138⟩,⟨(R u113 Z2933 113),(R Z6504 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z500,(R Z4335 u102 102),(R (R Z7459 u16 16) u80 80),Z500⟩,⟨Z1442,Z5136,Z1442,Z1442⟩,⟨(R (R Z2292 u107 107) u124 124),(R Z5998 u40 40),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3328,Z6656,Z3328,Z3328⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4547,(R Z7643 u88 88),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1582 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2469,(R Z6186 u88 88),Z2469,Z2469⟩,⟨Z3591,(R Z6825 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R Z6856 u40 40),(R u65 Z26 65)⟩,⟨Z750,(R Z4616 u102 102),(R (R Z7672 u64 64) u88 88),Z750⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5451 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6256,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3878,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u84 Z177 84)⟩,⟨Z1099,(R (R Z4820 u87 87) u107 107),Z7788,Z1099⟩,⟨Z1867,(R (R Z5575 u87 87) u107 107),Z1867,Z1867⟩,⟨(R u56 Z2737 56),Z6410,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z380,(R Z4155 u102 102),(R (R Z7407 u16 16) u80 80),Z380⟩,⟨Z1348,(R Z5024 u102 102),Z1348,Z1348⟩,⟨Z2176,(R (R Z5780 u60 60) u124 124),Z2176,Z2176⟩,⟨(R u63 Z3016 63),Z6562,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z531,(R (R Z4387 u87 87) u102 102),(R (R (R Z7482 u16 16) u64 64) u80 80),Z531⟩,⟨(R u93 Z1489 93),(R (R (R Z5180 u60 60) u107 107) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z6050,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3417,(R Z6708 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,Z6874,(R u1 Z43 1)⟩,⟨Z883,(R (R (R Z4683 u60 60) u107 107) u124 124),(R Z7708 u40 40),Z883⟩,⟨Z1762,(R Z5481 u103 103),Z1762,Z1762⟩,⟨(R u49 Z2528 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3990,(R (R Z7188 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),(R (R Z4886 u60 60) u124 124),(R Z7813 u40 40),(R Z1144 u88 88)⟩,⟨(R Z1948 u40 40),(R Z5627 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 (R u56 Z2789 56) 63),Z6442,(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4198 u87 87),(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),(R u65 Z441 65)⟩,⟨Z1374,(R Z5065 u103 103),Z1374,Z1374⟩,⟨Z2199,(R (R (R (R Z5825 u60 60) u103 103) u107 107) u124 124),Z2199,Z2199⟩,⟨Z3195,Z6594,Z3195,Z3195⟩⟩,⟨⟨Z568,(R Z4435 u102 102),Z7536,Z568⟩,⟨(R u29 Z1505 29),(R (R (R Z5232 u60 60) u87 87) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z6096,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3489,(R (R Z6779 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R (R Z6942 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z959 u20 20),(R (R Z4748 u60 60) u124 124),(R Z7746 u40 40),(R Z959 u20 20)⟩,⟨Z1821,(R (R (R Z5518 u60 60) u87 87) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2576 49),(R (R Z6324 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z285,Z4051,(R Z7270 u40 40),Z285⟩,⟨(R u56 Z1210 56),(R Z4928 u102 102),(R Z7836 u64 64),(R u56 Z1210 56)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z5684 u60 60) u103 103) u124 124),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2844 56),(R Z6474 u88 88),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z478,Z4247,(R (R Z7447 u16 16) u80 80),Z478⟩,⟨Z1410,(R Z5108 u87 87),Z1410,Z1410⟩,⟨Z2251,Z5964,Z2251,Z2251⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z6628 u40 40) u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z606,(R (R Z4503 u60 60) u124 124),(R Z7607 u40 40),Z606⟩,⟨Z1553,Z5266,Z1553,Z1553⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6146,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3538,Z6802,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,Z7006,(R u65 Z128 65)⟩,⟨(R u84 Z1035 84),Z4777,(R Z7771 u40 40),(R u84 Z1035 84)⟩,⟨Z1851,(R Z5540 u87 87),Z1851,Z1851⟩,⟨(R u113 Z2614 113),(R Z6356 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z321,(R (R Z4110 u60 60) u124 124),(R Z7340 u88 88),Z321⟩,⟨Z1309,(R Z4977 u87 87),Z1309,Z1309⟩,⟨Z2152,(R (R Z5726 u103 103) u107 107),Z2152,Z2152⟩,⟨(R Z2969 u60 60),Z6520,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z504,Z4342,(R (R (R Z7463 u16 16) u40 40) u80 80),Z504⟩,⟨(R u84 Z1450 84),(R (R Z5145 u60 60) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2298 45),Z6012,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3337,Z6666,Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4560 u103 103),(R Z7647 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1627 u16 16),(R (R Z5304 u60 60) u124 124),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2478,Z6198,Z2478,Z2478⟩,⟨Z3613,(R Z6831 u40 40),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3671,(R Z6860 u40 40),(R u65 Z30 65)⟩,⟨(R Z772 u80 80),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z7683 u88 88),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5457,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6264 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3882,(R (R Z7117 u64 64) u88 88),(R u84 Z183 84)⟩,⟨Z1108,Z4831,(R Z7793 u64 64),Z1108⟩,⟨(R u45 Z1873 45),(R (R Z5595 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2750 56),(R Z6418 u40 40),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4160 u103 103),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1354,(R (R Z5030 u103 103) u107 107),Z1354,Z1354⟩,⟨Z2180,(R (R Z5794 u102 102) u103 103),Z2180,Z2180⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R Z6570 u40 40),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z544,(R Z4402 u87 87),(R (R Z7486 u16 16) u80 80),Z544⟩,⟨(R u93 Z1493 93),Z5209,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z6064,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R Z6719 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,Z6879,(R u65 Z63 65)⟩,⟨(R Z907 u20 20),Z4703,Z7730,(R Z907 u20 20)⟩,⟨Z1771,(R Z5488 u107 107),Z1771,Z1771⟩,⟨(R u49 Z2532 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,(R Z3996 u87 87),(R (R Z7193 u16 16) u80 80),Z247⟩,⟨Z1151,(R (R Z4901 u60 60) u124 124),(R (R Z7817 u40 40) u64 64),Z1151⟩,⟨Z1990,(R (R Z5644 u60 60) u124 124),Z1990,Z1990⟩,⟨(R u63 Z2802 63),(R Z6450 u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z459,Z4211,(R (R (R Z7430 u16 16) u80 80) u88 88),Z459⟩,⟨Z1381,Z5089,Z1381,Z1381⟩,⟨Z2207,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2207,Z2207⟩,⟨Z3205,(R Z6604 u40 40),Z3205,Z3205⟩⟩,⟨⟨Z575,Z4451,(R Z7563 u64 64),Z575⟩,⟨(R u29 Z1509 29),Z5242,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2362 109),Z6108,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3496,(R (R Z6783 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3761,Z6949,(R u1 Z100 1)⟩,⟨(R u84 Z971 84),(R Z4754 u87 87),Z7750,(R u84 Z971 84)⟩,⟨Z1828,(R (R Z5524 u87 87) u103 103),Z1828,Z1828⟩,⟨(R u49 Z2586 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4065 u87 87),(R (R Z7296 u16 16) u80 80),(R Z295 u102 102)⟩,⟨(R u56 Z1217 56),(R Z4952 u87 87),(R Z7847 u64 64),(R u56 Z1217 56)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z5695 u60 60) u107 107) u124 124),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R Z6482 u88 88),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨Z489,(R Z4316 u87 87),(R (R Z7451 u16 16) u80 80),Z489⟩,⟨Z1414,Z5116,Z1414,Z1414⟩,⟨(R Z2267 u60 60),Z5978,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3317,Z6638,Z3317,Z3317⟩⟩,⟨⟨(R Z613 u80 80),(R Z4520 u102 102),(R Z7626 u64 64),(R Z613 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5279 u102 102) u107 107),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6158,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3547,Z6814,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3829,(R Z7014 u40 40),Z141⟩,⟨(R (R u84 Z1040 84) u88 88),Z4801,(R (R Z7775 u40 40) u64 64),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1855,(R (R Z5552 u87 87) u102 102),Z1855,Z1855⟩,⟨Z2626,Z6368,Z2626,Z2626⟩⟩,⟨⟨(R Z347 u87 87),Z4122,(R Z7371 u40 40),(R Z347 u87 87)⟩,⟨Z1321,Z4997,Z1321,Z1321⟩,⟨Z2159,(R Z5732 u107 107),Z2159,Z2159⟩,⟨Z2979,Z6536,Z2979,Z2979⟩⟩,⟨⟨Z508,Z4351,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z508⟩,⟨(R Z1462 u124 124),(R (R Z5159 u102 102) u107 107),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2306 45),Z6020,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3355,Z6676,Z3355,Z3355⟩⟩,⟨⟨(R Z694 u16 16),Z4584,(R Z7653 u88 88),(R Z694 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5420 u87 87),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R Z2486 u80 80),Z6208,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3618,Z6842,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3637,Z6849,(R u65 Z19 65)⟩,⟨(R Z720 u80 80),(R Z4602 u102 102),(R (R Z7662 u40 40) u88 88),(R Z720 u80 80)⟩,⟨(R Z1655 u80 80),(R (R (R Z5428 u60 60) u87 87) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2497 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3866,(R (R Z7072 u16 16) u80 80),(R Z165 u20 20)⟩,⟨Z1065,Z4808,Z7780,Z1065⟩,⟨Z1860,(R (R (R Z5560 u87 87) u103 103) u107 107),Z1860,Z1860⟩,⟨(R (R Z2675 u120 120) u124 124),Z6386,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z4134 u87 87),(R Z7397 u64 64),(R (R Z352 u87 87) u103 103)⟩,⟨Z1330,(R Z5006 u107 107),Z1330,Z1330⟩,⟨Z2165,(R (R Z5744 u60 60) u124 124),Z2165,Z2165⟩,⟨(R Z2993 u124 124),Z6546,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z518,Z4364,(R (R (R Z7473 u16 16) u64 64) u80 80),Z518⟩,⟨(R u29 Z1480 29),(R (R Z5166 u103 103) u107 107),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2316 109),Z6034,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3372,Z6696,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3679,Z6865,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4656,Z7692,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,(R (R Z5470 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z6280,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z189,Z3898,(R Z7147 u40 40),Z189⟩,⟨Z1120,(R (R Z4856 u60 60) u124 124),(R Z7801 u40 40),Z1120⟩,⟨Z1930,(R (R Z5605 u60 60) u124 124),Z1930,Z1930⟩,⟨(R (R Z2781 u102 102) u120 120),Z6428,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4172,(R (R Z7418 u16 16) u80 80),(R (R Z405 u80 80) u88 88)⟩,⟨Z1359,(R (R (R Z5044 u60 60) u107 107) u124 124),Z1359,Z1359⟩,⟨Z2186,(R (R Z5805 u102 102) u107 107),Z2186,Z2186⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6580,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z560 u107 107),(R (R (R Z4412 u60 60) u87 87) u124 124),(R Z7509 u88 88),(R Z560 u107 107)⟩,⟨(R u93 Z1498 93),Z5220,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),Z6078,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3460,Z6751,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R Z6916 u64 64),(R u65 Z68 65)⟩,⟨(R u84 Z924 84),Z4734,Z7737,(R u84 Z924 84)⟩,⟨(R (R Z1812 u103 103) u107 107),(R (R Z5500 u60 60) u124 124),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2553 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z265,Z4024,(R (R Z7200 u16 16) u80 80),Z265⟩,⟨Z1165,Z4911,(R Z7826 u64 64),Z1165⟩,⟨(R Z1998 u40 40),(R (R Z5660 u60 60) u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6460 u88 88),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z470,Z4227,(R (R Z7437 u16 16) u80 80),Z470⟩,⟨Z1394,(R Z5096 u107 107),Z1394,Z1394⟩,⟨Z2215,(R (R (R Z5860 u60 60) u107 107) u124 124),Z2215,Z2215⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6614 u40 40),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4475,Z7583,(R Z588 u16 16)⟩,⟨(R u93 Z1530 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6122 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3506,(R (R Z6788 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R Z6970 u64 64),(R u65 Z115 65)⟩,⟨(R u84 Z1019 84),(R (R Z4765 u60 60) u124 124),Z7759,(R u84 Z1019 84)⟩,⟨(R Z1840 u40 40),(R Z5532 u87 87),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2591 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,Z4083,(R (R Z7303 u16 16) u80 80),Z300⟩,⟨(R u29 Z1267 29),Z4964,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2116 109),(R (R Z5717 u102 102) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),Z6498,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z497,Z4327,(R (R Z7456 u16 16) u80 80),Z497⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5132 u107 107),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R (R Z2289 u107 107) u124 124),Z5990,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3323,Z6648,Z3323,Z3323⟩⟩,⟨⟨Z618,(R (R Z4543 u60 60) u124 124),(R Z7638 u88 88),Z618⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5287 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6178,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3582,(R Z6822 u88 88),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,Z6853,(R u65 Z23 65)⟩,⟨(R Z746 u16 16),(R (R (R Z4612 u60 60) u102 102) u124 124),(R Z7667 u88 88),(R Z746 u16 16)⟩,⟨Z1659,(R (R Z5440 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u113 Z2508 113),(R Z6246 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3875,(R (R Z7077 u16 16) u80 80),(R u84 Z173 84)⟩,⟨Z1095,(R Z4815 u87 87),Z7785,Z1095⟩,⟨Z1864,(R (R (R Z5569 u60 60) u87 87) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2713 113),(R Z6400 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z359,Z4147,(R (R Z7402 u16 16) u80 80),Z359⟩,⟨Z1344,(R (R Z5021 u102 102) u103 103),Z1344,Z1344⟩,⟨Z2172,(R (R (R Z5765 u60 60) u103 103) u124 124),Z2172,Z2172⟩,⟨(R Z2998 u124 124),Z6556,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z525,(R Z4378 u87 87),(R (R (R Z7478 u16 16) u64 64) u80 80),Z525⟩,⟨(R u93 Z1486 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,Z6701,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,Z6870,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4667,(R Z7704 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1759 u102 102),(R Z5476 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2525 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z218,(R (R Z3963 u60 60) u124 124),(R Z7169 u64 64),Z218⟩,⟨Z1140,(R (R (R Z4873 u60 60) u102 102) u124 124),(R Z7808 u40 40),Z1140⟩,⟨(R Z1945 u40 40),(R Z5620 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2785 u102 102),Z6436,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z429,Z4183,(R (R (R Z7423 u16 16) u80 80) u88 88),Z429⟩,⟨Z1368,Z5058,Z1368,Z1368⟩,⟨Z2193,(R (R Z5817 u103 103) u107 107),Z2193,Z2193⟩,⟨(R (R Z3181 u61 61) u64 64),Z6588,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z564 u107 107),Z4422,Z7527,(R Z564 u107 107)⟩,⟨(R u29 Z1502 29),(R (R Z5227 u87 87) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),Z6090,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3465,Z6760,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z87,Z3738,(R (R Z6937 u16 16) u80 80),Z87⟩,⟨Z936,Z4741,(R Z7743 u40 40),Z936⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5513 u87 87) u103 103),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u113 Z2557 113),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z276,(R (R Z4040 u60 60) u124 124),(R Z7257 u40 40),Z276⟩,⟨Z1204,Z4919,Z7830,Z1204⟩,⟨(R Z2002 u40 40),(R (R (R Z5677 u60 60) u102 102) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),(R Z6468 u88 88),(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z475,(R (R Z4242 u60 60) u124 124),(R (R Z7444 u16 16) u80 80),Z475⟩,⟨Z1407,(R Z5104 u87 87),Z1407,Z1407⟩,⟨Z2246,Z5954,Z2246,Z2246⟩,⟨Z3306,(R Z6622 u40 40),Z3306,Z3306⟩⟩,⟨⟨Z599,(R Z4492 u107 107),Z7598,Z599⟩,⟨(R u93 Z1534 93),(R Z5262 u107 107),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2395 45),Z6134,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3531,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,(R (R Z6981 u64 64) u88 88),(R u65 Z125 65)⟩,⟨(R u84 Z1029 84),Z4771,(R Z7767 u64 64),(R u84 Z1029 84)⟩,⟨Z1848,(R (R Z5536 u87 87) u107 107),Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z314,Z4096,(R Z7332 u88 88),Z314⟩,⟨(R u93 Z1292 93),(R (R Z4973 u87 87) u107 107),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2144,(R (R (R Z5722 u60 60) u102 102) u124 124),Z2144,Z2144⟩,⟨(R u113 Z2939 113),Z6512,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z501,(R Z4336 u102 102),(R (R (R Z7460 u16 16) u64 64) u80 80),Z501⟩,⟨(R u84 Z1444 84),(R Z5139 u102 102),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2293 u107 107) u124 124),Z6004,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨Z3331,Z6658,Z3331,Z3331⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4548,(R (R Z7644 u40 40) u88 88),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1591 93),(R Z5298 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2472,(R Z6188 u88 88),Z2472,Z2472⟩,⟨Z3594,(R Z6826 u88 88),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R Z6857 u40 40),(R u65 Z27 65)⟩,⟨Z767,(R Z4624 u103 103),(R (R Z7677 u64 64) u88 88),Z767⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5452,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6258,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z178,Z3879,(R Z7094 u64 64),Z178⟩,⟨Z1101,(R (R (R Z4823 u60 60) u87 87) u124 124),(R Z7790 u64 64),Z1101⟩,⟨Z1868,(R (R (R Z5578 u60 60) u87 87) u124 124),Z1868,Z1868⟩,⟨(R u56 Z2746 56),Z6412,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z383,(R Z4156 u102 102),(R (R Z7408 u16 16) u80 80),Z383⟩,⟨Z1349,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1349,Z1349⟩,⟨Z2177,(R (R Z5786 u60 60) u124 124),Z2177,Z2177⟩,⟨(R u63 Z3018 63),Z6564,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z539,(R (R Z4388 u87 87) u102 102),(R (R Z7483 u16 16) u80 80),Z539⟩,⟨(R u93 Z1490 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),(R Z6054 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3420,(R Z6710 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,Z6875,(R u1 Z44 1)⟩,⟨(R Z904 u20 20),(R (R (R Z4684 u60 60) u107 107) u124 124),Z7713,(R Z904 u20 20)⟩,⟨(R Z1763 u102 102),(R (R Z5482 u103 103) u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2529 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3991,(R (R Z7189 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z4891 u60 60) u107 107) u124 124),(R (R Z7814 u40 40) u64 64),(R Z1145 u88 88)⟩,⟨Z1949,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1949,Z1949⟩,⟨(R u63 (R u56 Z2795 56) 63),Z6444,(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4200 u87 87),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z446 65)⟩,⟨Z1377,Z5066,Z1377,Z1377⟩,⟨Z2203,(R (R Z5826 u103 103) u107 107),Z2203,Z2203⟩,⟨Z3198,Z6596,Z3198,Z3198⟩⟩,⟨⟨Z569,(R Z4436 u102 102),Z7547,Z569⟩,⟨(R u29 Z1506 29),Z5236,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),Z6102,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3491,(R (R Z6780 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R (R Z6944 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z960 u20 20),Z4749,(R (R Z7747 u40 40) u64 64),(R Z960 u20 20)⟩,⟨Z1822,(R Z5521 u87 87),Z1822,Z1822⟩,⟨(R u49 Z2577 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z287,Z4052,(R Z7286 u64 64),Z287⟩,⟨(R u56 Z1211 56),(R Z4929 u103 103),(R Z7839 u64 64),(R u56 Z1211 56)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z5687 u107 107),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2847 56),(R Z6476 u88 88),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z483,Z4248,(R (R Z7448 u16 16) u80 80),Z483⟩,⟨Z1411,(R (R Z5109 u87 87) u107 107),Z1411,Z1411⟩,⟨Z2253,(R (R Z5970 u16 16) u80 80),Z2253,Z2253⟩,⟨(R (R Z3314 u120 120) u127 127),Z6630,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z607,(R (R Z4504 u60 60) u124 124),(R Z7608 u40 40),Z607⟩,⟨(R u29 Z1554 29),(R Z5268 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),Z6150,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3540,Z6803,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R Z7009 u40 40),(R u65 Z129 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z4781 u60 60) u124 124),(R Z7772 u40 40),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1852,(R (R Z5543 u87 87) u103 103),Z1852,Z1852⟩,⟨(R u113 Z2615 113),Z6358,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z323,(R (R Z4111 u60 60) u124 124),(R Z7341 u88 88),Z323⟩,⟨Z1310,Z4980,Z1310,Z1310⟩,⟨Z2156,(R Z5727 u103 103),Z2156,Z2156⟩,⟨(R Z2970 u60 60),Z6528,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z505,Z4343,(R (R (R Z7464 u16 16) u40 40) u80 80),Z505⟩,⟨Z1451,(R (R Z5154 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u45 Z2299 45),Z6014,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,Z6668,Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4564,(R Z7648 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1628 u64 64),Z5305,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2483 u80 80),(R Z6202 u40 40),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3614,Z6839,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3672,(R Z6861 u40 40),(R u65 Z31 65)⟩,⟨(R Z773 u80 80),(R Z4643 u103 103),(R (R Z7684 u64 64) u88 88),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5458 u107 107),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z6266,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3883,Z7123,(R u84 Z184 84)⟩,⟨Z1111,(R (R Z4835 u60 60) u124 124),Z7794,Z1111⟩,⟨(R u45 Z1880 45),(R Z5599 u102 102),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2752,(R Z6420 u40 40),Z2752,Z2752⟩⟩,⟨⟨(R Z401 u80 80),Z4163,(R (R Z7413 u16 16) u80 80),(R Z401 u80 80)⟩,⟨Z1355,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1355,Z1355⟩,⟨Z2182,(R Z5797 u102 102),Z2182,Z2182⟩,⟨(R (R Z3049 u107 107) u124 124),(R Z6572 u40 40),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z546,(R Z4403 u87 87),(R (R (R Z7487 u16 16) u64 64) u80 80),Z546⟩,⟨(R u93 Z1494 93),Z5211,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,Z6066,Z2329,Z2329⟩,⟨Z3454,(R (R Z6733 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3721,(R Z6880 u64 64),(R u65 Z64 65)⟩,⟨Z908,(R (R Z4722 u60 60) u124 124),(R Z7733 u40 40),Z908⟩,⟨Z1772,(R (R Z5491 u60 60) u124 124),Z1772,Z1772⟩,⟨(R u113 Z2549 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z256,Z4008,(R (R (R Z7194 u16 16) u40 40) u80 80),Z256⟩,⟨Z1154,Z4904,Z7818,Z1154⟩,⟨Z1993,(R (R Z5650 u60 60) u124 124),Z1993,Z1993⟩,⟨Z2803,(R Z6452 u88 88),Z2803,Z2803⟩⟩,⟨⟨Z460,Z4215,(R (R (R Z7432 u16 16) u80 80) u88 88),Z460⟩,⟨Z1383,Z5090,Z1383,Z1383⟩,⟨Z2209,(R (R (R Z5840 u60 60) u107 107) u124 124),Z2209,Z2209⟩,⟨Z3206,(R Z6606 u40 40),Z3206,Z3206⟩⟩,⟨⟨Z579,(R (R Z4458 u60 60) u124 124),(R Z7567 u88 88),Z579⟩,⟨(R u29 Z1510 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3498,(R (R Z6784 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,Z6950,(R u1 Z101 1)⟩,⟨(R u84 Z972 84),Z4755,(R Z7753 u64 64),(R u84 Z972 84)⟩,⟨Z1832,(R (R Z5526 u87 87) u107 107),Z1832,Z1832⟩,⟨(R u49 Z2587 49),(R (R Z6333 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4066 u87 87),(R (R Z7298 u16 16) u80 80),(R Z296 u102 102)⟩,⟨(R u56 Z1221 56),Z4955,(R Z7850 u64 64),(R u56 Z1221 56)⟩,⟨(R u45 Z2084 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),(R Z6484 u88 88),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨Z491,Z4318,(R (R (R Z7452 u16 16) u64 64) u80 80),Z491⟩,⟨Z1416,(R Z5118 u102 102),Z1416,Z1416⟩,⟨Z2279,Z5980,Z2279,Z2279⟩,⟨Z3318,Z6640,Z3318,Z3318⟩⟩,⟨⟨(R Z614 u80 80),(R Z4523 u103 103),(R Z7629 u64 64),(R Z614 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5280 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6162,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3566,Z6815,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z146,Z3830,(R Z7021 u64 64),Z146⟩,⟨(R (R u84 Z1041 84) u88 88),Z4802,Z7776,(R (R u84 Z1041 84) u88 88)⟩,⟨Z1856,(R (R (R Z5553 u87 87) u102 102) u107 107),Z1856,Z1856⟩,⟨Z2628,Z6374,Z2628,Z2628⟩⟩,⟨⟨(R Z348 u103 103),Z4123,(R Z7374 u40 40),(R Z348 u103 103)⟩,⟨Z1322,(R (R Z4999 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2160,Z5733,Z2160,Z2160⟩,⟨Z2989,(R Z6538 u40 40),Z2989,Z2989⟩⟩,⟨⟨Z509,(R (R Z4358 u60 60) u124 124),(R (R Z7468 u16 16) u80 80),Z509⟩,⟨(R u29 Z1468 29),(R Z5160 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6024,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3357,Z6680,Z3357,Z3357⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4591 u102 102) u103 103),(R Z7654 u88 88),(R Z695 u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5422 u87 87) u102 102),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R Z2487 u80 80),Z6210,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3619,Z6843,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33016 ok33016)
