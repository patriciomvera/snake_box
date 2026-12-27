import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s32899 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 1098959680723877908) (lf 77978150488493595035746308)) (node (lf 15637880999) (lf 94563234840592) (lf 1153030369411907652) (lf 15637880999)) (node (lf 48933703852101) (lf 1080958476085723180) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 1062939682415673380) (lf 15638241445) (lf 15638241445))) (node (node (lf 42332338626571) (lf 94568939094032) (lf 114360215797796) (lf 42332338626571)) (node (lf 62125695672337) (lf 774702703892070424) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 7896071253637961613364) (lf 14430134419) (lf 14430134419)) (node (lf 110620845065368920025317422) (lf 1130517868967493702) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136316053) (lf 13087522846) (lf 130856380121176) (lf 117110136316053)) (node (lf 35737953558581) (lf 6715425576528734748700) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288983) (lf 16107044936) (lf 6510288983) (lf 6510288983)) (node (lf 7986913385) (lf 135249326424076) (lf 7986913385) (lf 7986913385))) (node (node (lf 221195) (lf 13086867532) (lf 1062950674377408560) (lf 221195)) (node (lf 4362592311) (lf 100066161770526) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 16845537300) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 7305649321597894688782) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3490139) (lf 1153035863748902932) (lf 1089541)) (node (lf 26941055131685) (lf 864790088797028368) (lf 9076843027138708570180) (lf 26941055131685)) (node (lf 51132458639373) (lf 7896017207143898185774) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986798663) (lf 1130531060959739942) (lf 7986798663) (lf 7986798663))) (node (node (lf 25839664226311) (lf 123158389325840) (lf 135251071254566) (lf 25839664226311)) (node (lf 31339638579221) (lf 7822239225953552613400) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007239381) (lf 116560312827956) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129722695761) (lf 1130533262801600592) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 30238650327059) (lf 11544059948) (lf 17181868148) (lf 30238650327059)) (node (lf 12953526453) (lf 105563585773596) (lf 12953526453) (lf 12953526453)) (node (lf 123709622509781) (lf 16107044942) (lf 123709622509781) (lf 123709622509781)) (node (lf 208914994659388) (lf 1062926485121531916) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10551816850382935736334) (lf 14228414548) (lf 1071971067906097200) (lf 10551816850382935736334)) (node (lf 1441187619047702576) (lf 954849988058923038) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348688) (lf 1130504671606538262) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359023) (lf 140747018207246) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3195245) (lf 17181098006) (lf 1105927)) (node (lf 130304812884133) (lf 1008911876090232848) (lf 8707908146763358076998) (lf 130304812884133)) (node (lf 44535523156041) (lf 105564793733166) (lf 44535523156041) (lf 44535523156041)) (node (lf 13282160193960349040712) (lf 129752774836272) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 26939175854093) (lf 10201096216) (lf 118759604551736) (lf 26939175854093)) (node (lf 6936804533563976614036) (lf 116558433779736) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 47834326425623) (lf 12214452278) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153054011731837160) (lf 1130538761970434152) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118209782145171) (lf 819754099167117364) (lf 1153040262869221412) (lf 118209782145171)) (node (lf 1548459) (lf 117658213859356) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 1130504670935449612) (lf 680011) (lf 680011)) (node (lf 3514795) (lf 7969930265536739541004) (lf 3514795) (lf 3514795))) (node (node (lf 1368227) (lf 83567715745808) (lf 140753863868464) (lf 1368227)) (node (lf 1630403) (lf 7822203208151649861676) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 13153894427) (lf 827459) (lf 827459)) (node (lf 3375425) (lf 7969930266636251168782) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 7969876227838769135638) (lf 13356032135)) (node (lf 91276186993368266130636814) (lf 14227767312) (lf 9003074071839315427408) (lf 91276186993368266130636814)) (node (lf 62128917192777) (lf 116559910174766) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722466349) (lf 1130512371275055172) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 29139004497941) (lf 10469531676) (lf 118760544075846) (lf 29139004497941)) (node (lf 101717107957927) (lf 6641602571436743295004) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 7896161332227578953792) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706416615636) (lf 1152999579327774732) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1261038683667218452) (lf 105558351282211) (lf 7969930279830390702118) (lf 1261038683667218452)) (node (lf 4362575917) (lf 783713201681711134) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 738675560569667598) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3424537) (lf 91268994875406) (lf 3424537) (lf 3424537))) (node (node (lf 8412526040113556504708) (lf 774706000279355408) (lf 8560262128882793775160) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 100067101294636) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990851) (lf 16846323828) (lf 1990851) (lf 1990851)) (node (lf 3293511) (lf 108861583835156) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 7305739396888977145876) (lf 1335429)) (node (lf 1908921) (lf 11543085072) (lf 8781587035567761784900) (lf 1908921)) (node (lf 99135754527527676485877828) (lf 11543363628) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 1130537657895387172) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 98966985670672) (lf 134151425392676) (lf 42334217805837)) (node (lf 1466419) (lf 94568200896536) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 98961281581108) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913796782) (lf 1130531063107223622) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136283269) (lf 864785690951942188) (lf 129757942218856) (lf 117110136283269)) (node (lf 4362543159) (lf 810733700068573212) (lf 4362543159) (lf 4362543159)) (node (lf 5973401625) (lf 1008922871206674508) (lf 5973401625) (lf 5973401625)) (node (lf 7986815033) (lf 7305649320498383061004) (lf 7986815033) (lf 7986815033))) (node (node (lf 1269899) (lf 123151745384515) (lf 936856480001851440) (lf 1269899)) (node (lf 4228309023) (lf 7822284265248361283614) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 1130504671472320532) (lf 6376054863) (lf 6376054863)) (node (lf 3326245) (lf 9076536752677232869390) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 1153055654958497812) (lf 2483200005)) (node (lf 26941055082509) (lf 1008905279020367888) (lf 7969930297422576746566) (lf 26941055082509)) (node (lf 100344827885064449117683724) (lf 819750794525327406) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577798375) (lf 1130534359494672422) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750407) (lf 548880) (lf 13288128560) (lf 25840603750407)) (node (lf 64324987297813) (lf 7896071238244798824472) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 131953475846196) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488510795824) (lf 1107999867945271376) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84023517546404981246148614) (lf 864786790262095907) (lf 828752495148138532) (lf 84023517546404981246148614)) (node (lf 864792845495992472) (lf 10469572636) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123159866687700) (lf 123159664394326) (lf 123159866687700) (lf 123159866687700)) (node (lf 17248944352) (lf 7674674273965792755724) (lf 17248944352) (lf 17248944352))) (node (node (lf 86441664369572064459407374) (lf 14362894422) (lf 1044953867785797680) (lf 86441664369572064459407374)) (node (lf 141300197728441) (lf 10603839518) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345490649) (lf 1130531059885998102) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211569) (lf 9076626824669780443150) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617434119) (lf 3211631) (lf 7969732112650693017622) (lf 2617434119)) (node (lf 1062952877763674252) (lf 5235081232) (lf 9076897071433748742214) (lf 1062952877763674252)) (node (lf 53331750412361) (lf 11677532206) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449976939) (lf 138005219033136) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225005488064806924) (lf 783715955829489692) (lf 135252279214136) (lf 1225005488064806924)) (node (lf 9002857884217955877012) (lf 131951596797976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103366625961301253300994070) (lf 123157516910646) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 140754334613612) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145159) (lf 954862087988478004) (lf 972868784883105830) (lf 118209782145159)) (node (lf 1564843) (lf 6420241643651337650206) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 1130517865075179532) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 8707836057283482812428) (lf 3244301) (lf 3244301))) (node (node (lf 29140078338053) (lf 711654505045000208) (lf 8707746009480191049784) (lf 29140078338053)) (node (lf 46734412161093) (lf 95669054717996) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 16845946950) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 8560262105793049591822) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138699) (lf 3375485) (lf 8560181045397803286550) (lf 1138699)) (node (lf 1071961176664260774) (lf 5829873772398985314328) (lf 9076843038133824847960) (lf 1071961176664260774)) (node (lf 101553901283135817486237712) (lf 123156980039726) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057873069) (lf 1130522266879852612) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 83417800140907063963435012) (lf 810737553727979550) (lf 134153707094086) (lf 83417800140907063963435012)) (node (lf 135802102669463) (lf 774704903049543708) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 123158187999296) (lf 135804116066455) (lf 135804116066455)) (node (lf 134705476960436) (lf 1153003977374351372) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 10268893333) (lf 13087801408) (lf 9002947947960004640806) (lf 10268893333)) (node (lf 4094074909) (lf 8264925058224903012382) (lf 4094074909) (lf 4094074909)) (node (lf 794717) (lf 882790748645785614) (lf 794717) (lf 794717)) (node (lf 3391773) (lf 108861181181966) (lf 3391773) (lf 3391773))) (node (node (lf 10847144907794593103878) (lf 864777994168942608) (lf 9003056044246666379320) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 7896071249239915102252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315726437) (lf 2097403) (lf 7315726437) (lf 7315726437)) (node (lf 3457353) (lf 129752305074196) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 7674728321559367811092) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 95662343831568) (lf 8560262135479863541828) (lf 90068884478223274941366282)) (node (lf 5302231115) (lf 8265105209906579554348) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 1130504672680280102) (lf 1892455) (lf 1892455))) (node (node (lf 774704907278172292) (lf 10939367440) (lf 101166210285606) (lf 774704907278172292)) (node (lf 12282405043) (lf 95667712540696) (lf 12282405043) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 954862082686812212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 131407344877742) (lf 1130534361642156102) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230218758660702340) (lf 107213927055404) (lf 17181769832) (lf 7822230218758660702340)) (node (lf 3825639449) (lf 7084369465202851627036) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 14362001484) (lf 5973385289) (lf 5973385289)) (node (lf 7852466233) (lf 1153011673955860492) (lf 7852466233) (lf 7852466233))) (node (node (lf 85837127663780156267462668) (lf 622659) (lf 936857579513495600) (lf 85837127663780156267462668)) (node (lf 12953575583) (lf 86866653675550) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 1130512368053829652) (lf 15101321375) (lf 15101321375)) (node (lf 3260711) (lf 1153012773601722382) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1220741) (lf 3514795) (lf 101165136543766) (lf 1220741)) (node (lf 90671650296583557193433100) (lf 100060658843664) (lf 9002947965552190685254) (lf 90671650296583557193433100)) (node (lf 61028331806791) (lf 100067235512366) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911047) (lf 107762541953072) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911371) (lf 819738698689306648) (lf 15838576688) (lf 96217938911371)) (node (lf 101716973740181) (lf 1008889885857742872) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 8855301946572114755638) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107217) (lf 1130533263338471512) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 87421443301511) (lf 95668450983982) (lf 8707691955289546227748) (lf 87421443301511)) (node (lf 516147) (lf 1008892084881031196) (lf 516147) (lf 516147)) (node (lf 123159866687640) (lf 698139315498287116) (lf 123159866687640) (lf 123159866687640)) (node (lf 141303352131776) (lf 7969876222341210996748) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 999903581552459926) (lf 16107044931) (lf 1108004263508508720) (lf 999903581552459926)) (node (lf 140750441922748) (lf 117658348077086) (lf 140750441922748) (lf 140750441922748)) (node (lf 141302345474257) (lf 11007123492) (lf 141302345474257) (lf 141302345474257)) (node (lf 3506485) (lf 8560172033800502018062) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1237127) (lf 3375473) (lf 936831191234248726) (lf 1237127)) (node (lf 26941189349415) (lf 116553870311440) (lf 8781623070961850581072) (lf 26941189349415)) (node (lf 53331750412305) (lf 11677564974) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943819) (lf 936849887965347896) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023082331250700) (lf 85766739353628) (lf 118760409858116) (lf 1225023082331250700)) (node (lf 31339772698647) (lf 711654507863588892) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 12885491776) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 1108019656671526939) (lf 2007157) (lf 2007157))) (node (node (lf 7896026202252887867526) (lf 12080144436) (lf 7969822193439333613606) (lf 7896026202252887867526)) (node (lf 1466523) (lf 774706002426953758) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 1071941932861472780) (lf 1827019) (lf 1827019)) (node (lf 3440913) (lf 1153051256375050252) (lf 3440913) (lf 3440913))) (node (node (lf 10773348927598900822020) (lf 819740897712504848) (lf 9076689898154307928120) (lf 10773348927598900822020)) (node (lf 97926681115941660810297348) (lf 7822230229749414133804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 14496784472) (lf 1876131) (lf 1876131)) (node (lf 3195205) (lf 9076842997451894620174) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597722763) (lf 3473789) (lf 9002983967960930648086) (lf 9597722763)) (node (lf 35737416622125) (lf 7084252369413516525592) (lf 9076897081329353392216) (lf 35737416622125)) (node (lf 1966289) (lf 7822239241346715402292) (lf 1966289) (lf 1966289)) (node (lf 1080994218402152620) (lf 1071964473856475204) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 99516071190675) (lf 86866519416862) (lf 127557308317776) (lf 99516071190675)) (node (lf 135801968320663) (lf 6715398554930970476572) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 622664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805995245751) (lf 101164465455116) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12416393365) (lf 5235081283) (lf 9076770953051996094502) (lf 12416393365)) (node (lf 499741) (lf 810734799177547806) (lf 499741) (lf 499741)) (node (lf 6241820701) (lf 1130517865209397262) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 129751902421006) (lf 3522845) (lf 3522845))) (node (node (lf 15503581351) (lf 1008893184392282128) (lf 1153055657374416952) (lf 15503581351)) (node (lf 1035945575395639430) (lf 94563100852268) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693637) (lf 1130504672546062372) (lf 7315693637) (lf 7315693637)) (node (lf 3440973) (lf 7305649324896429572116) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597579) (lf 3359067) (lf 8560181044298291658772) (lf 1597579)) (node (lf 11745452171) (lf 1008901980485435408) (lf 9076770969544670511172) (lf 11745452171)) (node (lf 42336231399437) (lf 123156845821996) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274535) (lf 1130512369261789222) (lf 7047274535) (lf 7047274535))) (node (node (lf 94568470126724) (lf 116553870237712) (lf 118758396592166) (lf 94568470126724)) (node (lf 16308953267) (lf 7896017195049270280216) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400518164) (lf 963869282075787316) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856946225) (lf 972891879123910736) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 17044108140551) (lf 963864884029186092) (lf 134156391448686) (lf 17044108140551)) (node (lf 101717107974297) (lf 864776895597117468) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287234073) (lf 14227767374) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056435) (lf 1153012773467504652) (lf 2056435) (lf 2056435))) (node (node (lf 990895282651873428) (lf 131954482479182) (lf 140750776483888) (lf 990895282651873428)) (node (lf 1581121) (lf 954849988058906654) (lf 1581121) (lf 1581121)) (node (lf 53332555800657) (lf 1130537656821645332) (lf 53332555800657) (lf 53332555800657)) (node (lf 3391789) (lf 936826793187737614) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 118757322850326) (lf 11074117765)) (node (lf 90673421238059478307602444) (lf 12214255632) (lf 8781623065464292442182) (lf 90673421238059478307602444)) (node (lf 100948774286038799349235726) (lf 7822284274044454305838) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15503777959) (lf 138002668585008) (lf 15503777959) (lf 15503777959))) (node (node (lf 95667109314694) (lf 954870333587488792) (lf 2097200) (lf 95667109314694)) (node (lf 134702591025301) (lf 963853888912998424) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1008906378532192310) (lf 1761367) (lf 1761367)) (node (lf 141303419347177) (lf 1130533264412213352) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118207768879239) (lf 1080959579020197934) (lf 7969885242734605287460) (lf 118207768879239)) (node (lf 352283) (lf 8265096193911231774748) (lf 352283) (lf 352283)) (node (lf 761931) (lf 1130493675819008012) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 7674737324360576057356) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 783709901133381648) (lf 1108013059601662000) (lf 319523)) (node (lf 581699) (lf 7084333445201925619756) (lf 581699) (lf 581699)) (node (lf 1153045214564942040) (lf 393243) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359035) (lf 7969885230639977381902) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 7305739397988488773654) (lf 11208351879)) (node (lf 61026184060967) (lf 116553870327824) (lf 8707908152260916215888) (lf 61026184060967)) (node (lf 44535388905489) (lf 11677581358) (lf 44535388905489) (lf 44535388905489)) (node (lf 7315742797) (lf 1130534360702631992) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013723795) (lf 963856087935901724) (lf 134153572876356) (lf 12013723795)) (node (lf 65424633159703) (lf 7895918118056491204636) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881943) (lf 954868679756595264) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852433461) (lf 6051171644292049518604) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759301653) (lf 12215148598) (lf 7969876236634862157862) (lf 31337759301653)) (node (lf 2056347) (lf 8264916051025648255006) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 140754333827084) (lf 2056403) (lf 2056403)) (node (lf 3162391) (lf 82472901722126) (lf 3162391) (lf 3162391))) (node (node (lf 12148056197) (lf 85767141687312) (lf 8707800052675719594040) (lf 12148056197)) (node (lf 125357547602052) (lf 98967589650476) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892515) (lf 15838961772) (lf 1892515) (lf 1892515)) (node (lf 3342661) (lf 91269397528596) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13624270987) (lf 83567380201488) (lf 11006246948) (lf 13624270987)) (node (lf 62126769446959) (lf 6346391613663047041048) (lf 9076897090125446414440) (lf 62126769446959)) (node (lf 5839167571) (lf 864790089333997620) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 1130538759554515012) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657349) (lf 1008893184392585246) (lf 135253889826896) (lf 86321931657349)) (node (lf 9076626847213796245654) (lf 783712102304301084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 1008922871206674504) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805928128694) (lf 118756651761676) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 972878684850667668) (lf 589891) (lf 9076897053841562697766) (lf 972878684850667668)) (node (lf 12685058221) (lf 7896017198347805163550) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 1130533258372415502) (lf 15101305045) (lf 15101305045)) (node (lf 3473695) (lf 17181032462) (lf 3473695) (lf 3473695))) (node (node (lf 8486322024707295297670) (lf 819749693805658128) (lf 8560181070686570725444) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 94563235102764) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 1130512369127571492) (lf 6778560549) (lf 6778560549)) (node (lf 3359055) (lf 891794094777827348) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 1106053) (lf 3375445) (lf 1107966880112836628) (lf 1106053)) (node (lf 1908903) (lf 954857684640038928) (lf 7969930296323065118788) (lf 1908903)) (node (lf 57729796874309) (lf 11543347244) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 1130533259848810532) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957921293) (lf 94562496643088) (lf 118758262374436) (lf 24740957921293)) (node (lf 62126769446929) (lf 7822194189957278826520) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929188018558074372242) (lf 8265006135112823734324) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192090799) (lf 972886381565771846) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626117) (lf 783720904101576748) (lf 134154915053656) (lf 99516339626117)) (node (lf 31339772813337) (lf 7084360458003596869660) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348761) (lf 117653516173388) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986913369) (lf 17181016076) (lf 7986913369) (lf 7986913369))) (node (node (lf 1286299) (lf 116559171977292) (lf 1098979471933243440) (lf 1286299)) (node (lf 4362592303) (lf 864777994706092062) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 1130493676355878932) (lf 6510338135) (lf 6510338135)) (node (lf 3227941) (lf 8560027918612425900046) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 9002983966861419020308) (lf 1409392645)) (node (lf 59926672416811) (lf 98960878764048) (lf 1153049061109858372) (lf 59926672416811)) (node (lf 59928551661581) (lf 8264952088618760306734) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798631) (lf 1062940781927301158) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603766799) (lf 131952334995472) (lf 17181229094) (lf 25840603766799)) (node (lf 31339638464533) (lf 8264961083723387158552) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237781) (lf 8265105214304626065460) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129722695729) (lf 1071971070926241872) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47830836371475) (lf 11543273516) (lf 17181884534) (lf 47830836371475)) (node (lf 106115288703129) (lf 85767007830044) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441764505) (lf 117661971955796) (lf 119311441764505) (lf 119311441764505)) (node (lf 208914457788476) (lf 1098955282677366796) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10551960965571011592206) (lf 14227767363) (lf 1098992666072973360) (lf 10551960965571011592206)) (node (lf 1441187619047669808) (lf 963857187447881758) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 1130511268676403222) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457327) (lf 7969822180245194080270) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543626759) (lf 3244397) (lf 738672805482364950) (lf 1543626759)) (node (lf 846771849111306380) (lf 1080969471201902608) (lf 9076843028238220197958) (lf 846771849111306380)) (node (lf 53331750412365) (lf 95662612480046) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175145191) (lf 130852286480432) (lf 16175145191) (lf 16175145191))) (node (node (lf 44531361898509) (lf 13087473688) (lf 127555697705016) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 8265105198911463276568) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641372183) (lf 116560447045686) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085498367919587536) (lf 1071986464089030764) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 100615985488007) (lf 98966985834548) (lf 1153049058962374692) (lf 100615985488007)) (node (lf 1548443) (lf 8855446047466539712540) (lf 1548443) (lf 1548443)) (node (lf 12765570287955020955674) (lf 882790748511567884) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3547567) (lf 8560226075896518934540) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 83568118398992) (lf 140753998102576) (lf 1400995)) (node (lf 1663171) (lf 7895990184446622285868) (lf 1663171) (lf 1663171)) (node (lf 843843) (lf 13154607172) (lf 843843) (lf 843843)) (node (lf 3408193) (lf 8560226076996030562318) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1253511) (lf 3539321) (lf 9002893895968383074326) (lf 1253511)) (node (lf 91277957943850287122169870) (lf 14362001424) (lf 1153055658985029712) (lf 91277957943850287122169870)) (node (lf 53331750363153) (lf 8265105211006091182126) (lf 53331750363153) (lf 53331750363153)) (node (lf 7315693645) (lf 936856485035114564) (lf 7315693645) (lf 7315693645))) (node (node (lf 46731190542357) (lf 13087506460) (lf 127556637229126) (lf 46731190542357)) (node (lf 101717107957911) (lf 7084324429206577840156) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 116561118134336) (lf 118211661586583) (lf 118211661586583)) (node (lf 134706416615604) (lf 81373255860236) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10330573028832560988180) (lf 1008911876090257472) (lf 8560226090190170095654) (lf 10330573028832560988180)) (node (lf 4362575901) (lf 783713201815928862) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 747682759824424974) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 9529851918) (lf 3490073) (lf 3490073))) (node (node (lf 1368103) (lf 783713199668314128) (lf 9002983986652628320312) (lf 1368103)) (node (lf 47833655336967) (lf 864785691555921964) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990819) (lf 16509747227) (lf 1990819) (lf 1990819)) (node (lf 3342663) (lf 114359142055956) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 7674674278363839266836) (lf 1597573)) (node (lf 127555698213028) (lf 810743593928343568) (lf 9002947964452679057476) (lf 127555698213028)) (node (lf 12101460473106039095364) (lf 7896161321232462676012) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16443547813) (lf 1130538757407031332) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000833945388945089052676) (lf 100059182293008) (lf 135250937036836) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 783709903281045528) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 954862082686779444) (lf 64327403610133) (lf 64327403610133)) (node (lf 1080995317913796782) (lf 1062958374113345606) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 6641530511650192507012) (lf 94568939323436) (lf 130857453863016) (lf 6641530511650192507012)) (node (lf 3825655833) (lf 7896017197248293535772) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332425) (lf 14227767372) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986683961) (lf 7969732107153134878732) (lf 7986683961) (lf 7986683961))) (node (node (lf 1286173) (lf 123158389325900) (lf 972885277557686320) (lf 1286173)) (node (lf 4228243487) (lf 8855301933377975222302) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 882790749048438804) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 747675606690611214) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 90170020102166) (lf 4630683653)) (node (lf 59926672416805) (lf 12080021520) (lf 8560226107782356140102) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 7822239238048180518958) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257863) (lf 1130537658029604902) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863667727) (lf 734172511369134104) (lf 13959299120) (lf 43433863667727)) (node (lf 93091568025198314593337380) (lf 105563317338136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 864791188845625398) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312604388730732592) (lf 1130538760359821392) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 87421443301523) (lf 864786796906020910) (lf 972867685371478052) (lf 87421443301523)) (node (lf 516157) (lf 85767142080540) (lf 516157) (lf 516157)) (node (lf 1008925627905638552) (lf 131955757547606) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17248944320) (lf 8707691942095406694412) (lf 17248944320) (lf 17248944320))) (node (node (lf 105014031999119) (lf 15033720928) (lf 1062968266563715120) (lf 105014031999119)) (node (lf 106115624304824) (lf 7896161313535881281566) (lf 106115624304824) (lf 106115624304824)) (node (lf 141302345490641) (lf 1130534358420930582) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244337) (lf 7305793436785970806798) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764917767) (lf 3244399) (lf 8560027923010472411158) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 116553870278672) (lf 1153055658313941062) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 954858784151928878) (lf 62127843434569) (lf 62127843434569)) (node (lf 7315742763) (lf 882806692436803640) (lf 7315742763) (lf 7315742763))) (node (node (lf 1225023080250851340) (lf 878297595318222876) (lf 17181376568) (lf 1225023080250851340)) (node (lf 9002857885867424645268) (lf 6346391615862070296604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 131953610063926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 1130537662861443182) (lf 16577880275) (lf 16577880275))) (node (node (lf 6715326495144419672198) (lf 1008905279020490804) (lf 1107976775717486630) (lf 6715326495144419672198)) (node (lf 1564827) (lf 6641602572536254922782) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 1044920335097200652) (lf 2056413) (lf 2056413)) (node (lf 3244303) (lf 8781623033578455236620) (lf 3244303) (lf 3244303))) (node (node (lf 55528894341157) (lf 774704900767711248) (lf 1153029269094957112) (lf 55528894341157)) (node (lf 42336097181701) (lf 7084360466799689891884) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925349) (lf 13959913552) (lf 1925349) (lf 1925349)) (node (lf 3522881) (lf 8707836058382994440206) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006739467) (lf 3391869) (lf 9002902903167637831702) (lf 1006739467)) (node (lf 1071952929991475342) (lf 6346382606463792283672) (lf 1153049062452035672) (lf 1071952929991475342)) (node (lf 101553901350691461298454544) (lf 131953073193006) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057823917) (lf 1044942876092203076) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83418980840614172431630340) (lf 819744752982736926) (lf 135253218738246) (lf 83418980840614172431630340)) (node (lf 100617327796375) (lf 7895981168451274506268) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 131954281152576) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 90169349013516) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 10939367496) (lf 1153035864956862502) (lf 101715094462613)) (node (lf 499765) (lf 8855220868584682405918) (lf 499765) (lf 499765)) (node (lf 6510321693) (lf 1130511268139532302) (lf 6510321693) (lf 6510321693)) (node (lf 3440925) (lf 114358739402766) (lf 3440925) (lf 3440925))) (node (node (lf 10847144912192639614982) (lf 86866250678288) (lf 9076843020541638803512) (lf 10847144912192639614982)) (node (lf 126458200121538) (lf 8265006130714777223212) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047258181) (lf 747687708499165220) (lf 7047258181) (lf 7047258181)) (node (lf 3539273) (lf 134150351650836) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 8560172037099036901396) (lf 1597575)) (node (lf 11745468587) (lf 95662612267024) (lf 8707836088069808390212) (lf 11745468587)) (node (lf 15772246155) (lf 8855401020266358947884) (lf 15772246155) (lf 15772246155)) (node (lf 7449944167) (lf 882796796832153638) (lf 7449944167) (lf 7449944167))) (node (node (lf 85771370446980) (lf 5100822544) (lf 107763280150566) (lf 85771370446980)) (node (lf 12148170899) (lf 6715425574329711493144) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 963869282075770932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 1130537660177088582) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957683957892) (lf 94568939372588) (lf 134156257230956) (lf 7822230220957683957892)) (node (lf 4362543129) (lf 7822239228152575868956) (lf 4362543129) (lf 4362543129)) (node (lf 48933972287513) (lf 1080987063388209228) (lf 48933972287513) (lf 48933972287513)) (node (lf 7047159865) (lf 7305658327697637818380) (lf 7047159865) (lf 7047159865))) (node (node (lf 121506572181645) (lf 1597516) (lf 972886377069330480) (lf 121506572181645)) (node (lf 12819292335) (lf 1008893184392626206) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 936833944576983060) (lf 14967038111) (lf 14967038111)) (node (lf 3309863) (lf 828740400520232974) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1351813) (lf 3539297) (lf 107762206408726) (lf 1351813)) (node (lf 90673421184014633310388236) (lf 100060793061392) (lf 1153035867104346182) (lf 90673421184014633310388236)) (node (lf 44535523106831) (lf 864786790799114286) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911015) (lf 138001863180336) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911367) (lf 819744752580083736) (lf 15972810800) (lf 96217938911367)) (node (lf 99517816152213) (lf 10201137176) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 105565330604086) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363561) (lf 1130534362850115672) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 100615985504407) (lf 107214061273134) (lf 7305793448880598712356) (lf 100615985504407)) (node (lf 516139) (lf 10469605404) (lf 516139) (lf 516139)) (node (lf 123159866671256) (lf 10403020812) (lf 123159866671256) (lf 123159866671256)) (node (lf 3162371) (lf 8560172032700990390284) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552459918) (lf 702645106632753168) (lf 140751984590896) (lf 999903581552459918)) (node (lf 140750441922744) (lf 123155906297886) (lf 140750441922744) (lf 140750441922744)) (node (lf 141302345441489) (lf 16845668388) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359031) (lf 9002893891570336563214) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3408241) (lf 972859988790083606) (lf 1368199)) (node (lf 26941189349391) (lf 123151745384464) (lf 9002983999846767853648) (lf 26941189349391)) (node (lf 62127843434513) (lf 963865983540903982) (lf 62127843434513) (lf 62127843434513)) (node (lf 15772246187) (lf 1130522266074546232) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675923) (lf 85767007789084) (lf 127556503011396) (lf 1543675923)) (node (lf 65424767508519) (lf 711654508132024348) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 954868679756578880) (lf 119311441748119) (lf 119311441748119)) (node (lf 958579) (lf 1130538762775740532) (lf 958579) (lf 958579))) (node (node (lf 7896026205551489900678) (lf 13087703092) (lf 9076626837863919976486) (lf 7896026205551489900678)) (node (lf 2056371) (lf 774706002561171486) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 1130534357749841932) (lf 2056415) (lf 2056415)) (node (lf 3457297) (lf 81373390077966) (lf 3457297) (lf 3457297))) (node (node (lf 12148121765) (lf 864776894657298448) (lf 1153030368606601272) (lf 12148121765)) (node (lf 97926681115943859833552900) (lf 7896017206044386557996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 16846094424) (lf 1925351) (lf 1925351)) (node (lf 3227973) (lf 1153049057485979662) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11476770955) (lf 3506557) (lf 9076843001849941131286) (lf 11476770955)) (node (lf 26941189365777) (lf 7895909108658213191704) (lf 1153055659521900632) (lf 26941189365777)) (node (lf 16107962577) (lf 7896026217641687826484) (lf 16107962577) (lf 16107962577)) (node (lf 131957302050988) (lf 1130534361507938372) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 117108257235091) (lf 86866653634590) (lf 129756331606096) (lf 117108257235091)) (node (lf 7010591510958326464662) (lf 7084333436405832597532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 117653516173384) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805189939383) (lf 107761535320076) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14563877013) (lf 116553870278723) (lf 1153040263003439142) (lf 14563877013)) (node (lf 12953559221) (lf 810734799445983262) (lf 12953559221) (lf 12953559221)) (node (lf 761933) (lf 1044920335231418382) (lf 761933) (lf 761933)) (node (lf 3359007) (lf 130851414065166) (lf 3359007) (lf 3359007))) (node (node (lf 12282290311) (lf 10603446288) (lf 1153056756886061112) (lf 12282290311)) (node (lf 1035945575395639430) (lf 94563235069996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 882795697320525860) (lf 7315693605) (lf 7315693605)) (node (lf 3457357) (lf 1153012774004375572) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335443) (lf 3391835) (lf 1153030366190682132) (lf 1335443)) (node (lf 15772016811) (lf 1080959575597105168) (lf 1153040265016705092) (lf 15772016811)) (node (lf 59928820162629) (lf 131952938975276) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986864231) (lf 1130517866820010022) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 117653516083216) (lf 129753513033766) (lf 1171471)) (node (lf 16308920467) (lf 8264952076524132401176) (lf 16308920467) (lf 16308920467)) (node (lf 119311307530437) (lf 1008905279020580916) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856913489) (lf 1130522267685158992) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30238650343447) (lf 1008900880973979692) (lf 135255903092846) (lf 30238650343447)) (node (lf 12953526455) (lf 7822284264148849655836) (lf 12953526455) (lf 12953526455)) (node (lf 6510288921) (lf 1008923970718318670) (lf 6510288921) (lf 6510288921)) (node (lf 2056427) (lf 828739301008605196) (lf 2056427) (lf 2056427))) (node (node (lf 990895282651873420) (lf 639043) (lf 972891874627551280) (lf 990895282651873420)) (node (lf 11806208975238779568176) (lf 963857187447865374) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 12986944728738600517712) (lf 16845553686) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457325) (lf 972855590743572494) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 127553416003606) (lf 13221601413)) (node (lf 95119232770189) (lf 105557948629008) (lf 9002983994349209714758) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 7896071250339426730030) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1908841) (lf 138003205521456) (lf 1908841) (lf 1908841))) (node (node (lf 95668115988618) (lf 963877532842246168) (lf 107764488110136) (lf 95668115988618)) (node (lf 103915996881045) (lf 10201186328) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254343) (lf 12214435894) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507057856721) (lf 1071984265065775208) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118209782161559) (lf 11678277678) (lf 8560181053094384680996) (lf 118209782161559)) (node (lf 11584834534455200006170) (lf 8855392004271011168284) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761883) (lf 747682759690207244) (lf 761883) (lf 761883)) (node (lf 3416479) (lf 7969885229540465754124) (lf 3416479) (lf 3416479))) (node (node (lf 352291) (lf 810731499300257808) (lf 140753058463792) (lf 352291)) (node (lf 614467) (lf 783720897994670124) (lf 614467) (lf 614467)) (node (lf 1153045214564942032) (lf 1269808) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391803) (lf 8560181040999756775438) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3277175) (lf 7969822184643240591382) (lf 13355835527)) (node (lf 61026184060943) (lf 123151745400848) (lf 8781695128555888640080) (lf 61026184060943)) (node (lf 62128917192781) (lf 7896161322331974303790) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315742765) (lf 1130537659237564472) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161207443) (lf 963856087936163868) (lf 135253084520516) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 8855148809891132719132) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 963875879145553984) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 639588116121894924) (lf 7852433461) (lf 7852433461))) (node (node (lf 48929945346069) (lf 12214362166) (lf 7674737338654227218470) (lf 48929945346069)) (node (lf 9224227824150015983770) (lf 8855211861385427648542) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 1130485979371716622) (lf 1728667) (lf 1728667)) (node (lf 3277079) (lf 675618012652552206) (lf 3277079) (lf 3277079))) (node (node (lf 15369412773) (lf 954848888546885648) (lf 9002947957855609290808) (lf 15369412773)) (node (lf 1026937276495052932) (lf 7822239236948668891180) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990891) (lf 16846258284) (lf 1990891) (lf 1990891)) (node (lf 3162439) (lf 9932505108) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13624500363) (lf 85766403489808) (lf 101166076067876) (lf 13624500363)) (node (lf 62125695688721) (lf 711652309242986520) (lf 1153055660595642472) (lf 62125695688721)) (node (lf 14430150867) (lf 864790089602433076) (lf 14430150867) (lf 14430150867)) (node (lf 62129856700463) (lf 140750642962500) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516339658901) (lf 1080953531370700830) (lf 17181573200) (lf 99516339658901)) (node (lf 9076653869361651826838) (lf 7895990175650529263644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 14227767368) (lf 48934106603593) (lf 48934106603593)) (node (lf 1112522164304265398) (lf 127552744914956) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269787) (lf 1597512) (lf 936849882931986480) (lf 1269787)) (node (lf 12685058205) (lf 8264952079822667284510) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 1071941932995690510) (lf 15101304989) (lf 15101304989)) (node (lf 3490079) (lf 6125057700878335901710) (lf 3490079) (lf 3490079))) (node (node (lf 12416508069) (lf 864785690750451728) (lf 8707755023276515573828) (lf 12416508069)) (node (lf 48933703852103) (lf 954857684640301100) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906709733) (lf 1130522264732368932) (lf 15906709733) (lf 15906709733)) (node (lf 3408207) (lf 936830091722620948) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 1138821) (lf 3391829) (lf 140747420860436) (lf 1138821)) (node (lf 1515685) (lf 1008900880973791248) (lf 8560226106682844512324) (lf 1515685)) (node (lf 57730333745221) (lf 963864884029276204) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 1071946881670430756) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143965709) (lf 107213926793232) (lf 127554355527716) (lf 42333143965709)) (node (lf 11216124835161333678124) (lf 7895981166252251250712) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1744981) (lf 105565196386356) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 1130522267014070342) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670533) (lf 878297596391964716) (lf 135254426697816) (lf 117108525670533)) (node (lf 3825655861) (lf 810733699665920028) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 639052) (lf 5973401673) (lf 5973401673)) (node (lf 7986913337) (lf 738667307924226060) (lf 7986913337) (lf 7986913337))) (node (node (lf 1302683) (lf 116553870311491) (lf 1107986671322202160) (lf 1302683)) (node (lf 4362592287) (lf 864777994974527518) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 1130494775867523092) (lf 6510338127) (lf 6510338127)) (node (lf 3260709) (lf 8781388847497343172622) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 9003056024455457079316) (lf 2483134469)) (node (lf 59926403964965) (lf 98961281417232) (lf 1153051260133146692) (lf 59926403964965)) (node (lf 100344827939109294114947140) (lf 98967723868206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 6912794663) (lf 1130533259983028262) (lf 6912794663) (lf 6912794663))) (node (node (lf 43432789811215) (lf 131948912074768) (lf 12348489776) (lf 43432789811215)) (node (lf 64325255864357) (lf 100065759117336) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 117659824472116) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722499121) (lf 1130534362313244752) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 47830836371463) (lf 13087637548) (lf 8781397866791225835556) (lf 47830836371463)) (node (lf 12416622745) (lf 85767142047772) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509721) (lf 123159530176596) (lf 123709622509721) (lf 123709622509721)) (node (lf 1711431637323710524) (lf 140746883989516) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10551960982613777399830) (lf 14362632278) (lf 1107999865461932080) (lf 10551960982613777399830)) (node (lf 1441187618913452080) (lf 1008893184392675358) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1585320401323098192) (lf 1130512368188047382) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3506479) (lf 8560117990604973473806) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617368583) (lf 3342701) (lf 6789140491931134230550) (lf 2617368583)) (node (lf 1062952877763674276) (lf 12885426192) (lf 1153049061244076102) (lf 1062952877763674276)) (node (lf 62127843434573) (lf 95662746697774) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175145189) (lf 138004682096688) (lf 16175145189) (lf 16175145189))) (node (node (lf 44533509398543) (lf 878288799225069596) (lf 129754720993336) (lf 44533509398543)) (node (lf 9002857885867424759956) (lf 117657945423896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 8265105215404137693238) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011597586640) (lf 1130534364192292972) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 118208171532423) (lf 98966985867316) (lf 828753594659766310) (lf 118208171532423)) (node (lf 2056381) (lf 123155772080156) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 891797947766325260) (lf 1827037) (lf 1827037)) (node (lf 3383707) (lf 8707800028486463782924) (lf 3383707) (lf 3383707))) (node (node (lf 1466531) (lf 954846689523597328) (lf 7305793459875714990136) (lf 1466531)) (node (lf 1728707) (lf 8264925065921484406828) (lf 1728707) (lf 1728707)) (node (lf 942147) (lf 16845930564) (lf 942147) (lf 942147)) (node (lf 3440961) (lf 8781587005880947834894) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1253509) (lf 3187075) (lf 9076680872263355498518) (lf 1253509)) (node (lf 96218744414351) (lf 15033171984) (lf 8707908156658962727000) (lf 96218744414351)) (node (lf 62127843385361) (lf 117659421818926) (lf 62127843385361) (lf 62127843385361)) (node (lf 7315497005) (lf 1130517868833275972) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801155093) (lf 774708756708950046) (lf 129755660517446) (lf 46732801155093)) (node (lf 105015777091751) (lf 774704902646890524) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164759) (lf 8265105220901695832128) (lf 135804116164759) (lf 135804116164759)) (node (lf 134706416484532) (lf 1153002877862707212) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1261056277933662230) (lf 12886237248) (lf 8707800042780114944038) (lf 1261056277933662230)) (node (lf 532541) (lf 7822203200455068467230) (lf 532541) (lf 532541)) (node (lf 6510321749) (lf 1130494775464869902) (lf 6510321749) (lf 6510321749)) (node (lf 3522841) (lf 101164599672846) (lf 3522841) (lf 3522841))) (node (node (lf 10846928735012479320070) (lf 810734797835190288) (lf 9076770962947600744504) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 864785691690139692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 16846340214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375433) (lf 118757188632596) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 9002839851673342902292) (lf 1138823)) (node (lf 1400875) (lf 819750793317302288) (lf 9076734940747651481668) (lf 1400875)) (node (lf 12101532535098593321030) (lf 8265096202707324796972) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 15369543845) (lf 91269867372582) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049483) (lf 100066497314832) (lf 17181212708) (lf 95118293049483)) (node (lf 3557187603) (lf 7895990173451506008088) (lf 3557187603) (lf 3557187603)) (node (lf 64327135043605) (lf 12080185396) (lf 64327135043605) (lf 64327135043605)) (node (lf 131957436268718) (lf 1130533262130511942) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 7822122132367603810436) (lf 107213927022636) (lf 134155988795496) (lf 7822122132367603810436)) (node (lf 35737953542169) (lf 8264952078723155656732) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288981) (lf 1008923970718318668) (lf 6510288981) (lf 6510288981)) (node (lf 7852597337) (lf 8707601870102859120652) (lf 7852597337) (lf 7852597337))) (node (node (lf 10478164998020038606868) (lf 131954482479180) (lf 1044942872669356080) (lf 10478164998020038606868)) (node (lf 12953575607) (lf 105563719991326) (lf 12953575607) (lf 12953575607)) (node (lf 6375989279) (lf 1130511268542185492) (lf 6375989279) (lf 6375989279)) (node (lf 3211559) (lf 7674593210272011567118) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 91269531746326) (lf 4630814725)) (node (lf 59926672416781) (lf 864791188308672528) (lf 8707800060372300988486) (lf 59926672416781)) (node (lf 100344827939107644646129676) (lf 7896026214343152943150) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257831) (lf 1130538757541249062) (lf 15638257831) (lf 15638257831))) (node (node (lf 81605370723237347941498886) (lf 734173610880778264) (lf 14496235568) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337364) (lf 83568118792216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406084) (lf 864791189248278582) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 1044953871208480856) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615582834835) (lf 95668450951214) (lf 1098968476816900132) (lf 100615582834835)) (node (lf 499755) (lf 954848888547278876) (lf 499755) (lf 499755)) (node (lf 1008925627905638552) (lf 131956428636256) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17248813248) (lf 7305793435686459179020) (lf 17248813248) (lf 17248813248))) (node (node (lf 855771350710796430) (lf 15033172035) (lf 1071975465952673840) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 116558836432926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709890961617) (lf 1130537656955863062) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391797) (lf 7674728318260832927758) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 747680004737122326) (lf 4765048839)) (node (lf 1062952877763625100) (lf 131948912115728) (lf 8560262142076933308496) (lf 1062952877763625100)) (node (lf 44535523123217) (lf 963865983540887598) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040960235) (lf 1130511270958104632) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605750796) (lf 810737553593761820) (lf 108864805060676) (lf 10035389090457605750796)) (node (lf 1499191) (lf 6641539521041959993372) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 105558351347776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577880243) (lf 1130538762373087342) (lf 16577880243) (lf 16577880243))) (node (node (lf 7895918115861830975622) (lf 1008913530995081268) (lf 140748628820006) (lf 7895918115861830975622)) (node (lf 2056383) (lf 6715389548831227346974) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 1062934733606715404) (lf 1810587) (lf 1810587)) (node (lf 3375377) (lf 1153040261258608652) (lf 3375377) (lf 3375377))) (node (node (lf 10773348927599370608674) (lf 783712100156669968) (lf 7674737348549831868472) (lf 10773348927599370608674)) (node (lf 97926681115943860034904130) (lf 810742496027377708) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 16846028880) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 8781623034677966864398) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2885787659) (lf 3416479) (lf 1153035863883120662) (lf 2885787659)) (node (lf 1071961176664260750) (lf 6641530511643681980440) (lf 1153051261475323992) (lf 1071961176664260750)) (node (lf 16107962577) (lf 7084369478396991160372) (lf 16107962577) (lf 16107962577)) (node (lf 131957302051044) (lf 1062957274601717828) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 83418980840616371454885892) (lf 86866250981406) (lf 17181491270) (lf 83418980840616371454885892)) (node (lf 135801968418983) (lf 8855211860285916020764) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191327264458147414166) (lf 5235114056) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 91268860657676) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393367) (lf 5100863555) (lf 8707836071577133973542) (lf 12416393367)) (node (lf 4094009373) (lf 95668115193886) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 891797947900542990) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 118756785979406) (lf 3473693) (lf 3473693))) (node (node (lf 12282355879) (lf 86866519113744) (lf 1153049060304551992) (lf 12282355879)) (node (lf 117661100425350) (lf 8855301941074556616748) (lf 117661100425350) (lf 117661100425350)) (node (lf 7047258149) (lf 1130494776941264932) (lf 7047258149) (lf 7047258149)) (node (lf 3375437) (lf 135249863294996) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 7674737328758622568468) (lf 1204363)) (node (lf 11611234443) (lf 95662746484752) (lf 8781623064364780814404) (lf 11611234443)) (node (lf 128656485138570) (lf 117659287601196) (lf 128656485138570) (lf 128656485138570)) (node (lf 7986815079) (lf 1130511269750145062) (lf 7986815079) (lf 7986815079))) (node (node (lf 94567463469188) (lf 13086851088) (lf 108862791794726) (lf 94567463469188)) (node (lf 16308936883) (lf 7084360455804573614104) (lf 16308936883) (lf 16308936883)) (node (lf 102762974708232082422267924) (lf 1008905279020564532) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856946281) (lf 1130538759688732742) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230220957885309060) (lf 107213927071788) (lf 135255768875116) (lf 7822230220957885309060)) (node (lf 106115288719541) (lf 8264961085922410414108) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973385241) (lf 15033172044) (lf 5973385241) (lf 5973385241)) (node (lf 1693418338862694456) (lf 7969741114352389636108) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 846763051944411276) (lf 117653516173379) (lf 1044943972181000240) (lf 846763051944411276)) (node (lf 12819292319) (lf 10603790366) (lf 12819292319) (lf 12819292319)) (node (lf 123160269340830) (lf 1044920335634071572) (lf 123160269340830) (lf 123160269340830)) (node (lf 3326247) (lf 882783596853985294) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1613957) (lf 3195235) (lf 108861718052886) (lf 1613957)) (node (lf 90673421238059478307651596) (lf 954863182198259728) (lf 8560262136579375169606) (lf 90673421238059478307651596)) (node (lf 61028331806735) (lf 864786791067549742) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577781959) (lf 108862053597232) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206178758790) (lf 83567716098072) (lf 16375513136) (lf 783713206178758790)) (node (lf 103916265447589) (lf 1008889885857775640) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002017000365523092) (lf 100060793208886) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074449) (lf 1130538760896692312) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118208171548823) (lf 95668451000366) (lf 7969876235535350530084) (lf 118208171548823)) (node (lf 516123) (lf 963856087936253980) (lf 516123) (lf 516123)) (node (lf 778333) (lf 16845471756) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 8707745985290935238668) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140077751713934) (lf 711652306021711888) (lf 1062977062656868400) (lf 8191210140077751713934)) (node (lf 140750441906360) (lf 131951999451166) (lf 140750441906360) (lf 140750441906360)) (node (lf 9445746397716005191888) (lf 11141341222) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3424567) (lf 1153029266276384782) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1630343) (lf 3457393) (lf 1098960780235505686) (lf 1630343)) (node (lf 61026184060971) (lf 131948912148496) (lf 9076770976141740277840) (lf 61026184060971)) (node (lf 53331750395977) (lf 1008901980485697582) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224444023324234301610) (lf 1130531062167699512) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 954852741669879836) (lf 129755526299716) (lf 10134659219)) (node (lf 65424767508503) (lf 711654508266242076) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881991) (lf 963875879145537600) (lf 122610110881991) (lf 122610110881991)) (node (lf 958549) (lf 140754334695542) (lf 958549) (lf 958549))) (node (node (lf 7896026205551422750854) (lf 954863182198366262) (lf 1153022670817132582) (lf 7896026205551422750854)) (node (lf 1400987) (lf 7822194193255813709854) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 1098963530625744908) (lf 1826971) (lf 1826971)) (node (lf 3178773) (lf 666610813397794830) (lf 3178773) (lf 3178773))) (node (node (lf 11611185285) (lf 85766739034128) (lf 7969930289725995352120) (lf 11611185285)) (node (lf 125358554259650) (lf 8264952087519248678956) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990887) (lf 15570526312) (lf 1990887) (lf 1990887)) (node (lf 3260741) (lf 1153052356020912142) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13624254603) (lf 3539325) (lf 9076897045045469675542) (lf 13624254603)) (node (lf 62125695688749) (lf 8264843990133075312664) (lf 1153056759033544792) (lf 62125695688749)) (node (lf 16107962577) (lf 8264961099116549947444) (lf 16107962577) (lf 16107962577)) (node (lf 130307833233580) (lf 1098986071620747332) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 99516339626131) (lf 954852741804097566) (lf 130855843250256) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 783712101901647900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 131948912164936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928259798) (lf 108861046964236) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119309428007061) (lf 116561319460936) (lf 1153049059096592422) (lf 119309428007061)) (node (lf 12953559213) (lf 810734799580200990) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 1130531059349127182) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 134149948997646) (lf 3408159) (lf 3408159))) (node (node (lf 100617059360903) (lf 783720896249823248) (lf 7674737355146901635140) (lf 100617059360903)) (node (lf 44535120453701) (lf 1080958476085690412) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564549) (lf 1130511269615927332) (lf 7852564549) (lf 7852564549)) (node (lf 3490125) (lf 828743699055116308) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597587) (lf 3440987) (lf 7969930269934786052116) (lf 1597587)) (node (lf 15771984011) (lf 11677319184) (lf 8707908145663846449220) (lf 15771984011)) (node (lf 44535388872717) (lf 810743595270570030) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927751) (lf 1130522264866586662) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204107) (lf 123151745048592) (lf 130853024677926) (lf 17043571204107)) (node (lf 8929043885775664726162) (lf 98966247473176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771155) (lf 12080234548) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856913457) (lf 1044949473161969744) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47830836387863) (lf 1080971124496269356) (lf 17181818990) (lf 47830836387863)) (node (lf 106115288719513) (lf 7896071240443822080028) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973286937) (lf 14362001486) (lf 5973286937) (lf 5973286937)) (node (lf 208914994790492) (lf 936825693676109836) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 8117414155484147122316) (lf 1597518) (lf 1044949469739221040) (lf 8117414155484147122316)) (node (lf 11806208975238779568176) (lf 1080950779504328734) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 12986944728738600517712) (lf 85222217875478) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506477) (lf 1062927584633159694) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221666949) (lf 3260777) (lf 129752439291926) (lf 13221666949)) (node (lf 130303739125925) (lf 105558351282192) (lf 9076770970644182138950) (lf 130303739125925)) (node (lf 100949364644900102929432590) (lf 8265006131814288850990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7047258185) (lf 127553751547952) (lf 7047258185) (lf 7047258185))) (node (node (lf 95668115988614) (lf 1008913529116033048) (lf 108863999754296) (lf 95668115988614)) (node (lf 134702859460757) (lf 7896161310237346398232) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106488855) (lf 963870381587415094) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419347153) (lf 1130534363923857512) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 100615985488019) (lf 11677491246) (lf 1153030367264423972) (lf 100615985488019)) (node (lf 1564861) (lf 116558702215196) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 85221546786828) (lf 778323) (lf 778323)) (node (lf 3449251) (lf 8560181039900245147660) (lf 3449251) (lf 3449251))) (node (node (lf 417827) (lf 819738698689216528) (lf 1071986461069115440) (lf 417827)) (node (lf 680003) (lf 783720898263105580) (lf 680003) (lf 680003)) (node (lf 1153045214564909264) (lf 2056240) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506491) (lf 9002902898769591320590) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 9076626829067826954262) (lf 11208417415)) (node (lf 61026049810447) (lf 638992) (lf 9003056057440805912656) (lf 61026049810447)) (node (lf 53331750395921) (lf 8265096203806836424750) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584194637) (lf 1130538758749208632) (lf 7584194637) (lf 7584194637))) (node (node (lf 7748434236364146507923) (lf 1080949679992627228) (lf 17181474884) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 86871887822876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 1008911876090347584) (lf 119311441649815) (lf 119311441649815)) (node (lf 134706483601589) (lf 7305550241306580729868) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 48932092846103) (lf 13087719478) (lf 7969885243834116915238) (lf 48932092846103)) (node (lf 1548349) (lf 94568603549726) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 10403037198) (lf 2056395) (lf 2056395)) (node (lf 3375385) (lf 7969669057857863204878) (lf 3375385) (lf 3375385))) (node (node (lf 99517413499013) (lf 1008892084880637968) (lf 9076734934150581715000) (lf 99517413499013)) (node (lf 1630279) (lf 8264961094718503436332) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 15973179502) (lf 1925315) (lf 1925315)) (node (lf 3211591) (lf 101165002326036) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7453250302387237781643) (lf 107212852920336) (lf 107763145932836) (lf 7453250302387237781643)) (node (lf 35737416605713) (lf 86871619387416) (lf 1153056760107286632) (lf 35737416605713)) (node (lf 16309199059) (lf 864790089736650804) (lf 16309199059) (lf 16309199059)) (node (lf 61029808201775) (lf 140754334285892) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 117108525703317) (lf 10940039198) (lf 127557845188696) (lf 117108525703317)) (node (lf 9076653868811560468630) (lf 8264925057125391384604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 14362001480) (lf 5973401685) (lf 5973401685)) (node (lf 135805122822326) (lf 129751768203276) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 237595) (lf 5235114019) (lf 972878680487821360) (lf 237595)) (node (lf 12684992669) (lf 98966650126366) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 1130534357884059662) (lf 14832803997) (lf 14832803997)) (node (lf 3522847) (lf 738668407435853838) (lf 3522847) (lf 3522847))) (node (node (lf 1368229) (lf 94562832187408) (lf 9002902928456405270596) (lf 1368229)) (node (lf 57729796874311) (lf 963864884029259820) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 1044925283906158628) (lf 16443580645) (lf 16443580645)) (node (lf 3457359) (lf 972858889278455828) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 1204357) (lf 3424597) (lf 7231952420594004721684) (lf 1204357)) (node (lf 1908901) (lf 1080958476085461008) (lf 8707800059272789360708) (lf 1908901)) (node (lf 57730333810761) (lf 1008900880974069804) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676901) (lf 1130534359360454692) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217707533) (lf 95668450738192) (lf 129753378816036) (lf 42334217707533)) (node (lf 11216124826914795126800) (lf 8855211858086892765208) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 64327403610181) (lf 98961147363380) (lf 64327403610181) (lf 64327403610181)) (node (lf 131957436268774) (lf 1044943975603830854) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117110136348821) (lf 810742501865848876) (lf 17181638744) (lf 117110136348821)) (node (lf 35737953558553) (lf 810733699934355484) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106505241) (lf 963886874261880908) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986815065) (lf 6789140486433576091660) (lf 7986815065) (lf 7986815065))) (node (node (lf 1269907) (lf 123156241842252) (lf 891820483057057840) (lf 1269907)) (node (lf 4228309039) (lf 864777995108745246) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 137998641790996) (lf 6510338079) (lf 6510338079)) (node (lf 3309861) (lf 9002749776382260445198) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 1153049057888632852) (lf 4630618117)) (node (lf 59926403964941) (lf 954862082686615568) (lf 9076897070334237114436) (lf 59926403964941)) (node (lf 100344237589254090412032012) (lf 7084369475098456277038) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040927463) (lf 1071947981182058534) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863553039) (lf 1335312) (lf 13153894448) (lf 43433863553039)) (node (lf 64325255864341) (lf 7822284261949826400280) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307415701) (lf 123157382692916) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129454063665) (lf 1130537660848177232) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832447049751) (lf 810743601377476654) (lf 1153012775078117412) (lf 47832447049751)) (node (lf 12953526425) (lf 963856087936204828) (lf 12953526425) (lf 12953526425)) (node (lf 123709622493337) (lf 131955623329876) (lf 123709622493337) (lf 123709622493337)) (node (lf 141303419248833) (lf 7231952416195958210572) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10551960982613777399822) (lf 14362001475) (lf 140751447654448) (lf 10551960982613777399822)) (node (lf 141300197744825) (lf 1080950779504345118) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025179345) (lf 1130522263792844822) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178801) (lf 9002839848374808018958) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764852231) (lf 3162479) (lf 7305649325995941199894) (lf 4764852231)) (node (lf 1062944631225090188) (lf 5100863504) (lf 1153051260267364422) (lf 1062944631225090188)) (node (lf 44535523155985) (lf 1008901980485648430) (lf 44535523155985) (lf 44535523155985)) (node (lf 131957033582820) (lf 138005084799024) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 44533509398541) (lf 878296495806578716) (lf 134152767569976) (lf 44533509398541)) (node (lf 9002839869819446395028) (lf 123155503644696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 117659958689846) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896691) (lf 1130537662727225452) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782210711) (lf 98966985883700) (lf 936839987327270950) (lf 118209782210711)) (node (lf 1564851) (lf 131951865233436) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 936833944040112140) (lf 1810643) (lf 1810643)) (node (lf 3391755) (lf 8560262104693537964044) (lf 3391755) (lf 3391755))) (node (node (lf 1351717) (lf 10200743952) (lf 7674728341350577111096) (lf 1351717)) (node (lf 1613893) (lf 8855220876281263800364) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 13288824902) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473729) (lf 1153035863346249742) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10201645188) (lf 3219847) (lf 7969885235038023893014) (lf 10201645188)) (node (lf 855780147877691534) (lf 16107044880) (lf 9003056061838852423768) (lf 855780147877691534)) (node (lf 62128917192721) (lf 8855446057362144362542) (lf 62128917192721) (lf 62128917192721)) (node (lf 110016382146554406048989228) (lf 972885282054144068) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 46732801187861) (lf 878296495940796446) (lf 130855172161606) (lf 46732801187861)) (node (lf 135802102669479) (lf 774704902915325980) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 117660629778496) (lf 135804653068487) (lf 135804653068487)) (node (lf 1103514964915290292) (lf 82472767504396) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1261056277933662228) (lf 12885450816) (lf 8781587019075087368230) (lf 1261056277933662228)) (node (lf 4094074925) (lf 7895990176750040891422) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 85221681004558) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 107761669537806) (lf 3375389) (lf 3375389))) (node (node (lf 10847144912193109418018) (lf 819741997224149008) (lf 1153040264211398712) (lf 10847144912193109418018)) (node (lf 98531217821732469624815622) (lf 7822284272944942678060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 2097307) (lf 1876069) (lf 1876069)) (node (lf 3408201) (lf 127553281785876) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 7305793440084505690132) (lf 1204359)) (node (lf 3154485291) (lf 864786790262095888) (lf 1153035866970128452) (lf 3154485291)) (node (lf 12101532535098593321028) (lf 116559775957036) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 9003074085041038983332) (lf 137999849750566) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049477) (lf 4832387088) (lf 11140464678) (lf 95118293049477)) (node (lf 7717953587) (lf 8264925054926368129048) (lf 7717953587) (lf 7717953587)) (node (lf 102762974726248130400632900) (lf 98961281613876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131957436235950) (lf 1071965573368102982) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7822230220957885309074) (lf 94568939356204) (lf 135255500439656) (lf 7822230220957885309074)) (node (lf 4362543157) (lf 98966515908636) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332377) (lf 1080981565829988428) (lf 53332287332377) (lf 53332287332377)) (node (lf 7852597305) (lf 9002749775282748817420) (lf 7852597305) (lf 7852597305))) (node (node (lf 10478164998020038606860) (lf 1335372) (lf 140750642249776) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 86866519457822) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 891797948303196180) (lf 15101321431) (lf 15101321431)) (node (lf 3227943) (lf 7969741115451901263886) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155205) (lf 3490145) (lf 10066722838) (lf 1155205)) (node (lf 59926403915789) (lf 100060390408208) (lf 8781587036667273412678) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 8264961095818015064110) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577847527) (lf 138001057775664) (lf 16577847527) (lf 16577847527))) (node (node (lf 81605370723245044590043142) (lf 810737553325326360) (lf 15570108464) (lf 81605370723245044590043142)) (node (lf 101716973740197) (lf 963853888912949272) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 7822284278442500816950) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363565) (lf 1130531064315183192) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118207768879251) (lf 107214061240366) (lf 7305739405685070168100) (lf 118207768879251)) (node (lf 499739) (lf 963856087936237596) (lf 499739) (lf 499739)) (node (lf 119311374647448) (lf 698136016963354636) (lf 119311374647448) (lf 119311374647448)) (node (lf 141303352131776) (lf 7674728317161321299980) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 999886538786652302) (lf 15033983072) (lf 1098997064119550000) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 8265105202209998159902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474265) (lf 1130538756467507222) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424565) (lf 7969876223440722624526) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1171591) (lf 3342703) (lf 828744798566744086) (lf 1171591)) (node (lf 1433647) (lf 589840) (lf 8707836094666878156880) (lf 1433647)) (node (lf 62128917192783) (lf 1008901980485681198) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726091) (lf 1130512370469748792) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023082331250702) (lf 878300893853155356) (lf 114362363281476) (lf 1225023082331250702)) (node (lf 31339772796951) (lf 7084261378811794538524) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215052822) (lf 954868679756546112) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9224480056519836713138) (lf 140754334629998) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026205551489900690) (lf 12080930868) (lf 7674674288259443916838) (lf 7896026205551489900690)) (node (lf 1466539) (lf 7084324430306089467934) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 1130533258238197772) (lf 1827027) (lf 1827027)) (node (lf 3408145) (lf 1153049057351761932) (lf 3408145) (lf 3408145))) (node (node (lf 10773348923200854310916) (lf 810733698323546128) (lf 7969885253729721565240) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 810742496161595436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 14496235547) (lf 1876163) (lf 1876163)) (node (lf 3178821) (lf 9076770939857856561166) (lf 3178821) (lf 3178821)))) (node (node (node (lf 80396297311661228071944203) (lf 3441021) (lf 8560262110191096102934) (lf 80396297311661228071944203)) (node (lf 1071961176664227982) (lf 6715317487938654404632) (lf 1153052360986968152) (lf 1071961176664227982)) (node (lf 1835217) (lf 819754093060210740) (lf 1835217) (lf 1835217)) (node (lf 1080994218402152620) (lf 1130533261996294212) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 86321931657363) (lf 89620801486878) (lf 118761215164496) (lf 86321931657363)) (node (lf 135802505322663) (lf 94568469331996) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 131948912148552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798700558169410289718) (lf 9395634188) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14563877015) (lf 13086851144) (lf 8781623047872106397734) (lf 14563877015)) (node (lf 499757) (lf 7084360459103108497438) (lf 499757) (lf 499757)) (node (lf 761941) (lf 1130512367651176462) (lf 761941) (lf 761941)) (node (lf 3490077) (lf 127552879132686) (lf 3490077) (lf 3490077))) (node (node (lf 11745419399) (lf 954849988058529808) (lf 9076897063737167347768) (lf 11745419399)) (node (lf 126457193447558) (lf 105564659515436) (lf 126457193447558) (lf 126457193447558)) (node (lf 7852630117) (lf 90170355744804) (lf 7852630117) (lf 7852630117)) (node (lf 3391821) (lf 17181081620) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335435) (lf 3211609) (lf 7969885233938512265236) (lf 1335435)) (node (lf 15772000427) (lf 954858784151683088) (lf 9002983993249698086980) (lf 15772000427)) (node (lf 59928551710789) (lf 8855446056262632734764) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047274567) (lf 891803996086911014) (lf 7047274567) (lf 7047274567))) (node (node (lf 94568470126730) (lf 5235040272) (lf 114360350015526) (lf 94568470126730)) (node (lf 12282388627) (lf 810731501045317656) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 12080218164) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856946257) (lf 140754334302278) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 954857689941966892) (lf 17181802604) (lf 1237015)) (node (lf 12416639157) (lf 100066027552796) (lf 12416639157) (lf 12416639157)) (node (lf 6510288969) (lf 16107044940) (lf 6510288969) (lf 6510288969)) (node (lf 1693417238545760312) (lf 8707610877302113878028) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 990878240020267148) (lf 123151745400899) (lf 1098987168514752560) (lf 990878240020267148)) (node (lf 12819226783) (lf 86866653708318) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 1098963531162615828) (lf 1843297) (lf 1843297)) (node (lf 3326251) (lf 891790796242944014) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 114359276273686) (lf 10000375941)) (node (lf 90673421238057828838834188) (lf 1008906378532012048) (lf 8707836089169320017990) (lf 90673421238057828838834188)) (node (lf 61028197523471) (lf 864786791201767470) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577781927) (lf 138001997414448) (lf 16577781927) (lf 16577781927))) (node (node (lf 86871016292486) (lf 954852741401444376) (lf 16509747248) (lf 86871016292486)) (node (lf 103916265447573) (lf 10201169944) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834291348) (lf 12214403126) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303419363537) (lf 1062977065811017832) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 100615582834823) (lf 107214061289518) (lf 8560172045895129923620) (lf 100615582834823)) (node (lf 417835) (lf 10469621788) (lf 417835) (lf 417835)) (node (lf 761939) (lf 738675560435449868) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 1153029266142167052) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 774702701744422928) (lf 1071984262045827120) (lf 303139)) (node (lf 565315) (lf 6641611587432091074604) (lf 565315) (lf 565315)) (node (lf 1013431976714764496) (lf 16845684774) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522871) (lf 7674737325460087685134) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 1107967979624464406) (lf 10134610055)) (node (lf 26941189316623) (lf 622608) (lf 1153040265822011472) (lf 26941189316623)) (node (lf 62127843418185) (lf 1080959575597367342) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 1130533261190987832) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 954848888547205148) (lf 130855037943876) (lf 14161191059)) (node (lf 30239992635415) (lf 7822131141761518780444) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653084887) (lf 12885524544) (lf 135804653084887) (lf 135804653084887)) (node (lf 958517) (lf 78074720927756) (lf 958517) (lf 958517))) (node (node (lf 1253401) (lf 1080963977066709046) (lf 7674728331454972461094) (lf 1253401)) (node (lf 2056363) (lf 7895981169550786134046) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 140747891376140) (lf 1728715) (lf 1728715)) (node (lf 3277077) (lf 1153002877996924942) (lf 3277077) (lf 3277077))) (node (node (lf 15369347237) (lf 85767007469584) (lf 8560226100085774745656) (lf 15369347237)) (node (lf 116561454579844) (lf 8855247897879028072492) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892547) (lf 16846225512) (lf 1892547) (lf 1892547)) (node (lf 3293509) (lf 90169885884436) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11476787339) (lf 3383707) (lf 91270471270436) (lf 11476787339)) (node (lf 35737416622097) (lf 85772107743256) (lf 8781713156148537688168) (lf 35737416622097)) (node (lf 16107962577) (lf 100067638165556) (lf 16107962577) (lf 16107962577)) (node (lf 131957302001836) (lf 1130537660042870852) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 117108525670547) (lf 954849988058832926) (lf 134154378182736) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 783712102170083356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 639048) (lf 1777753) (lf 1777753)) (node (lf 135805928259766) (lf 114358605185036) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14564139161) (lf 131952334995528) (lf 1153052357631524902) (lf 14564139161)) (node (lf 12953559197) (lf 7822230222052832739358) (lf 12953559197) (lf 12953559197)) (node (lf 761885) (lf 1062934733740933134) (lf 761885) (lf 761885)) (node (lf 3440927) (lf 135249460641806) (lf 3440927) (lf 3440927))) (node (node (lf 127005875364007) (lf 810742494416699408) (lf 7969885260326791331908) (lf 127005875364007)) (node (lf 48933166964805) (lf 11543314476) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564517) (lf 891802896575283236) (lf 7852564517) (lf 7852564517)) (node (lf 3539277) (lf 882786895388868628) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 8560226080294565445652) (lf 7158066364012550996100)) (node (lf 1417261) (lf 819754091852234768) (lf 9003056050843736145988) (lf 1417261)) (node (lf 59928820162573) (lf 7822230230848925761582) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927719) (lf 1044926383417786406) (lf 7449927719) (lf 7449927719))) (node (node (lf 25839664226315) (lf 123151745310736) (lf 134151559610406) (lf 25839664226315)) (node (lf 1482805) (lf 7084369463003828371480) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 8265096207105371308084) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856716849) (lf 1130531063778312272) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47832447000599) (lf 11543085091) (lf 135256305746036) (lf 47832447000599)) (node (lf 12416639129) (lf 8855301932278463594524) (lf 12416639129) (lf 12416639129)) (node (lf 103971162662587912732344344) (lf 15033172046) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 208914994790460) (lf 972854491231944716) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1302559) (lf 1008922871206674499) (lf 1062963868517138480) (lf 1302559)) (node (lf 1441187619047702584) (lf 10603823134) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 137998776008726) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522861) (lf 1071934784022118414) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 135249997512726) (lf 13221798021)) (node (lf 130303739125901) (lf 954868679756480528) (lf 1153040265150922822) (lf 130303739125901)) (node (lf 1712209) (lf 8855301942174068244526) (lf 1712209) (lf 1712209)) (node (lf 7584161865) (lf 138004279394352) (lf 7584161865) (lf 7584161865))) (node (node (lf 783713206178758790) (lf 10939990040) (lf 114361557975096) (lf 783713206178758790)) (node (lf 134702322458773) (lf 8265096191712208519192) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 1008906378532208694) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419314385) (lf 1099005862830047336) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 118208171532435) (lf 13087653934) (lf 8707836070477622345764) (lf 118208171532435)) (node (lf 1548467) (lf 8265105201110486532124) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 828747552983023628) (lf 778315) (lf 778315)) (node (lf 3482023) (lf 1153030365653811212) (lf 3482023) (lf 3482023))) (node (node (lf 1351843) (lf 864774695634010128) (lf 140753461166128) (lf 1351843)) (node (lf 1614019) (lf 783720898397323308) (lf 1614019) (lf 1614019)) (node (lf 1153045214430691536) (lf 16845832248) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3350935) (lf 1153030365788028942) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 7305793441184017317910) (lf 13355901063)) (node (lf 61026049777679) (lf 1008922871206674448) (lf 8781713142954398154832) (lf 61026049777679)) (node (lf 62127843418129) (lf 8855392014166615818286) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194605) (lf 891820488761327684) (lf 7584194605) (lf 7584194605))) (node (node (lf 1220629) (lf 10940022812) (lf 114362497499206) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 6420241642551826022428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 12885540928) (lf 135804250415255) (lf 135804250415255)) (node (lf 134705544077493) (lf 8707502790911056789516) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48932092846101) (lf 105558217089088) (lf 1153030367398641702) (lf 48932092846101)) (node (lf 4362575925) (lf 7084333437505344225310) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 16845488142) (lf 1663131) (lf 1663131)) (node (lf 3408153) (lf 90169483231246) (lf 3408153) (lf 3408153))) (node (node (lf 125906229502117) (lf 10469212176) (lf 1153035866164822072) (lf 125906229502117)) (node (lf 47834058006599) (lf 8855256905078282829868) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 16846274670) (lf 1925283) (lf 1925283)) (node (lf 3227975) (lf 107762072190996) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155085) (lf 94560953065488) (lf 108862657576996) (lf 1155085)) (node (lf 62126769446957) (lf 6420241640352802766872) (lf 1153056760912593012) (lf 62126769446957)) (node (lf 16309215443) (lf 7822284277342989189172) (lf 16309215443) (lf 16309215443)) (node (lf 13503521126143666995246) (lf 936857584546742342) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516071190661) (lf 10603749406) (lf 129756868477016) (lf 99516071190661)) (node (lf 1515577) (lf 95667980976156) (lf 1515577) (lf 1515577)) (node (lf 48934106603545) (lf 15033172040) (lf 48934106603545) (lf 48934106603545)) (node (lf 1112522164304265398) (lf 134149814779916) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 253979) (lf 5235114051) (lf 1044936275599491120) (lf 253979)) (node (lf 1564735) (lf 8855256897381701435422) (lf 1564735) (lf 1564735)) (node (lf 123160135106716) (lf 9932333076) (lf 123160135106716) (lf 123160135106716)) (node (lf 3178789) (lf 7231862345302922264590) (lf 3178789) (lf 3178789))) (node (node (lf 1515687) (lf 94563100622864) (lf 9076689904751377694788) (lf 1515687)) (node (lf 57730333745223) (lf 1008900880974053420) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 1130531060825522212) (lf 15638241477) (lf 15638241477)) (node (lf 3539279) (lf 1044916484390125588) (lf 3539279) (lf 3539279)))))))
set_option maxRecDepth 524288 in
private def p32899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16f29edc87525921e7e3e6879ea7b3083c13153d78c1a07823a2c45305021d129eac64d0d114f4e36386e2a7a31b1c30486e283670d0c19e859103654f3e1c982f2a79b17242e58688a7971fbc43687faa3b7476c92e924d0e22475a0e7c1b7004a08bc0e751dba3b6494c38791d4a3b71c4c38691daa793041c16253c780e202e29dfc07101691bf603880948df31be42ea86fca33b467c8d08695233903de07b93bea78b07040fcc63703f14cc61c79330a7870d2412245bf86820d241d845bd8b7e15142de47b590be1ed29e0c6ed15494efe2be83a4a77b0914126821501254eee37b86f505e213b29dcc2e909d9066e0c1819aa76f01c404953b58312060c04953b388fa1b3a8bfc071016d45f68be917ea763070c10a801ea75f4a54193810aa75b0b4c0f553ab871e0eaa9d4c0110bc94e9e31283e587720f929d2d3a50e1e1c348f253a5a3de1c4c93853a38c621a1a9d0c3b9009a0f9a9cfc29106b54786382870323c14e760e086330bc94e6e06d84d309054e661028242a72f1b5c36a8a268f5721643d553958c8207a49c9c68d10711e9e43287a69dff031c77f5391801e005405b538f8426099a9c6c43314914e2e72d82a31b314e26247938790de201e42f8806a70b0efc01a83daa707179438c86cb0ac132c6189830b196121ae1c1839c8e7721ac39d88290b3d4e061b1839e90bb21bc38a873d8e7a21729bfc5690e390f3e1db83ce8fb721943ed537d836e073a9bdc05100cd4de610581ef00cd4dde1b5871ea6eb189c32353718e324dc29b9c3b70bd6100c1e753718d9215829b7c2a30bda00a40e8536d842601dc05a536ba6d6031c0608f6aa6d73b5c0628ef6813310442b38426812f025c0028098a56b0e5495a535fa6be167a9b4c17f0712046c0d2536782fe0e2c05581a69f4b0e0c7d2536586de1994391536386ca15a42c193618b424d7e1d0842f905e20c43e441b1830a06c2214c4290a7210ba9aec5650a16166a952c5730cba4a921dac4cb022b4c7c3bb410f821e001c08a43b3876a0cf41d9535b807a0f5a9acc651082946e603a809487e7017c1f9476190be1d821f9c3c109d218d41f9517fa35245fc38591b8a2fb4d648be870923614d66389870723090f562ff83d4a6af17b40e7517185320d6a8a9c3c10c560fc28a8d1510e0e454a7e8c7130e1245c27e7c29105e93ea601e81109f4b0d941d04fa39f463f447e787131f513e8e7d28fc90e123e8a7d2c70b0e0e3e921f6c3c107d94d561df81bf007e007a9a9c60507a94d461098242908f21944234d7b9afa35ec2b0534f8f0220ea9a6c60d007e0f623ebc8250fad1e06433878087db13741f647898c564d2239cc7390f1101f60c4807ca64301e405b4773a6421dca9a5c3c107d94d261e083eea68f18c49a2c63904d14cf61e0933ca687075400f47438efa16843a18832a66b4cd43b9534188724cfe39f8778a67b18e41f7533b838207e299cc0d902954a3e2bd928ea66f0df40cc47f98ff24cd643b8826a667041407b801ea663084c13641998afa0662997c3c107e54cb61e0863907e54cae0e0863903f14ca61bb83b08e9321643a4531d83064c72993c8770ff11f5607587d50eaf21343ab484390b2210a992c6c70dc11f4643387d0901b21dc40647fd8ed220a239fc73f0ff91e664368798a6474a84414532190ee21a240ac83110294c7e39e8810a63b0ddc0cd531b8fae20943c3531986ea4baa40bc7d110ce205a98bc7af10be1daa98ac7d110ce20ea989c185031202da988c6d706d61c82987c64d0cdd4c361098268a61718a432353098bfa1b8c2ea8646a60f172437b5305a60a1c3438790c0a60b430c38890fca607431c881871322194c062ea85db0d0d4bfe2e485cb0d0d4bf614482aaa5f71d0443952f980fe195c97552f78c5e1bda42ac73f10a94b1e1b692c6a5eb4a8497052f386ea0eaa970c36925c14bc619383aaa5df0c8c94952ed838607141ad52eb84260922974c7050e064302973c34104d14b96381870121f94b8e02b80b6a5c315dc36b8720a5bf21441cf52dd8e7e1d4c06652db8f861da64368768a5b321441ce52d783a60de412152d5816606ca969c7c30f5b21b43d652d187860f142b052cf85160ab2966c28307414b2e06f86d109614b2632f8234a58f15dc32f8722a58b0a44961c21306f20d6a94bc17d0aee0632429c30f0dae0e7438f8851a5421f0a3a2c36f0cbe1aa442888530e8a1cec3fc886b0e4614d494b52c186f64afe07d83a493d7292405589eaa57b1d1440684caa577066c0cb837b02214ae614582dea56f15dc39052b5830a04cc0d852b38bfa191a958c60907b51a3e3bf868d90ca1e2a05ec68d0ba61a3a05dc0bb001a02f23e5c7430f951e8e42b87a2a55f0e3c39552ad84c621443d0c8770f414aae06a801ea55306140d952a788f612c2952c6a90e464a8e42992a190da21aa94fc17f05060e141d081a7253b1f0494dc8770ee51dee418877aa53301fc12452978a7210ea94ac32125270dcc1d5529186f20912947c37d03351dbe1c1836302fa09c41d080830f92063c3a0c7410edd4a360be8083031e4a2e06692898ed221b43a75287889e4a162c285a08333060c07e8198874b060c0cc43a3874a0cac1d1528382fa15ac1b1818c8b4b05fc2c383850349168e2d285350b454a0618383810745) (ReplayFast.packedGroup 6 0x1d2606280c31e09022e010913b1e1244cc7f880c300d610749b989c10fa61d2404580e114460c5c14882c1225e0dcc1898a3aa8cb01449a55461a62a50b289bd34b226e44ec2019132a72b01449ca946100cd518e03a9358a8c305b483d53dfa7be4202557c5010a362abaa19c04504ae18640f4542d8bd61902a04c631265d4fbe7c183fd1f014fae7c184031efd02be022825703d24fbc057539580a24fac9ca5407a6ce5016a038746a7ef1e2c0f25395a1024e54028934b1ebe4c1483f843304064eea9cac051272a4fae0b78066a6e710749b953dfa6964d5a89bc3fd07ea44da9ddcf5f20fe41dc83c80470c4a095c8f0d1e126cd4eb630283d8a72b420c3899084a6af42141fe907ea60b420c1fd907ea6074fac312825723c14c0697f9374a5ab4c04a2452c98e4e0eca95dc395251b164495441978af6065a7c2c43308623e128f0c7e30f2a07a289ad1e122720fd489a51e188020fec899446b88d6165c29851518eae00027e8c637277521de0c192ba90db0db494648658c324e5242fc5e92759216e317940490b30dbc9ef48579fa24542426c36f259120de9829302906305d4a04482f8d3250ca412c04d2859208e38091e0904306dc9ab4099888602620c6c17d031906860bf81a0834f05fc0d341cd836e07320e8c1b703a1063e0be818e832305f40c843cd876e0f321e9c3b707a506a60bf81a8834b05fc0d241a382fe068a0f2c1b903c90f9e1dc83e683d306e40f441e78372079a40fc39725a90fa61dc83e88f9b10149fb47b78f9a1eda3bec7cd0ef91dc63e687708ecb1f343b247bb90621eea3fac831105d1efe41887f48ec720c43b142118f7e084239bc8250e6d1f8641287e08fe7215c3f947e990ae1fa23a9c8570ea51ebe42f87ae8f2f21b43cb473590da1cd2037c86d00dd1fbe43687ee8f7b21dc3de47b390ee1eca40ec84d10b5200642c88008e67219439945c7906e171a2a1c8230a85206e40e85429033207c2a147bd9032150a3ddc8210a851e5e40d854286771ef419d47358f760cea108c7970421000639a80008e671ccc00047378e6e00029ffc60327fd4fae312804d08660f923d3c1830f4d4f5e29093ea8e8f01343a342fb87820bea165c3c105954ece0df93d6a74f1c649d941cf8be6073a9cdc3c527354d9e02693a6a6b30f0c9ac535b8b1a4d9a9a9c3bf26b54bce1c792f287db017c1f6532b877e4d4a1eac3bf07a94a3e0c1928e81bb061c06e46cf8e321b3a20ac3c3082906560c18194832f060c0cb419d830606720f0c1bf03c10f5e1df83d68cab1c6c32a429d838a0a72241c3c5090506be0c281ae836b06140da41ad830a06b295bc371256d0f661df83d880c30184995534d877e4d327bdc047009a3deaa2fc47b09d55176095801e849b1a4c3434247848e0d04126545b8c6a4d229fbc02b27ed516608580150121515e02a94558c624d229f2c3c127c9514e30282b6a8a3164429852c587264b12a27c29f02211e563df8794a89b151c275544b85c20d6aa24c62f0de94e560dc82590d3a4e529c9d3930c81511e03c80b8a88b001405c53e58c6a4f92402c86d10094fde1db85eb27ed510e1dc9442a83b018499640d781ae1582a02d4050de90f460dc825f03d10bc61db83d083d706e40f541f983721864a0e405d80ba070417881f8a88712f41f3540183725002408c5431022217c40e544180ea1582a1fc05b265d50f62f586130d3a1902a1dc6370de950e63278560a86f193433653ad8d461902273c4e7275950d624f85608eb701243ad48678c560fbe1e0805507dd21064338840909721644255433845a17c42119422909f1a043ca87bf109d50462ff84a728211ee643b87b906754f8e31593e2a8630de4164542f8bf619343568670a85b0b443a3542b82e650a60188066896f1b1c37b44b38966151c25b474b854e26ea310c04d0c410f6e1df83da815b0f94056874b0fbd1e9e2be81968f171e9c3c554278682099aa12c38d05e60cfc1d5475990ca1d62a0ec2d103d50ade1df941c85630adc158835a8c431884a0386238372188aa11c6490ccd50862eb85d9003d507e12780b8a80f501c3f0541d80760f629d6c4e10ac10bb617682ef06b520d643388350b8d188e31193ac8d171ab4313868aa8230efca08541b8d5a1a2aa0cc4f30cd9505e3168646a82b1da43ba54138d8e1bd2a08c03d07b5503e35986468e8f06e431281ea80df1d1c037540d8d26191aa05c24f017d18861dc862109760f9aa04c4a905720442a03c8250f2550162ed8688a80718bc37f85db0d21136626c84d30ac1500612c81e8a7ff19bc279c5db0dc113c6278854f09e54ff6030933ca7f7148c9fcc47b09dd4fde24483d0a7eb18242529384a5630efc95843f185b21e4217dc63500aa0fc217cc2f9068e0bea9f9c02f0df94dbe0db936ea7e31b8414a86768f2306e43c853ef8f1e1d2e42c874aa7db000c0a647918c3201240f543eb87820faa3adc1b901a6056416881eb02521e44426875a8597016c1f742c785960cfc16353eb8af2163c2db53e9826a164c27753e781fa15f425853e589b60faa9f1c5ff0c8d054e1b2836f1795053e0a9800f029d4f86890908d05523fba374c3850b0e4d7a372c0d5021519de37485cd0dc919ce33b85cb0ce54f7e2b9808726ca199411a88710f37215c3cd53dd8e56)) (q (ReplayFast.packedGroup 6 0x33daaa4c7290765551e07d8194a9f3037ca7c5545871e4bbaaa0c5730e451b2e36584828f4b01fcaa0477b84c61dec3d254bd8af252f2aa1c42b0a7e166a19bc3370555550606f8194aa7f07b4134553d8aca14342cd553b8a2a1c52a9cc50d092554de1078275046954d633285730e4954ce2b9936484430cdc11082aaaa631044215552f8b1e16eaa96c807092554ae0fa93ceaa5319ac33485e4a0930e34824552790ea5342a89c6d72a25549618d83aaaa47074c160552185220b12a8fc60507b5547696c8720aa371b6ca8354bb8ade1c54a5d8720aa3321443915517a96a1092a8ac57b251e0e9401b808d01de007aa89c28b2a0f0daca8355118f6a1ddaa87c5250b79543630483d8aa1715ec1d2480b8ee2202aa84c58d015606a2a83c2ad0f5e21bc390550586e215dca81c6570e45540607d82c4a9ff074c16154fd86ea5322a7dc47b09d953e636882c4a9ef163c29285b8a9eb104421d54f382020b12a78c059003d53be23885bca9db117c9524c8b8daa1b5c64554eb81763e82a74c8730fea166aa73c56f2621539699f843aa9c7164495a54e18a02168aa6fc07f0cae0922a6ec10f1fd5536e070818ca9b317ec33685d30c8d535e9509310a9ab15bc36a8720a9a714fc21554d18daa4adaa67c1070749533619083b2a997201c24754c9871e0ec2a63c505247953161c7826c893b12742b054c38af65142a5ec58f297952e6a5c8426a98315e42dc54bf864e0eca0c8d4b9032152f629085b8a9771cf443754b98fe61db2a5bc63507dd52d63df8872a96721bc39e8716a9630dac98880e110e61d040c654af882a1582a56c8710fe610aaa55c7690ebd52a62ed866ca5270e3418a9292a94f07b413354a58af64c72a51c57b03350ebe1c6831d075d52863a98778a93f17e4a33549d938626e405589b4832700dc089818303261582955c0572555200e31281e8892f1ef44018496a93718642f686a70c81526602d945499e7123467954978d2602f240cc73f103152561bb83aaa10717e484154938b264aa2a48c80f098d523e01d83d6a91b17b4a3344d58c1a1352a45c38d25dd52262ed85cb0dcd521e2f686130d3a5044a3344d5807e0f6a268c4d509a215823c2c78503a152162539352a90717e49be821f0df952062ff82b6a27700f489d547f88561fcc40c547d8bee519aa00c61f280151de1529476a8f7017c3c454798bf20f3aa3bc5f703a151d614882f6a8e718ac16547858f0a03aaa38d44500cd51be35383fd0c8151b60b7937aa8d701143478f08a62b0f3c98a8640a8d3013c0389076a8cf0094114937ca8c300ac15181d0a89f012416881ea9037124c403881aa887151427754358b924d22a0fc12f01b950463c0883b0c81503e2a785b6a7df00b42fc93eb05461f6439c81d0a7d7122417853df805a17b49ef82f10f9e1f44346883b03d209d432053df880a4c0a9ddc627281d4dce0198246a60717e49be931b05e1478613889b6a25f0dd41d59085869209223c2c7570f09420e01682f103a21214a27507d8c4a013412c843123c141de312804d0d1a507c0f44f838c2e0ff41f287db10723e0a825d4610fbd128e25194348097012ca215049863a0eaa823c38d075941162cf90438f2e20a27c4c29105813e1e10d85e49db3037400f4cb58ba619b23e9c7d30fbd2ab6256811090031da494142e385c605420fcc04903f11d2e1be819c8e9315e4257446b808a4c0a045cf5f1db2080c840808b0e921d2c76c846b00a64cb4556907e8fbf009c9b9446ba096014c99690470c2e011c21983e50fbe20040ff904520860314353846a955b42042198cb5155933ce2fa82f0996b33cc08f811d196a4f7c5c84ed99ebe44dc3a58ed89f0741243204ed9a1023b649dd4f0984ae07a23a5c74b225e42047c191351fe23c227c1d3ef1f064fac17d93f51f121c047c34f7f867a0bf23a5d081011644dc7bf8749225e1d2c06290788e9740ac104939527ea5044163907b1fae1d2c8444c9b8aa216ea3a5c1590e9502be06280ae8e933d7c841913719361d24045907d02ee4204101907f086640ac83d930520ed41f6017907f008e4204219908520f2185c35383e50fb620e4a168641209241f2a28c3770749501e1c881aca093179c1ec5045a0924114389904aa1073d7c89b8c9b0116420c84053df872a06b2982c2d1280d454e14980dc993742049ef8c9b1ebd44ce31494129937420489b8c9b02e64c1264dd1370e9200bc840912f02ee4fd41638f7f0bfe0f6c293907f1fae41ec8448433054e326c2318a24a25f44dc89947499ebe420489793df0e9244dc8a953dfa26e4e5683f83f520f94e362a885b6a10740ac83f9083086612f467947d390021f4a897cf5f226e44ba9abc591035d44be8408749225e454e9c6907ea27712ac958513780aa4d2a89ac05522a544ce9829080a25f3dfc7f8c0351f0317fc1ec4f7fa1024f7c02a93569bef37dc6fc85609e0b0d3c17e408b9efe01440459153272a00bc78290809eff01440459153272a00d40039081226a05bc0a68151072a51449544f099f020fd47bf4f058e9229247af8ed9886641fa3a4c7491ebd022e9ca802f006a00840289081226e51940458f831f023b647bf861726e61f4441d942d0d4e3df2045d465210201449ca8035005e001c0328151226e00c404584331492) (q (ReplayFast.packedGroup 6 0xcc00f93551a9a370a736c3c11b8d392e0df8033003d390612186709c7b35142188d5088d31a7c21884689c63090c3394e2384522fc2700c26912dd37be1a1834b0755286e50d8a0713f609d45214a0784e209e45034a1b93ea286c13f8a0e9b2f1a3ca004d8f8d1e07a26bdc08913e902fe1aa834b0312061405f934505953556026886485cf0b9c37b4d4d883a39b25ebc18703125082573c355069606240c286270c5a09a405f490d8ba619d2482c5fb0d76191a473c6ad0c8d05ee0bd8dba87cb031c20e89fe82f737641a18355049205ec1f288e7006a370c01a8031006608b42118905121a364c06389fe921b108c1a1835128aa2fc46c783f91b2a189c35a92b3059208244864905a8aa2fc44828a819b8e0fe46ea491393fe031c6e5490583062b9c018803306860d44032820915020b040708bcc91cf00841a18351006a00cc0188d431af634dc4898d4b11ce2f5c482806504122a0469f82c106222f325ebc6270d6a4aca473cd311a6e350c1a1854d06a2156c6aa82c9096a239a489c5f10d4620843c0883b28aa35141fc86170c8111b62d9846c921b15340c1855b096a24345e68ae717f61b6c0738d96921b108c4828e4b1cea362c35a82a70cba2f5a1f2c189030a0d541a583e5016e09b2473c48d05522f423d4c7810f5122162c3957287cb34cc0bd803506860d5412483e51bba1a646bd8189030a22140e7878310861eac41788e5016a35a2472c25b01820a1a442c035031206146f98423177a096c05a8d6087cb00cc0bdc34306aa09240c3818902f60f940df81c711ca007c44288e7045a569cad282071a95239e1aa81830696353476181fd04d2388c12c89330112232a442cdd906860d541248189030e0f940df801f11ca071c0bd834b2b4e09a447343e582f60d0c1aa8249030e0d2c0c483e51af6244c48682690382007c1df8885120a37bc6a88699123a567c6a586bf1aad37be1df84231b8522166bd8183118e35340428884921b35ec0c381892b46239c76182591c460704486801e91cf568c0c48185017e061c0c48d630382007c1df88e69af735ecad08d4c9af708a41168e009ac7358c12d82571c4d358e2af85550a9a156c6b18d3d84b235ea4b7c189030a02fa1f2c34306aa092472083e51a7905ee1a18355049205ec7208d3d11ca0f966f7822f030e0624489842307ca38c2472cd3d1c82061c0c481bf26aa007c71883c1084638d44b783f9040e38f23fdce1304ae35a20bdc17b06860d541248e7b030e06243fd822b045a34dc0df88e5003d39b61fa896e91cb08b469d835506964c4c1338d2f04ae199449947fb86860d541248e7b02f61fec98988e49aef0e141cf4913830e06244878911003d2416482841f0836350a482cd470846398a472c355030e0d2c0c4818504ce568c473801f12262394482890e91cf061448a891111ce24160558d69084634ba3fdc189030e0f961df801f0ba20f620bdc34306aa092473d8187031205ec00f85d107ca0f6473643e59c4606fc7008d4d0bb2527c3bf868d07ca4d2474543e583120614312804d07c905ee1a18355049239ec7118d4d0cf206240c283bf078239b474580270c4a01340bd8e01045217e49be87fb0efd05ee0bd82071d6d1fee34683e59e1235da0bdce2307823a2c0268625077e39b4013835502f6060c1a583f90bd6502c3eb87e105e20f3c3ef83e507ce15b420c84790b121e5c3fd843b0136095c13388cb01122412a05c04d0c4a06240c28793286635de0f4940b1aed39ee0c381890382007c73d8d4d2b5207f470055a98452243648682031d6d24361e08e8b077e24347364e7b877e0f04ad3822b0be6244473d8d431a8a00b4ad48d4b0d46185c1fc95aba8222082ad4c3bf0456244473d8d43083656a46a34e7b84560efc211841f1cc639ec73595a98d6a197448e4e7b84560efc351891d0d6e39eaad3c3bf2b4e08b4488842303fa37caad3c1fd1a6d567e1a183550492353469e959f2b4b35446a685e906860d541248d3d030e0d2c0c48d3b04d20964ad1822b1a6e06fc9aa801f1a860f046a2804d07f22192ad1c18703122414481801eab3f061c0c481c1003e0efc6a181fd2b3e56861158d36ab3f0f046a2890d87f22432acec11d0345566e044818eab33181430184acab2f15a496f8722ab2b1c6c3288560ab27070c0e08266ab2315f403c80710ac20d140cd558f8ad6536aac6c13f028a007aac5c5672a6156261ca8593028e06c2373c5d50b921b9aac3c56b2ae156161ca81330359560e2c98135035d560621c873f102555fe2c98135036155f62b595710ffa167aabdc4510b0a55e62b595712aef1ff42d05575814a11440d393350b4555ce0d38239a66a167a119c239065a08caab1c5232ac555c61b68083031d55be2c38b8ca61f1ac4987556d83da09aaab5c64f082955a623c84ff092509be07d82c684d709bc1a4826aaacf03f43d3554786f6551a9b2c56729d24d92ab2c1ed05f131be187830918dd558e07e84aeaac315ec960555f8e5616e2a9ac58f0a4a16da110c6d70cca54d4429886910de1ee43d782209f4f02ac7d3555d871e09a2130c7a104c1556e03f8194aab315a49885557841e09cc42c555581de554e24080dcaaa30e3c978554f889e2922aa6c275041e19840448234a65b0fcc99682f4aa5b54b4437554b8b1a) (ReplayFast.packedGroup 6 0x351e1c994a69a8b04cc1ca82f29a870d3c19f81d3048934fe134826d00e253c269dc36529a934de2bb818e9a6702140c7467f8c9219fa698c58908f256042644d2f8fa21e048414b63805a17e41784ae780a203540b4815095c3136c37c4a8b8c0650624f5c2a903a124d614f8676925f4e4c0f4490b8bd6101443244699b8637441fb8dc6817f02fc02a892f12150fa6033817704150d2e4f58a10817f24bc05f8dd906aa0d2c30293b515c202b4029804f04ce11a46dd805307ca36d412b8a10817f37642fd8ae7282e2b9c6ec85fb26ea2b9c6ec85fb06aa0d2c13483e9126a013c6b18a8b017e157c1aa834313ea081c12140bf8abe0d0c1a5821f041202fa545c93500064ed2509c02d0bf24df249ac0ad005e376457385fb12690fa61aa834b04d238d47068a1307d202b4017893597ae191a1f4ce35009a390c0c2804f00a2359c49a8d9d086e097c3c98b630fc2018c1f4811d15152b9e6ec86b91bcd2b869da855e9503004c9d44a138c3a189471349b78bf251824b7c96f1376038c4e7496f81ce03944d949378c9a1abc34449358c3e50040f4825f1acd24ce09d8178925f000c01780ac8f0b17dc1548784925b0d541a181830312024c04b80390489244e0c381891c951fee2bb83710e451f7e94e839e8fb315dc3914739a91a19c63d4828681d74544075455f815a36ec69980c108d3013c6ae417b805a17e439c949e817f0eac50d40ad815a05ec1a1835508d200cc121855f261e18146dd834b1a663774338826d04d202fc10183e50fb119c60198db1045225bc6ae80c104b627d22afc17b015a11a40198dbb0bf6157c35886710fb337546998db1290e3772338c17b0bf617240bd860526920f922afc47101590d462af835107f21014741455f9cbe39ac1ff8e6686a30d447434469830e062423485cf0ba2007a234c17b015a0d540c38343031211a400f85dd0abe1aec1038e408abf06240c38469003e17740bd80ad0abe19c435e8de68abf34cc0c4818708d2007c1e08bd702f602b43028dbb06aa0d0c1a5821f048607f42af87df1cbe384c3ec82691ce225bc12c87fb1ad1157e1aa834b0abe0f047438e1f06aa0d2c1348ebb12de09646b987fb886e24da3efc3c106aa0d2c3ef826912de358c49783f91c2e35b474794330d3a1e2c47247df97ae1f661aa834b0abf1ac4989826727a911a60bd80ad1b760d541a18183069606fc0e085df048619c498786bd04d225bc6b195a3119224c40448d5687cb2a046e1435187ee3ab2056c0ad07ca0d441018e9c86a302b40e0893307ca398c2f58d4702f611a43268dbb06aa061c1a1818903fe07f412189352102519c3c0883b06a2007c1e085cf1cfe19c41fc86170d2650b21a8d0811ca20d0c0c183510062364c160891305462b8404289f687cb02b40e089331b760d540c3834303060d440c48d33018e080c0ff81fd0486157c1e0801f006201941608d9507ca100c4968d8b139626dc07089f687cb39ac6fe822907c9157e2af8e6b1bfa3a1c20e8027045217e49be83f50e734c6c1e7455f8abe15542a6855b0d4e1fec50987df20961f6430b8739291a37da509ce5f1be6185c473d48d0bda50423fdc3fd0806397a234c0ad038224cc6dd818703061fec0ff81fd15ce11a469b8d4b1aa2350c69f802d0bda100ca1e883b0fa21e0417881d126de121414f8d310062044a234cdbb015a070449987fb03fe07f4573834306aa090c99e8d2f142624b4473840308d1284e6dd80ad038224cc3fd834306aa07f412181ff15ce4cf40638a13140134be7438dfd1d7639ac2188229083a2fe2573cd471cc63a8c74e8e512102521c20283f91d3239fc9f287091d51284e71e8a13083a2fc41fa84031d0d284e72f84311ce11f4e2e785dd0ce911a60638229083a37f470287d308d124d66a38229210124b67368d428ff7080c056c7fb1c021fec05694991b8d239e2af85550a9a156c6a282291bed1fee1aa8d4d1b9636ec0bd834b04ce24b44738d630d1624d4509948d0f0e1f5c30287df0ff5284e6b982571c3d24d66f582571ac11a2e326868a91cf372c6dd892d018e0d2c1aa826711cd24ce0c38189077e00d400f492d86960d541338dcb1b7634ec69780c504ae239a485cbd72691239e5098a1508822842056cdcb1b760d541a588e704ce02b469d8d2f018a10cc12b8a14815b0d2c1aa88e704ce24cc1a18d4d0486372c6dd817b126a24b4485841d1c46031c6f58f7b1ac21894219806b04ae02b2496c34b06aa099c49a8187031200d45eb801f0bbe24b43488d62926b061c0c483f5121600d45eb801f0bbe2b9ca0d8d63120624d41148f84921737cc6b48e13045210cc12b8bbe91cf24cc1a183551a9a090c6e58dbb02f634cc70088e7121639d41fe83f51cd539d606381831b2b291c4ea808913f9242e0c38189006a007c573890b045236c2573c34306a20ff41fd951f1bfa3ab425284a704523afc6ca82c90552241a473c17b0bf62b9c4734e0186aa0d2c70046058c0a00d41ec4933a62624ca736c2291be524ce2ee834306aa3534121817b0b9e0efc33886931b9636ec1a582671cda24cc6b1942f1cea387c709861707fa412a73ac62504ae35a41fa904b1ae524ce4998937083a10cc6b44e6d9a7634bc2198257126d35366e58189030e06fc019801f1cda34cc0c48187037e)))) (q (q (ReplayFast.packedGroup 6 0x558e229933d014a2f72a78d5911a65537ea0a8d32a99f0764160546f850634b2a2ec45301994f9e07f82c0a6ab0d8c6994d8f8092363a95fc03b095d01b6192806c8ccf0e1499e42618c7e1aaa036c66700da098495f80fb06f633fc60c8bb31a3e11341c280a5267a1dd43bc87ef0ea64d540ce807f04fa03329aac57d1a2a3494332808708b20f2421452bf86f60e5caa392bf0a8a4fcc954466780da098433382910726364c09b813b265a33fc60c8d291a3e09f41ef90a89d771dd40d0466780da0d94664866718320e04741c76904fa4b726b6c1c5299d1cbe1bc83972a8e4afc046808f0a8a152c40f95af003d01b60368cff0e5e34b4232828308ee469a4d5c423238d21662bb807f0cd31c8c97d8d3680db0984109837900da060c07d89ab135e33fc42c8e9d0cd219ac0e98d6d068e0b0242ccd1508b215cc0c1836510b20e846de8eba90b30de43e187c725421d4c391865726aa0922036c69304c20d9467f8b450aee01b474e86570e46345443987411a6501b61bc824f00da0dfc1c28381176633240c2813305224b1468f8d9d0aa611343a794f1036901b61b2806d074109be950876906f215dc6ce8d370e460d3ca6f426184c2518460c88591a290986130829106f209bc58ac0fb2a450b5e2b192c084df31a41378260842f1c6c10b835a84df0e0c13b837905220d941d08e830f85098616b946104c22f1442c8c4e84c34fac16b946106ca0e843e192a1162a09bc9d493eb28c20d941d087c12536332460c8261176509be1bd9547257e15142b187210da238d413783472b612c5616b93eb28c20d941d087c30ed22c5439695628ccf30647518b4485af31a41b282771f4a1f0c950866701f60b5a2f7c13128b908461b2942f074101b62bb8379043e1f0cadb8769254234dc69992b70e4601b42f782108ccf0d9413b8fa50f861da4950946f04ee3e943e192a106ca0b5e1bc81d30ccd09860bf81a1041e0b5c13052dd8f860e825eed2dd0ef10b5e16b87b8962b2c545ee4845889a0f7c21c466785820b1c6a186d10cae1c7a325c52308f64f9a108c64b0422211433355b78f861f040be8d9d05121ee2adac38b034d56ce9508722ab634aa401c86fcab5f061c14992c2aa0315dc1b895a7031902ce0599500a9771b5428a94baab5b54cca5a92c6ab53071c16055a7a5f64adaad2c79b0ed92c567518b1499732c546998cb8ab472bf46998c4eab4307749db559fa55201c49c9426187063e9410782610f81567637082c4ab3703d4081801eab2f1b841634aa386260c245515591a5b60e82ac5d29d07414f261bd93c8ab034a740d352c78ae61994963557587060e145b4546f81be040494b946eaac70c24865554186262a3a633c2770506319aa9dc11f02c554e61a7834106aa3e1aa8fc453019d54561a7834105855406058801ea9ff1d8c3e454f98cbe2ffaa78c09b019d536e2b985771661533e149801e9a1315cc2b78d088ef74d6c1c5877aa94f1b54a9d54798da20b22a0dc3a52836066aa37cd3b16713e1e9768f8706b5518613b827d17894fae1c193eaa85f1f0ca10d2a11a75506e01b8094a833066c1d280370df9505e96d83a2a81709f442c536ba6d63bbc85580c31ec54db69b693bf25ad4fae1c08c2ea7ab0a541ad46fb8b9a172437d4e879d0e0b229dac8430f054ece7b193a9a75231540528b68a753028c0538ba4a74b1f7c9b4539383624aa402b80b8a6eb00540a8535580fe03429a2c68f03994cf6052858d034d0abe157835aa6270de413b828318ce074c738530f820e0672981c2771f4936d62be8db4a58f021c8f1c4472a6139fe3328e7ea2a3021c066508387024b7a825c7cb073d3e162c581a69ef7046c0d0485986ca54cc42c887506661f2c1d04f09872a0d6a761c1d31a860b0275fc11702f13aee1c1838118d24b146644e0d86f6383275bc1270b160692756c37903a6350c1644ea98cba5502751c5772ae13a7613b827d18d230640e98e9984264a42747d2c70aee4becab84e8b83b61792743c34f04953a0e6ce8b449cff021c11a479d8f7e1e7273dc0fb06f6067273ac37b0749077e1bc81df1ce3084c1224e6d8d061a142f24e6b83065642733c3652b2d398e2c295749cbf1594a9c4e518c2e51ba725c403209527ae30493848bef17dc4f54a0784ee281a721c47b2ac53906221958a9c7b162cace4e3586f65402713c36929b5388e1bc94fe9c3f00b498142e380564faa06cc0d905c52abe28b8aae83030114784406f830201ba108c1bb042137661b68dd89a6f0dc469b4e17805a51e249bc62f126d200e02688029c27013c9894cf3805633ca706c57d299d38161c8928c90a70d944294681886e1a6430e825b0c921a02700d3a50e021c2438391e2903f061440f4dfd86ee06626fbc03f276537ce1c8957e9bd7159c22d85a0866f0cdc1184dd98aea566a6eac5910a4e16e26e8c575073e4b6cacd4dbba69a514c1214db5874a066c03893329b6304140ce4d9d86e215dc3b492a1031a53e495b4d958ade038c1b8818c9b2707b49e74d8b86c209f41cd4d338aea34ca6b9c37d2a2935b66b685e50e320a549614d6d83e21a149864d698b0615ac2cf4d6786260e8a1dac3b50349358e1a4833d048935860d394a1019d03ae1bd819880d701ac01180ea9aa3162c08e81a49a9b16446a5c7270b75) (ReplayFast.packedGroup 6 0x4bd697a87c32cb70c3c1cf5459806e516294bc371252d596614b8d92acaf09a4b2ac3410755594e04d8d468f6304cca1247638ec61ec2b28c1f504cd0bae1758266ac9f1dc443a9310ac9b1804123564b8ee64c42b24c77110ea4b8294bc76925424a5c15392b6ac8f0da42b880e70319546e2bb80e72a3559163e1964387020e7a97cc3710aee1da495092f8ac83578c97d8ea89d6f0e2475b563f8dae569ab1ec5c90dc54be669b92f90e455446093858b05be54440d2563b8bfa1b8ab1cc04f017158de1c783acabbb15dc1b895dd1a6d58d600b8009012558ce1e283bf095958c601c8037058158be664962d8dda34a2b15cce904fa3062989d3e726260252b14c3610469589e001810cabff09b4134805922fd4f9e0068003012933e60ec93e680db57fcb13832100da57fc67c806d19d133e613e95c095632ac428e851519f12ac655f85111561589eae0827d19d101b6036962586e64eaa689c6651a250896112871eac47081c16348638ec21dda3dbc7b710c558860e181c104d144a68c09129045e3c6aac9c0b72b25587e027917e83e307c4135426584ca4f3ab0ec0a52c393aee39a8ebaac3b114c5ee9612ac2b174c337413d828604f400f561387124cf29eac71927a92fae01b8039058d216600180b880db21640368beb2b820c840364beb86422faa623c09b188d533e36393070dc151861bd8103299d4ece1b083a0a6e31ddc987c76102c5262e1628f0926e21b82064d2a10e9d01b603693b301921cb24c3c9871316007a064c0c906f64c3a9d9d61501764eca784c2c10c160b12036c85907662fac674806d2c26429261ec2911e112faea308beb18791dee107877a9d17041c9e482c7052a3a2ab0dc36f29a958663bb876102c1585e105805326755856634885904e63062b00c03102192fae13b827317d55696ad28234819303245a24cdd828e5782064c577019231a43b795fe81932164b008c3d17d6020c7518cdd04e60322b02c05702955806634837302fa58041b895ff010609cc1078ea30ece1db43cd8231038e0b0c14482912c0a1ee2b09c313158d584696d8d66ac1f21441d0560d90a24adab05c57101c6145424c560987224aa2a93c0e32a4d581e2c98147036958161c38cc88ef719ec3bd44cb8dda11e427e81270995580e31b86f6ac031b44aff8b452b4f569c75155ff90b23062afec39125dd57763b895dcabf70e2c5d955f9888e029c06655f785060e8aafac283217157ce96d839eabe300dc9de55ef8dda11e41dac58b076957b687790f7090e433aa55d4ab02cd57a62b895e8abd715c41b195e981c60632a95c04f00a6099a09bc1372a55579e1bc81dd18cd4fae2eb85dd0d0d387e2c981450369216642c93eb1c3e0e3c67455e58aa2023403e55e386e234caaa4d5cf0eed387e42c8e1f19d14ea613d90b899bb029c66e536d86e24a5a70fc3212a924fac1c695e300c20e441a4834706f2087c0e98e23048a0b04301913b07661ae435e805326da4cec2ea93a90dc23dbc7b48f5f1ed63d9c24283fd1c3d578e9f5834906f255240e9824504161ae41d9536d809e4db2a8fc0a52a3d578614882f2abbf14740b255cf8ec205929f5d5cf27d5571e1b895c68cd30dc42bb8668abbb21d439255cf8642573aaedc093048557660d880572551575e1bc8103011e0652847d08f1ec6097c85955d58dc20b0aae9c051029557461a78242ab9f21641bc83ab19d157360178066ab9718a4482552786e24a5c3b89526ab47001405a5541809e4f1a944c4830ac1032694480c885670acc1ad54db8f661d9aa37c05102a109be1b8826ea7d721646745379805e090a989c00702a14c3e1c883aaa5870e3c94a4e9d8416014c9e24aa380620b1a42cc39910b12a3e245872090b32a3c1098aa310b20de403692c305fe074c1228dbb28de3a72961c06d151e084c551885906f2074c12292d7011e53649bc4d09872e4b0a0efc66b03bd2a8e0368a8f19722a8c42c821306f2074c1228dbb19920e041b292df06f2091432b8d089d3b0de4122865706ca0e8c3e192a11a13342438f857d020e1b4425a84b308f614c2684c2450cae34243914c67811e090a623c117036930be08d82de956b045c0d84a8f80da216455a831706f2074c14882c101be0d94617886f10ea1d843e59303151e311caa08c4f8a3a059a617c31706f2074c14882c1020e388c3688d090e412ad60368aa327d60d9442c839f0f861f149508761156a30bc13b8c470a3a059c06f8c670ae6313a617c06d10b24fac5518365073e1f0c9508ab51c1a14cc617851d21592ad61b28d3b157e041c55a857318cf1c8c39086570da23ab2617cd3b19f12d0e2be930e95fb15cc20f872290b357041418afd18ce4c4c5a1821325ae195c1b2885895fb57046178afd19730e4c109837903a60c5c0f68245261a1ab41054afd852209dc1bc8afd03a60c5c1b282c305821b4406f95a7252d30be03695c1185e568c74e83650cae536c391887310ea1d043e58cb92b930e04183839eab470d94109837914ea15dc0e992d7048a01fc32b8668985f570413b806d27d62a3c617830706ca0e7c3e187692b45571e94b92b701be51e2ae2c0a50b1a3582ae1c34f0591570639690b8ab7f0d9439055bd8e5a432aaddc72d1bd156e609a8178ab6f040416355b183a6091aac8c3191265)) (q (ReplayFast.packedGroup 6 0x153c2dc57398a36168ab9bc11b07125b82953c5790a424a9aaccc5770b364c8c95b5439ab3219b438d9438a82b4db4a0a81a4ae6b09fc9d954f385220c64a79573390ba56fa20bc50d0daa15cc23c85832a7a209c41488052542123c390871d065e105c3de573186ea4122b97c39f085e168ab96c56b13bd2186180839c902b2054430565bab122742b10c35f2cb5563e2c185010b3d54b6a7386db2a591ec618e87b08997162c26554838d7a11b20d4c389035104b618f812c9bab15e46ea45f7805217da1aac3692b1d0d0e1aa80bf0cae0d0c124422186de08829efc61927bd4cb601694829a7f588469f433786ce0cda02fc05f26595c9e1b197268537061c14d56d387060e046184a798a3629e28b7c2c322760b028a4d1491f1e3f3412c8f9aa29345bcb699148ae570dbc390572986da063aad9c3652b655c9eaf9818ea83f03c4a0f57258b0e160c5d85723894a0b12b90c0a32d8d5c7e2c389f2ae3b4beca99571b870a354294ccd9d1a6e0d3c94c5381870a4e02adac0a32b695c66af18aeea66b4cd42d056c18b0e1d9c3b4929b1052069c06285a08a17142cb605717843a1952b74c36526c100fe01f83d6896b5ba425a571586da0632b89c27317dd5c4613b827d17915c3e1a3833d05855c362d1842f07455c2e00a800701295c262118ef6ae0706fcb8155a186f20914ad08248968701dc1ad49c186f62d0a250c5170a36270214ac295094130f60c28c3c9ba30db46e856c1ad822702b83c3c50bc2175c37b84eaae0b0d8c0c7570383860912285c5190a162712b80ca5708aa293a5f5cbeb0df95bfe32b80bea83f1204a0f56fd84ee2ef2571d6fd15c609dc56f56fd84fa09cc57956fb8a2e2c8a57ac51715e95be62b3856514a15bde09d95e09e8b08ac1148f4489e7180c2798674ab37566c1eb56f5a53a4ecab6fca09143a09c4522403f807e5b7ab79c5010a1a2eaab78c5010a1a348ab77d5271a15566e1bd8103007606526b6c37b1ada0b1416181bf2b355bb625784b10dbe0f62b75c3651aed017602e84eaadd34d3416356e7810a2b2a481c5870e86068a440c903110e09c4440490384fa09dc4814acf969e3764567541f8526507a486c5c9121908e62c3823903454e9e36f82c28dbb43c487b870f217d128636e93a6893b128424e49ab93564762b72c03105915b8e17f839e815b02b42b042b58a360ad276cc17102da3b6299ad33503495b862c3823903492b4e043808315a52af61c29580856b14042868abc855f0ad415756df86f200ec01e8e86adab5b34b6a56dd869e0d041644ce18a02143467056dba65e175424156d980ae0164af0509d84b6095c84e56d790a20e8a525c50d0a2e292ab6acb4f16be09cc4f4516f84b6095c8b756d384be46b2b68c5d50b921b82aeac1bf038a5752b07c3652c1e56faaeac5e30ba25752b67cd3b06ca4b7ab66d6cd169209dc4f056cd84e209f44f1512b9e3e08bc89556cb8b0e0e14b64c5a1266a069ab63c38b11092d361848b4c999f145c2868cceab3b14345cc55738b0e0e14ab94f09858a1b1c784959cad8b1fd42d156c3861226f2b60c50f149552ee1b294ba898f160c26356bf861628b2b5ec36f17714dd600693748353162c09381a8ad77115c13056b99bb24b6c9d956b7870a2ecab44c31d07651f661b88769254234dc3ec807f2d115ad6284811d26e235428e0c6772c324702170c35b05c2099ab59ce3d0a12552608e95488f6b0e243da56b186160592b57c365253d586636b96189c8715f472156ad8afa066a14ec31b06420a72b51d68f2d461792ad1c04f2b46019ab52c05702995816b52960498cf075463356ab811e03e40ca4859800a2162b54c16d03615a9e0028003016d5a9600a800f01695a8e540801901695a8615282a320015966366829caa230e24a8853cba3c64f2cb3a412d825a5962b4fc3650602539cb4ec85110d50b6e08d82da90c7058443181a09b6315f41be808f1b6135860518d609673038459c56198daa327aafad6190349344e68995f51a591c7e32f871ea29b097c8a642ad86be0ab2b4dc3650e455a6625b86c72c795a5e9f395cca70718d49c14c2f88b203423dac7770f6a30baa7cc38919911c7e36b871e985f0a2c1818c2e8e4b0dac39247638ec60ab29d4c005002a0442689cce91a2653f469693a918d150de97f94369a2719cc88b8d130cba53e2689cd13182d537ea6f933cab27005c00895929a8b07b418f8d44a5eb0da497a5695861e0e8ab49c1d7048d5a4636b9120ac930da4b248d328c9b090c32686070cd95a3e00b801101695a3637684fd0e295a2e00a800f01710b7e18182dead13195c123553b8a1254ea98bd3171c4d59061b89640ad0f4be43e1568585320bd2155c28b05555a0e0f6839326195a06abf86f8a9db0a0ca7655dd8dae577214dc71905360d6ab3fc015000e024ab3ec6db0ade0394a835525871a5492b3dc27729e30d8ca784b3981ca2ce2b3cc36b1d51591eb2392fb29cd59de0df81c1041559d62088447087559ce0178092a5e30e449785671872259be1ba83b0a96315dca58566d854e3b8ab35c3412bfd59a60528e3caccf0e3ca9256658aea478ab31c38d06360eb2b03c3952c0d5976b2e8d46acc3195c36042db87121ecc94d82db0342078c04d8266acbf09a418f965d869e364a987d30f0ed5) (q (ReplayFast.packedGroup 6 0x4e84a00824f059a30a425c94031d79079612682071b0e1a341028e5503fa388471f83591b521c641f38d7504ae01140c081e50c46184416684e91d810f9e10381fd040a093471f8d870d1a395471083591b5200cc1ab834d293209a46b243598e360124a2782d1280218440f283591d7909366c387db0d1a08140fe871b069a0d4c6cf824d05e62ab430c94330d120f9c38c85530ab236846ad804f0c4236bc42b8da509da013437f94010c5e36aa42bc635059518866d385530ab21bac169862109de079c6d28259281236aa344d4330c321a246d08d5b10ae36bc169874703ce369412c94991b55215e9f28da5009a200c9d09401049e12e4a018daa8d13186438d83e78092513c1f881e92802396472e824f0f2509360fe82051b0e367c126883b0fa20f9c30886190d1224da1f3c1fd040a361c6cf868d0e32215c55681eb059a30a41f3863509d313a437f43e78fb61a34a0081eb059a07a412786f90e3612e41f38d7c985308146df8d870d1a188c6f24aad83fa36da344c353069a07f410283f305ea0f04019871b0e32152c2ac81bf0d12179470a860b03b638ac6798d8515ce05a406a84dd1559215e42b83f3185135f63c98e90985307f46be485783fa081442b8c291da601343848e949afb37240268db69853393c0268e1090af07f41028c2907da215c1f68d7d1c1e39726bec3ed05a61c4c75a4d6580a202ec033957f28c930a61a9834d03fa081417a8d871b3e1a3438d83571c26099c6148d65286609647198d7c9acb1c6c6b2825b1c6638a2709c353069a07f410282f506ae384c614949904d1384e0fe82051b0e367c38d824f1c2638b412c8ecd1c6718c43484e13840a0fb4707c7090e0e394a6cfc68d1c1e38bc0fc8d9f0e1239243898e3b27ca137c71b974f0df1361e10282070f9e384c71f8e2f0e1e391c30587091c921c4c71d93f51c664c942f5848505e212a40158d869c27081c0fe8205107209346eb485f8b921bd23c9c62f0d211a2638d8719037e0efc30685e486b3093c348424d8e3615741ac85530a9606fc12683c10d1218349c18e5a8d131c6c3448e111c9a1864a1e942d1cb21a4c9d1468987821c6c2ae871906b2154c2a581bf0d124e0c2f286310f261c2473c4793a87a1c2476646898c0e182c34486190e1e38aa344c85f0e1e3b1a126c0330e36384c76f89370d12093c72b87931c2a3b4ca16862f04991e4e42f87931d1a3984a1687130d4e3a1474b94831d011e4e38c88030f261f849d084b91cfa1c24a248e789cfb217c2f5942d0e263944384869325aa3b5488a4e57926e1c6c726942d0d261a8c97f866d1cad1a2649b86891c9a525ca1649378c2e186470c46898e36217c772862f0d121a4ca168e6f126e39f2772c85f0e1239e488a8e950bd61c4c7288ed59d6a3aaca418ed49dbf1c6c38c81bf077e18342f2862f1cb53b4e3848e2c9cb7396c758c7130e0e397272dceb11ca639749fa87011cb53ac63878eb11d9f1c2475a4eb1a7ea1c247694e139c26393c748943d0e1e1c4c7308e9327ea3a12709c6171c26396442f870f1d8a3b2c7588e7327ea1c4c7594eb18bd61c4c7288eb31d4a520c7674e138c2e1a74a1e86410bce17a41ec8e4d1c2a39bc389907d1cd239f4a418e649ab3181472b4d578c0a3ac24c5c625030224be3478a1280971adc35a809700963d3a0c8c04d125d012e04b86b50d621adc34994571e2206447a880971ab2013c6ab8e130bd23cfc78c8f370c2e01344978641049e20ec41c80b901761f443ed80050b22019c0258f4d0b5a262a025c2e300963b940b48ee89317013ca158617009a19044978839049e1f6c83b80bb2742001400a80790972019c1f4946d040a149c0d88347067a0d344c5856103c217342414d59809e355c6ac47a994261ea41424edd84564df26abd34d006a0f641eb976500ce18242bc820b02e25cec25841919e22515c04b97630d621adc6ab81909ab33cfc1fc8f369aaf515c79f83f907fe3bcc01a83d907ae172c2bc8d591aae3d342d397650936158400684148323025c21f86931dba17b478686192ece190476f883b04561e040c84f0d8bda3c5c789822b0c2e50440c84edd8d263b7478b8edf1e1a5d9c9a685eb1e693b7634985e92ed23c4c76e9767808a5d9abb4cee10bd21a4c0238f192ecf095c4974f11a8ae025cbb186b10d6e1a4c0fe97671e7e3c4430b8097087e17b4320883b0f0206441158f5083232fc45728bf3039a4df450984110aea0da40148191084d5d9ebb383ff1e7d5d9e79f83f92ece3d32785c22b1e155d9ebb380351e6d5d9e02980670a4e0f5c79b5765806a019c29383d6aec71adc79257618b5a1342bafc609254d06561bb8194925f186449742eb869e0baabaec42f2c855d6e071930f2bd1098e1c1827907420cb41315759870a161c9b0477b81561deababc0a508a25b2abaac3092c855d4e2c8839103615d4608d936906064dc2ba7c2cd0e8d483e90792332402100491f478b809a0964a00878b0509483e907921b07ea495a907c3dd07f6483aba6c04f00cd4e8631293a0a41f483c1fb9232ae9700b498d5749854a482aba3c33d067e0fcca0e82f2ae8b0ddcb5657438b1e53eaba0c54f0b695cfeb9f8a4d14ab115452a573f88c611746774a4788c2119c5235627801e589ab9ec34907594c6e98d83d2ae77) (ReplayFast.packedGroup 6 0xd4410391411b8639e40268e691cba0d4423b83bf243649b471f877f0d1a500493786b527d539e672e8351040645ca734d1b31cbb0d442eb85cf1e2d38fe1158a129b8f08ac4c545f5872e55fa1a8cdc7077e0f041a88e3f0bea11ba427c61d109d228611788a09b4f15141d244778cae02fc23b8da70d7a38fe9358dc307f20efc90d4dc787820efc3108eae9b4f17742e7866c88ef173c35d8da708ee17d4a774dc3878243824c3d19b07ea462a45ec2291e91228621189108fab1f5490183f924991f561fe83f5242111a692883f524290f962c3838926690f4e1838365078b5d742d143c392f60f041df83c2804f0f041df897b004e0f0e1e983c5078611a46e383f51cd10f161e08dc907f20fd46cb8dd687870f941e983c3078a17d43ea85a90b5e15823eac3c11dd2365c71d45f587860f142d585b10ac10f961e983c121da3c441fb8e69220d0f4e72e83c1077e371486e90cd1b860fec74990d0804f25ec1e083bf1d02365c01390cd21a60ffc86883d30b4620a495092b707ca05dc38790ba87cb004c005806687a7228401383bf078243344bd8e811b2e434c1ff90d103160a7c1f28fdf01c20f4c45e817721750f9600e800b02e6042a1e9c29f0b9e17841df82a70dc64362013c97b1d02365c00983e507ee0fe487e8e3f2186009c03f8d3728561da43b88fe7105221d42d192b7054e2282013c97b07ca0fe47408d9721e20fdc87e8e3f2186444400e80130016006477d80271d2a50aca3680671fce40ec0ab80d30bea39e494b87d507a517d641485a3130d0f4e9508e79256e17d41e94e958bba173c21191090d7a19b271fc0130016135a1f2c97b1d02365c1e080130016438c20290e107ca42f426bc17700cd0f964bd83c11d02365c871840521c237241df83e50b9e0f0c2f08e3f0dc2127438490eb09ae3a5271fc3c11d02365c71f90e29b2f175c2e783c11b2e437c78b90ec9b2f3c6479a90fb0b9e175c85c8647120a081c10186b5222e4234851911d0be2365a79acf190bae173c32393bb0d7e1ae487a90ab21e6081c10185f12102425c6cbc02d009a365c76e4f198bae173c1df90dd219e3c5e35f86469dd310041fa90e09d0325ec7898f1107820efc78686930d661ae478b8e8107ea439485490e70be2081c9ca802d04563ba476e4f179e260f041df90cd214e435c86a84310c3a19241019093109f013412c884f28013c4e1e083bf1e2643341fe90d29e270fd420190e29e230f041df90dd07ea43b2786c5d70b9e191a774d3b528453b961bc81d32b864b5a73ece7d26d93b7e1488ed586f2548a769d71d1bb13b3e18c96f69d9b3a5caf14ec9837606f439a4ec184f23e92758c5772a2e1fea734ce691b96373474990fa9d370e5c0d84e97810a52e272ece971cba0efc2d585b11b8a370c9684e97877e433a74ac5d70bc21bd2749c5af0b524b424a6c37307612286450806d12993a2620f90d493330dc43b492a115fa34da227c44f1302116c4cc444f8886113c4c64e81883a106c3344e7da5f61fea73cc76925424db424692b69cef1b4406f95009cd316cc6f385b30b4e16b46f492d09cc301fc3344e5d877e437272dd1b1098a414a172c2e5289539662e496149caf0b4c12c81e69cab17b43204e5386ee5322727c3771b693936a7196809c9310740bd43598be20d6271dce3b21fa43bc1fe90e08917122c81a84bf21d5122e25e84bb207d121e2458fdf090e3faa245c48b09124362723c4af2a1a12c2722d0bd1c7f1c3c8744e3b9c7643c41ff90de9c77101c1fd90e29c6f15e42db4e338fea167a715c5ed1ca10bc601682f09c270dc496f87fa9c23165c3944e0f80ae45fa637d3fd18dd1a1e380870d1d56356474d46338e360d5c1a68687017a18cc1334daf8d5e37a26d6c6330d212b9e20e898086b3009c1ac4637859a12e457342e78e3218dc1734dab88da3b226d4ccf70cf634026d3c71b0d7619b26d2c5b30d7e1ca26d1c433018a28526d0c0552869367e12d8bc69b33129cb914d91868a0d346c6c5b307561cb26c3c6a70d3639126c2c7192875356638c8d589afb1c047154d598c6a136c37a4cf39d4a3a04a4c8d7098f318c47444c6f8e360d5c1a686312932099c3484c298e321bd437b84b9059a0f3a1f3cc6f19560c1463c43cfa80a4e821acc423079d093625286e083cb07f410281e5049a0f9c61494b706b11d6e6798e6908063a6a1acc35906a60d3417985530ab213b437c435980660d141a993e51afa183426a93f5094e0b140f093e51afa129c9fa893706a60d341798357068a1be425c875b1ab2195c1ac475b8e1e38ac6cc875b1b5935f649b8353069a0bcc6be83f91b46385472687190e1e1bdc37c8e770b9212e4370875b095236326bec93706a60d3417987191c9e38646d286f909721d6c6c8870f0dee3a4c2e48d6589521b826adc4ef226d33ce20284071cc930a612682051b7e1c246f243e787ce0fb461446899d621a22614c20507ce0fcc126868907ce08141f98eb104990f9e0f283e7049913a62748dc8955b37141fc8dc88dff1bfc1fe84031cc11bfe74083f91cc91a267678e528c4318841fc83ff1cd1188674284051cc113a61ff8dd287cf37241fc934d1b890d6615b8248849b081c6eb41e5840e09341ac81e51d110d6612682071b0e1a340fe8e211c7e1f6c02688030e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x34e61168d389b2f08ac20d8c0295cf3474632867b1a552ab66d48c48935f0794703822b1d8926a6016899d8fa21e0417886db03a1264e12c8bc692f7030439c496983ca1c641a283530bfa25a4b1d4975806201440b4806692bb19dc6458de092a70cf41d2493f88a24a1248ec38506c615ac0c787692d824b72186c30d244512b623d85210959244e0058249048a01c49a1490180160e4c1098291258a56bc0c483432c62007cb6c965091c70d3c1a082c08e7308a439c48cf8016244a465c00727d9231636396849187230c4628f4108363cc2462c41f0846480a461d24f1e92107490948bb898a438245cc27d276521f61b1975490030e54099831928e91f4e40387f08d23119c141970c8bc34a6cb8d45dd8ad249ba2ebc8011051173e1af830d073d0f0e1b286e8801725ec0058f111b2d002e1e1800b0e5916562a585530b75025604d8094889f1314854400b80160f0c4d7844f078311cc39490fa804f146c74a40199f4245348df4013871e4c32005c00b06ea006497885d70bba16542f085cf2d46004c013933b0d220f0404a893e8783004c2eb8595004e4cec0058693043e0e6434883c11ed23d847b9878b1ec516560058019077f0dd4aa84095a13a423a00cc019004f002c1ba952480330f0c04a89af09ee00640134095878626bc2b4891d012a168441492a1262225744a988c312020d461c89294812b0f0c4ce89ae804f0f0427b85948017009c005401d8ed220a4b9c400b91c6025400e800b07860d441df89ae8b2b5c1c45d43bf8b9e1784370897511721b548814095878600740058532803b1f4c2be8e0d0b9e0f0c4d7856903060efc9688581087e1784371963309ee4cd42cd4019935e175c2f086f70032164c45d89a9220900661e0801d0026052c2788594801721f44c987d30786175c2e7800b00320254aa381e108e60c9c45083b30d7e585a43ec99310fa0e441e189af0fa610fc462487d93260c9c2e785e1252a0eac371887c918f4c4428094e890fb21f401388cb118e233c13990a6918b21f44628587004e232c46382731ac121f6013887c93270e3c193949526f9249636b9598922b05dc0b684f09223146c2cf48a186ee41223e9c3c3135e267445087d321e522864928665132522561178229233d0efe72e83bf112a2284556897a91430d141a686bf076122562ee85cf0cea24446d543bf8d220f041e189af0bba173c00583bf003219d404a88951d1a3b147378ea11a9e10c457348958016006404a81e5077e245444a90811cca22846a448958886114444a498183ca42041158e38922b26043328914a76b0d5c9da53eb863a4b22789c56f08f20394a964dc383ca090a348c691078626ba6b2c34725dd25a66b282c08d234fac34889690d66370a4cec99d1325370e789897a92d3264c4b4899d888626724b4d0fb0d231a4448ec58513391a469f5869112d2524c35b86b10ad21ad46e1882910664a843e5891d06f2535c1c283830702240449f895d030a084c9da92c4a9af25a41b28721073e1b44a5cc2ff1a85370e21f859b1b8625eaa4bc54509e91a46a4983730d21411e1b99046a9274fac35b85cf0bc2254c37196908d234fac35b85dd0bae532434853c3a78659ba74ace9506a9512e1ba92f0a877107420d8efca3e750ec8f9927d0e0a47b28f9c7010e1e47caa1dd1f124fe1c2493d5411864e5252a02c3830741500e867970921e526a64ae86ed13514ed60f28244a74707fc9794aad87820efc5568dd6a72b55dc6ec538f86da08b40c753838a1a168a9bec02711c54cd641492a112394bee0f28357068a09125eecbdd034d4b662809106a59b0e141b192cca52f0d94754526f86ca4d7a911d71b242b4a746bb4f139e260f041df90cf21be0fe4878520f8ad60d8cbac4d97877e365c86e4a47ae7e116c5235043a0861672900d5e901c652aa8fcc7f310590d462998350a36310bc1cf51598886168245cc51b0a1a22e2462c0271189439e2cd90e5a9ae20a2436c56b10d9435e070816291875cdc4614d618716358245dc51b0a0222ea86ac30f0dae0d94988950710ea0cc482550a78dae42d2849c4452a6141de2438fe4a0e321446bb5047862a411a829c6ed20b93c5e1b98f1688533aa432e88710fe610a27a8d0cd098a436a398c7311a253d3e14583050dda54427a6c32307653cfe1b2951c9e6f0dac96c94e69e6b13148384d439a86388a78cd2db03193c5e148831505893c361b295c89dd30a4418a838d05e53b7622193649b2f0f048768d9707f24442757cdd91d2b1ff42d14e93acea4c9c3b348cf86ee0dcc4674e819052263695094e68aab15542dc491d932654cc492491192222634332891c9223197432f89109cf3122c81c4e5b9cb6464a734c58f09d939761a8897a930f0e44a494469871e4e3a1a8c3511cd20fec72e89871b2e11a24c3c3511cd20ffc72e89870bae173c1df8f1721a539a61df8e5d0782433272ec35107ee101420083c11b2e438a6e1c3bf1b860fdc1ff92229b870f041df9201080a49124c3c351078243b41df83f721b91f562bd85b888ef17cc76e446987820efc23491f9080e47d2234c3ff07f648121a8c3c1077e370c1a887d50406261c23b91591cba483c34992030faa1acc35c8469242610c4324884e9cbb370c1df83511e1a1f5223bcdc306a20fd487743519cba) (ReplayFast.packedGroup 6 0x19dc9e884ae89af375c0238de903ca0d141a683530756135c161896909d1135e6eb8de9008e0d341a283ab09d237a41a68047068a0eac39584d700161ae46d287190e3617a432286430bc917a60f28357068a09144a18945120e251c22085f089af0d341a283ab03ca0d5c38c854b053e58ec26b80310bd205cc39586b9048a1844006800f2836042a308d42b09ad17a61a68345075613a62a9854b0e561cb435f85b689af079426b8df11c120a9c6c144d7a7160a941548d88857317ec15c446d86de2d421e6cb29191a591c67d434baa4e33ea15cc6b90cdd011e02382091bad093603380310339011e12682091b7a07fc6378055008e0ae40b695cd05cd0ae60f28db71b66377c6cd85ed00922192023cde9008e31bc0ff8dbd0aa61564a5b82b9069605b40bb8d5a85731a4c23682b886970d5c1a68c6f04d20d2c02a95cd03ca36dc69a8db31abe1a1c4bd434b80aa51c215cc69d0d463acc76284050c0a39ca126c24d1bca37a4023824d057236f40ff8dc907fe0d2c1fc8719079a1bdc37c85c909ae137c310805102da00d403344d786ae0d3413485530ab206c4276846d0b661a4c35e872d073205dc6ef8db7009a1e2ca0084d70f1e0adc42595a31cde1a046b543cd9bd2011c15c84e90b660c6c396434b8e32154c2ac86b708da3ad497b93b9289109366f480471b7a0ae41e681ff06ae0d341a5824d0bd2184435b82691d2209645e4461188da1c1c74245e983ca37e41158e8d0d7a19ca126c6eb1b7a011c6f485530ab20ffc12685e908da16cc0bb86108bd307946fd822b0bd10f361a293b5079a1af423686208c231af429884d709ea0144ae645e99aae1882126c3f91bd2011c6de81ff069618fc38084e908da16cc35b872d07321e2c765824d1ce50d2e70c83ff07f2387470a824d1af90ae66de81ff057237246db804d0dd607fc49b8dbd008e37a40f285530ab20d2c37693a119fa1f8c3f084eb0f2a20fc23694010d261adc72a8e0686971c1c6f48047196e0c6c39685b31ba50ae60f28de51b6e0ae42f685eb0bd237d43028e02857337246148d550c5e377a126c7190c120932023cdbd057200d49d6804685e352349a7949a85cf0bc46ef8dd7290e34d2023c1ff0c22082415c82f1079a0d5c1a68047049e09a4133949917ee17c41158eb91d1a38942f686a70321011e10482b905e20d2c3088035079a0b9c3ad86ff0c2a011c12b846b177608ac74640479c423864353804708663e0a30ad3490c6618c43618615155a38a2173c2e709ae2fc46ed8dcd083e34d23adcd7904562fda1a5c61104120bc41ab8553069a014c028804f036a099c6af86ff018a0d2a37fce9f1d42386c2f686a32ecd184610482b905e20f341ab8553069a1844029805500a2013c37f81b504ce1d6c12b896b0be208ac6d18e8c92d72efc4fa80a516911d6e3ad8d748c23082415c803503ca07fc1f48610921f17241ec475b9ae20ff46b746ff9c4238641fe8e1a8c2338ec17883cd06ae0d340ff86111d3e3ae4710822b0d4a18cca4c86c31d7a09a44c946339d3e3ae4352822b1c420d5c1a68d7504ce095c5e394550d8518460ff86111c36101c70e8d5927ea35f4716461185e207fc01a83cd06ae0d34308826728aa185636186150c661a1c5e38c57135e08ac21a8d788d0f15742a9854b0ab2095c69e46338be23a946cf8d708c230d5c1a694990d8609a417386110c2b361c3518ea085cf154c1a682e68c23135c6008bc704b23b14752841f1aa517c64c08ea089af079426b8d391c05135e11582291a9d0f360f28357068a090ca2993b4857308246eb82b91bd2079438d83cd2102399401685f90be23a9426b8611287a20ec3c0867503a2180c36b8ea68c2317c475284d70dfe1c6c3438ea70c0619d226bc1e5210239940168357068a087c12188210f0220eca1e86ff0eb600bc02a84d68be31abc308871b0be21744336461183ca0d5c1a28e30879b0ae46f481e506ae0d143538dc508060f3435789771c6217c62f88633001600bc1a9855900e23b6403345f1809e18ca1e6cddf05e2184c20185eb0d4e1c6c72a883b0f02284c10f86750c0626a46f042f183ca36ca173c0672d524efa15ccdc50412079417882b90c1e0b9c1e685f121023a9c49a86870dfd17c600583cd0d46079438d87190836100c677893512d61b0c70485e50c5e1c0470543cd801607941ab8345048a1c6c38c8dff1d3e08ac20d86a517e2300448783f50d8631e42f242e7801607941ab8345048a1c6c38c86110bca0b9c6ff8e9f0456106c48742e78382185430c85f11c36106c4b542b984120bc40f28357068a09141e682b90c2a18642f8899d08362fc41158e0b05ce37b24ceceab05ce386a2f8c4030dfe1d6c6ac8eaa879b07941ab8345048a08246ff8d971d3d0ae62f881e506ae0d1412286a305720fe42019081130200b4410877f0f061a3442183cd084635249f98d71030207fc70d43cd9302508c0ff8cf30302386a15cc6a30be2079449a9081083607943209315107600ac3e88d83079a0ae42428676926b1a8c2f8802d045656aa178c1e51d42380c75c86a7005a17e4201899d1b5250b441d87d10f020bc40e88485126936a630a8619222a0b9c712499d80163ae40f2871b0e32183c763899d0c2218642f281c11c4926760f28e030bf200b4a16899d1075)) (q (ReplayFast.packedGroup 6 0x92e46f824b05910bf60e281bf1b91092e2f185d90dea269412581c1038a06fc17f8313061e0bd445f8e2f129d092e2bb81c3037e229c49082fd0ed24a8469b87fb262201fc32b824b129d0bf61b181c1038a1d7c3e18d77073e23f41bf94e305fa22fc08b850902c9229e2bb8969114d0b262f185d90dea237c1b181c5037e26944ac8e390aee0e04376887d2e4e384c70c87c30da21b5c3b4894f26da037c1648379124208bc8454e3986122562125c379049538c62b786d509fa5cca717c33d1b9138b62b48e2986ca0c3c83893109c4b15a470d8e21a646563a6f6c5012dc136d66da8efd1b6736cc6f68eea9c3b0a2cb3e4e1b8ad256fa70cd60d073d1c5628486ed0e2936260938d889beb0d8c1cf87c30ed222fcaf589a09ba714344a34da9870a0e0447545b58b1e14842da497b8b0e146c46ac5690b3d22de9b6825f81be4a9a12dc25f04b6451a455c50f128d0b561c096ce816b02d445588b6816b37d446a8948812336a405a8091071e0e341c8833d0bb2004400d85e3038a06fc37b8921127625ec16a814b0646372616081012ba90b560e0832105a925ee13988a685ab372416a897b209d0b5616c82d5228937268c282d520ad36a6048838d12b102d6048839111fa02441c7838d0722070400881bf002e253c4908959127636a419380b5114e028c1398f7d1f163e4c1688f5b054605a47aa4da981220e3c49d8921041e253c1b3838d12b20a2c0bf837f117e046c6d48dc901363aea6e4c38f12760e344ac88bf0236006c00883910296070481682571eb136a61c68959117e046c00d80110722052c81748cd8b0e56d2457c6790032096c12c8f908eaf1b5c4a74091808e0244004801100cd024619380908573122c72d409192420eac15c837306ee178cb3b963b001206fc00b8757119a1b5c0488da88eaf253c00481bf002e02446d488af01061d5a6d4cda9045e08b48964da99e1e08ac79149078dae36a215cc0bf05724bb21d4d131230208a479542b986ee0dcc2e880090036178c15c83a9275e241c3718dc88573002400b967701220ae2483c37706e6002400d83a9275e38644838dd30cd138662e885e30dc606fc9f04dc9837e372215cc5df07660ae42f181bf1dfa43148438db52c76241c15291129c2b070c0e283752e065bfc1ad48af8dae2222455c8af01ce22aa46ac0e111a9382e43888750f361f2cb148333073923ee1d18d77050623ea704c5df0ba20df4703c66d2e05380e3ec96449bff0294a2e4dfb8bb200449a44df9870a23f26fac0e301ca23326f8c56d082251fa6f6c22b1ddd1d5e77582a51de103b63ab80ec9bcb15a4ac74de18dae241a6edc5870b1a347a6e9c5df0ba206fc33a8db49b934f844664abd957a0e8a6dfc1c1038659dc35682689b6b36cc8438229216136ce117822d20f136ae19e82f29b531b544a442df85160b7a52ac44529e92936230954f14991186231846114a936960f68fce9b47021c0428aee9b3f07941ab93b504861abc37f4d9b981e2bbca938a889b2f003400180929b234c3c9b64d8d824e0c1437683892571362627e95ee8fbf1f7c0d24d8782024a9a162c29106320b126c1c575010a5c9a6c0c3df298d35f686490c10e0e430a6bcc4270a8212426bac38304e25ae26b9c38504ee562cada4d71872e4a326b7ce931a6510f62c4844d07be10f26b6c4630b4535ae2b3845d2eb1356e08e85032dc1035606a83a49ab319946794c01872e30026abd29d26b5354e138886a9aa317f49924d4f8a06167a689c3770af6528c68983a49a934aa4aec871a9a83160c4a34d3f88ba168a69ec07f019534e62818d689a5f51bc003946c9a275d4c4bb8e0499e70d94a8c83a099df0d8c0418e832e512606ab489811aa131e628a83132eb531be06f876926d930a694d85a498031644946800b03612ab69b881a4935f0c4c1b2922293531da4950936d25961c824cec363062657ccaf449938dae0c3cb994981900e1dda11ec23d04820d6a16ac2d505a2452a4bdd05705a641324bbc071006e002a4b5d2a9067a066a4b4c27d282e55c24aec05b2695251e2b2859e80d74db40358d36928b0d94a6a885190a23c324a1c58f28bd186e30d8e56926f193c03a84148017002c955483f8016393a3f1c00b1ad904f6005813c8bdf002c2f747e180163a2a059c00b01651e560058f868eb7002ca9c472f80161cba38dc00b1b691bfe0058d3e8d13002c6b94687801654a2337c00b1cd918ce005958c8be3002c99945e580164ec22acc00b2739135e00585e4803f002c00f4435a692174c20a443188623f342199238886310c421a8fb8886f1ca468943e79c8a438a173c4a71f51011e2f8863307ce011c26b855927fa18ec0f2834506a6014c3438173058219bc6d98dbf1b020b9c15193c7086d1a1e029863309ae18ec33795cd05cd19be1f3866e85cf0b9c6de46339bd2011c26b8559068a0d346c686328cdf1c6c6d643e79bd2011c2ac84d703ca0d141a6835300a6364431983ab0e5a50ac16083e70a4e25721f3c05303ca0d5c1a2806703da00bc1f382431be238bc6a0822917ed18ce9fe8dc907fa373221bcc891b92377c21b8d5e8c4315bca964611806a0f5a2acc5f109ae011c30887190aa615647e886888c2b03540b480311a5d18469fe85f189ae18ec02381e5041517a6a5b84ec89d3) (q (ReplayFast.packedGroup 6 0x1894235877f0f9e20e432086930d46445430290db005a284c5b181d1043e121436c93ff223d11ae346946928663dda012c62508d63ddc012910f0bda3944261883928d23c02012c46b1eee0094780802f28d21dfc99690db28a6445410485f308ee08ac8648029039a3fb4152913b223d009683e911b0c4a01340e3807f04521854012877f0d1a07a4127868b048e2fd43599122804b0094313847728fa445488f86ad2565185631284c3221e189c72490db0bfe5032261c6a711cd07ae0f58fed136e4fbc3bf8787220a1f6c3eb93a116c612e4242816f0a5d07ae312804d0c2a1e343ee81eb0c6e4e821e7d0eb041240fc2fc81e31bc6432417c8825260a0b443c683cf145e1f443c084c109862d8c70b8e3f28ce111c6f847138e264412475c713219123a6001934a90bb15a436b885d26210546003800302a123261b7827f2dae1c8a457c2131a8d22b61b1935e914f0c3c12848a386c61f043e1929b0ed216940ad818c912b225478e42c988a20b2211ec1e5047922461c48d88861b0d7c186488d830a3422175c34705d51dee13a877a8b6b15e42da48898a42250a443c3752c6d12b62bc84ac85fb0d2417e42e187260b82436d375262500fe995803e8e3f0d9c38f4845861654ea3adc58910891ce61b78e7e8cdb3834acd42af83ca0aba2ecc32519f10bf61ab875a85ab0a6436742a1861e2af212ac385117109468d8859e83871ae41d39676812b248416a8095038507164578fd504ae45da04ac3752e06177c2e8866d127607042ec83912d1e0714357809511e9071685182571ef1070e49081c3037e0714b81824725220df44a7807f0e72237a0e2c2d5124225940e2833d06fe195c004801104a224c41b285730e4621d43e5839f05fe0c3c03382fd124d0946004801104ee22441b285730e4621d43e5839f05fe019c18782fd1111071632b8255038a17641be8250838b07140e180bf1262011c446835b06fa232212ac255127221b4443425584ee09e445142518706237c1b1817d0cae07040df87fb1c2621a443982ff0e8238bc9b6894f05420a8c3dc825104aa449c3579124911b221c04286688f2b0bfc82545d98cae02fc97681c11b6e37a412c86af1bb90b5616a85d912c91ce62bb964f1a6d176649081c10026229c97d83751b5e241a16ac92105aa176418988be8bb317640c58009038606fc00b8739067a576a39cc5d90316093c0e081c304d2177c2e881bf2c6a091c33686930d5a1abc3589111211a3c0c87d80c70e7117662ef85d90ba207040e185e3038a237c0c1837d2e0619b444682691b5e1e52446c8df06fa5c0c32b8393072e22341b288fc911b22b447788eb1e1a15ccad987c285ab24840e281bf05aa245c46f83630fb21f0c47482ff1c06223414188fb1a8a255a446c31f1119245e0df85d10382070c2f19635048e090c19e837904d2564c4a786af122e05c437193e085ab0d9416a492b864a0bf216ac37d2e06177c2e8866d06fa5c0c32b82d5033e564c1c988fd05fe0bf44a048fd9aee1f0c4c792a112910b5649581c511fa35140cc895905aa26824a4c5732d3524ae17f88fd122f0e5c6df49078bbe17447034881812a220247acf7304b23d821f8c0492802446c1f8910a91d317642e886472ced22de70a8090855b0c0414582ac916716149b040c386c60e142c3920f0742030cac048a7871e3852440cf611ee609647b1486d850609ec49542c984e6029c436424b86d234ca0b5c49b2735043629295b8816b1ac4135401b8012006c125816b059214840868881016a148448385d10bc61b847f5488182d6092c164852112923372164c16b0496237c47a88b711d20b24453892085930b24189830911650b260e081bf122e0b2419e95e1130622044d24cdd8ba2002400d85e3037e0434acb4917872a337245bc16b0496237c2e880090036178c45b88f51c5e237a47ac16b0496237c2e880090036178c45b88df049605ac48b88f50b1e252423d84ef13070e046fc814712b1252617f816b11be1744004801b0bc604343708da5114e366a48bc2ff06c60e7c70c87c30da21da49b680df254e37d212fc6d104bd23d62ec85e30dee0c5c474c16b0496237c2e880090036178c45bc6e302164a9c6e4416b8496237c2ec85e3116e05ac18c88e90dee14946fd894291d3092c45b88df02d60c6447482ff06c617442f186e111ea15dc1cf87c30ed2063406f8da5122e3b4c4c148f591be092c45b816b05fe0c64b6788e986fe55fc6d4416b85fe17442f186e302d6241c1b188e91c320dfc1c2957f11e923a61b18e192c8e0dfc1c2957f11d105ae292858f254e05ac6fd94fa916f17442f18ddf0dc6092c46f8e45116e378472b950101be4a9c4a49647129d252618789489caf092c6ef85d10bc61b8c00489071c9f15e41ec84ac9bc315dc1b181bf073e386470997270f8608b43ec8de092830c3c1848940916f22dc722c37f070a55fc47e48b78aee17442f186e306c60e84b0787c3120e1da445b4ddf9bbe070412582fd067a5bdcabf8da911be06fc4d24ddf84960bf419e957f06f222024d2c57706c60e844d2960e9bbb070c0e28ddd1bbe0d6a71cc7d90ee938be1bc82c89b93241c05a95009b4b07140df94308aab15342aa4c6f862e36924d2c6d10f8631bc1634881ab262202164c1c5037e0b0e1618e770581) (ReplayFast.packedGroup 6 0x1df40d248df820e4a9a469c7c1117f0c4cb75479782fe0ef41dd858b0a121e5c4078838916f0a0c2b9865d19e522ae36a960e892f0edc1de83bb0ade1b5424b48958aee15cc469486587720eec21c80a511511fee32e87fa9097532c3b548418cba3ac241fc3b7077a1b542b793891a7520ee1b295bf0e0a35da247c6d50ade123a41cc3bd0772047426448198b2653ea24cc373273d125624a853709311f8e3f180a701462e9a3f1cc57014a2daa3f0d3231c351f7628d970c8fb7084c19f8297048a4bac3ebc039003d1f4655b96ef1665092e3fe824a85bf389ca6d82de8f9f0eec1de87968f3b143ca73862110e614f43fa88aa8f1f069c3bc875301951e1e184830b060a2a523abc365210656fa261cf451129005e00b84c28e5f164409e81b08e37168c2d085870a1a2eb2389c273041e4b1c3ce87388e1f12fc25d90588dc7007c0858111011a5ab2345c37d03351a2682c905d0976416a343c02f009e4edc11495cc80130024600467580123522338c0091a2519be00489008c6f0024489400b8012002a319c009107d04f6004813c8bdf00242f7461780121f82059c009016517c6004872e8bc7002438d45df80121a1a2e8c0090cdd135e004863285c700242f8422980121a220e1c00909ad007e004801e837f15140d840958ad2024628b85850892439a00dc5972b81002600d8091012a0b8c7068009062e259445f8959128a268204ac5d10bc61b8c3ab85df0ba206fc85a9089012a08ac10f8675222507062bd9534812302447048091043e02541ba97031b7a42e40e188b6803707040df801b01220dd410f9703012a36f485c88b7074e082c35c89068037237c114801b12c908a60df872d2172423404a8229045619a230ac6ed004917ae6ab8fa4898750ec7794017a80650ec74440118626362a004c5d1001200442f180170dc21f8c66e44778b0e35ca235c569127d10662c680a52d5d0fc62b494e929cd0d66145873485c70dec49541f9861e3cfa0f5c56919e5073e23d852109dd06060eb8e7082f700cc10540258832443c0e790db02f6100c87c83f921d6515c88d8181080a4414012908b216e1a740f5878f1096448ca41911503fa428412c867e83d7106488781cf21b605ec1fc90eb004a422c85b9457080a44140f584dd207e0fc40fe90a083d7106488781cf21b605ec1fc913721d500960fc90c902f6073c86d8419221e0fe48758181080a4414012816f02e640fc7f6936f0efe1a34a2781ea804b05ec0e790db0832443c1fc90eb00aa573478090b70832443c0e790db02f60fe48759457223617ac34e802483f3106488781cf21b605ec1fc90eb28ae446c02a8405220a17ac0bb95cd216e3c0434e820521160096a33802504521e0c85087ab0c7223941658f7683c7369c0d841818832443c30c81ea82f7078c0bd90a1030243ac85b8419221e185c0e790db03fa422c49a911503fe4324387911f224607e441d8e2b290643e20fcc7d10f022d8c5098485043e13ca0f1c419221e05ec850910503fe23aa0c0c1eb02f707e488a8419221e073c86d85eb03c6422c85b817b21d6355488d818121f21ac410284752192448c2d98712830310648878619039e436c2f58e510d4e20e4725846b1e0105ee85b817b03023dda0bdc1cf21b6106488785eb008a21940bd418180aa078c84590b70066106488781cf21b617aca4c911b10ca50f4024883b207e1f441f6910505c6060403341f983c6422c01981bf0832443c30c81cf21b617ac23b8641107620e43e8868d06b23c0410290b7219250cc0fc8f77207e25dca368fed0f9a441223bc419221e1a8c85b442182de34ba20cc203083242820f4c05703d2581220cc2070841073e0e78419221e00f47c0442183c6422a20cc1cf290a073c89d911f0e1a44120e7c1cf216d07ae9fe90a083d302e40d58b42839f4d348458025214207a48878fed0052181488a86a308ee1e0441d81e9221e07fc86481eb0c2e39541ff81ce879f11dc115867083d74ff487541e983d24d3484541e983c6080c85041e3804a42da0e7d10527ea1c3c88f418182d23fb2012c02521d6060486d8867221e17b4a2b86052236445412c869d0456073c7bb94330f1a1e3c42087810f56508c23b81cd050a15cc01490d4839f0094875818121b600d448782ca830306047bb802d004a43aca399457221e446c0e788210efe1e04346883b07e250f481f840507da44120e7c21f04524fcc7804181804a43ac02a81c703c601140c08f01005e515c88d8789221e0fa448591048303011401290eb293e1dfc346940102f7515c88d4025804a05ec312804d039e436c01683f507ee43e48828209219206043c6878108ee284ca3b9115043e447c35d8e59256506060f48181289e093c7bb903f03a3013ca22946c839f3fc40bd402582f6189402681c7004a43e40e890db0c0a520488a82471e0236cc0e789fd0efe1a34a0081e9223609ec35a8bf483a305ec1ee83cf03d60824864417ba21e17b42618d550c4a378c0e8948d11ce1dfc3c386a30d1a1f6c3eb911528664d9c9d086050b12436c0bd8b630842106452a84791031130e8878625038e078c1fc83ff21b644140e8803507d25234027877f1eee1a340c041d1a21e071c0f18f0103a20fe41ff90db220a00bc1f48d9727ce523c2be837d094e0e920e8cf010bda)))) (q (q (ReplayFast.packedGroup 6 0xcd44cf479782fe410a2c4c45d076e0eec03f85888ecb0ebc2b4857313110cd619a894a8ae31fc4403848e8a5717bc248449782fe0eec1de85692089102e1cb80b303590cd62b78948820b230408288e0865f0ef41dd859f066a209c19787bc820b14ac2048583081612e40828967076e0ef41dd856906ca411419a84971b82373c0ac84a71afd11162b48e2126210cd61de83bb04a20cd4822410586ee047408b8105074a15f40dfc49111ed041608e8583076e0eec08288f711e215f42b3931d00fe11142c44105822e0474082811f280e15c431989a2820b0ddc082803711ee066c1c881be8b13167c8fc84268ae3045c007805b00b215c40888ee912a915c61db83b9219a129c870452b8812160c1dc83bd09924c7c415859f0ace2642288c2e30f4d13ee1bb83910ce9125e1d7852b1b9d12461c881bf28a111161d788f9088623ca205c3af135a160c205894688530ebc41f8962881722544144409935a0ebe20583af0eca236c20488e10af65294a28807f01be26441db83bd07761242205c51108110ebe21484450b16125c27d83af023a23021d7c8db088a125c2c584fb024e256c1c68117081215c40be840b063a0ebc19f858905ed13ee204857102fa203a24bc4fd08111116204849711da13f42224497881213ec47f84458eca236c20483b907763814ba9809b022e34c44cd440b8eca125c46d84090816269c4bc88e111ce13eca68844510c9125e46d8409031615eca2880df085223bc0bf858b092d1d964bc899b088226422c4c6eb0fa5111695087e688131d944b38445134623842bc84090b12149c46084f702fa25e420589a70aee1e5c47f8d4d0fca26c22c4c17d12f2102c4d385bd11ce266c28285770b11102620589a712f214143ea88c10a4e10fc0be8577081223fc6ea88e70fcb16244cd44098816269c4bc8505076e0ef41dc83bb0b16203c3e987bd024e1f944ad886508120c74473870923cd1f563ea891912f11f562058157087e169c40487e5264e226c166887913361f5447f480992f2102c4d38507087e255a3e9c3bd07722592222c4291346062c6fe8e0d088a239c47788c112f2254428283110c7e1b5c2c58839102a1c5a222cdfd06ee15ec0c583b9077611142dc85bd11de23044bc8581087e141c41c899b10261cfc21c80ab299224f2222ce0d1bfa15eca28818b08160edc1dc84a9094e23bc4608951023a1b5c831946523f910a64d3840b885214844d1840b085213dc47e440b9322102c21f884111b6163c43d84450af6352c452440b8852148427b83b70772212c3e988d711a2123c40487e908151f4e42088db0852148427b83b7077a0eec2bd94a528a201fc06f8899092315b421387d3092121961db83b91261212e44988418852148427b8841109621944c289570fce2256402848e90cb212c42088db0852148427b83b7077621944ab87e70fde225446b94a500fe15cc2134895876e0eec0428575084d219621484f710ca202424748659096210421484f70fd2255a425c84111b610a4292852109ee0edc1dd896d116a25cc2b6884b091e234440488eb29492106420893512d9210622c844d12fd123e1db83bd091d1f562c6886488531d944b3858f076e2644420857b294a1f542db807f0e4e10fc4738979085218fc1b5891312a2147496088c090830edc4c889410e4e225449188dd1082238246ec8a511ba0edc1dd8ecc92834374a5e8610924726444918459126b111c4b849239322111421f88a50e4e16f248cc3b70772055c28e893492270edc1dc894091d71fcc03f842691cf1c9c4d848db8eca259a407c3bd0772203a44dc913134d1d963b289908b130ef41dd889b0b121ef43f2425fa5421da49b6825f256d226e1db83b90c7e112c20441cf8b1e073a447c0470ac121e6460899b12b625e4ac48395134e16241de83b90776141c4ab87e5264e203421c8c4709911fae1f5934b0b92000c1ec476590f224643b289790fd64f5c4d3899b0a0a110487747eb887e22a447f899b070a1faa43cc92312f214743b289190b22248c71b8879118210fc4bc88eb1286141446d933711cd21e62c8888f0a3a141443c889b1287560c09a93fb08f6215e42b84ec924725e4454876512322564470899b2b5a248c99b8942923324644d1400986fa4a3c04683a5011e002248cc919107d254e1eb9385000650d24a4c3b7077a539c36d938892870edc1dc8935a1a224ec87049198a22268a473c89b123256b44ca47eb814a239a288c51112f11d964a1897711c215ec4a489a712f213dc29388c1126a0c4c47f8591115211644ab87eb0eca577c627811701be254c0d8497792f2256445449658f9e52424acc45911d5255e1db83b90815253e0c183a50336518c25145cb8b9610524a4c521128713dc41f89a29283434487e93e321c124ee01a893980aa019a49ac58b10720454b8d49318c7e1022495c3131ace53fcaef4927800a0f62474c8e907ad111622b844490830edc1dd8840888b11144b84921850653c248bc3131b05244e4ad89078df21852480c3092d9d203e3e7880f099110b643887f30859212e2bb83b7077a1b544258d9491fb15dc1db83bd29a21b549c448ef91de23fa47dc7272cdd23d62c8857b0b7523be33888e091d70edc1dd93550aea3a5a473c3b9077616349a081a691cb05fc1de83bb0a86) (ReplayFast.packedGroup 6 0xa5c354872709322344a588c9306e65322468c6a9052e2d0424c8a632bc602143b6875311a22ec468e80a5088e032a468ca632bc61db43f98085071e1c9c2c89753022e59bca6492c9012e0dcc17f88d101c23b8c6c8810f09ee5302468cc99258e2f4a24ccd110e4e298caf18767253612647698bb1182a2344372c3752cc5126653180850e4e06142c883911c0a5d4cb3780971a6a4e4c002807726ea12643728ee301c23292468c8d111ba16346298cbd07163dea470cb672bf22e8a46ed5b526d230b200bc0172805236e2c680a51add1aa65318b411a565904688432d8cba117c13d92a50d520cb419592ac82130de475681d302124ef246bd28b1a6d204e14b8a631026339c46b833501761c9c5d888d11ef1235e14b88d7176252941c7807f14c634ac6888d1d0ae619742c680a52b5a478c60a87ed04264c9caff867914a9235e5318bb1017602f45738f7311a3028c0528c529193523c9a98196918343742d990d09133028c066874d0e9e4a6c3f794d32b69204e4098296893b373487b849d0ced21961bd872e902719c467347458cf6029c3a242979a522b1444c881310ca0a5c4258a6291534c0c632429794c622a453188c1182a0e5c2b4818506fa084c44f882910664a843e5969b1e1a195c97592fb198e023c1ad8d47052e02ca460c36514c615a444d8c651a3a0e0c45948b587063192432c86519cd22a613e8542914b02f4573911c913321945318899155229cc4528a8d157255ec2358a8510524a8497c92e106f22a62452c56926061f243fa893f157122664328a6311322d044528d1d08d620a43b492f906aa0de465248a58ad2339c63293030f921fd444fc93f1a39226e13b8c64913321e45a0486590ca34a244bccc50df22256b168024912719dc8814883a5f220a4235487b9d46578c5fe48799a3a55ec60a486d8cee46ba432c81314c62b142b483910a36344422e85a310524a8498892951949212e2288d1c907f4c445e9433b88d6347212ec25d0675204e5318813107e2b0c6728baf00da328c1c285cf0f824a6c99e8d1a90830c1c9d2483f8ad2298c5d8883f2eae347241fc81319cd20562be868a88ef0d9423b40c3923a030c06080c72d95204e694881317622054562483da5c2329241cd3111615207697c88289027298c5628bb118ca204c46648158ad2146cb9b897b198e20a418d92a1262258946524813a536209c4bd480f8ad243944bd480ba62230820fcc6d703f120261878f368fe30e5c6b881b1025602ca397c57b29460e9401b872e8fcb0deca51857b1cea040c397941910da4d5a397c3950e5e01c494647db8bbe1f6a3eec38d063652523eac58d0cf602ac9ad933f14a91ed63da936885870de40e9829105851f4e29691068f9f145cb6288728f77074c3ec454386261f72264c31304a110bea6a93231ba510263e0882710d20e7c46a87111c350ef6184825087770e1413896f526b50ee62e895fe866b1c9c729423380fe08ca0bec42f2ea9041608283b912ce0d8c204856b02fa0ef41dd899109920cd420444c98f7a1d9c41388691a6e2bf42d043b98992150c47f8df3134e0ee408284090ad605f41de83bb0a024112264c40909921024082856b077a0eec0be83352089150e2048587020a15ac0be83bd07760dc42a187bb0f9e1dc44398829031e168457e899087730ee42044797862a58923b2c363024e162c3ef46ef870659ea348c0e106224b3a320c80b2c150ebe1c296ce820b0ebc08289ac8b8b01940968063003d170e08d88628b8312fc8ff41b58b26135c0da42ada5a60ab2082c10511c116261af97548ae347e404c448f83320cf4abf4105820a123c264c51b0a2e22d224bc65f119112462c3856906ca0e142d083a1018a069a247c105091e14344d1448f9bfa259c0cc835d01fa15a427b83bd0776123c0bf8587070a23943de81170f825b8c0bc448f83320cf4247957f11fd0ee62c183b8891f14044d3442d80e2013c017801e8853164c23d857d030606bc954896b09ae0d34a2041bfa1ca167a082c10511c206fc4d344278b0a3b720dfc409037e23fc2c988a9084e259c27d89a3091e201441485a308ba2642213c83f084e268c7068950884f15a42e285c30b821b5c4c9830f26221d5c377869110de21cc40e873d0fea20f438b85a308c619021dcc58513290edea9982712d390cd62c2899a865f120409f80f522a506fe2c38496833b161421c410591c204143b28335037e06742c1832f112613241db83bb0b364d9441483b911050cbe2c18765076e0eec197895f08ba166c9b2882912120ee63f7837d2ab6109a197c583077a0ee446a832f104e20a440692a1098e1c1470d419d837e0cd43b283af113e26241d789630852267c2be819d085a199499b891a885b0edc1dd842d2d3506761d7807f010e06741be891a837f0cd43b283af076e0eec0ca807f037e227c4c484910fa6109a248c3af1bfa15c44cf41bf866a06546fe8765037e124444984170993110c44b44918eca1324248845112fd12462c183bd077612443cb88f0892351442a283b9077612441c892a9022e026c698897e8993160c2c48194837f160c03f83b7077a0ee41dd8899130a117421387ed101a1ef4264817f022e06fa3e9c447132d0cd607d80fd075e0cd407e80f90eca0edc1de83bb0b0641141eb8dc0866b)) (q (ReplayFast.packedGroup 6 0x1e7c05041e386c220a441987990f96028605083332e69028604386610469008e2c280a70cf62952000c0230002298c09580a103c609745318023014230541408d2a83c7078c60a40ed872654fa050c00101420dd4aa8812b004600040508a6301da097639394be81db319413d8d2a81430cec673825d14c62d0405080ed0eea38e495081d310790976000812b04ba0e5c72694e319ce0cec0128b410d52298c2f58d1086770974095800114c65584004933711de0cec67395bf10d24a6c05080ec8bd715dc9aa8d830ee21c1443a95be870f0a2c182951a825734a4531800102560e1c46b883f0a570ddcaa843879a520e1c095800114c614acaa283751a3a220c38c452b870e04ac0008a6328962ec46328b41119a21ec3dd8774870f34a4000812b06ea5544095838714c60004095884b1bfa14ac44b8d1c870f0e1c000412b8256008c53185eb19ce09f45ab8c11180a15a4bab45eb84ba04ac5318ce706ca17ac5d78d0d070a01b46518d1b0b1a029499e877925361cfc3e096750cf25a0c6628301073d17ae5318ce7025615a40509725109616842f588268257298c0958d29168215a444f88290ed2578c68847198ad22cd441c9323127d04ae0118a630256078e13e8ce68257000412e8c1501df0e5c109837d11da03bc20580b30bde579495440ef825603bc0f1425d8046298c44d8ce68047097438c802303161f841c7880b0e4e59bc475487980a20552405c0230316298c43c80970ce6202c6878ed31825202e0c588a510163c8243cc71911ce1f82409cd9722fd1f8612e87190fc21c9c85c47e18046298c4098d2b0fc2117c688481394c6235c38c944b00011f862bb8c651a222ec432e881280472d0412e8719000255846fe80228e3309740008a6319ce1c643f080a110f11f86a7186a910f11c66673800104ba1f84531889901422d04ab08719266e0cec477960e913323940048b408fc3298c67387e1116a21e6a788d108fc3339c12e80011682298c3f08bb111a24a7445447e1aac222d42c894e30fc20cec4778f3f03f20c2463947e18332559c2f8c33d2b3d0cee2b785731a0d0a9e22f889884bb0a9c1cc825c854f34a4673836514c615a415397250142212c9b042a799ce298c19d80010be22d0415388788be323942b485f1266e227c3f088ef994a1b6c69142a78ad22d0468e893f105220cc3b492a125f21f2c9b68e1b06f20e8c1538ca4867734a46738a6311521f243fa833a91db0df4b5548e59a3a3054ad68d1091af3054688955718c9225e2c28ca52de20fc4691452b81f2551c07d808d0a5509760008a6304ba339c46b806d1946239460888972c7e2cfa44bc8a1112d239646b800106ea239246bc00111ce235c531883f8ad20e3c977889f10521da495088391d4620fa475ca63012e229479248d7871e37f497780238046235a473c3bf0001235e6fe88d68b8f1b2c2b041098212171a470c5690b422366991953290f715a45d88ca52c962332389c769253109760008a6310f61c4c12e88e111b2318c6868b3f175e0e2c1b894df1a35236653188d91a21238612e800114c637f41c3806d2c32235e33b90b4870f0e1c531474186de10ba1c3c5691bfa2ec463280a307165bc4442425d8002298c470825d00da343459f964919450976531825d012e2294777425d87220dd4b38904925de34446dc845d21561adc8598c651682331c6528371010a578c46b838705161d0412e48e191c20002472d049112d23866fe839125de19dc01190b491b311745d88b4118ca021405188d6914b2294043808515d522965fe8083165d1c4e66a8a6319ca117461d8713114a2c72389c71317d211742b4933719c2168c414882d25421d4c9888c812a8e01fcafc8cda8e271c4c66d48a5810a235c0538cda8e87161c3a188cc90f71ca4452483581f605e2405c65d0cbe2ff207cc0f9011e06523f2c30b20b91266052858d2795000656280010932298c38ccd1128163052076c0ed17611aa61c08cc6820b1c648b84001893200040508a631762041446945eb820a2ec214bc0a5088e1e3a082d29b01db4cf468e40a1870a2ec2000c0010932298c14b80a100122d040768381198e52c465c8ca481db245c68840a1852e000435480098af60022040c7330efd000624c8a63052e0004040887b0eda1da43f987c301424c0c62640a18dde314c9638bc281030a5c24c800114c60204050827701da09dca058b570bd63012035c10500d51cce08287328b8f04142e34737820a20d2084c1050e6d02060008d1114c615cca058aeb17860e0c13b81f90fca2f4a000c0011a2215dc0c58a6306ca4d54042876d0ee21fcc43a86ef18a6478ca6a8657256e202c62d86d1021100065318001014209dc04080ed973617ac68140a191ce0d945b38c53267a0c4c90a408184ee4c0c3e087c725361d4c05088d10101028656c85eb166902062b988e711c20c4cb6781f900fe2eac4e08b788003298c4728c6500023442011c6d51a45000608293030f8a1d843e387530ae609dcb0788eb11b22c9c18981f90daa24ac22c8c4f185e033c069802301020284076800091d74a3c03f8c2f19f9239e1c2838316cd23961c1838115f630b41be872e865b029c33d832c893312645624813810a226224cc8130932339a46ec31b2cc60cfc6c948d198ca4d6c68e44999682) (q (ReplayFast.packedGroup 6 0xc3c28b858504a20e04b2d40c3807e20640e4845108c633345c880c31649072601f81c910ae161c478856b0b4220a4950842891e32c0c47b8b1890af072440c8b8c839300fc42b8385018623c42d18e631066072458448f181860e1428b8b25160a4cf494e962090af215c2cb803f103223e42b588ff0b4620a43b492830e5a441c2918b7d01c223c247fc56b11fa24fc41492a125c2145c5b848fd8a2e2e4247ccacd15aa23deaac932308d5030e2b580c291e709dc5b648f195765d5c53e48eb87f243b2468c0a3186d206642b847b0b2e2344291813527d252dc40c48d18e5a234242bc7170b2e19dc42b875911cf1cb4890485790ae13dc2d18829254215a4adf8d3b11af1b5c65048578b2e11bc01f85970e5a235c92b4467826a164c42b93e888c31144230846719e92396b10887d139d235e28b83cc807300e49db48d1ab120ca43c390ca9153234453043d3a54222a41e948d193be591c51548bf92de276c4e280e1144d22d65168a1f13ce22ce1c2962091534e5cadf48a5ad8626fa44fc3132d7d226e1be83a49077161cb6446518ca2205603c84148f0f20ec3c3881490771e1c41d48998652432a44bc1d32521220e2c38b9690770c4c1878a92902b2a7c1888c6c8eb31b5c36a8c7e89af146c4da43d3947e539c51042398b0a297201fc2391b6200fc04ec83b1c8500fe11c803f013a0f4cb038e0d148a220c4f943d3894229144e38a57149e28e422a83d284730274525809d007e135cac1971f0ad208e22f1c5472885135e2b487592c0e142cb8f82398b3e20a49508a451a76298201fc37d047206642cb872d013a205411c803f00b6507c0949546847300fc02d837d0bc6027428585970e5a14cc883403f813a00fc11c84d71c8636c441dd50d0c95135e2cb872d1496441a11cc4d7007f165c396809d0472148c01f88158cee20ea27ac9ef1a7627a201fc03f21ba295c53083c9149d08e627b809b0b2e02742b4853308f6383440a889704721bac27a85932c3d225e52289931455220e7168a2a907b14344f744d7813a0df426b8815107a015c2f1483d9032587a26bc5970e5a142c8834239813a045c26b82388f3b271c5308a2b01ca1e7241dd39722411e764e38a610f3a28aa11cc23913e51d6652289c714c2251451c47558de61bc4540473399be029c62044938daa124a01fc9eb007d0ace0f282b289af023426b471788c6114422e8cec89af023c26b449184261242336c015090252ba248c37d18cd116e2868d0a878b084c96b80632bce0f12197c86910e621d494d87f50f96124216ec83303931f2cb1041b98272116a094c08d0391027619785870e2e02740948e0d0ad203a42cf882910664a843e588bf1a762b02094c3850252159c55b851b1cc63412094c3850b0e5d5c094859f10661f2cb108c9c82535d5c28d8aba81d3143428d8ac0813b0cbc38b83850b0e062c2cb84b902ae23b42b4883d053e4b0407d941f2a8e1cb42a38545011a3fbc00f804102724104069888309ee55cc2cf866d013a209c414883321ba1ecc95087cb005603a43aa87590e6604a40dc81bd061220ec16e488382720154276483d86fa06641978717070a161cbab8d19193a14343fcc35f114d1c5e197858719ae159c22e85a1104e4a6c4668c4110524a842cb95bb030610a49628cb32c26337a214ccd70ace4c4464243c5811a007a197c32f078a2e3453e8b9f0a3611742b385a310524a849888b7d1c1a34ec5d643c5865e1c5c00583c52bae20f21e2c32f00161c5cac483c52b120ca42cb83132b790f1655b8ac1154a2a7422e850d06020d7c1e2400bab12164c1be818308f615f470680f71b6210a433a8e6b074a1b8c005834d00b6158427a85db882a176c2e986f68e2f562419785971556335c659845d06161c5c6718e0d065211bc85f47179556146c66b845d0b4620ac39e876110524a8441393272b1232cc18585670b2e220c64295d71096337c6208585014e1fe4b3a8ceb0cf21b5439687170e3a18ecb304883955632cc18580e502cd20f6ac4884b2da615a44418365112e143c6308d0b107a346244bd6d306ca225c62c8c310b0a0c1c128489786ca09dc981935f0f9216143fa8d3f1a09220e55d8a910b0a114413b96e890f7019ca36804f035d212e2c98397255206c409f80b2907f14345c4480b8aca159c5cc432f86fa06641978b8d173e2eb422e85670e365084414432f91da0df40cc9583107e20cc3e5880b109621ec1979547011a013c00f487b81de4c0c612484b8b2e335c22e872d08de43ea405c37d033220fc41987cb2afe0dfcb10880a907f20fc2c2893f1ba6159c685483f9a0a346422e938290170df40cc8ce319ae337c286880a907b09dc22e88b2900f177c97d442b8a1a10aa3d2c05509e1166e22a935c88b704bc00f442b88b6159c36a865d26fe21bc4388873100e1fcc3fa859b0a7e14f421587a51cbd20e66b28f089017161422183f08ff311742c280230ff254f203ec08d00fa1524345430386063872214cdb108511f8602d801e8f7713b4a5b84ee8e330df458a46a9a96e4fe2172c2e5020a174413445c38712170a330c00f000604422f5c2b51a510cee0419562846b0c4ca0b95ea83c70cc4a8d41cb8a1a302a0e4c08f003d04260e481cb021102861b084670ace021c33081e31bd614fc21587f70f96) (ReplayFast.packedGroup 6 0x186102860e8083082c0198066801700fc030800b29f900e61098040801700fc03083bf007e0184961803f00c24bcc01f800b00c2384409488f1038a00e4357801306ea0e64b8087a8838b124442541298c6e0e3c1098375266211a434186af2632091409482af2c4904a609481c48c6f02fc3ed834280c3002c01f86371be601846fe972d143a27cc48d89192d8d246e50e89f3015629723ecc7d913bd18de01f800b0c6e246c94984a10ad21e9248dc637123600fa1abd2a106ad246e1c881b50b2606141ba89872bb20eacacf88590bca1b8a31bc00b0c6e23c64e389f3119f203c51547a5938e27ccb9b8a388c6f002c01f80610b2613ec0e2c9c7145652c44ef4061801600fc31b800b007e0714b37838d072201823cec62b09d5071601f81c5001618de6f9971f2df2292c31b447388e62872030d6f900c227ca0e2c03f038a0dd43ce832103a64a5494983492e1e0914b6886b92c2d1e76005879c8e27380493346378b3e2874413929b08e729749ad89f286af541438940619472271c285973680bb018402e429d8de25a120e2c1c5001628745338a5d13e61f5452b41e9a69a36ec12241c5ab1200fc1c883750756250401f83910b26061400583750b2e06c4aec813f038a18dc2398a4d2b3e3734303835b29520a720e2c593007e0e440d88df312820d3c1ba818506ae07a200cc1c50031184e190973d25ad002e00588f088eb11d427845bfa91a184c12c8d8e877319140e1429b840a16fc1214285871a04120fac375278501060fa87a5119e0d6a005c03f00160efc01f800b00820c6c9794041807e002c2af838f04260dd42cb92f305361c5c3948041055e4f540ef83b926a1010634992f3071e084c12783750732087c49696a72722367c1ad891b2cb200944a481fb00261abc35b8637215640dc84b8041050a0b649fb494984264d4473886af2bfd24b61098375266211a435781fb04890a6e005803f1c22164c1c781b1027e261c40f92f304260dd41cc86370d5e004c38b87a88253084c0f7818102520a6c2ac403984260dd401c491b80ae4ce22afc0bf0abe1f6e32b892c8f531a4c109824f043e07ec73886bd1b7642ac84087a9219d1e9614c81f70fb51e2e36a8b768dc70abc12146a38bf6593234ecab7173e5cdc65d45f38b9a4c1a274c69d21e9139e33b8836801700fc005837507560e4405d85970e2e11bc4a18f6a896307549bc447588fe1bda230c1d311c64b5a11fc47b05aa08fc03342d5806a00c4257423f80a20154a7d423b8a3629f20c8c47f032107469fe94b705f1064637882d48017165c237803f03a2002c11f83a7064e064401f8321064e087c0ff820508c215149b5802f00ce003c02a891b0e2e5144173823a88c300fc19381ff0d26011c1ba8399043e4dac017806700aa246c38b857d129e42ac86f90970f1643d20e8c59708ea00fc193821f03a2118405d90ab1ed64dac3f1820903fe081401790f100ce1a8c02a90f328a608ea0e8c00b007e0e9c2c9898703a206c211fc00b007e0c9c2cb8532847742ac7b590972102437c4c590ce8017165c237800a842f13a4258400b807e0e9c193800b0323216405d85932bb2019a005c00b007e0c9c48d40f783ca1582005c03f06ea38443498183074e0c841938597008e25242be8db101ee002c1d2819b0dc60234237803f06420c6c1ba87a52cb2085c1ad823b047e02ec20a84e703fe082471d87172156420487985f31ed6437c84b90f104ae06424a4c03f064e165c38b846f01d243ba3d2c9750f4900e698c80390489250e4a18215814608524a1cba9014e2db20dac015000e5a2c0da4941930e00fa49ec5c91969123683b9103091a434249ad19d1262496434e925e92631a64351925a9257074ca8a92d6924701849e284f092374dac484cd972b9923fe0538ba091ef2a4405180a714f5181e1248607048508560528c5880fb085403e403f91ee00fc52248eb91d64442468c0ab10750ef6416893e812302444688b86812302940538b5e807f02441de88f91bd2379c96288f706f200fc2cb846f21f60f4c47f968710f90ef647c891b09ee00fc47b972d01220de41de971f1212167c148882710524a6c3b489232506037c495852302760c6478482f903fa0b02495c0bb1ef25274189831721950ef648d84f7007e23dc1de492393b227349ad89c8923b0de40e983172b6257c44894909ae3e5cb448443bdab125b4c1de49099212167a48dc8f711f2441c48cc517149d245e28d949c877b5cb44ef8a5d14720d8c2c283bc921320cc3e5890892270de4761490993be21f451c48ff945e115451848f98b2e1cb247bc5970e5a23c62cb846f0e2e43ea472c51b156d22d6bab8b3690af0e045c0481984ee31623e7c62b09e11626141827718d510e69508d3b167907262c28411088610e2061c2772809024601f80c32e5a072451d8a21012228f20e4c0c32e0207221e9c9d5089227620e4c03f01865cb40e48587070a168441987cb2c425cb42c385a110661f2cb65809b070a067c51288e5015622d44578a0a8393030c4f98819007e030c0e4972d0f9e16142d0882910661da41e987cb06aa11ec2c4885711e2148c23348f1ab1226f242bd60714711f3e52487cf25c1206601f80c30392288c4f285170b4620cc3e5887d2b12287a0e4d72d139e27244ea89d906be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3482183c1c9055e0d842b38a67147209fc1c0860e855f002c2b38a0918360a0c3ed87c90fea4a1c60441c98ace581c04d81c9055e09f404380a1019a34843a983bc855f150c53341c98016282460d82831291008e011801100160ac434984a103920d9418382ae8393159c127960701360abc2c2893f104e20a4416932725421d4cb3a81c90c3a146c13e91508a37247cb4d95bf0cc6196433f88490da61cda250c2b10016245c5048a3906c22442158c9710942245c00880230016164c28d893105622912498c4fb01d223642d1451b872e2f8428d830b0362168c08b95cf1055128600584a10b0a256a250c5670b4220a43b488e12e32128210dc6510436105248bd58900210c1e2c28931122e20cc1c083072095256e6048ed3166d24461c0895a802324440088a7c92bf09f41b08d6a922300440058587138e2a24214c45d11c107c634281f0804f19945ad4011804e004441492a1001628920afc393273d00462cb89110022002c2b3872d0a36441c0af8e0d0a65057e41987cb10524a840af8428922325c4413929b0b0e4da40058911122f23845f049118ace20a4950929312bd1ea64e4808913c108ee3d489d880230044013c9110b0e5c7c22e823a8023002c4148769136220cc3e588290ed2209c94d800b004e0e142d2896713be00445774027804e20a43b4800b12a1009e01388290ed2002c221845d1359009e2c388290016245c949802692ef159c33a899a847708ec2d1421b843609a2451c1ed1e0a351a01cc1e50071057e1c285cf0b0e25dc5ec415d86c6057c4518d770ece0574614415fa5060d8c451815f1aed150e13f854292ff2b547698b5292a32544590495faa664c445ec4917904e20a494d876926d22702488c5671221181e9618b0e85cb084c9a883430c0e079417247bf8ace1fd43df95428d3b109c5d4467588862ea22a5c5851811142e08d830b1559135e6ec80892b4910ae2b58b32807f15a44728b9f0b0e1a742cf8829254255649498c968047008c628803f004610acac48d050b0a15a4472859f0722164c0d8811710561d8455b96b1197510ae0118b9f0ad2008c1c5897f1a0901760558d048047260c011805d0563021c12dc56712bd017601182b1007d008e011805d001600fc4fa8a7f178e590432e8adf2e7220a4950955926fe2edc36886d517820c8423d857d020e12d2011c03f00ba096caab825b0016159c3a184d7004629e42c984fb0a361434541402389ae0ddc011859309f6306c2158c0e8047168c41393270ace1d0c5ad802316a5135e26b850b2c82146c543450b8a3629aa26bc5a3105220b43b488552bc62bb413d865d2d762b9212dc25b05633b4ca9988e110e616042c387f50b46142c26b84fb2e7226ca12dc00b14110176005805d143a2f24ad68c58836b54cc5044077810e5b9a02ec03f140e01dc02e81b50b2613ec07441b5801606d42c28931104e4a6c9ad823a836b159c12d8a230716245c41d405d86ee002c0da83910b2658240d895892832273c2a3805c836b002c50f407789ee281c0058a1f0b2600fcb048859072206d41bb8183001619d4acf93932832065403b854b02220ac4a4a4a1f8b4620a495088272536287c9ad8a25aa662d7250fca232e3e287a511c5670e86555c5a94a1fa6ca28024e7d0ef220e426485686b7139d281e00580970b2e11bc4d28ef693fb16143fe8930933725ac2d0425b8a3629ea013d2a10ed2009ca998aee804f37640138bd884b3266c12d8f9904b23e324f3d0ab21ea096484b49cf84b244024e0cb171bb22f824decb3726b62b724dac31121ad26c65ae8dd915b926b64ec8dd9140112864ef8a0909423aba4d3c9a7010a021c56f49a79af627324d2cda313be022450449a384e609ec60d49a18b0a24c24cfcc312e6e2db24cdd1a122ce095c7e2494195222aec9ad8a7c8baf05642eb491b9286246a3b2c3890ec91a1e34393f2914715ac45149318ace4562094c12912811a46352893085770da434842b385760aca41ac32310691c661928718932f13e46a044ff89fe3c4a42bc38510ad2656005800093270e4c6374991864219da371d2f304260e3c1a183750dc508861878220931f0d8470547df870a1f7a4c4c40527bd1c5618587148f0b00a43c2466f86f219ba4c3c383070a2db24c2c383143900fe4c28d05130a00fc2248cf0930b00fc4c1c455088633da4b9c56912e525e62b4897892ff314447280ab110925e61b2825092ef0d84264497386ca132628d84c892e31c5cb80496f870631424b6c56b06c609424aac30712a925ae2c28ba892cf0d8c94181591aed07ae1c181ea92cb1f2c4ab48d1871623424b1cc5128162f224afc8e12a66199429f94ac92b32fbc5908ed319ad25466ec8bee807f254401f8c510706257c55b403f92a200fc4ac8c590b0a23845e4495992b20abc52e41eb84e219940f5495f86ca256e28d83132e5d25662b3858522b220cc3e5895912af0e0c4ab4959941209dc4a4495784e24eca4aac3632c85254600583bf877e29124a7c0e318fd252e1b08d52876f0c241b283b69293150c5444941928230fc1408bb8928309ec1398bec925b5c44b898c4091e3150c55b47db95124a045f047a99da62802307c23926c1104e2099716877f31045f7955719ad0abe604940b1a090716a058bd882530a0c503827d178d) (ReplayFast.packedGroup 6 0x1f0c11287ad05551ede6c687b72d1921be2918932844b1f043e187b925420892420c33f1efd207eb0c91f08bd7055c2f5410b8006042a408c349069e0c7c17944cb88f2204426546158a4611ec30a4813867e36aa369c0e102c61b4c3ed480786da5532369c6d30eb91ed69b487b52ea21dd438188068bd714242f548078f5a0aea3cfc38110811d9637c889519911ce60d2929b0f825cd20d4c39311450456265811503511856233958289af14a40bc40f181e203fc00f4493863e597219cc52328bd06f61848764837706ec0de87b885cb29a40938a6e85c711e424941dd83ba007a170c4110ae6199413e8087258e51fc3fb83390f3e1ce2153c47b0a4215e42c8881f1ae202c442582e3257e1442124d4b50e39071e0e38ac70c2a135c124872729f90a1631b8213071e0dd41728285102657fc1708685100d092655b82a706ea1c9cb38966f069229dc4a085750eea0dc43b492a1031e01fca818248854f1c9cb37837f054d1e3e2b99512854f529403f8671054e271c48d8abb088e16343c744d78c2a2b1c26b81c690bb025c42e44d7956e135c19a872729920dcc5448a77153a199443744d789ae2ada42ec7271e05135e42e82a709ad21760cf84d7294a2aec48d807f10ba2a2454889c7088e16341bf827317b9135e5448a91138e29dc1b6866509ad2176393932889af083c13984d68cd30c6c9644615958e071c42e866915562adc2b989c71576185453e800914ee4d543b487710f8621d443e92e1154a32e454e46158cce38a43ba929b153a4a843e095bf2d361854b754669956e19a455548e186e226a2334cac710ba2a442b98383138e19a413b857b06fa22ac0fc83a51582041c54e48d183a64b5c4958e7711c5217642e8ab6916f0d0410c941a90bb21745554883ad4e5d32318c63107d521be04495dc908b15cc44147af804a4b94881870722191b8e34f910a8cd32aac53b86ef138d18c64ae823c893329c455380e7152908f631893fd04d5071e5638ab7108a2b240e3823d294a530c03f80df06ee19742b98a8906de54cc438879b2a6e2a441c793ab05fe1f7494a8aa52a262a7211eca891da629da0e3cab71592071c11e82a78ce229f20e3c1c70cba15cc24c94a500fe2a444e3827b054d126653b964113721f544e141c7893229f433881c68933084c1c7865d0ae6271cb208a77294a01fc4e3819f2bfe2aec33c8498847b271cb208a76838f4bcc17f8213071e197405f837514ee0dc43fd866910de01fc3d793190dc6090c54e81c7047a1b5c97e435986d60d62446c0d300d5220e13883831ab1212636888de908b21245638aab156e2b241b28ea910ea1f2c7608a91108a0e1453e800910bb271ca058a8890932adc53b8ac92c82271a422c8b7138d19661bc86588fb721147134715911a389a369c5372579140e376885c899315a4b4d442b876a2c1c0728b2c876b03840718c90803b15a400e415d87121bb41da401d82ba0074011842b1a221f6c41492a1088a34ec64b8e0d1a1510ae00e8cd70046007468887db10561cf42158c9702ba383468586d50e2a4a4c65d442b804600742228d1082bb00742158023003a140c599836502ba34442c187db105220cc3b492a10f965c147138b9f192e5a6cae48cbb052201fc18984c9074625bc11686d31805140e00e842b003a21244418cd716661f6c415876110524a843b4850326da4adc06f86d11e2e32ec08f96b0911b0384188930e91071f6c41487691666389c64b484980460074688484581c24c3a416ccad07be32aa1d6c34107591f6e2c18d4e825304a450d47d9862e578239bc2910e6d1e961958d328f2f110c4684737a5421da4ae347298432057a30ec61d10511b4e1bc82131b86223233fc6d11c3519660e993508c3b4a841b28e1b0e46094430ac6d10cae52e200ec023003a000428185970e5a0c562989106803b008c00e8001062a008c22e861525260d442818567082e0c84b12899f056238345d646158fba1be430a844518ed0c562b38023003a0c54000459d8002241c51c43158b06140c2cf882b0e7a1114515865907223834a4a929314c20bfc51c86ed294d0076011861d062a269422e801d16822bbc2c188e0803b007469b4315862a159c30e89950a0611742c1859d10521da42cb8729299a19fa18ac5670c3a2654281845d0b061674415876110521da4011867f062a1be4af18b170dda211418580df299a0c848ee86bd12250c5630e89950ace140c22e85830b3a20a43b4867f25420c54148891d1c46195c368871c8cff578c331c445161d18762b3802313be298c69c88290ed2376430e8a088cb3140c4f987a505621e5c50e461d93be34e441487691c4e28ac0e987d88c1f241c66045d7a52632722a1c9071701146e64e84ff1a31128637c861519650f063768b80877b047c08e8b80860f0d1c6ce42b18716356a157c585110507261c28b9e8047002c011801114ae300c4b8827d11e1008e011801119ad00fe01f8a5682bb0d8c2b58587070a05742cf82510bae5b82050ca470781008e4b88022807f300cabd8d048047008c2c9800b0022300c52b88e50ad20dbc2d188290ed24a84ab894d5166613ec6854023807e00460088023014256b44e340a180222aea011c00b151100464b882b10022159c01181c9055e0d84183827d0142332c1c093610b0a)) (q (ReplayFast.packedGroup 6 0x12e42cb8e0d0a5a0ad481c8127154908ee11d81271bd9057675b81272536209ca70958f0a6e16640ae423b916229bc28085690ff9048e25c82b5024615a4b70882905ca049c95089488247160c25c82b511a902a61648011003a258c0478a7d0152160c1b2842f158102a61b28569090a05fc1c185830a023894ac78979078655ccb7086d110520bfc13882530152048c3b48ec90e6a01ac14493c91c4629aa11bc2d319950046008800080bb0074562401180ba004423641eb88b62bba008c08f059207ac008800b0ace1e5c11d401180160b2404781eb0ace1e5c2d18a010592159c04781eb0b460044aa3807f001603ec1c5817f06460dcc10781b506de199411b423b8ace168c11d41eb801607ac00580111bfa19d441492a1144919d62b3871b08ba5c7c41e859e88db008c16489b300ba002c2368b3314ae161cada87750ed2561c601446d8016161c6fe8c030e82342a22dc743181d10264ed874113950d5e5d4867b176909466fe846d085e2e6211bc86910e21ee43cd82892b5208da02ec05d000107ae5ae8ed315b901760f58675059201744ca85670f2e2114604405d83d619d4164873700ba161c1c5836508124a6c128935b0a2e33b202ec02300ba12142b4836505920e2c2c3815708124a6c0d385a526b60d94595897d17f2223496d895680bb0174164425186f215a41b2838b0b0e22142cf8251015620a417f8357165501762b4845b071601744424737804603ac2c383651ae610bc5284675804619d42b481eb0f2a335c1648797090a0e2c0ab8b1912c21cdc3fec3710b0e2214b70859f0ffa22323cac0eb004519d6164867503d51d0e1b8842e8ceb15a466789a88b4711743a144b393f61d0451f41eb811e0b2425989b1136607ac1c185a30a2e2b444bb837906ca20a4419879506ad168e1bc836507062b744cc839f05fe0d5c41486750b4526663e187c913325b120f5c1eb16b926ce0478b9e844f25b417f82269363008c07585690706002cb6a8fa50f861f2495087f509ea26c40f5845d0a1a168a4d8c8ab173126b60558c0893530e2c4cfc8850156337a4c1c5690716161c442859f2dc202ac4148b1912c21da41b8888c92b733643a08be48a1b14345aa492986de55bc21748e39d7e169239bc517199912ce0478b8c88530d846b942c9831e3092113c37911c623520c7c2c91306023c39b82c916da10a46fe818f15be089c28b8bba844f0dc44fa85870ad2167c41487691a662ef20c7cb6d08520c8c1b98929031e13dc28b8a1102020c8cad386d12b6e4d34259418f86de161c0bf85690b3e55f44148769254236740c7872305120a441138a0d07121cd2494cdfd16da161c2b489cd12522bd42cf49299bfa0dcc2b4882710524a6c950972b0da253cc578961315f110a62c38429178227d4286842f0656398c5df44298b0e0dbc2178a170852312a164c08f16da0b244948517189124a61b28587070a102494d85a5034e10bc2b4817f0e6e055c2cf897910520bfc184876925423b244468e1b0da22bfc1bd80fb2a4203ac61542c98592145c61942c99252023c39b8b6d0b0e15a40ab859f10521da495082c915e60dc495b94d10da230e44ad837929e6309c1c496e1111a22124adcbb91da630d2164c0eb059230e44ca8a0f12b630d2446c043111a063231cc31902761bcc17c863909e1266e09383e49307002c949891692e70d9421742c996be161c16443c38ad20f0a164cc392d7a10ba047c08f059225cc61295fd188125ce164873692231754b1e42c992e60b24047891128963212488c9730592260c6f98bd9194a32744888c9693070b240478c8492e70b24498496f82f651b2406c8592e991cceaa094068a83076c9d34351aa4e28fa164c351011e57f416444c78dda28e220bc5830a0255f447242c9948a0b2420b89950ad6563c414882706f2337c39984c719660a4418c8d9c898f203499385010dda33441ef875b0a82131a164c41717de0b2466f4417abfa2c841bd8199148a335c671845d2aae105c4ca8bee92cf19ec66f4963803a2aaa4adc45d082d0d46047801d06a22aaa4a4d4d115412506231957882a70c240a94931803a2a7248bc6f9004a30c43768c649223140421348e5982a1bb45f048959a221bb465d476f8b0a2cda2eec4551649023e0478c25011e28740478963132a160c1bc85dd15fe0d942178c6103321cde00e8a908bbb14041bc8d69105220cc3e5887d1862074c39b41538dda38c2047c08f145609dc0a988330f963e920a9c08f02a609dc1c185690bba563c49f8001091e23922eec569127e2a5c28c8c8882a70e642ee899502a6030c3e487f50ad224fc584876f179d17762c18277070614042ee461d8a0200021dbc5170a1a33ea047c9110c3a0edc047800b0002160c1c18916876f22549608545256a0eda495c2711405247642c86fc912b0e0c4958271112a2474500492b8ad222ac7068a59138a24762c28972876f282451c83b714ad245e4b989c68c3b2444b968383122e26542c1861c922f0e64b6f836507060e843e192a1122d1876ac785010c39245e0da8a56922309dc1cc801a91e3131487648e59156346218ac597155e0c52471c3571051023e07d95471cea023c04685450bde58e40d748ad89f2342a451c56b1159225613b91e08a3314646b642ab87165422112c28b06ce) (q (ReplayFast.packedGroup 6 0x241a170c27111450b3e187896c84a309445308c0f1a3256b4685425184a20b3c6f985f5077d0b3e167800085a729747208a56859f13e42c1897107e20a5600d8bd9193a109c64b425186ca0944000957f0bea56241bf808f052a5c441d0898d0f850a561cc829484a30e6400d85970b0611e412886770e5a1b648904295943a5b7cb4f8a3884a325c400d8a2b17b232741708c96834b1b640d24223863e55920e5c01b161d06ee3768b16834b0c14b46418f9a465bc466183050a0505f619193aa81d711542248b9681bb0bf432a4043803a29f200dc0dd01d605f414f801b011e010c2b48011031e563c41488330ed21f2c4ab81a5159e2e120d2c29f0036023c0218add053e01741918373003600442b4958f10520c1c977417d8376010e14f801b0022140402140eb81d60172021c56901ba0174075829f003600442c1859f10661f2c4148769031e0e2cb708827110a02ac0be80dd090a01740ab81a507160a7c02e815715d20dc402141a592ae260a0bec29f003600442808569053e006c00885830b3e20a4950818f07165c8402e837301ba37f4242815702fa53cc368972b139621fc3fe417d87165b8409397210396222c3fe40dd853e006c00885830972023c0c780dd2de6202c2cf88330f9605f433a96cd1f4905f614f801b011e0174008858302fa03740d2880b09725bcc2cf88292542289412841a595ae1d0456540dd853e006c00884b90ad2187414f805d0036063c00881a501ba0c64148817d0b065c8420484b31c6a1b4471241a5853e006c0088501053e01742b4801b031e0e2c0be80110b0612e42cb859f2dc220a408b8127100a069406f80fb29160b8c58941eb8a5220d206ec58301ba15940f5815d146a10a465741eb82ba2f6a06ec38b0b065b842cf972101ba049c41989651459072e1c596e12e42049c4e8417d853e006c00884b9011e05f4b798d6910521da416781bb853e006c0478b5c82fb0a7c00d80110a020a7c02e817d0ad6006c0088d6910521da4b8a80df0b2e12e40c7838b2dc2045c0d288330f96255c4cf41a58646135a0bec29f0036004425c81cb031e0e2c2b589ad110904b6280879681bb0e2c25c81cb2e425b8409389f8803705f41cc801b01ba165c096872d217209f44f9417d8036088a096c01b0e5104863b48043a53605fc0d381bb1119006e09080011bca04b41c280430242017400d810109ea02841928587104e20a494d92a1034e026c37c829505a60d1c33f8e34825b048409685692b1e0002096c0430242000402e801b020213d46fe882725363adc659412180361e54021c5690086161c39a4043808620a495087692a66295cac38b32808715a42c380430b3e01ae28b8bf6808701741928587104e4a6c021800102fa0a441c981ed025a04dc1798065003e045c10c96530345010e14f805d0036055c0f5848517c220a43b488272536161c1c481a5034e247c5778043024201aa27ac37b064a153c0f28f888143165c050417d9d6e2f8200dc0dd02fa017400d80fb06f60c942a08b8101ba006c0be8537073214341bd805d01f60c942a083810b4a0e0427a880b0b3e2eb4b8f827d115513d61cc882910664a843e588b909e916965aa8b4d2d9d153e192837b052204b420b813728c2007a29bc6df02fb4b0c0be85970c3a1cb416bc529220d05f62b483b70a6e0b5c1b085870b3e1ba413e805d03d60d840be8a3885af161c96184b300ba07ac00d82d725860edc2c3859f104e20a494d92a10a9d14de29b92c317dd15061488f09132514de2c38973181d0dbe1488d92839714040e5436d8ed20b3e6ec8b9e8447037402e9545171907ae1c9883c8037037400d81eb16aa037429b80dd0e862b2a0f5c01b03d506361b8876925422a3c0c6401b80360edc06e8223175a5084414896b128d088e02e9545003603742a0401b876e15a402e801b2a8a0dbc2c38223085e2c6a111c5870b3e20a4950836f0e465cac413929b02fe0e14374957312f21694111809b022e1ee414482cf0e35006e1db805d2a8a15a41b685870b3e20a43b492a10e464e3c00d483d83da3b3a3cbc5870b3e20a40bf8371085e3b243fe47378fea1cd64b885a08e5303745ae454f8a9e256a38dc6d5162507ae2c381ea8dbf037402e86df2a8a55ba36fc05d01ba551433acb890e822d3a30bc72d23cd01de03b8ad316a11436ace883f0a1a502c41e458588a2029441d454f9cc6584c19594d5195d03c6148813701e2105e0c4872882ab551cb8593e702a9102e8658705224103762c2839700ba03741bd81992afe00042cb872d25b255fc2cb852881bb0e5c02e8417052204cc4008319026e4f3c0fb957f256a56142a780b101e20374205803328260b1a20bc39700ba55fc20b80008b33254466b4585872e4bbc02e44178df200943768b17082e28e22acc025206e131486f4541969e24a45c445378b0a2d4a23ad3912d4911b632e909288b7495c83684bd24650c569a3943e85cb00ccb7241d983b22a8a02ec05d09720b9418a42d383e20dec169826704da1a0c2ac86df0c2d0f0e949872c85cb23e414f92c301510b4e1a7854105f90ad683691df02b24082144c3172cb9094e90c84c520c1048e23a84ec80bb008c02e40a981524a4c091423b91ee5272091c01d002212e4164808f029e29f41c5856904a6048c242823a84a7) (ReplayFast.packedGroup 6 0x277c14f801d00220e2c09642c5858a008c0008569084a0b241288c60884b07244569720858b008c00096f9082e298450e803f04a2265c27c838b06fa28ac41496e101f64a840938a3911420b1433f8a44882f007455b8a910392271a1f8c44514550ac615889ba83bb0de418c841701e20a447c4813703b90d9e1b389ee8047008c005803e87a711144ca43bb8ad210a2096c56902590ac64f2856905610ede31682f886db06ec5a0436791fe2d92066c0a5019a52840d1435786d2537a199c1b92aaa007a183c49905c2253a180c6ed196506b69a5946500b606b2171c5ef035d0b8607080e516350b7636d881a812b2aec04a8ab285430d7c15042d78592591c630412182421f0a113cb7d044e160c008426f864609ba113cb8d16fa261c11342d3863219ba078c31901e106362bb818c852b15bc171423981f613d2074c0e9156108c61c28238830f0b2461140a9853e02a2008c29f002100760ab801c81d7372c24e4099830e19b2035caff0cf62cda01fc29500d600fc04c8dfd01d615a41188bf70b0e11542d0882925424c4421340eb81d62b2a118c01b179a2d445f8858704610a5616b82d3052a161c52787172af10b5e14a82d30036161c4a0856b1456145c39d92e085a701ac04c8dfd00360b4c4ea8b052ab221cc3fa846b16490b4e2b482950b0e01ac04c8dfd00360b4c41492a126222c3a169c5a108c60f4a167c4c321010a5601f8b95007e006c5be80951751026604c8c0f059e0a542c3836b085d0b3e04c8426852b0264199425b86ae2db20dfc1bf225608b478541bfa27e22f48d54099876e15a404c8587037e0a5204cc03f0d3a2e7a040c15d18ed01ae0408bef010201ac167825b05a6161c16b856705ba021c22e85a110521fbc28085170002390c1e3809919990b4e12d806b059e020401f8b8513d2021c28080011c860f1c5c3857112ed096e16982dd010e117412d42dd81022912169c01b007e020416942cf8102333c16742d78102335a169c569170a31ec2c381be859f01ac040803f0ad20b4c167858711b2167a167c2cf17050b4e040803f00362e1463d8cd30b0e0d9c21742cfaa6621c43f988730fea1994167845526ca1efc2c3807f2ace2e22125c6d9060a1eda040c2e105a6161c040856705ae092c16e42d78ace0b4c04082d685c30b4c1c28081003627fc5e696210f824a6c99e8bf885bb26842d0845d14010b5e00d89f72eae2f3a169c33301030b4c2c380810ace006c16b88b30e6e1f2216bc95f14550b4e040803f00362df44f9827d010e1174b4a87c70ea60342167c4550ace0f242cd853f08490abe3f788051af10206040806b013a006c01f8b9f0b0e0d84716842f1921027607e8e430f4e00ec04e42ad9a0a029452b41b7855a06da150c583059d06de1c08860810306dc01f806b01fa1e9c0409725003615a41c280fd055e54cc150887309ee38ca167c501114d0abe7168c96854354cc33288691cce4a6c17f88e2836f006c2cb81b70e5a19dc4779120836f165c39685010b2e0b5a040c07f173e54cc33288710fe639045d4402b805606dc04089b684a33a044cb41cb867a59aa035c06b039508e61c58c408393159c2d141b5a4b248142118f4280d706d403581c90b0e026c1c281a725361f043ba856b2d96006c11c9621179a110c5e74239870a1da400d8dd92c42323c2248c86839306d4199803f003607240448b9e836b01ac0da809b0b0e0e140d3929b0f82006cb108b0e8463556428b873a80d701ac0e5c59919ae27f466f406b80d600fc4c381cb0ad60b842c3823104720b742d089a108aa31146ba8bf2847315ac6788d0505a63142118c01b07760b220e5c01b0ede0a8456e40eb8ad2006c0e580eb12fe43944d040eb971e0abc07585171249072e1f88acc839315a456e97050ed21f0c41481cb12ee0724b1041cb96e626845ba406b86da072c118823900d60b3a11cc3850472145c1838cf0847315ac1c285870b3e25b4b7088290602045c3b48dd904a108c600d8bd90462145c64642318ad6161c2cf88290ed208e20e5c36d0396159c59941cb8396161c11896fb049616844d085dc86db00fc2b4836d03690fc65a58ed316e50db64b5836d0b42167c47e844308922e3a1b6c82906da2d72167c385059d0eee64e83bb17b10b3e2c382ce85432bbc57f8b0f166e09c405582a085c325ac5ae8b6d172a145c170435d937a2bfa199c03f16b90b4e1c580ab089220ea128c4931975092e1c282dc8473376464b4231870a161c3fc41b5807e2b7206bc113030e035a01fc1b5000209444b8848f046200fc2a5824b15dd00fe1f8808304b600fa118c251036a298c291847b1be6291400d8a2b061e08c42339606846308e46f9848f13be291451c8381123225b20dac01b0ad206d45ec84d7085106d62598251036a559c0cc807f06ba37f42c1801b0ad225c4169850304fa16849b0882910660ccc3cc92a10f9608c41d182a52e55140e66b95ad19bd0b4e64e95ad192d06d625982512ace01fc5048a57036a21c433287f305a5135e504845d180512ce4b885830966135c125c56b003628246018bd90496168226bcaef0967160c25995790ad64e5452b44b38036198a214c583118d109e00d8bd88813269452b43f195de2cdcad68b3287434764115917a85c30e0c1704307861e374217ec2cd0972)))) (q (q (ReplayFast.packedGroup 6 0x19c4096812501fa338a096c011014204b40924127867a5062092c57b0b22065c2f883a480b30044050857b0ce2538c2c8829f06fa08a499b88ed074a003409895d901be0b8c1bf805900b604940938a6104ee05761b586d7036e330a093c80904ee131c1878e30824b12e437c86770eb20c048bc9075249212f49388175105a0b448f740a18016028463440a980163322050c011097202a41cc872d010209dc05086f9007e470a050d58501424cdc48e95668143002c13b83990e5a0a7c8e0406f84f633aa008c06f014200444c3836b061e049499b96cd03f20e7429c87c1264e246c5d4875b172904964c388f3061e3cdc5d640a18b1600444c3836b061e01bc6b996cf18c24cdc050406f80de00444c3857b024a4cdc1cc96df0022261c0fc857314ad0496187839914c2045479b80df11365b7a037c00b00220dacaba806f16d227c413b830f03f221ac29c87c1264e2e4c5d280a70eb501be00580112aea162c037800b06d60c3c6b9839f18aa04263e0929b0ccd01be00580112aea049c0bf836b1432227436b830f14b602ac99b9567140a01fc1078271129607e442987c10f8614e432d929b0f421ee43cc87ad00de0aac9ec828f051a0cdc092867d0211049e005858b06d6049c0ae8d7318b905762b78e28824f002c14f86772c32286452f830f049628dc05d8a5b063e3e9a008c12701520044a6181712591049e5c68127077d052e1398be2824f4cdc67180a90ade11e42bd837d074a037c2c5817f19ae13f416e841119bd02a600d800b0151028e00580a501463152054c4b911421d9201fc00b2c5d00460548011007e2d7c6fe94c3025a2d9201fc011015200fca6180df1bfa0454630403f802202a461f803f02522ee432f871f10d221c43d988551b1a309c18f81271872149c9ee8c33087e0982093c71f10e21e6c32f86d7053e121408a867701be460c0cb82a3046500fe99b814b187100460548011007e530c06f8dfd022a2eb201fc011024e02a45c5803f169e1d145c3403f8af60df499b83a5025a2e22008c127015200fc6fe80111a4e04b4a614011a986037c08a8dfd0022342a01fc127014602a40ae8129007d057699b8ce3029715ec1be83a5025b037c08a4127943a02a409394c301be37f408a8a60824f02a41b58a43024e28fc99b9567025227ec03f820f27b61c7a093c56f148615ec988811510e2037c3cd8197074a01fc1be812913f6083c42640a9801610dc054411588f213f431040a9801629044f88dfd14be092c4508a36814302ec1cc8943125a3d8a047c00b18d102060058a6480bb162c6b940439a4229742328cf6807f33ac05d80bd12ce3e7a011c0a3022900760058d1e8037002c6744011865a3462005c01d004600fc008801b0142084c02e8397030a0de49ea81df0ba209b4ad085690cae023c2c189710b4220a495084c90046006c02e80112a8a084c005803f072e010c250808e80870de461e8133063220046c295e0807f008c02e808f0022006c1bc803f25f220a40408d68807f15a4011805d0022551400e89df15ba22d45904023825a008c01f80a90102010a011c0a90ad6008c5158c85193a24fc4148769024d04b60118930824f4d5464b40a9803a008c58740958296048a040c501011d010e008899506ea20746b4401d803a010c02e8a9d0047008c222800080870204008803f01de2e7c040808f0b06004401f80ef0426010c2b3845d0b4220a441592a10e7a02545c684c90cae02a444b8b7c81530eec0474095807e03bcaa28dfd11422df45d681a5170102060218569002200fc109808f010202a404a812d024e25c41f2412d98ee0d9419787230cae225a04ac095010102a64b896cb013622ba01cc213072604142e88038812b0e14150808e8103025404088a119bd02060478011025a55146fe80a9010104b666b8cb308ba266a054c03f0016023c128818e8073084c1c98105261a07dc01c85df048902560bf808f0b0a1144052893f0712240c41380950822335c4508cba812b4c9c2c187bd09820672021c9c70022010c04a954514550256008803f01de084c1be808f030628ac522809501f638941a981e528f102560088a2b13e6057c0ae8a38811f265401f4011803a02a40088095011d02a6008808f00870f4c01f4011808600445b640438022010c09680a915ba27cc53e8b7d06aa1da44148519172904b6021801115ba004401f89950ad21404222958f044e2df4137882880870044021812d002200fc4ca818d175a37f45cf8b8d08ba261c13b9362831b00fc0058995025a00444cb88330f964c0c5c688a10a8504b64f98011882e00fc4ca81c9002200fc4ca88cd2536209c6f24011807e26540e48011071600fc4ca815713be11140964011831a004416282c9101e2a420e4c445059100460e48011132a0ac4466929b104e1dd4950803f12f6556454e42b1807e233c4e341c9839200fc00d82b1119a4a6c413803f003611144bd8a9c8563111415841c9831a07246fe8416839306340e482d7082d07260e4847719ad0b5e1be8a4507e238940ae86d129e628e2162c03f1bfa265411882c918a231042b382a0831b0b140c682d715fd063621282c50ad22334b908775031a15a4b9088cd0eea1da459e9587181e002cb78418da54213e42878011132a00fc0c694e714d9109616288a9143a) (ReplayFast.packedGroup 6 0xa560058abe8527002c692428f80162f52146c00b192909c60058a9a84df002c64f426180162b1a12ac00b14e909460058b588497002c603424180162ffa11cc00b182d08ce0058c0c8453002c598422780162c32112c00b13b908860058cbe83ef002c5d241e5801634b20eac00b1a2906062f9930a80735b44959401580725a0c00a81f7002a5a0ca1b8039002a5a0c0f28221115e526419f81ed048e4d340c0831f279e25bc71d801719e106061098181072654ac0334181ad0600e400a81d50301088600a847083ef189c3518646820b4e5c0824181a86e091a082c8bf2051005601c834304265a0c45781ed072605f42e88105002a1abc35882410d5a06020f5c1eb13aa07dc4eb41eb83d62c8c2268b2a83d711642238b248303526488890fb21da0ff484691111e0642e485182f121f5005601c81eb115e5a0c01c817d0ba20e4c14c82470302003400a80b1040e07b4462829d279e05340b78836830300e412381d52d0605f42e88299115e07b41108181279d088601c81eb840a091a0c0c13d25c505f63359692807322bc038822103060df40be81eb030200e20bec221092222bc038817d027a383a0bec1ed07261f6400582210fba089c000817d038e5a0c33c8225001208a4119823906be0c345cf94ed176908e6457809b19d62e3466b96790ee638f2119cc85135e2df2114ca4514560c344f9422580160892113d5892c3e22ba112c73101010886457820f80e259ca0fbc459088227620f5c6570cd602fc01c41e58426193497541dfa07211d47b641cb8af64b0404e41c9867a42120e2c00b19920c146534199a76e4b5a0bec06d0e320a4c1e24171875208ac1168f0682ab15ec73a4127891622ec012412180162d12084c3850aee0d8c9c087df02421f02050c10904a902760368011000202742bd80a12b06049cabf40a1813a15ec00880010a4a055433b809d0af6004400095350a4a163c2dc817d0d6e1afc03681c501421d6441b819902e209dc13e8197074a072c36b8bb68143027400880010b1e14940be88c90cee15eca9a85b90d6e1afc03680a109cd071604e80110002163c292817d119219dc2bd95350b721adc35f806d272e20dc050c171032e01940ff86fd014106de36b878a833342b438690ae82fb05f404e4187830e1c4c70091e90e1649e20c3c6d110463804934871123d505f62bd8011000211c4a9a41558c9611ec72182d52a1902760088001013a016600580588273002c33b881e825b002cb15808080fb002c67f406d80da0df4aa8807c814302847ba8045213d01f6008800100da03e46f99411068e018c03e833281df04e40b98055074a151ca4b407d817601f2050d10d213e436485a910312164462036c37d00da066400880010b1e15ec29285b901420e94a9a86bf0cee05c441b40a180da15ec00880010b1e1494aaf406d80160df40cc80598cee5864473401180b20dec008817d00160164ab0837b0022066411c806d02590166008852b01de01640508a2b038a325a050c05901de055202cc01100b203bc2bd800906fa4cdc1d280df190a02841c28a2b0b164a3c03f8c97052e32720aaca2118f631f4ad68bca82a716443f84137842622da077c0ef0a560042077c137002201640c381b70dae0c3c0e480ef266e559c0a993f31ae1054e42b8b8116ba09f40aa40ef8dae0c3c25c86f90cee077c07781e505161bb41c081531da2303c1108d0a83cb2f840928cba83bf2e040a98bac839312e437c84c713e638c41cb8a6114ba149c0d68d81149d06de0c384b900b204dc37c83850b160c3c1af84b91e9e5b3c01287df198612fc2628527226e43820c3c137060212e40ce4137826e0164a718187266e06dc4f98b9f16ba56b45d441b7870a0c3c71496eb0ae61f04156929b1f09061e33b86d7061e061a09bc059148a04dc99b850317dd04de00894e30af6338c08a80df032e0e9419f8341063e351c09b917e834b1b3434286f4833b1be4012418f8ae638a20c3c31f218d01660c6800b097201643b2415d80162eca02cc8a100b105561b5839d1e7e14ec11240598dae002c040801b00b203f41878d15024b09f43328087131e54ca07ec00b18310166005801100360dac07796b7061e01642b98d1480b34b7c390402383da597a008c01100b2558461280592ac2004407e8a2b1bfa19c4ab088a116fa32840118c7681fb0164ab0801102aa538c0ae818701fa04920c3cca102a631da0aec059002205720aac059002205540ae80592ac200445be836500b90576ab08c8482ab0164ab08011145502865bb84fd014234ea098c4fd01434e1c14a40598016004402c818702ea286202cc01100b202841c892ef0319028625c801100b2028437c803f0e5a0634706812d003609dc8e1412d801629040968a5e8143002c95a85452582329a02cc011026201646fe80a1097205740aa81ea82bb4bbc1a387188143002c0508c9e80b301640ae41319142002c008813100da02020c6c00b194d0576005815c82eb002c036415d826201b40058e0d14bd04c60058c8300160d94514805d16f502860058a2918ea008c5bd405981420162096c00b02a628da050c00b00da27c44488a3680b3002c63a889116f5004609680590142004409280fd18c10166096813100b2004405094e3024a037c07e815d04ee24aa098c0110142)) (q (ReplayFast.packedGroup 6 0x4f5c393847082bf07740af834b165103e6b6880f883bb077455941f9810a59920eec1dd1e9a03bc03e81dd297a19dc645912083bb0774393807c83bb33c40af8b291a025904527415f82be03645ca837700fa077439383b1071a32dc1bf94c301be15ec0778cf729ee52f42c681c7060e142a0eecd0100fa057c0ee8cf10ae607e438e96790da21b540778c8d11be33ea0fcc573294a01fc43887f3212633da0eec65d19e1057e6688125824a01f41cc81dd1652072c0e38313149e03bc6248cf104ee049462483830ae6057c0fc8c8c82bf01f42b9815f10923cfa0eeca4f03ba32dc0928cf126aa1db43b887f310ea1bbc62292e1183a04249638bba83bb0d8c1c0830903ba0c241c081251b06310a0eec27704e20e6a0afc125189233ec1c18210824b33c4092815f1da62ca20afc15f00fa33c42b98e2904de32320afc07d01de2e541cb957f1566057c59482a72b1233ec4a28cb682bf03bc5ca83972afe2acc0928a4f04fa5844751412597ee293c0928b9502be32340ee8b2901de01f41e6825f0eea0b0a0eec38500fa0e640e58ab306de173a0afc07d024a2e54109804707320de40ee8b290306072c0af8ab3196e0d94aa5879e83bb04945ca80ef008e0a54a0f81dd196e0e14077807d10fa0c243e196cf06450dbe3e0929b05850a56527829515650b0e3338cf6824b293c09282c317ed0c8e12f8cfa85870e5c077957f15662ca414accf126aa1da43e18955002a32da092c07d00122fda084c317058503e6084927b01f249fa084c1090e021c3493a4109a4fa1c0c93540f98e0e49ca077c1091566049459480ef19a20c4ca588c8d149e15dc4b48bf703a60de414a80df085232dc07c87571c265c9c368865700fe3a1a14ac57706c639f421786571ce23122138c7c30ed24d5467840ef824a2ca467e8109156614240778c8d01c20c441388b95023a3642138c109156603bc6468311024a2ca40708cfd0a1201f424e975281df4a4c07741098212049459480ef149e0c741388d011d1e5cc45fb4271a59201f2084ccd100fa33f40928b2901de538c5ca83850aee4bd40848c8d05fe0b0c5fb8cef149d049607781250fba3342092ccfd024a0044559412580fa0c4c4d78b950e5e0df45fb8a4f024a33c2084c365070a488c2c596cf1566004459492f5021109be13783851c1a5b3c67d426f86260e7a12ac5472e8101de03b87a913d9089e6d18b2d01062fea0eac5510b71002e005825504e2039c14a400b801609bc11341b989aa45ba07dc3d92ebe0f5a07cc381196d03be0ce836f19f9008e1c98022811b0234b98803e811b03e46fe837500da004407d954706460004046941f0372007c41a883901dd00fe054808102ea00fc095c6d7031900fe01f80810e5a04ac0ba84a30e5a0b5402c91210b2604d4b4c93fa82570cbc0408175113100fe251808107220484256835b04c200fc2c98ab50256147403e412b8886075201fc305025600fc08f839c895b37cc16a44a3824205740408175031a0da4164801d29be075224ec1171b210a862bd8197074a573402781b283ef1b5c65440a3814607dc1504493865e432a0fbc0a703ed094612882730541123e04b82251de110de3e18769086d0d6e0ba818c80f701ec1ad448b812e3bbc112cda3044a090215dd31705751226042931a869f03840418fdb28b23bba132c34f04c90c3618c830c847b08f41f743bd877a4f02240c1e1041511e69a3934888ef2cf40728b0e87830f045d8446b821e128ca6044678b9a217a204c91128250a768da8697236d0a36a5881c682e305c48944229851e089c769828c844b08a414e8089044908a60438083045108e610f82390811118e2318e4e87a3187c1e843078a2a33ea170c30705c22c0a231c4ad007a4a9a22ecf3b246e108c8fb4455930a384a228d5cd26e50ee632183b8889351342dc4445812e043c0e3878706523fd478d88bf1b4610aa137c0e304dd110e2ba87148533122414c443782424d540ea41398e5a04e2217cf19018510a618b8ede85570aac67544278a8e503a212c70f23a1107625d84bd20e5105e8e491d9083a3caa1f8c4d12db50aae4b38c40815702aca7282aa87cb152464d43d38a924e321e2c5e32a690efe080886e87770c44b5a43a981c250521cec50907390e7eab081c6873b1b4c29a87da871711ec240811086f70c04673436f8dda32da1aac51b1a390d4e27285db0ac10d0e1b1975a825f0d8c63c40f3825e03ccaa94337862e0dba149c9a701062bda11cc9a501062cca0a1c65d0cbe2d42013c02717390366338839101b2164c6f981c709f65624054829306064a540c6413d84f609cc11c40d986860ddcb3380d9072206c42a2873326390366000801107220ddc0c18143066e58242a28553263a514401b813d00e60d6c06c83aa866f00040088143038e19c43199293066d0d0e33882d4866f14b42f582d111250bc61788260866709ec6b0432f80360cb4187818c865b05d4040430d8522004407d837b1c1a00047c48f09027607f417c40b18266597405885c485e30c4c00d42e38d2224d434f86a724ed0b7619f95d0853310143e6881705310b5e33881ca8017002c59c41c78016071a16ac00b0ec90b4600596188593002ca7c42c5801657ea158c00b17890a860058b68853b002c52942998016147a14bc00b18e9) (q (ReplayFast.packedGroup 6 0x94049809e8163080c17a409f805605dc9648525002200040dd84fd04f6245c97980b12586245c139827b013d02c627d81f70585027e3768bde812741241c6833f02de0bda008c011000101a611c804a8093436487483f9221900ae0158069065e0122034c523065e0cb40bb8138809305dc0b98fdd02de40c4069802b02ae00040248529090a0bec85e80692186081c83d87852266431a034c3f921764fd48638785269a41ea024c025098a44dc0158177065e42f2015c06500c605dc0b781730a4e14940e58001016206642d685b30b4e06942af809f043203dc1019135040e42547f09035217a3bd483f804901a6024c034802a81ef3c0c049967f00ea43b4a0e96db01ee0fa204fc55f07f2088c060809f1df640ec6eb80932cfe131403a85c70049027e0608203040e027c773902d2056025c10f898a813f0f8c26280252b96027c86290911b8e41ea04fc0c1211a027c7f48dc71fb1027e069802b136e01a404f877f2ce61a344018eec84470fe47ac8f531eca3dbc10182071ec23d7c412868f136d069603180b10332169c2d685250002072c293806502de069210cc0c11ef106962af86111b8a3d9c81980c11de6024cb3f80750ac20fc43658f50833305bc05881a526d6149400081cb0a4e0194031817702e64d2c308809300d206641f18219217e3f8c86780d307f200ac87882072101086606283f51ecd069681b80c51eb1066686f80c51ed102e617183a921bd02de1718d20816302c4038816f0a4a02ec280802325aa088a058c07102de05dc03180650a4e14940e580bb016e45fc10c81a5016216cc05c81990cee1be42058024834b008c11181a51b2502c605c81990cee0dbc0584135a7ca13e2058ceff21ed01c605882b129c601c429284212ea610b2038c06f05620974038410d821a0ffc1fb9220821b49a41fc921880e301c428182b080e30ac40388325021a04d405894e32b06013c491806f078a132c35f820b057e20da0eec1dd04fa09dc5e041dd97ce09cc61c4071830a0ac42c881352b0602c4b45957f069a21640ee82d7041e12e40ab8113021a082403883d70cee121c11382988a07538c058842d8df2245c012827706f501c6abf958310b25a2c19e834900e210b49cc41dd8af211eca7d81dd0ac101c6abf834d0692560c09a85250b22013c086801f00e201e496b84c90c2a035a037c0b10a0616240378c408a0702c4a2589a318d60a045e442b181620ac40478277011a006a158c0b101fa09cc047413d83ca04f414082b08a03000437c802506f60a0c27ec6ed199513ee14088e4864700d426640b1816201940a940b98df20c8c01240b18bea02c416a4059865a0162038c07122fe212c05c425584aa39a227cd41d05f113d628490ac89af434c26b90fc895b43ec86e840307ea12b488844e981c604c2246c65f181110963448425239e13148f24425897a1092224c48d0891092e9ad824a826304c4a6a441f883e139e1e686aa895b44d4876440f8b721adc2db42af84be103c15787e6891b12b479a9270890f121c24644cd899a438c87e83f721a513962728403080a43ba272d0d1080e433a14ccee31df23bec14c8ef289af100487844d5a20e43742029110899f0ea487044cd899a0ffc20290cc899b43841fc90d0899753dc264c5470bc652dc73444c7ad9e342a223c085014a111c065874d0e9e4a6c3b484c38f4a4cf2260c03507ae12fe2bc8e468967487c2009266878b163c21385e9078907562a481d4839f163c0e794fa895b12f425d9074894746348ca83f7235112768c583ff230d094e12991f6881b19dc16890b480fb103403e440f881e01f2202c40500f9116622c807c8897112c03e4441888201f2232c46500f9100e201807c87970f2c03e44998a0e01f223cc50500f90ffe1ff807c87fb0ff403e43fb87f601f21fcc3f900f90fde1fb807c87eb0fd403e43e387c601f21f0c3e100f9101e203807c88db18f403e40cd8b1a0332221c58b08f1107620e84428473269411c415d81b205721e2c525078902ae2c680aa85c30b8424c415f9cf6057a1e8c57308d9011602283d088f305fc26544578aee238210dc079043511362bd8197006221da085c00f0215073e2bc81cf08f64a9c31a84af2692000ca864401880201f21cfc58d073d0b7e289807c857703841c4811b057614d43da42bb86220aec3ed870305bd107620e906f098a49a2093c1271cf11126924923b20d613c425f8000888741a491a84bf248510a62148a66887b163c22442af8ada0aba171c44d00f9050e21e807c804f050c01342938526368c5de429d85c624d414e89350d361a848de42398472300a217c27d2df910a652e867b14390536028946f2576053220dce3b00f90f3631f807c81df0f3420d80ee883f115c03e441b8d4e13a21efc41f13550f3685786e321e10f2603e88eb21b90ea61ef807c873f0e2408d83a8873b0e4cb2b439ba9620d6a1c1c50913690b2e1cb934708f218c41658e1e85c3055c170437981c2038c5e8436f8daa235a1a5c4c714c50c8e1bd827d11c90c1e71380e129550b0ead388e4854f05449bd4295913e2292138c5eb04c102c618f80b084df105c793841b1e51097e1e4807c8423133c29e84cc83bb01e43f0415fa63a0272092c51d00fb049403e8cd081df42ac34d90b280fb01f40af80ef297a) (ReplayFast.packedGroup 6 0x2c06c8081027a002c06c812101020e6c0e3401b82ae087c1a7400b8016055c1ca95890002007409281ad0a62133a005c1c700360204005822b007e0cbc21b83a28457383404e4133ab9a0932005c22f045604ccac4800a845f04cc94995890e5a09c43e9422b81b20162099c3952afe04ccafe8058826704cc1ca80590f62507433b82d10102000401f919720aa12f4294803f25de0b44436400b85a214b4138800a826f00b49dd41038af2129c24d84a5096902ae04094a500fe530c0838a5714c229742b680ab0e4e299c1e8865d0daa0922055c0812ac2071c52b8a5d0206530c0838a610ada104406c89f30af6411c51c811b026e54bc21f80ab08e20cd450e413788860002081c1030852020439394cc820719e404094c301ea040ca52857b026e0e3c37f40e181c204820a5c42f0295088e35a847082a315e403381510a4208fa0ecc20304d107360168646834b07340d2822307fe47ea0e6d21324ca0fe491b40b788ca02da026c0552851010e211822f180500b610185c907de0824021828f0bf607348ec85fd24c2180484085ff240e00b4a3b877f0d1a4594322922d009a200c0ec9401056d07360e6828f0b920fbc3008043210208242ff85fb0bfa08ac3c6878105624622115c209008617fc0ecd17b2312451c8c883f7009a20943a3919b0c46414416691a509be1bea0e6c60100860a3c84082090bfe17ec2fe86450b92179c1f7828725fe07341278259017601bc40641cd845607343bf868d03b2453c40191cc83b308ac0e6878310861dfc423868d03b2200c8fa9231245e0a940228699105e3edc6548f391a862faa0ecd15722d2456c8b383f7054a1a0434c91611f1a32a401581d92e990a1e2f385fd0bf617fc0218209051e1804840822b039a1e0c3d5877f0d1a17241f7864525fe279c1438699245e200c8b341cd85620734ba491c6856f093c9e6925e856300b450983a128ee468c11592608533463c8cc83f723650a3e322847084e7484c89f92371f96262c8b6426fae9638fa11dc125047509460b788cb28d9092e1c783ab26024b9a121c5b1111d010e02186451a2e1164533424184120eca021c44b0c8a010a119d24907ea489a114c1950b661332113c5c90b9600349a442258ade125a03dc07b0ac1088e0d2921c84330b8408787592019084627e8d2a83f7105c1ef826e81f7521407d932e83970de4577414988b210aa074c1cb029215e407485ad0c2216bc0fbd0dd21f60fd487641cb829215e407485ad0b5e136c26e831705f218441018141a1ba444420190fa81d305242bc8611029207840fb81490af203a42a285470992219c0a084eb039658046a8962283ef0524292813b0991078626a85b109ca135a0a4c14902760c640e88149027603a42a2854709da148c2bf41cb8a8a151c0e5414987860c5c0a44195832a078486983f521c5078620183fd2199052682382f12b7903a62bd857d01d20c3429985450a8e052417485e8829315f42bd9293061a14cc39685450a8e13bc275814901f31e2407c934881d315ec949830d05e215ec2be9293061a03a4299861683974ee427541c58ec20e0a070c0e106b506ee1d484990421069620283f72481066673088d0801719dc005810f2045065686f90cf07f243c2009c38f04260dd400995ff03f6090a0c0c4a3093a0fe4202919282f70cf4a13413d807e0236046848a82730654ba2811081fb0c6c0f6839c81ef0e4c109952a81df03bc7d78fb907f23f22077c0ef1f5610147dd40ef87ee0ffc7d840d381a63d1c79e83f71e65034e0698f3107f23cea069c3ff080a3cb204fcf2f1e8610147a04093807e024c01580ef064e034c04f802481a709740c083270df2018c9e285f31bde097474e817b01a60f6ca2d84cc81a7034c6c381e081df00fc193802b01de009437c85f3299e1b1c25b93d30af211ecb018629020212bc079d34d041503be01f825d012600ac37580f301de0c9c031858f04ba03dcb6896170c161b8423f934909d503de23893d681e7000448b827b09f903be12e806300721e2444440d38df2163c2bc847b01a650e497d40d38df211eca5e93370af2163c2b080d3068e0d241d380f306ea50e4897824500ea365c3eb40d38df217cc97793d308c5024e01f8327259200ac0498837013e0604012409fa5d2431c3859102812700fc19392c9071e4bbc0158911096e4c24038c0251afa1c2c38490fc807f012419380710126023c1c79495007d024e1968049011a2284090812b2b4e03f2038c049011a0c9c038824f04a209cc1258775013e2bbc6fe88a10125027e1398049011a0cb414783690ed234cc1204049865a027401f832f063e56f2015c0490a46027c196802b011a034c45082d101de569c09040ef851e08ccb238aee81a70124291809f02ee024e196867705a207148634049813e00ac024831d05a90126024802b013e024c16a4049813e0b540159049067e01240b78d92809300ac8249747013e0ecc294832d011a04f4233840901a61afc35e812b218e012488984a7056e37dc6d98feb21120a8c14740d3a0920cb42049747002202340b9816f284a080c06990f7221a0ff487440d3865a08942478229012e59b204fc02b0a4e14940bb92c9076616cc04f84670df24c94985952525260cfcba3816f270a364c024885b01de07da04fc02b02ee))))) (q (q (q (ReplayFast.packedGroup 6 0x9c6444800a84c335c400542498b2a002a115ce3700150886726800a8097012c005421da986002a106d753001507cebb0800a83cb381400541dbaac2002a0ebd53500150746a51800a839f529400541b3a51a002a0d0d4bd0015066ea77800a832f4f740054191a9c6002a0c6d357001505fe964800a82eb065c0054161a7ae002a0aec1b3001504ee2c7800a827316a4005412d8b4e002a095c52100150486293800a8233149400541118af2002a085c5910015035e393800a81ab16f400540c98b76002a05bc5b9001502a62db800a814716cc005409b8b5e002a047c5ad001502362d5800a810315ec005405980b2437c1fb90ce80b30fec20090cc807f3a3c5ae4009801212440f7800b003a019a004c00b0922002400e837d042615ecba6806704d6099c02a83a500160d1c0078491002a00fc00e811105ce148424f84a90f0e0ca437c86cf00b200b42e8930080b3082c0eb85d1255e08aa027c3f920cd0026005805900120df42bd819b2c3e09ac0408015007e00740468e71040a013a046c00b286e02d435785bc81030154a04404f8f0e013a02cc00b002a016400e858f010200c41c587ba8103002c1be950a80b3002c00e837d001215ec06a95d2809f00040a786f90849012605b8248807f1f7400580092986037c97982ff007e2df45cf878f170100fe005803f25e6007417f838f294a01fca6180df038e0cd410993a308d2026c02485c318ed01260248cbb1996117cb3c80c90195012608d828b02c20b6c3ae403f9456002c52b85732986037c97982ff066a299ca52807f2cf221c43f983d12a2628ca010c6d729664dda005c0810016012401f802101190126010826107360482010c1750016036402480a30176023c162804f0042376c02c8677090a37f42be82610276514406f84a909563d8c7b28205041207fcafa8f6d1ece3d7c7b78f610232262202cc0490016036405180bb02563dd2027c7dd00150126005837701b24eac0ba804927225a9c027961f0271013e193800a8093002c0ba80d704c2002c1c7817506ee4eac010817f1bb607fc133820d0fba0634164822101521dd2010c15d001701240ba81910652008400580f70e5a04b485c400b8042013c02a81910412002c0518f6f1ed20ff42378f6a8043012402c802100ce03860028003005e1442010c04904c203840ba80210342042ca1441a1ae9a3f6c7a980c112123b8a010c059090a01241308121034200c4010800301c2081410495cd006a3f5c7f38fdb1dc63f7c2f68489293d0686024826101c20cbc7ee8031009205d4197826101c23f7408580668017002c02481750652064619795bc831319dc87b413b86220c2c14b40d79bfa062203dd25d241610149294023837e230c601401f804611bc00f40238046011c00f813b0b1e14942d8831f03a224cca7d8e69006201ec2ab80d7013a057c9f5948f099a0c7c01680fe8047008ca5e8081007e42e2011c13b01fa5a2402c401f803e543c18f8023003e124a011d689003f007c01185250a4605cc3968f170102062601f840c81ff03c41db8646804704ec1e28081007e002c18f80ff027613c400f81910312008c05d80a31f323e5c1fd8f9a8047008c0f686b30ba2082c30681808313007c0f280f108ca476a07fc13b063e0742078c02d2615007e07881a113d619dc0788525008e007cac840f1810200fc078832f063e4292078c32d0cee0c7409d81d10a4604ec27885230de2020401f83bf27a258ec0c0407b81d253dc074953508e203a418c813b03a254d435f86110451007e09d85250b1e0c640e884ed0ab613c426580ff0c72507c15e80f1003e0c640e892b303120bbc17680530bca0eac03d41899dd21caa03dc1290301007e29286f30de20c64148813b00f61f64074801f0202073a00fc5d9003e5c3c6a8820a803f507c0ed81c30a4a163c0319535081e007c35e841280f7507c14885d903e6007c0c482ef0de2163c18c804701d20bb403d821d08f613841dc81b9045109361c287388493299c2258a5c842b2914baa8a38834314842c7813b0d525d0a07ec525099501a62378727050e0a3c07e809b042a068403494c504d60d040ff9636834311bc143824d01fb0a3c2378271038e0a1c393819f087e09240d080cb0e9a4a6c152829b01fa0a1444340fd88de0a1c13881c7051e10fc0d080cb0e9a4a6c152829b0492012c07e42a587123dea124c28f050e067c21f81a101961d343a7929b0ed234dc1ae41a188de0684152838d051e23ec11c41a184e2071c1c4811b03421ddc3b08248854b0a3c143829b962e32ec2238cc0851f11bc13881c7050e1c9c1bb94a529860cd496483b101be0bfc1bf838d042a218cae6811b023a0c8433094bd198d0a1e143828f08de2174147846f04e2071c393857b06ee530c055941b25920ec406f93a905fe0dfca5e96b514c50a3e2378271051e1c9c48495cd0dca530c0558661297a1672147c37508de1c9ca52828e850f11bc03f829b050d0a3e309828e85370dd4393829b25910a3e2378271038e1c9c3728a5d1456277c1cf8a38850f11bc03f94a5047109c612e846e849b1c9c0cf94fd128502a61ac80a884434cf49b4822082a301440a8424982360494b58422f824a0592030c61100c108ae8f691cb07f2474a09ed19907f2463a036c12502cd0076ab0806c8017) (ReplayFast.packedGroup 6 0x8240009109023e07fc102909b210e1e44014878d0f0252344108efd043e5a5a0add03d02b643fa02dc055006a016a0c4c3dd1ff63ffc1fd82a3005a08241038ffd27ea00d483c8ff5058e4004ba696a11eaa1c142199003200a2a5c0c4831318f90af615e83fd0806403a15ed01907ea404a151cff707ea3fe214ec10d247909d6b2e87932cba36b417c426f86c61f7a12cc0d701a9095e433805884a70444096849b111d08fe923922507ee49b206dc16f09a6036c0a641e19ed20fe47b741d78276044423d888e815b04b404780050006011c20a80ac838740dc81a83f5206503ee142913721f612b487683fd1fe2444205fc10b01aa0324088852e80b7243c07d402380b6008c1f68023014602fc30294d9032902fe02d80230136195c02380bf02f213640e0d46d000a55aa0bcc6b90386008c0518195004607042978657017e04e404d804702f24eb20e1c05b07da008a0e0c05b02de008a02dc0230146070435c860500b6071c0ca81d7024205dc0b981c3283a0fac105890d03a60dbc04c41c38c064fc433b8ed509e5026686c90f70806443203dc1e1203d016e30281c10d5e1ae406b80230272026c051819500b644dc0238657017e065409584d102ae195c02393fd126e0264440826b26d6283c4e6831308a9016e02380230146026c09c81c10d72195c05f860500f6065402d81c3264213420e1c1c10d72181401180a312ba065203dc07b03290266327956b126e026400288768383181418694d9045105e624d8005065d01ee0c2818d0362016c4ae8397288e1342011c31f004605e454581c300f60124302823f00aa52dc0e0423f804611c20bcc1c3004611c40bc41c380461814238831880f7008c30284710632075c89b40238c0a1af435c86af06320f7403d8023226d01ee18c805502f2019cae6942900660fbc9fe890d2da2070c03d8ee5101a4dac9cb423791964dea0fec47924d107ee12981fb097612f483241fb8b82417a0f0d01507f240420e1d351067a4c320e0c06700f601940e3812524aa1c0492641b5837e091c601419385c6110452b418981ae4c2a0c3c13b022208fa0bcc161226d027e08c809f069e11c415f409f8232027c07ec07107ba133204fc119006a0f6c95883d5003e01c41ee85f3122a061a038c07100ca04641ec83d71b4203f2044cf671eda10147b740718112027ca5b811902260fbc03887af064a1b9a089c119027611ec17481690d51037613a8a1c813f022408c84cc8113008c04486bf10ce43b2044c209005a046432380f10c5602248ff91c50e1647da044c02d0c8e18ac078862702320cb40b482030412081c04480250e1642f2044d19322ba473c89c9017247248f44db868f0c35008e011804502c20d6c33b836f21b1011608c813b03c202a2011c119027602a40f0811902760af40eb804508020afc02381610382081c104835b004659fc0c9817928f64382022c119027602a40eb8161008a078410390810bf243cc855826f2bda0d6c33b40738386174406e406f9f92219c7dc4023848e008a022c0450382097c4ed85750c22075c08c806f012e280c1678089040e027a037c01f146a07040eb811900e6091c037967280e7081410381d3144e0c148eb840523a901be03981c103ae358c18e82452afe289c1ba8bad1c5228fa022c61100ca075c0e0811908b20114103820904064204867825f00de358c123967f2ce6083c039831d04ce044c85f81891f82458480e82a3183e095c8cd41898e220622037c1c103ae184422c8045040e0824867825f003e025c6d182cf03f63c745ed809306122f9a022c4590c22018c08c804500de51541b4406f8232184422c804500c6493490283f728aa48aa022c4590c22007c0eb81c10232011410788c3013e06d46d18369080a4ff4a5b9209240e455c9068695048e08148e386c3046d011622c861100de42040fe804527fa0bbc1b483f72455011612c8405036a496c8b180451f85096692888c322c23f04022c097008a087c49741fda40648141b494b70e0e4832037c4590c2207f4361826b04b20a7462f825f1f5a462403787e286d30bbc1ff840523e90d6e433835a86bb091c00b8db518050d6e0b0813b02320afc2758d5106b60c94b11435b823204ec15f816909d909362c6824d14890d6622582e314cd07e60fc87ed0fee4a6c3b884c2869f04ec0e680f10f390d361c08900866b11ec174407b80f612cc2038403242d0cbeab58560865b073407887ce83af046406a831f03ae058408c932b03c10c7e35c94d8863b025c039929080b3016486890e107ea43ba18cc22901a90c3649e83ee85df0bbc90191f707fa4842177c2ef24520fe492642ef87ea100c91a40fd85ee11ec0b482ee801703f400540fb81f6002a00ec01d0015090e121800a82a3054400542298452002a081c103001507860f0800a85f7132c005425d84ba002a17bd7430015095612a800a85e339a400542ef897e002a176c4c100150ba63a4800a85cf1134005414d829a002a170c3c5001507560ea800a85b7155400542d7887a002a0e0c1c100150b56235800a85430a8400542d1aa5e002a164c86500150b161f2800a857f109c00542bd87a6002a0aac1550015054e0a9800a856f19a400542b19192002a14dc8c100150a5e19a800a851f23d4005428b8d0e002a142c5b50015)) (q (ReplayFast.packedGroup 6 0xd04441826c8087156c2ab84d10c6100de00180191106010c01b80a3009e00d408683d928da0004233802503520af2027c043006e028c0018019110608f41e440438032000c1118324806f000c00c8883047a00dc01a810d07b2019c000860908ce014422480250e02107201bc0030032220c11e81c701de060401b80010932010c03381ef00a202d402780f72cba5a5c10280d30182044a027c6f901fa10740fd83bd009d010e00c81c7006e000424c8003110608f40c080ef005e00cc46580d30182044c35880b52ada07fc37c8295084900de0018019110608f40c080ef03e200dc03395cd000e034c04a80c103da22bc50480b5045a069201bc01900ee04ec11e81f103de014405a826b024613c4341827505121d5433b806080070164061813511e600640e381250086020402c80c3006e5b541be813300a6015403780bb170e2d7c0018fb922920ea435a8001021a03ba001c03700b2030cb6a8b87170a00640e38125008602041be813300a60154001800f00de02ec21f80a311361a2c06f948500fe021c5c4831f04be0abc36a81d30c763ecc418820a810f041c0d084a916de000436b83a91f7900de021837701ae0ec41a481cf043a00dc1d9806f01760064b4b8209127207a47e98fbf07f23ed2037c9430269016602180590032071c03782db039e087401b80d7076646cca428939041204f48dd406f80b2035ca75405981862e340ad80c30032071c09a8043087e052c02c80a700de08ec1d180810f8e1f143a9876101a2059c03f808701be1d2c5a4414b826a00640e3843f0295056e0618ba88297033c3a987c71acd030e09a843f00d208c44a1814b125a57140678cdf18b230243a983610185052e09a894300d208c421f814b2b8a033c66f8c590ea60d94061c7c70185052e021837d026a250c0348231087e056c99e87790ea6052c065415b9032337a0a5c07f03a104d64f98287148a00640e3847301134a6c4694043923602ec00c80431abe35740ad8939226e01544338005011210d40f9410d8c2201de0958186808701dc03f8043006a0f640be82388087010c03bc0bb0032242476b4043817601dc02181e11ecd01de52b8f670846078435d8f708087006448480bb0d761afc103824700863b8403b8da3052601a40a54043848e3b6c7ca8f9d008641e204ac13b0129024600c81c680df0c4c04840458f0e086200fd6cf14c1006600c801f000204347f88479003e011408691350d761afc349806f14ae04d4127921b047e0a6410383cb079e450209ac06f08f2011452b825d021a1ad435d801f0022081c1018113012e59cc1458d63063a06cc8a48a0b13c6063c5074113848e044a037c479003e011408691350d6a1aec0088693040e080c0378097036a368c22e8f1f1e923d2c09a8f1480df0434101820708f2007c02291350d6a1aec35f863b0d26087c123828b053209cc037829b247e45044c5917280df3f340378f8f026b19241d4884e821b007c89b84cd003e00d41ec860908ce1eba07ec10d053a47fc202924280b32e5c0538b60808b011400f9136808b006420d8ff1003e44dc00c805880770cb4012401f808a007c0c1808102be0074158803b2372075a00fc01f008a03f49c285f3008a03f44f583d502321eba089c1bf141103f60d0801f0232035c07e89df06e211ec08884570f86085207ec047008a007c08c813b0222157c0ad82f704e202662f9892706a50116022811901f90116022809902321afc17d816902da219c16b8d512c4605ca022c0450232095a04cc11902260cd44ba82f68033006408c8099226e048430880a3026a028c78190dd222e108c85c802b14ad05ce1b79120826b1aec1e440758df218bc37a86cd05e5012e03b804a8033046404c8121011e04b405181770022025cb3f967300ea18dc44784830d961b2400c822323e5006609a8177013204b404781190022025c31b967300ea223cb3f81210d9605bc14580a30d82080c17c826b0032245a09ac099025a023c08c8011012e18dcb398075111e59fc09084830d92175436580a302ee24148f94099823205dc0908099026a05cc1f591352da21b720b9c119000205bc2ac41358242184409a830c81330484308830d013204d69f2819502321be4090861102f205dc0b780110406081c4098811048a025c1ae40998242184408c830d02f205dc0b9816f0022026409a86d10cee0094114891304060be41614135823204840bb816f0132184409a82330002070c26290e8826b0464090817702de026430880250e0a0b3a04cc61100020fac09a91352da202641518024861b046489b834f02de0464000830d00490d3e08c812108ce4e1425642c386960b0c1b642d18102035c168421184220092197c37124010cb6227902e864b080c441826a863f1984a154319a016401c1fa9008861b23c4820403d806a21ea01dc03b007a05d2182d03520760ff481b42ef80aa44d4a0e804085bf020410e83770cc204ca16dc4f701ae03540ea82db00d2126416f836703ae0002035c06b168d0af61de904080f70af403d405f8522507402f95e0859f42ec1fa90bc85471b543768cc284a71b54650416b811e04b42b0825302d617349c2415b82b61faa113c68f0bed056e09d8953022211ec2b0822707b20014001843480533fa40ab815b025640f40ac90c52162) (q (ReplayFast.packedGroup 6 0x4d341eb800100f200a408e81f5004d024e1718036805f010c0e34007800e00bc173408f811e0364395408f88e20a3a043d5491c7901ee60d827d19d501e603c8001038e1264883407988e20074297872b01f501ce002819480e300740e3406980d20002037c2270e8d01a61d4803680cb03940738a6880c7010c28481c6809f589ca14404782da00aa01dc169005500760b7801c805700ac1ee8071226d00ae00c8471003a0b84015801901e20162015c01d05c2049c000401d803a002c00c81190242028c09c809b008e44dc0278195039a019403185d517ae00ac9909391251100ae00c8119226e002c051804f032a080c078813704d60464000801900761564440802b06b22852027c119226e002c051817702420f549c293f5060a44dc1ea8001009e119c012404f898a0f9a00ec10b03620cf40c6800b003a083c02780230391013e0858e9b00860064094804908e242aa00ec081003a5062005c04f0016000400c80d5024218440249137032a03c42ac4043864e010c1d9405786e606e2021c05702de010c02b8121014601bc4748001270a119c034406f808644dc02b8019014605bc0218001032a03c4034c5590032012202cd1370835015e02180190002015c533806900de41241ba8a09085202f406e805880df010c02b859c80d3015c19383b3008600641c783ab068201a40c881e50442054c1a58315006a018407e4069864e0e3c1d5834125e6589400c806902f609a4b5392ff04961202034c0570086000400c8a67040607b437c834b079a07f2030c1cd026e18b4aae405988f246b202bc05700860c9c00080112cfe025c107837503ca412437c809310f20ae489a917c80af010c19383b30002008c897805708f23be202bc043002208e2027c01908e1010e027807107ba046409d8111008611ec19c82f702d2085a027c019013d010e00c84710222048408082bf2dda00d41744041808234640218b371bfa03640e3821d1c1a2ea428480df193a047418886d706d60eec0b183310ec5010e52e8043009e2aec01b8d211d1e5cc4604404f808652c42eb40438972183a020c2fd19824a4c64e811501be039c10e8b36806f00dc0218041299a3272020c019038e010401b804f0086000c29782d1166e015c9f283ed27fa08345d482bb19822104b31405780ae010400c829f006e000c027852f05a2043c68c81c701ca0c44021805904120c6202bc0370006013c00c80410a5e0b440e383c700ad016600186c5265601ea020c003008603ea01bc0430006006402c828f19be00dc1428040806f00640e383130086000c02c828f006d016659b8019038e549c02180031a320a1405f8040809f010c0274057966e346436a86411b29013e00180d480970ff493540438096035c00c8041009634743078043009600640e3804f0006042c1158313072a06b402b8b372962327418b90bf02060b3a02bc0190019013e68e83651a320d541a684e919820b2459b404b8086000c00c8161038e3464189834d006e5624660404381ae337a020cd1d19be2aec4d78ba8806f34641d78ba8806700d4033805301e5003e1a483ac800b11c4001c00300320014006c2a1006225d4ba6818c800b00cc89b80190066003400280030646042cba68067035e003c0a64033800a000c08581850066010c271814507e600dc9a4815d0ba60102021c003021600640c68e9b101900de0198003030a001408584e3028a0fcc9a485d3006e010640a824303ae03e201bc03300060514ac4801900ee000c0d9834726924ff4006803700325b4449c804105ca0ca2019c0032b12003400284cd0066000cac4810b030a04440eb827129f6157404c403393d64e142e685c90dee1eba006c0050006042c01b8019038e088c35d86bf016e151c088800d2b12010c17882d7028a04fc3148d510dee1b3401981ab101a02cc1078207041250a422881d92dba012a019c10b016e04440e3815d1212019c019820928521144172804b9b6a1e1c0e58fdc8087000ca3d94730319003600c81c7006e000424c9135000a000c08586bf016e04441ea86bb05320034406820f040e06d474d81132e9a015c2288da31df100360d98261072a1be4012842d06950016001810b030a023c002888f001a036c0d7400d800a0064006880d0006028c047810b030a223c0238e9b008605ac1e4400d811e000c0858185111e011c35d810b030a00644068643005a3a6c03984d908fa14ba002c0a30006006402580050aae00dc001810b035e06cc130815d068e0d241ca800d022e13dc001810b0032071c484820928da25d410384b102a202b41608445291207743c38ae306860862006c003021606bc051800d03821b02006c0030216155c047818500320032002c557011e000c085818500320014006d59528c64d64056800c800b000c051804f00b20064360956b000a0036006806680b300dc00c800303660e5414a834902ba042c0d786bb12120824a36820702e212c4504404f8032012e03c86512ad61b0440688150ca619441cb81d8806f000c1c880d707620d040f283b3003200dc11182012aba203201bc0030722035c1d88345068225340f2820d0766061400c8037011e203415b81ff0842086c26c40378216061405b81d50a8e0b5440682ed05961332001c003006e0e3c034829701ae0064a7e94c90096) (ReplayFast.packedGroup 6 0x1be40b08ce280371454242830b059a000c01294cf0daa431c88190f715c243a41fe820922190046a588b3d0db6039414f867700865372007c13b002200bc085800f005a006c27b8139004e00845338bb500520474b3490470eee32a43b0831102c9008600d812d004e0044021813b02160adc0a7819d0b3a0ef481b902f018a031c7ac961f1dcd006e09d8001007a003c008802f02162ed408e803f005a006c0528020807b00f412c8010807f018c008403d801e00b400d8011005e042c0018bb5023a029428480218022010c09d810b03bd006e0078011008e299a007c00f2172003c09d801b14c60044017813909e9003e09d801b14c60044017800f011a04e42ce92930a1228ac87783110d4e1a94010400f8036004401e838d001e59bc504400f802200f41c6801b14ba042c4f9804302761dec50e88dd063607b423a800f04cd00f6085801b13e604ec008802f14c60474021814f2081006e09d80110036010468e401b807a006c09d8011005e0004b34811d0eee4c7c0dd403d803604ec0ce803f00221a4c01e838f00b100f608580bb017a096c4a18f72804f04ec000401b804e006c037813b088e3444223801106ea029409d8895002200bc1c6803d05fe5aca013c01100360dd403780a508a604ec01780012cd21de43a980271a7a073a013c011027601741b6401b80de04ec008802f00360004b3487790ea6009c140951e804f004409d8aef0fba239200dc06f02760044017801b050230544728075004e2f6200dc18b00de114c09d8011005e01ec013807900ea006c60a407b88a604ec008802f11ca020cb0e80cd023a331a03cc13b002200bc5ec8ca5010604740664075acd204740e2877680df01bc01fc01102160dd41bb803f15b901be085813b00222ec43768b8100bb0e3402cc31b007b0eac0084027a526004601e8011004e00640858bb4807b004408589f30216004402c8ba8802300f4118813b004e004400c80010216160448d81a70ef24a6c3d187c1012a01bc03a8b4718d60d8c02e4075807a042c09d80270022006411885811236069c94d87c10ef21e8c04a806f017a02ec7b992cd00d501be085891b004e006405e80bb013100f609d80270022006401e8a671a4233ac5a3838506c6537c68b403d807a0e145228cdf00b3114c09d8027003a0004037813b004e00740008479220d00f609d80270002154c01e8059148a337c03a8bef00f20b4c2504079948a337c642835719ad01d6140833a80b301e402c8a5d007a04ec01380010b02154c0de8a3905a628ac187807504dd01e602c8a5d1412093403ac117004e007400c813b00020d64005806f811a11e48774059807a0d8c2c08921055a4a7a01ec13b004e00444ef8b2108322cda013c0270276042c04b8059017611d401e839300f207b403a4059827600040e38087006e0164522850900de59a43bc87e900fa0294001811d004e01ec04d8f5d1f463f041f98430813704e47bc407d8c760b8c1d4807c80f701640438037038e01bc09d8001148a59a43bc873f014a19e40a14059812e071c013831300f6016204bc06f038e04ec000811d004e042c04d408780de071c09d8001023a009c0858097010e026e0a786f901360c4c818409b99660c043f24097838e009c08580bb017a246c04b809985563dca04bc31300b10256085891b148a299c21482631439021e0e38087012a0c4c5224095810e071c189808700de071c09d8001023a337c1889669190a1ddc4c9931f0dd606ea043c087038e04ec2848000810f071c037813b0002021c4d78a44810f04ec000806f038e04740438165014a1d742f08cde80df009c09d800102162e340e3831300b201ec037408b822e08ba03dc3930276042c01e81ed00f208dc03a407983da0e4c09d810b2aca0bd423a82ea80df071c085813b029e1be45c0811f20a5016608580bb12363d9201ec13b021655b4076847504c9009e09d803d004e04ec1048058804f04ec085813904a2009a01ec0030079012e05282e31ed5011e0018258807b023403c403b88a2019a019c07b14cd00c60ab8076805b00dc690402b870a2672014c6f90421002e005802a804f011c0e3800b8052002c8208027040a07fc0ab83c928ae0154ae69111214642e4846911d0b7e3c0a013c1570052002c013803112720f22013c027208100a6820802900560824013402b8056071a014c03b038e00ec104802d040e00c401489392e9a080c001800b0766432c86e90ed21463de485c908d131603fc6588281113d00a601581c70016410406a81f702820154104942b004f432c0ac8fee8017002c0148027006a24ec033974d00a600cc104806f007a521402580271276095400080690092116a037c0352a19012e9199245080e48fa01ec03d227a406c8af8fbf249649140259198807b00f41fe8fc7204245ac9319081234e012e1139432807b49ec7e991752286409c8dd85f70c4a51aa019c03500ce014c014802700660a141ea820a806700cc01a806700a65d3449d8029004e4104045803d27ea00040e382b5023e04740258f5720363fcc1d483e107fa02bc0c4404b82b2474c8f8806f22a900f601380d4806700d449d8027021a071c7c0948521da000424c804b08b500a6102800b040e00ca013c0270006066a013c605000600d4820801d025a521401e810d038e)))) (q (q (ReplayFast.packedGroup 6 0x540d1877910aa004c577804b0cbe00a2009c009000601bc59080810b1a00540d1877525421de439f8021006e19e40cf838f06ea004c1d540378012112c00180810b1a10ec29c93110c0d008600180090102067c05d804100d63dca00ac00302362c5c001800916661f540488aff002a2bba00bcf6d01463daa001c0090326005c0e3806d006e000c010406f801202042c68313008e2af2010c00900f6022404f400380da0024040808d000601d403f858d008e02940108c40806f009400480810b1a1d3494d8037034501b60048081043a0ddc0e7802f01be01fc03a874d0ea24a6c3b0809306fe0eac17f806c808b0f3488883cd21fa028c05b4009805a0024022806f091a42c2022c04b18110026055802d002e071c004819f1236067c05d8f63008a3162004c18304260024045821d039e0e3caeb80f505663a6405986fe8117337c1cc83132dd600943e287610116002a055c0ab166d02de1e680a921e102d60248f03016a3bda001c003008e012c5f740b5838e049405189091df102ae01680ab1a09023e1b1808680671da40474003800600ca030c00300c100760fc801c8167000ca1b40afabee0072056c003039902aeb20801c8093000c024400f801e0542054c46500390286050801c80d7000c03540a78006065a052c333003900e60018038813f199c00e409d91b6007204dcdff00390266a6f801c812f59d400e4095aac60072049d33d00390246ad6801c811f34cc00e408d819e0072043d29f0039020e041801c810b09f400e4081814a007203ec085003901ee0018cea80f3000c693407581960072037c0030ce501a60018cca80c7000c59d405f80062ed202ec00316fd016e0018ca880b3000c58f405580062d1a026c00315b5012e140801c808f0a0c00e404584f60072020c003017900fe0018d16807b003c0644007802e001c9bd403b803a000c2c4401d8006295c00e857314ce197401d8a2b0dae1c9443887f3007a277c0e7807f2126297201ec01d007628ac021828c8077000c533801d14ae02ac4ef87fb10e21e6c32e83212586287440381991411007600e8a44806f045c005401d800600745338a570cba4a5c951841e803b000c533801d04fe09e45048a39002a287200ec00314ce00740e38a5710a24a5a00ec0030732007400281968057000c078402980060d6427340278006023a012c0030e55008632c8008803f0ca4022400781c2001a00dc04319ad00660958334802f076c021809c801b0154ae640038032009c00b801f003632cc0488019002e007c0018001001a338c5c684ff05923212006cce30ade1b5427f8c8502aa037c098832b1301000e01280032b12007c00b800d175a00845c24025ab1200da00cc017003e00645558017003e2c84001801b002e007c01294b1190a04244ac4025801e2c44a938caf045604ac37c837b0049007e00780190006035c06481c702fe04444c880d509ee02042b1832105fe0adc00d801f060e0dbc0f590f6803f2c041978c70802f007c01d8091005600a418980168053003c1488317000608ac09580011b320cf402f80288057003c01d800d00060244013822b025601a40158313002e003c11584a5094e4d3402d907f21be43a47f082a908b22c1a00bc00f007600340018027022203240158023002e2cca013c00f000608ac09580010222003401e80270032013201ec01911365a5c0ba403b8032071c001803b0cee00341b7809321ed00ee001801f062e0c4c85f8093001900ae007801f001a062c00180190056058401d80a901d2071c08781251fca0524877403b800600ac0b08019003e56240e3831306c613dc9008bad006f0034001803700960064441402b800244dc014c00d0006009e05c8036803f006c00c8aa5001a024c00683990036000c00c8313217e0ca40ff8209040a0a7c855909721e2420413b827d0c32079c2369344801b006c51c8019056e009c00f800d137e0d444e9400d803e003400c8027038e27cc4ef802b14c1007e007800d00320adc001801f0455009e0078019056e003400180810152007e0e38a4513e60c4c1c289af003e04ac000400d80320034ac48019038e0adc5228313072a277ca588a2b00d20c5c02f90bc8037003c00d80d702fe000c064811113220064124854d01020c8416282d5020a003c00c80030036035c06481c702fe04444c882490a9a020419082c505aa035427b856305fe009c1838029076a038caf187670ed64a6c3b0803b007a2ddc07590b5018a0a9201ec00f0036006400180d70192071c013811102fe0c8417f856301aa13dc18382528077006400180d7038e035427b817f05fe083408b8164805336447f58117023608340db4027801e000c00d80d7019204440bf83210032071c04082490a9a0b1416a899106de11dc7f5402184be116430890ce80370b3400d89070001006e00d80210006058401383090702003c001808101920ac401184c7002f000c00c8459002e42fcb4b803b041201540ca4027804e000c00d802101220c241b296430f8a1d8411782d9012642fc0ff9096804f000c0b0801b00420244184838100321f446c194bb16790086166859d00060584530834d003700640e3801b00060b341bd816119c61b5428a830b06063214a938b2102aa037c0b3875f100a125412f8cd680370b34001801b004a) (ReplayFast.packedGroup 4 0x4c18982251679005e000805900c60c4c04296d72c35005600a83130002009c02a80af08721f0a00ac02700022c6c28a805902ae0052009c001164100260018b8c8003055c00d8009000214240c58909008a081c009818b004602d412380168027062c02280b50026005a00dc00900620494054818b02ae013c00d80e3008a002401880a90412338c0028313008e45ea00dc0051fc5005e03e80831805005601280450016219c01580ad002625d40a28147041209c4b6895cd08c2007a009c0ad0c5a00ac0058237054e01441048207072a0bd4ae682dc801301ec0048313002a016c0098078802b002403c8235025e267408b838100760cdc034401383c62672004c18b02ae049401f800500fa004c09580090059004e02489091e81002600083a9032644dc86f40038026000c0ab80090102067c0c981251106005a009c0030012055c040819f11063de2001c003001202042c68013011e000c0048013070a0d8c04c803e8027004c017807a8027071c00d8003001201f400e80130d32026c04a874f065600ca009c003001202042c6809d012e0cac3ff877d0125000e00180150041000e0098003038e010c5904015802a000c00480810b1a02841c28047010e2bbc04a835f00fe1964587401580060152009c00300aa000c00480810b1a)) (q (ReplayFast.packedGroup 3 0x15c114820700725c3a007c003024a00245d68011001e055c027801305fe011405682072da20b1ca938acc8027000c0928009175a0044007800100262b3436a8321008a00e48634013800600245d68125065d004600180092a4e0132007c00302ae013c0048bad00020a7c18880650db219dc8068209063640941e6804d070e0172004c00900020364008815700020834007831b03ca5d3401a897500320e44a9282ef067e01cc01580b0801300040f28157024a2034961805b008a0e44120806104125952000c02500020444002803c8003000c0008bad0012017c189942f015d00260048001804e00540008aef002e) (q (ReplayFast.packedGroup 1 0xc0ab8009000e01dc11b800106360bbca12815700a6080c033803500e5000e0ce80030781001e0ab8001001e073c16f8007252a0034190800b068e) (ReplayFast.packedGroup 0 0x1400180a7000201c2001c02f0003055c004800700ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32899 : (runProg 6 (evenMask 217) (s32899,get4 s32899 0) p32899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h62 h63 h64 h68 h72 h80 h84 h88 h100 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s32899 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R Z7235 u88 88),(R u1 Z18 1)⟩,⟨(R u84 Z1024 84),(R (R Z4805 u72 72) u103 103),(R Z7740 u64 64),(R u84 Z1024 84)⟩,⟨Z1829,(R Z5477 u102 102),Z1829,Z1829⟩,⟨(R u113 Z2552 113),Z6382,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z251,(R Z3990 u72 72),(R (R Z7403 u16 16) u80 80),Z251⟩,⟨Z1217,(R Z4957 u102 102),Z1217,Z1217⟩,⟨(R u109 Z2122 109),Z5602,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2810,Z6572,Z2810,Z2810⟩⟩,⟨⟨Z501,(R (R Z4252 u63 63) u127 127),(R (R Z7470 u16 16) u80 80),Z501⟩,⟨Z1414,Z5115,Z1414,Z1414⟩,⟨(R u60 Z2248 60),(R (R (R Z5785 u63 63) u100 100) u127 127),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3054 60),(R (R Z6944 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4592 u102 102) u103 103),(R Z7638 u88 88),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1554 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,(R (R Z6176 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3489,Z7086,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R Z7271 u64 64),Z35⟩,⟨Z1096,(R Z4827 u72 72),Z7757,Z1096⟩,⟨Z1942,Z5515,Z1942,Z1942⟩,⟨(R u49 Z2589 49),Z6428,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z306,(R Z4032 u72 72),(R (R Z7421 u16 16) u80 80),Z306⟩,⟨Z1310,Z4995,Z1310,Z1310⟩,⟨Z2174,(R (R Z5637 u63 63) u127 127),Z2174,Z2174⟩,⟨Z2852,Z6612,Z2852,Z2852⟩⟩,⟨⟨Z524,(R (R Z4366 u63 63) u127 127),(R (R (R Z7487 u16 16) u64 64) u80 80),Z524⟩,⟨(R u84 Z1450 84),(R (R Z5147 u63 63) u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2269,(R (R (R Z5834 u63 63) u103 103) u127 127),Z2269,Z2269⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6977 u88 88),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4670 u63 63) u127 127),(R Z7663 u88 88),(R Z745 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5285 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6252,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3536,(R (R Z7117 u64 64) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3811,(R (R (R Z7306 u16 16) u64 64) u80 80),Z88⟩,⟨Z1139,(R Z4854 u72 72),Z7782,Z1139⟩,⟨Z2031,(R (R Z5541 u63 63) u127 127),Z2031,Z2031⟩,⟨(R Z2651 u20 20),(R Z6474 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z356,(R (R Z4119 u63 63) u127 127),(R (R Z7437 u16 16) u80 80),Z356⟩,⟨Z1354,(R (R Z5041 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2204,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2204,Z2204⟩,⟨(R Z2888 u88 88),Z6668,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z554,Z4422,(R Z7551 u64 64),Z554⟩,⟨(R u93 Z1486 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z6060,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3337,Z7009,Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4741 u72 72) u100 100),(R (R Z7686 u64 64) u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5424,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2493 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3614,Z7145,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,Z7355,(R u65 Z130 65)⟩,⟨Z1169,(R (R (R Z4888 u63 63) u72 72) u127 127),Z7809,Z1169⟩,⟨Z2047,(R (R Z5571 u63 63) u127 127),Z2047,Z2047⟩,⟨Z2750,Z6536,Z2750,Z2750⟩⟩,⟨⟨Z471,(R (R Z4187 u63 63) u127 127),(R (R Z7454 u16 16) u80 80),Z471⟩,⟨Z1388,Z5089,Z1388,Z1388⟩,⟨Z2229,Z5732,Z2229,Z2229⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6900 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z586 u4 4) u16 16),(R Z4521 u103 103),Z7605,(R (R Z586 u4 4) u16 16)⟩,⟨(R u29 Z1502 29),(R Z5226 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),Z6114,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3434,(R (R Z7069 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z934,(R Z4769 u72 72),Z7712,Z934⟩,⟨Z1773,(R (R Z5453 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u113 Z2518 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3649,(R (R Z7193 u16 16) u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,Z7239,(R u65 Z22 65)⟩,⟨(R u84 (R u68 Z1035 68) 84),(R (R (R Z4812 u63 63) u72 72) u127 127),Z7744,(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1839,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1839,Z1839⟩,⟨(R u113 Z2556 113),Z6392,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,(R Z3998 u72 72),(R (R Z7408 u16 16) u80 80),Z267⟩,⟨Z1254,(R (R Z4965 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2151,(R (R Z5609 u100 100) u103 103),Z2151,Z2151⟩,⟨(R Z2835 u127 127),Z6580,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z505,Z4327,(R (R Z7474 u16 16) u80 80),Z505⟩,⟨(R u60 Z1420 60),(R Z5119 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2252 60),(R Z5797 u102 102),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3061 60),Z6950,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4603 u102 102),(R Z7644 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z5261,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2393 45),Z6192,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3496,Z7093,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R Z7291 u64 64),(R u1 Z43 1)⟩,⟨Z1107,(R Z4833 u72 72),Z7769,Z1107⟩,⟨Z1947,(R Z5522 u100 100),Z1947,Z1947⟩,⟨(R u113 Z2603 113),Z6436,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z317,(R (R (R Z4047 u63 63) u72 72) u127 127),(R (R (R Z7425 u16 16) u80 80) u88 88),Z317⟩,⟨Z1327,Z5006,Z1327,Z1327⟩,⟨Z2178,(R (R Z5649 u63 63) u127 127),Z2178,Z2178⟩,⟨(R Z2864 u64 64),Z6622,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z536,Z4377,(R Z7501 u88 88),Z536⟩,⟨(R Z1462 u124 124),(R (R (R Z5156 u63 63) u100 100) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5856 u63 63) u127 127),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z6984,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z750,(R (R Z4692 u63 63) u127 127),(R Z7667 u88 88),Z750⟩,⟨Z1645,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1645,Z1645⟩,⟨Z2467,Z6272,Z2467,Z2467⟩,⟨Z3546,Z7126,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3820,Z7313,(R u1 Z102 1)⟩,⟨(R Z1145 u88 88),(R (R (R Z4860 u72 72) u100 100) u103 103),Z7794,(R Z1145 u88 88)⟩,⟨Z2035,(R (R (R Z5550 u63 63) u100 100) u127 127),Z2035,Z2035⟩,⟨(R u49 Z2682 49),(R Z6488 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z4134,(R (R Z7442 u16 16) u80 80),(R (R Z374 u4 4) u16 16)⟩,⟨Z1358,(R (R Z5053 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2211,(R (R Z5701 u63 63) u127 127),Z2211,Z2211⟩,⟨(R u113 Z2927 113),(R Z6688 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z558,Z4442,(R Z7571 u88 88),Z558⟩,⟨(R u93 Z1490 93),Z5208,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z6072,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,Z7017,Z3375,Z3375⟩⟩,⟨⟨Z900,(R Z4751 u72 72),Z7692,Z900⟩,⟨Z1723,(R (R Z5430 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2506 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3618,Z7152,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z194,Z3873,Z7364,Z194⟩,⟨(R Z1196 u88 88),Z4904,Z7821,(R Z1196 u88 88)⟩,⟨Z2053,(R (R Z5580 u63 63) u127 127),Z2053,Z2053⟩,⟨Z2764,Z6544,Z2764,Z2764⟩⟩,⟨⟨Z480,Z4202,(R (R Z7458 u16 16) u80 80),Z480⟩,⟨Z1396,(R Z5094 u103 103),Z1396,Z1396⟩,⟨Z2235,(R (R Z5746 u63 63) u127 127),Z2235,Z2235⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z6931 u64 64),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4552 u63 63) u127 127),Z7609,(R u68 Z593 68)⟩,⟨(R u29 Z1506 29),Z5230,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6130,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3452,(R (R Z7073 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z959 u20 20),(R Z4773 u72 72),Z7720,(R Z959 u20 20)⟩,⟨Z1791,Z5458,Z1791,Z1791⟩,⟨(R u49 Z2523 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3656,(R (R Z7197 u16 16) u80 80),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,Z7249,(R u65 Z26 65)⟩,⟨Z1065,(R (R Z4816 u72 72) u100 100),Z7748,Z1065⟩,⟨(R u45 Z1873 45),Z5494,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2575,Z6408,Z2575,Z2575⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4014 u72 72) u102 102),(R (R Z7412 u16 16) u80 80),(R Z294 u72 72)⟩,⟨(R u93 Z1281 93),(R (R Z4978 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2158,(R Z5618 u102 102),Z2158,Z2158⟩,⟨(R (R Z2839 u103 103) u127 127),Z6588,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z509,(R Z4336 u102 102),(R (R (R Z7478 u16 16) u64 64) u80 80),Z509⟩,⟨(R u60 Z1429 60),Z5127,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2256 60),(R (R (R Z5806 u63 63) u102 102) u127 127),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3068 60),(R Z6958 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z696,(R (R (R Z4619 u63 63) u102 102) u127 127),(R Z7652 u88 88),Z696⟩,⟨(R u93 Z1582 93),(R (R Z5269 u100 100) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),Z6200,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3503,(R Z7106 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3763,(R (R Z7296 u16 16) u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1116,(R (R Z4840 u72 72) u102 102),Z7773,Z1116⟩,⟨Z1983,(R (R Z5531 u63 63) u127 127),Z1983,Z1983⟩,⟨(R u113 Z2613 113),(R Z6454 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z340,Z4073,(R (R (R Z7429 u16 16) u80 80) u88 88),Z340⟩,⟨Z1336,(R Z5016 u100 100),Z1336,Z1336⟩,⟨Z2185,Z5659,Z2185,Z2185⟩,⟨Z2869,Z6636,Z2869,Z2869⟩⟩,⟨⟨Z543,(R Z4386 u102 102),Z7517,Z543⟩,⟨(R u29 Z1473 29),(R Z5160 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6034,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6994,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4719 u63 63) u127 127),(R Z7671 u88 88),(R Z773 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5302 u63 63) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2475,(R (R Z6294 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3569,Z7131,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3826,(R Z7335 u88 88),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1149,(R (R Z4869 u72 72) u102 102),Z7799,Z1149⟩,⟨Z2039,(R (R (R Z5558 u63 63) u102 102) u127 127),Z2039,Z2039⟩,⟨(R u113 Z2719 113),Z6502,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R Z4151 u100 100),(R (R Z7446 u16 16) u80 80),(R (R Z379 u4 4) u16 16)⟩,⟨Z1368,(R Z5063 u100 100),Z1368,Z1368⟩,⟨Z2217,(R (R (R Z5716 u63 63) u100 100) u127 127),Z2217,Z2217⟩,⟨Z2946,Z6701,Z2946,Z2946⟩⟩,⟨⟨Z562,(R (R Z4467 u63 63) u127 127),Z7581,Z562⟩,⟨(R u93 Z1494 93),(R Z5213 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z6086,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3394,(R Z7030 u64 64),Z3394,Z3394⟩⟩,⟨⟨(R Z907 u20 20),(R Z4756 u72 72),Z7703,(R Z907 u20 20)⟩,⟨Z1736,Z5436,Z1736,Z1736⟩,⟨(R u113 Z2510 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3633,Z7161,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3877,Z7380,(R u65 Z221 65)⟩,⟨Z1203,Z4910,Z7830,Z1203⟩,⟨(R (R (R (R Z2079 u72 72) u100 100) u102 102) u103 103),Z5591,(R (R (R (R Z2079 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2079 u72 72) u100 100) u102 102) u103 103)⟩,⟨(R Z2783 u102 102),Z6554,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z488,(R Z4219 u102 102),(R (R Z7462 u16 16) u80 80),Z488⟩,⟨Z1406,Z5103,Z1406,Z1406⟩,⟨Z2239,(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),Z2239,Z2239⟩,⟨Z3041,(R (R Z6935 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R u68 Z605 68),(R (R Z4559 u100 100) u103 103),Z7616,(R u68 Z605 68)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5237 u100 100),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2336 45),Z6140,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3458,(R (R Z7077 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u84 Z969 84),(R Z4779 u72 72),(R Z7731 u64 64),(R u84 Z969 84)⟩,⟨(R Z1815 u100 100),(R (R Z5464 u100 100) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2528 49),Z6360,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3674,Z7206,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3733,Z7259,(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),(R Z4821 u72 72),Z7752,(R u93 Z1082 93)⟩,⟨Z1931,(R (R Z5502 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u49 Z2579 49),Z6416,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4023 u72 72),(R (R Z7416 u16 16) u80 80),(R (R Z299 u72 72) u102 102)⟩,⟨(R u93 Z1293 93),Z4985,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2162,(R Z5626 u103 103),Z2162,Z2162⟩,⟨Z2844,Z6602,Z2844,Z2844⟩⟩,⟨⟨Z517,Z4347,(R (R Z7483 u16 16) u80 80),Z517⟩,⟨Z1442,(R Z5140 u103 103),Z1442,Z1442⟩,⟨Z2260,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2260,Z2260⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6970 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4636 u103 103),(R (R Z7659 u64 64) u88 88),(R Z720 u80 80)⟩,⟨Z1606,(R Z5278 u102 102),Z1606,Z1606⟩,⟨Z2446,Z6224,Z2446,Z2446⟩,⟨Z3528,(R Z7110 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R (R Z7300 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1121,(R (R (R Z4848 u63 63) u72 72) u127 127),Z7778,Z1121⟩,⟨Z1999,Z5535,Z1999,Z1999⟩,⟨(R u113 Z2617 113),(R Z6464 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4096,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R Z349 u72 72) u103 103)⟩,⟨Z1349,(R Z5030 u103 103),Z1349,Z1349⟩,⟨Z2189,(R Z5675 u102 102),Z2189,Z2189⟩,⟨Z2877,Z6656,Z2877,Z2877⟩⟩,⟨⟨Z547,Z4406,Z7532,Z547⟩,⟨(R u29 Z1480 29),Z5173,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2299 45),Z6048,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,Z7001,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4737 u72 72),(R Z7676 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5420,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2484 u80 80),(R (R (R Z6301 u16 16) u80 80) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3589,Z7138,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,Z7344,(R u65 Z126 65)⟩,⟨Z1155,(R (R Z4876 u72 72) u103 103),Z7803,Z1155⟩,⟨Z2043,(R (R (R Z5565 u63 63) u103 103) u127 127),Z2043,Z2043⟩,⟨(R u62 Z2742 62),Z6520,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4165,(R (R Z7450 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1380,Z5067,Z1380,Z1380⟩,⟨Z2222,(R Z5725 u103 103),Z2222,Z2222⟩,⟨(R u60 Z2962 60),Z6887,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z568,(R (R Z4510 u63 63) u127 127),Z7590,Z568⟩,⟨(R u93 Z1498 93),Z5217,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),(R Z6100 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3422,(R (R Z7053 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4760 u72 72) u103 103),Z7707,(R u84 Z923 84)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5442 u63 63) u127 127),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2514 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3641,(R (R Z7189 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3975 u72 72),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z233 65)⟩,⟨Z1210,Z4922,Z7840,Z1210⟩,⟨(R u45 Z2084 45),(R Z5598 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2787,Z6564,Z2787,Z2787⟩⟩,⟨⟨Z496,Z4235,(R (R Z7466 u16 16) u80 80),Z496⟩,⟨Z1410,(R Z5107 u103 103),Z1410,Z1410⟩,⟨Z2243,(R Z5769 u100 100),Z2243,Z2243⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6939 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z4587 u63 63) u100 100) u127 127),Z7630,(R Z614 u80 80)⟩,⟨(R u93 Z1531 93),Z5241,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),Z6152,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3464,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3464,Z3464⟩⟩,⟨⟨Z988,(R Z4801 u72 72),Z7735,Z988⟩,⟨Z1821,(R (R Z5473 u102 102) u103 103),Z1821,Z1821⟩,⟨(R u49 Z2532 49),Z6368,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3680,(R Z7229 u88 88),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R Z7236 u88 88),(R u65 Z19 65)⟩,⟨(R u84 (R u68 Z1025 68) 84),(R Z4806 u72 72),Z7741,(R u84 (R u68 Z1025 68) 84)⟩,⟨Z1830,(R (R (R Z5480 u63 63) u102 102) u127 127),Z1830,Z1830⟩,⟨(R u113 Z2553 113),Z6384,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z261,(R Z3991 u72 72),(R (R Z7404 u16 16) u80 80),Z261⟩,⟨Z1221,Z4959,Z1221,Z1221⟩,⟨Z2133,Z5603,Z2133,Z2133⟩,⟨Z2817,Z6574,Z2817,Z2817⟩⟩,⟨⟨Z502,Z4314,(R (R Z7471 u16 16) u80 80),Z502⟩,⟨Z1416,Z5116,Z1416,Z1416⟩,⟨Z2249,(R (R Z5790 u102 102) u103 103),Z2249,Z2249⟩,⟨(R u60 Z3055 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4594 u102 102),(R Z7640 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5258 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6180,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3491,Z7089,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,Z7275,(R u1 Z40 1)⟩,⟨Z1099,(R (R Z4828 u72 72) u100 100),(R Z7758 u64 64),Z1099⟩,⟨Z1943,Z5516,Z1943,Z1943⟩,⟨(R u49 Z2590 49),Z6430,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z308,(R Z4034 u72 72),(R (R (R Z7422 u16 16) u64 64) u80 80),Z308⟩,⟨Z1321,Z4997,Z1321,Z1321⟩,⟨Z2175,Z5638,Z2175,Z2175⟩,⟨Z2853,Z6614,Z2853,Z2853⟩⟩,⟨⟨Z525,(R (R Z4367 u63 63) u127 127),(R (R (R Z7488 u16 16) u64 64) u80 80),Z525⟩,⟨Z1451,(R (R Z5148 u100 100) u102 102),Z1451,Z1451⟩,⟨Z2272,(R (R Z5842 u63 63) u127 127),Z2272,Z2272⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6979 u88 88),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4671 u63 63) u127 127),(R Z7664 u88 88),(R Z746 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5286 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6256,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3540,Z7121,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,(R Z7308 u88 88),(R u1 Z99 1)⟩,⟨(R Z1142 u88 88),(R Z4855 u72 72),Z7785,(R Z1142 u88 88)⟩,⟨Z2032,(R (R Z5542 u100 100) u102 102),Z2032,Z2032⟩,⟨(R u84 Z2661 84),(R Z6478 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z357,(R (R Z4120 u63 63) u127 127),(R (R Z7438 u16 16) u80 80),Z357⟩,⟨Z1355,Z5042,Z1355,Z1355⟩,⟨Z2207,(R (R Z5692 u63 63) u127 127),Z2207,Z2207⟩,⟨(R Z2889 u88 88),Z6674,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z555,(R Z4430 u100 100),(R Z7556 u64 64),Z555⟩,⟨(R u93 Z1487 93),Z5183,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6062,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3339,Z7010,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4743 u72 72) u103 103),(R (R Z7687 u64 64) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5425,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2497 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3615,Z7146,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3864,Z7359,(R u84 (R u68 Z175 68) 84)⟩,⟨Z1172,(R (R (R Z4893 u63 63) u72 72) u127 127),(R Z7816 u64 64),Z1172⟩,⟨Z2048,Z5572,Z2048,Z2048⟩,⟨(R u62 Z2751 62),Z6538,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z472,(R (R Z4188 u63 63) u127 127),(R (R Z7455 u16 16) u80 80),Z472⟩,⟨Z1389,Z5091,Z1389,Z1389⟩,⟨Z2230,(R (R Z5737 u63 63) u127 127),Z2230,Z2230⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z6902 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z588 u16 16),Z4535,Z7606,(R Z588 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5227 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,Z6118,Z2329,Z2329⟩,⟨Z3437,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3437,Z3437⟩⟩,⟨⟨Z936,(R Z4770 u72 72),Z7715,Z936⟩,⟨Z1774,(R Z5455 u102 102),Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3651,(R (R Z7194 u16 16) u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,Z7240,(R u65 Z23 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4813 u72 72),Z7745,(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1840 u4 4),Z5488,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2557 113),Z6396,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z269,(R Z4001 u72 72),(R (R Z7409 u16 16) u80 80),Z269⟩,⟨(R u29 Z1255 29),(R Z4971 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2152,(R Z5610 u100 100),Z2152,Z2152⟩,⟨(R Z2836 u103 103),Z6582,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z506,(R Z4330 u100 100),(R (R Z7475 u16 16) u80 80),Z506⟩,⟨(R u60 Z1423 60),Z5121,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2253,(R (R (R Z5801 u63 63) u102 102) u127 127),Z2253,Z2253⟩,⟨(R u60 Z3062 60),Z6952,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z671,(R Z4604 u102 102),(R Z7645 u88 88),Z671⟩,⟨(R u29 Z1567 29),Z5264,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z6194,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3498,(R Z7095 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R (R Z7293 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1108,(R (R (R Z4837 u63 63) u72 72) u127 127),Z7770,Z1108⟩,⟨Z1948,Z5525,Z1948,Z1948⟩,⟨(R u113 Z2604 113),Z6440,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z320,Z4050,(R (R (R Z7426 u16 16) u80 80) u88 88),Z320⟩,⟨Z1329,(R (R Z5011 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2182,(R Z5653 u100 100),Z2182,Z2182⟩,⟨(R Z2866 u64 64),Z6624,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z539,Z4378,(R Z7505 u88 88),Z539⟩,⟨(R u29 Z1468 29),(R (R Z5157 u102 102) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2290 u100 100),(R (R Z5859 u63 63) u127 127),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z6987,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z767,(R (R Z4706 u63 63) u127 127),(R Z7668 u88 88),Z767⟩,⟨(R (R Z1653 u80 80) u88 88),Z5292,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2469,Z6280,Z2469,Z2469⟩,⟨Z3547,Z7128,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3821,Z7314,(R u1 Z103 1)⟩,⟨Z1146,(R (R Z4861 u72 72) u100 100),(R Z7795 u64 64),Z1146⟩,⟨Z2036,(R Z5552 u102 102),Z2036,Z2036⟩,⟨(R u49 Z2688 49),Z6494,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),Z4136,(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z375 u4 4) u16 16)⟩,⟨Z1359,Z5058,Z1359,Z1359⟩,⟨Z2212,(R (R Z5704 u63 63) u127 127),Z2212,Z2212⟩,⟨(R u113 Z2933 113),Z6692,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z559,Z4451,(R Z7576 u88 88),Z559⟩,⟨(R u93 Z1491 93),Z5209,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),Z6078,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3385,Z7018,Z3385,Z3385⟩⟩,⟨⟨Z901,(R Z4753 u72 72),(R Z7696 u64 64),Z901⟩,⟨Z1725,Z5432,Z1725,Z1725⟩,⟨(R u113 Z2507 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3619,Z7153,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3874,Z7367,(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),Z4906,(R Z7822 u64 64),(R Z1197 u88 88)⟩,⟨Z2055,(R (R Z5583 u63 63) u127 127),Z2055,Z2055⟩,⟨Z2773,Z6546,Z2773,Z2773⟩⟩,⟨⟨Z483,Z4206,(R (R Z7459 u16 16) u80 80),Z483⟩,⟨Z1400,Z5096,Z1400,Z1400⟩,⟨Z2236,(R (R Z5749 u63 63) u127 127),Z2236,Z2236⟩,⟨Z2999,(R (R Z6932 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z594,(R (R Z4554 u100 100) u102 102),(R Z7611 u64 64),Z594⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5231,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2333 45),Z6132,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3454,(R (R Z7074 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4774 u72 72) u100 100),Z7721,(R Z960 u20 20)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5459,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2525 49),Z6350,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3660,(R (R Z7199 u16 16) u80 80),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,Z7251,(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),(R (R Z4817 u72 72) u102 102),Z7749,(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),Z5495,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2576 49),Z6410,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4015 u72 72) u102 102),(R (R Z7413 u16 16) u80 80),(R (R Z295 u72 72) u102 102)⟩,⟨(R u93 Z1286 93),Z4979,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,(R Z5619 u102 102),Z2159,Z2159⟩,⟨Z2840,Z6592,Z2840,Z2840⟩⟩,⟨⟨Z510,(R Z4338 u103 103),(R (R Z7480 u16 16) u80 80),Z510⟩,⟨(R u60 Z1432 60),Z5131,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2257,(R Z5807 u102 102),Z2257,Z2257⟩,⟨(R u60 Z3072 60),Z6962,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z715,(R (R (R Z4620 u63 63) u102 102) u127 127),(R Z7653 u88 88),Z715⟩,⟨(R u93 Z1590 93),(R Z5272 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),Z6202,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3505,(R Z7107 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3764,(R (R Z7297 u16 16) u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1118,(R (R Z4841 u72 72) u103 103),(R Z7775 u64 64),Z1118⟩,⟨Z1984,(R Z5532 u100 100),Z1984,Z1984⟩,⟨(R u113 Z2614 113),(R Z6456 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z343,Z4074,(R (R (R Z7430 u16 16) u80 80) u88 88),Z343⟩,⟨Z1341,(R (R (R Z5020 u63 63) u100 100) u127 127),Z1341,Z1341⟩,⟨Z2186,(R (R Z5662 u63 63) u127 127),Z2186,Z2186⟩,⟨Z2871,Z6640,Z2871,Z2871⟩⟩,⟨⟨Z544,(R Z4388 u102 102),Z7522,Z544⟩,⟨(R u29 Z1474 29),(R (R (R Z5164 u63 63) u102 102) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z6042 u16 16) u80 80),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3317,Z6995,Z3317,Z3317⟩⟩,⟨⟨(R Z774 u80 80),(R Z4733 u72 72),(R (R Z7672 u64 64) u88 88),(R Z774 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5306 u63 63) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2478,(R (R Z6296 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3572,Z7134,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3827,(R Z7336 u88 88),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1151,(R (R Z4871 u72 72) u102 102),Z7800,Z1151⟩,⟨Z2040,(R Z5560 u103 103),Z2040,Z2040⟩,⟨(R u113 Z2726 113),Z6508,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4155 u102 102),(R (R Z7447 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1369,(R Z5064 u102 102),Z1369,Z1369⟩,⟨Z2219,(R Z5718 u102 102),Z2219,Z2219⟩,⟨(R u62 (R u60 Z2947 60) 62),Z6704,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z563,(R (R Z4468 u63 63) u127 127),Z7586,Z563⟩,⟨(R u93 Z1495 93),(R Z5214 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z6088,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3395,(R (R Z7038 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R u84 Z920 84),(R Z4757 u72 72),(R Z7704 u64 64),(R u84 Z920 84)⟩,⟨Z1737,Z5437,Z1737,Z1737⟩,⟨(R u113 Z2511 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3635,(R Z7162 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3878,Z7386,(R u65 Z226 65)⟩,⟨Z1204,Z4915,(R Z7831 u64 64),Z1204⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z5592,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R (R Z2784 u102 102) u126 126),Z6556,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z489,(R Z4223 u103 103),(R (R Z7463 u16 16) u80 80),Z489⟩,⟨Z1407,Z5104,Z1407,Z1407⟩,⟨Z2240,(R (R Z5762 u100 100) u103 103),Z2240,Z2240⟩,⟨Z3045,(R (R Z6936 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R u68 Z606 68),(R Z4563 u100 100),(R Z7617 u64 64),(R u68 Z606 68)⟩,⟨(R u93 Z1527 93),(R Z5238 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6146,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3460,(R (R Z7078 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R u84 Z970 84),(R (R (R Z4783 u63 63) u72 72) u127 127),(R Z7732 u64 64),(R u84 Z970 84)⟩,⟨(R Z1817 u103 103),(R (R Z5465 u100 100) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2529 49),Z6362,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3675,(R Z7226 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3735,(R Z7264 u64 64),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),(R Z4822 u72 72),(R Z7753 u64 64),(R u93 Z1083 93)⟩,⟨Z1936,(R (R Z5505 u63 63) u127 127),Z1936,Z1936⟩,⟨(R u49 Z2586 49),Z6420,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,(R Z4027 u72 72),(R (R Z7418 u16 16) u80 80),Z300⟩,⟨(R u93 Z1299 93),Z4986,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2164,(R Z5627 u103 103),Z2164,Z2164⟩,⟨Z2846,Z6604,Z2846,Z2846⟩⟩,⟨⟨Z518,Z4351,(R (R Z7484 u16 16) u80 80),Z518⟩,⟨(R u84 Z1444 84),Z5141,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 Z2261 60),(R Z5823 u103 103),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6971 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7660 u88 88),(R Z721 u80 80)⟩,⟨(R Z1627 u16 16),(R Z5279 u102 102),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2456 u64 64),(R (R Z6236 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3531,(R Z7111 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R (R Z7301 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1127,(R (R Z4849 u72 72) u100 100),Z7779,Z1127⟩,⟨Z2001,Z5536,Z2001,Z2001⟩,⟨Z2628,(R Z6468 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4100,(R (R Z7434 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1350,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1350,Z1350⟩,⟨Z2197,(R (R (R Z5679 u63 63) u102 102) u127 127),Z2197,Z2197⟩,⟨Z2878,Z6658,Z2878,Z2878⟩⟩,⟨⟨Z548,(R (R Z4418 u63 63) u127 127),Z7533,Z548⟩,⟨(R (R u29 Z1483 29) u61 61),Z5174,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2301 45),Z6050,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3331,Z7002,Z3331,Z3331⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4738 u72 72),(R (R Z7677 u64 64) u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5421 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2485 u80 80),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3591,Z7139,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3855,Z7346,(R u65 Z127 65)⟩,⟨Z1158,(R (R Z4878 u72 72) u103 103),Z7804,Z1158⟩,⟨Z2044,Z5566,Z2044,Z2044⟩,⟨(R u62 Z2743 62),Z6524,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4167,(R (R Z7451 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1381,Z5069,Z1381,Z1381⟩,⟨Z2223,(R Z5726 u103 103),Z2223,Z2223⟩,⟨(R u62 Z2965 62),(R Z6889 u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z569,(R (R Z4511 u63 63) u127 127),Z7597,Z569⟩,⟨(R u93 Z1499 93),Z5218,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),Z6108,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3427,(R Z7056 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u84 Z924 84),(R Z4761 u72 72),Z7709,(R u84 Z924 84)⟩,⟨(R Z1762 u100 100),Z5447,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2515 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3642,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3979 u72 72),(R (R Z7400 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1211,(R Z4929 u103 103),(R Z7841 u64 64),Z1211⟩,⟨(R u109 Z2110 109),(R Z5599 u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2797,(R Z6566 u64 64),Z2797,Z2797⟩⟩,⟨⟨Z497,Z4238,(R (R (R Z7467 u16 16) u64 64) u80 80),Z497⟩,⟨Z1411,Z5109,Z1411,Z1411⟩,⟨Z2244,(R (R (R Z5773 u63 63) u100 100) u127 127),Z2244,Z2244⟩,⟨(R Z3049 u124 124),(R (R Z6940 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z618,(R (R (R Z4588 u63 63) u100 100) u127 127),(R Z7635 u88 88),Z618⟩,⟨(R u93 Z1532 93),Z5242,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),Z6154,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3465,Z7082,Z3465,Z3465⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4802 u72 72),Z7736,(R u84 Z1017 84)⟩,⟨Z1823,(R Z5474 u102 102),Z1823,Z1823⟩,⟨(R u113 Z2549 113),Z6376,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3682,(R Z7230 u88 88),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R (R Z7237 u64 64) u88 88),(R u65 Z20 65)⟩,⟨(R u84 (R u68 Z1029 68) 84),(R Z4808 u72 72),Z7742,(R u84 (R u68 Z1029 68) 84)⟩,⟨Z1832,(R Z5482 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2554 113),Z6386,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z262,(R Z3992 u72 72),(R (R Z7405 u16 16) u80 80),Z262⟩,⟨(R Z1223 u20 20),Z4960,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2136,(R (R Z5607 u63 63) u127 127),Z2136,Z2136⟩,⟨Z2820,Z6576,Z2820,Z2820⟩⟩,⟨⟨Z503,Z4316,(R (R Z7472 u16 16) u80 80),Z503⟩,⟨(R u60 Z1417 60),(R Z5117 u100 100),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2250 60),(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3056 60),(R Z6947 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4595 u102 102),(R Z7641 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5259 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2384 45),Z6184,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3493,Z7091,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,Z7280,(R u1 Z41 1)⟩,⟨Z1102,(R (R Z4830 u72 72) u103 103),(R Z7762 u64 64),Z1102⟩,⟨Z1945,(R (R Z5520 u63 63) u127 127),Z1945,Z1945⟩,⟨(R u49 Z2591 49),Z6432,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z309,(R Z4035 u72 72),(R (R (R Z7423 u16 16) u80 80) u88 88),Z309⟩,⟨Z1322,(R (R Z5001 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2176,(R (R Z5642 u63 63) u127 127),Z2176,Z2176⟩,⟨Z2856,Z6616,Z2856,Z2856⟩⟩,⟨⟨Z530,(R (R Z4368 u63 63) u127 127),Z7497,Z530⟩,⟨(R u84 Z1453 84),(R (R Z5149 u100 100) u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2275,(R (R Z5846 u63 63) u127 127),Z2275,Z2275⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z6981 u64 64) u88 88),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4690 u63 63) u127 127),(R Z7665 u88 88),(R Z747 u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5287 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6260,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3542,Z7122,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,Z7309,(R u1 Z100 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z4858 u63 63) u72 72) u127 127),(R Z7786 u64 64),(R Z1143 u88 88)⟩,⟨Z2033,(R (R Z5543 u100 100) u103 103),Z2033,Z2033⟩,⟨(R u84 Z2667 84),(R Z6480 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z363,Z4124,(R (R Z7439 u16 16) u80 80),Z363⟩,⟨Z1356,(R (R Z5046 u63 63) u127 127),Z1356,Z1356⟩,⟨Z2209,Z5693,Z2209,Z2209⟩,⟨(R Z2892 u88 88),Z6676,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z556,(R Z4434 u102 102),(R Z7567 u88 88),Z556⟩,⟨(R u93 Z1488 93),(R (R Z5186 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),Z6066,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3341,Z7011,Z3341,Z3341⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4744 u72 72),Z7688,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5426,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2502 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3616,Z7148,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3866,Z7360,(R u84 (R u68 Z181 68) 84)⟩,⟨Z1186,(R (R (R Z4897 u63 63) u72 72) u127 127),Z7818,Z1186⟩,⟨Z2049,(R (R Z5576 u63 63) u127 127),Z2049,Z2049⟩,⟨(R u62 Z2754 62),Z6540,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z475,Z4194,(R (R Z7456 u16 16) u80 80),Z475⟩,⟨Z1391,(R Z5092 u100 100),Z1391,Z1391⟩,⟨Z2231,Z5738,Z2231,Z2231⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z6916 u64 64),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z590 u4 4) u16 16),(R (R Z4550 u63 63) u127 127),Z7607,(R (R Z590 u4 4) u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5228,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2330 45),Z6120,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3439,(R (R Z7071 u16 16) u80 80),Z3439,Z3439⟩⟩,⟨⟨(R Z957 u20 20),(R Z4771 u72 72),Z7716,(R Z957 u20 20)⟩,⟨Z1788,(R Z5456 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2521 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3652,(R (R Z7195 u16 16) u80 80),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,Z7245,(R u65 Z24 65)⟩,⟨Z1042,(R Z4814 u72 72),Z7746,Z1042⟩,⟨(R Z1843 u4 4),Z5489,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2558 113),(R Z6402 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z281,(R Z4002 u72 72),(R (R (R Z7410 u16 16) u64 64) u80 80),Z281⟩,⟨(R u29 Z1260 29),Z4973,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2156,(R (R (R Z5616 u63 63) u100 100) u127 127),Z2156,Z2156⟩,⟨(R (R Z2837 u103 103) u127 127),Z6584,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z507,(R Z4332 u100 100),(R (R Z7476 u16 16) u80 80),Z507⟩,⟨Z1425,Z5122,Z1425,Z1425⟩,⟨(R u60 Z2254 60),(R Z5802 u102 102),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3066 60),Z6954,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4608 u102 102),(R Z7646 u88 88),(R Z694 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2397 45),Z6196,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3500,Z7099,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R (R Z7294 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1111,(R Z4838 u72 72),Z7771,Z1111⟩,⟨Z1949,Z5526,Z1949,Z1949⟩,⟨(R u113 Z2605 113),Z6444,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z323,Z4054,(R (R (R Z7427 u16 16) u80 80) u88 88),Z323⟩,⟨Z1330,(R (R Z5013 u100 100) u103 103),Z1330,Z1330⟩,⟨Z2183,(R Z5655 u103 103),Z2183,Z2183⟩,⟨Z2867,Z6630,Z2867,Z2867⟩⟩,⟨⟨Z541,(R Z4382 u100 100),(R Z7509 u88 88),Z541⟩,⟨(R u29 Z1470 29),(R Z5158 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2291 u124 124),(R (R Z5865 u63 63) u127 127),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z6992,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4707 u63 63) u127 127),(R Z7669 u88 88),(R Z771 u80 80)⟩,⟨(R Z1654 u88 88),(R (R Z5297 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2472,Z6284,Z2472,Z2472⟩,⟨Z3564,Z7129,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R Z7320 u88 88),(R u1 Z104 1)⟩,⟨(R Z1147 u88 88),(R (R Z4864 u72 72) u100 100),Z7797,(R Z1147 u88 88)⟩,⟨Z2037,(R Z5553 u102 102),Z2037,Z2037⟩,⟨(R u113 Z2708 113),Z6496,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4138,(R (R Z7444 u16 16) u80 80),(R Z377 u16 16)⟩,⟨Z1360,Z5060,Z1360,Z1360⟩,⟨Z2213,(R (R Z5709 u100 100) u103 103),Z2213,Z2213⟩,⟨(R u113 Z2934 113),Z6696,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z560,Z4452,(R (R Z7577 u64 64) u88 88),Z560⟩,⟨(R u93 Z1492 93),Z5210,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),Z6082,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3392,(R Z7021 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R Z905 u20 20),(R Z4754 u72 72),Z7697,(R Z905 u20 20)⟩,⟨Z1733,(R Z5434 u102 102),Z1733,Z1733⟩,⟨(R u113 Z2508 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3620,Z7154,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3875,(R Z7376 u64 64),(R u1 Z200 1)⟩,⟨(R Z1198 u88 88),Z4908,(R Z7826 u64 64),(R Z1198 u88 88)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),Z5587,(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R (R Z2781 u102 102) u126 126),Z6550,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z484,(R Z4215 u100 100),(R (R (R Z7460 u16 16) u64 64) u80 80),Z484⟩,⟨Z1401,Z5098,Z1401,Z1401⟩,⟨Z2237,(R (R (R Z5753 u100 100) u102 102) u103 103),Z2237,Z2237⟩,⟨(R u60 Z3009 60),(R (R Z6933 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u68 Z599 68),(R (R Z4555 u100 100) u102 102),Z7613,(R u68 Z599 68)⟩,⟨(R u29 Z1508 29),(R (R Z5234 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),Z6134,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3455,(R (R Z7075 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4775 u72 72) u102 102),(R Z7722 u64 64),(R u84 Z967 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5460,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2526 49),Z6352,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3671,(R (R Z7200 u16 16) u80 80),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,Z7257,(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R (R Z4818 u72 72) u103 103),Z7750,(R u93 Z1076 93)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5498 u63 63) u127 127),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u49 Z2577 49),Z6412,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4016 u72 72) u102 102),(R (R Z7414 u16 16) u80 80),(R (R Z296 u72 72) u102 102)⟩,⟨(R u93 Z1287 93),Z4980,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2160,(R Z5620 u102 102),Z2160,Z2160⟩,⟨Z2841,Z6596,Z2841,Z2841⟩⟩,⟨⟨Z511,(R Z4340 u103 103),(R (R Z7481 u16 16) u80 80),Z511⟩,⟨Z1440,Z5133,Z1440,Z1440⟩,⟨(R u60 Z2258 60),(R (R (R Z5810 u63 63) u102 102) u127 127),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6964,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4627 u103 103),(R Z7654 u88 88),(R Z718 u80 80)⟩,⟨(R u93 Z1591 93),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6210,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3506,(R Z7108 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3767,(R (R Z7298 u16 16) u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1119,(R Z4842 u72 72),Z7776,Z1119⟩,⟨Z1987,(R Z5533 u102 102),Z1987,Z1987⟩,⟨(R u113 Z2615 113),(R Z6458 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4083 u100 100),(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z347 u72 72)⟩,⟨Z1344,(R Z5024 u102 102),Z1344,Z1344⟩,⟨Z2187,(R (R Z5664 u100 100) u103 103),Z2187,Z2187⟩,⟨Z2872,Z6648,Z2872,Z2872⟩⟩,⟨⟨Z545,(R Z4390 u103 103),Z7524,Z545⟩,⟨(R u29 Z1475 29),(R Z5166 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2297 45),(R (R Z6044 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3323,Z6996,Z3323,Z3323⟩⟩,⟨⟨Z776,(R Z4734 u72 72),(R Z7673 u88 88),Z776⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5309 u63 63) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2482,(R (R Z6298 u16 16) u80 80),Z2482,Z2482⟩,⟨Z3575,(R Z7136 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3829,(R Z7340 u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1152,(R (R Z4872 u72 72) u102 102),Z7801,Z1152⟩,⟨Z2041,(R Z5561 u103 103),Z2041,Z2041⟩,⟨Z2731,Z6512,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z4162,(R (R Z7448 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1370,(R Z5065 u103 103),Z1370,Z1370⟩,⟨Z2220,(R Z5719 u102 102),Z2220,Z2220⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z6712 u64 64),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z564,Z4487,(R Z7587 u64 64),Z564⟩,⟨(R u93 Z1496 93),Z5215,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),Z6090,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3412,(R Z7041 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4758 u72 72) u100 100),Z7705,(R u84 Z921 84)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5438,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2512 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3637,(R Z7169 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3879,Z7395,(R u65 Z227 65)⟩,⟨Z1205,Z4916,(R Z7832 u64 64),Z1205⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5593,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6558,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z491,Z4226,(R (R Z7464 u16 16) u80 80),Z491⟩,⟨Z1408,(R Z5105 u100 100),Z1408,Z1408⟩,⟨Z2241,(R (R Z5764 u100 100) u103 103),Z2241,Z2241⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6937 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z607,(R Z4564 u100 100),(R Z7622 u64 64),Z607⟩,⟨(R u93 Z1528 93),(R Z5239 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),Z6148,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3462,(R (R Z7079 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z979,(R Z4799 u72 72),Z7733,Z979⟩,⟨Z1819,(R Z5469 u100 100),Z1819,Z1819⟩,⟨(R u49 Z2530 49),Z6364,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3677,(R Z7227 u88 88),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3737,Z7265,(R u65 Z32 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z4825 u63 63) u72 72) u127 127),Z7754,(R u93 Z1088 93)⟩,⟨Z1937,(R Z5511 u100 100),Z1937,Z1937⟩,⟨(R u49 Z2587 49),Z6424,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z302,(R Z4029 u72 72),(R (R Z7419 u16 16) u80 80),Z302⟩,⟨Z1304,(R (R Z4990 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2165,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2165,Z2165⟩,⟨Z2847,Z6606,Z2847,Z2847⟩⟩,⟨⟨Z519,Z4356,(R (R (R Z7485 u16 16) u64 64) u80 80),Z519⟩,⟨Z1445,Z5142,Z1445,Z1445⟩,⟨(R u60 Z2262 60),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z6974 u88 88),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z722,(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7661 u88 88),Z722⟩,⟨(R Z1628 u64 64),(R Z5281 u102 102),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2457 u16 16),(R Z6246 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3533,(R Z7113 u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3797,(R (R Z7302 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1128,(R (R Z4851 u72 72) u103 103),Z7780,Z1128⟩,⟨Z2002,Z5537,Z2002,Z2002⟩,⟨(R u60 Z2642 60),(R Z6470 u88 88),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4104,(R (R Z7435 u16 16) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1352,Z5036,Z1352,Z1352⟩,⟨Z2198,(R Z5681 u103 103),Z2198,Z2198⟩,⟨Z2880,Z6660,Z2880,Z2880⟩⟩,⟨⟨Z550,(R (R Z4419 u63 63) u127 127),(R Z7538 u64 64),Z550⟩,⟨(R u93 Z1484 93),(R (R Z5177 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),(R Z6054 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3333,Z7003,Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4739 u72 72),(R Z7678 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5422 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2486 u80 80),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3595,Z7142,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,Z7351,(R u65 Z128 65)⟩,⟨Z1164,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z7805,Z1164⟩,⟨Z2045,Z5567,Z2045,Z2045⟩,⟨(R u62 Z2748 62),Z6528,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z455,Z4175,(R (R (R Z7452 u16 16) u64 64) u80 80),Z455⟩,⟨Z1382,(R (R Z5072 u63 63) u127 127),Z1382,Z1382⟩,⟨Z2224,(R Z5727 u103 103),Z2224,Z2224⟩,⟨Z2982,Z6892,Z2982,Z2982⟩⟩,⟨⟨Z575,(R (R Z4512 u63 63) u127 127),Z7598,Z575⟩,⟨Z1500,(R (R Z5221 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2325 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3432,Z7061,Z3432,Z3432⟩⟩,⟨⟨Z926,(R Z4763 u72 72),Z7710,Z926⟩,⟨Z1765,Z5449,Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3644,(R (R Z7191 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z244,(R Z3980 u72 72),(R (R Z7401 u16 16) u80 80),Z244⟩,⟨Z1215,(R (R Z4936 u63 63) u127 127),(R Z7842 u64 64),Z1215⟩,⟨(R u109 Z2115 109),(R Z5600 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2806,(R Z6568 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z498,(R (R Z4250 u63 63) u127 127),(R (R Z7468 u16 16) u80 80),Z498⟩,⟨Z1412,Z5110,Z1412,Z1412⟩,⟨(R u60 Z2245 60),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6941 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4589 u102 102) u103 103),(R Z7636 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z6156,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3467,(R Z7083 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R (R Z4803 u72 72) u100 100),Z7738,(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1824,(R Z5475 u102 102),Z1824,Z1824⟩,⟨(R u113 Z2550 113),Z6378,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3684,(R Z7231 u88 88),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3710,Z7238,(R u65 Z21 65)⟩,⟨(R u84 (R u68 Z1031 68) 84),(R Z4809 u72 72),Z7743,(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1835,(R Z5483 u103 103),Z1835,Z1835⟩,⟨(R u113 Z2555 113),Z6388,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z263,(R Z3994 u72 72),(R (R Z7406 u16 16) u80 80),Z263⟩,⟨(R Z1224 u20 20),Z4962,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2150,(R (R Z5608 u100 100) u102 102),Z2150,Z2150⟩,⟨(R (R Z2834 u103 103) u127 127),Z6578,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z504,Z4318,(R (R (R Z7473 u16 16) u64 64) u80 80),Z504⟩,⟨Z1419,(R Z5118 u102 102),Z1419,Z1419⟩,⟨Z2251,(R Z5796 u102 102),Z2251,Z2251⟩,⟨(R u60 Z3060 60),Z6948,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4602 u102 102),(R Z7643 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5260 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),(R Z6188 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3495,Z7092,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R Z7282 u64 64),(R u1 Z42 1)⟩,⟨Z1105,(R Z4831 u72 72),Z7766,Z1105⟩,⟨Z1946,Z5521,Z1946,Z1946⟩,⟨(R u113 Z2602 113),Z6434,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z310,(R (R (R Z4046 u63 63) u72 72) u127 127),(R (R (R Z7424 u16 16) u80 80) u88 88),Z310⟩,⟨Z1323,Z5005,Z1323,Z1323⟩,⟨Z2177,(R (R Z5646 u63 63) u127 127),Z2177,Z2177⟩,⟨Z2859,Z6620,Z2859,Z2859⟩⟩,⟨⟨Z531,Z4370,(R Z7500 u64 64),Z531⟩,⟨(R u84 Z1456 84),(R Z5151 u100 100),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2281,(R (R Z5849 u63 63) u127 127),Z2281,Z2281⟩,⟨Z3310,Z6982,Z3310,Z3310⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4691 u63 63) u127 127),(R (R Z7666 u64 64) u88 88),(R Z748 u16 16)⟩,⟨Z1639,(R Z5288 u103 103),Z1639,Z1639⟩,⟨Z2466,Z6268,Z2466,Z2466⟩,⟨Z3545,Z7125,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3818,Z7311,(R u1 Z101 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z4859 u72 72) u100 100) u102 102),(R Z7790 u64 64),(R Z1144 u88 88)⟩,⟨Z2034,(R Z5546 u100 100),Z2034,Z2034⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z6484 u88 88),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z369,Z4132,(R (R Z7441 u16 16) u80 80),Z369⟩,⟨Z1357,(R (R Z5050 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2210,(R (R Z5697 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u113 Z2921 113),Z6680,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z557,(R Z4438 u103 103),(R Z7570 u88 88),Z557⟩,⟨(R u93 Z1489 93),(R (R Z5189 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z6070,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3363,Z7016,Z3363,Z3363⟩⟩,⟨⟨Z883,(R (R (R Z4750 u63 63) u72 72) u127 127),Z7689,Z883⟩,⟨Z1712,Z5427,Z1712,Z1712⟩,⟨(R u49 Z2505 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3617,(R Z7151 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u100 100),Z3868,Z7363,(R (R (R u68 Z189 68) u72 72) u100 100)⟩,⟨(R Z1195 u88 88),(R (R (R Z4900 u63 63) u72 72) u127 127),Z7820,(R Z1195 u88 88)⟩,⟨Z2050,Z5577,Z2050,Z2050⟩,⟨Z2757,Z6542,Z2757,Z2757⟩⟩,⟨⟨Z478,Z4196,(R (R Z7457 u16 16) u80 80),Z478⟩,⟨Z1395,(R Z5093 u102 102),Z1395,Z1395⟩,⟨Z2232,(R (R Z5742 u63 63) u127 127),Z2232,Z2232⟩,⟨(R Z2996 u124 124),(R (R Z6917 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z591 u4 4) u16 16),(R (R Z4551 u63 63) u127 127),Z7608,(R (R Z591 u4 4) u16 16)⟩,⟨(R u29 Z1505 29),Z5229,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),(R Z6122 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3451,(R (R Z7072 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R Z958 u20 20),(R Z4772 u72 72),(R Z7717 u64 64),(R Z958 u20 20)⟩,⟨Z1789,Z5457,Z1789,Z1789⟩,⟨Z2522,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2522,Z2522⟩,⟨Z3653,(R (R Z7196 u16 16) u80 80),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,Z7248,(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),(R Z4815 u72 72),(R Z7747 u64 64),(R u29 Z1044 29)⟩,⟨(R Z1844 u4 4),(R (R Z5493 u63 63) u127 127),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2574,(R Z6404 u88 88),Z2574,Z2574⟩⟩,⟨⟨Z290,(R (R Z4011 u72 72) u100 100),(R (R (R Z7411 u16 16) u80 80) u88 88),Z290⟩,⟨(R u29 Z1261 29),Z4974,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2157,(R (R Z5617 u102 102) u103 103),Z2157,Z2157⟩,⟨(R (R Z2838 u103 103) u127 127),Z6586,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z508,(R Z4334 u102 102),(R (R Z7477 u16 16) u80 80),Z508⟩,⟨(R u60 Z1426 60),(R (R Z5126 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2255,(R Z5803 u102 102),Z2255,Z2255⟩,⟨(R u60 Z3067 60),Z6956,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4618 u63 63) u102 102) u127 127),(R (R Z7651 u64 64) u88 88),(R Z695 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5268 u100 100) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z6198,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3501,Z7100,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3762,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1114,(R (R Z4839 u72 72) u100 100),Z7772,Z1114⟩,⟨Z1950,Z5527,Z1950,Z1950⟩,⟨(R u113 Z2612 113),(R Z6452 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z325,Z4070,(R (R (R Z7428 u16 16) u80 80) u88 88),Z325⟩,⟨Z1335,(R Z5015 u100 100),Z1335,Z1335⟩,⟨Z2184,Z5656,Z2184,Z2184⟩,⟨Z2868,Z6632,Z2868,Z2868⟩⟩,⟨⟨Z542,(R Z4384 u100 100),Z7513,Z542⟩,⟨(R u29 Z1471 29),(R Z5159 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6030,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R (R Z3314 u126 126) u127 127),Z6993,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4708 u63 63) u127 127),(R Z7670 u88 88),(R Z772 u80 80)⟩,⟨(R Z1655 u80 80),Z5298,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2473,Z6288,Z2473,Z2473⟩,⟨Z3566,Z7130,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3825,(R Z7332 u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1148,(R (R (R (R Z4867 u63 63) u72 72) u100 100) u127 127),Z7798,Z1148⟩,⟨Z2038,(R Z5554 u102 102),Z2038,Z2038⟩,⟨(R u113 Z2713 113),Z6500,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z4140,(R (R Z7445 u16 16) u80 80),(R (R Z378 u4 4) u16 16)⟩,⟨Z1363,Z5062,Z1363,Z1363⟩,⟨Z2214,(R Z5710 u100 100),Z2214,Z2214⟩,⟨Z2942,(R Z6700 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z561,(R (R Z4466 u63 63) u127 127),Z7580,Z561⟩,⟨(R u93 Z1493 93),Z5211,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z6084,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3393,(R Z7026 u64 64),Z3393,Z3393⟩⟩,⟨⟨(R Z906 u20 20),(R Z4755 u72 72),Z7698,(R Z906 u20 20)⟩,⟨Z1735,(R Z5435 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2509 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3632,Z7156,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z218,Z3876,Z7377,Z218⟩,⟨(R Z1199 u88 88),Z4909,(R Z7829 u64 64),(R Z1199 u88 88)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103),(R Z5588 u100 100),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103)⟩,⟨(R Z2782 u126 126),Z6552,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z486,(R Z4218 u102 102),(R (R Z7461 u16 16) u80 80),Z486⟩,⟨Z1404,(R (R Z5101 u63 63) u127 127),Z1404,Z1404⟩,⟨Z2238,(R (R Z5757 u100 100) u102 102),Z2238,Z2238⟩,⟨(R Z3025 u63 63),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u68 Z600 68),(R (R Z4556 u100 100) u102 102),Z7614,(R u68 Z600 68)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5236,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6136,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3456,(R (R Z7076 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u84 Z968 84),(R Z4777 u72 72),Z7730,(R u84 Z968 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5463 u63 63) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2527 49),(R Z6354 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3672,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3726,Z7258,(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),(R Z4819 u72 72),Z7751,(R u93 Z1077 93)⟩,⟨Z1930,Z5499,Z1930,Z1930⟩,⟨(R u49 Z2578 49),Z6414,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4019 u72 72) u103 103),(R (R Z7415 u16 16) u80 80),(R (R Z297 u72 72) u102 102)⟩,⟨(R u93 Z1292 93),(R Z4983 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2161,(R (R (R Z5624 u63 63) u102 102) u127 127),Z2161,Z2161⟩,⟨Z2843,(R Z6600 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z512,Z4342,(R (R (R Z7482 u16 16) u64 64) u80 80),Z512⟩,⟨(R u84 Z1441 84),(R (R Z5137 u63 63) u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 Z2259 60),(R (R (R Z5813 u63 63) u102 102) u127 127),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6966,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4631 u103 103),(R Z7657 u88 88),(R Z719 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5277 u102 102) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z6222,Z2435,Z2435⟩,⟨Z3525,(R Z7109 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R (R Z7299 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1120,(R Z4844 u72 72),Z7777,Z1120⟩,⟨Z1996,(R Z5534 u103 103),Z1996,Z1996⟩,⟨(R u113 Z2616 113),(R Z6460 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4094,(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R Z348 u72 72) u103 103)⟩,⟨Z1345,(R (R (R Z5028 u63 63) u102 102) u127 127),Z1345,Z1345⟩,⟨Z2188,(R (R (R Z5671 u63 63) u100 100) u127 127),Z2188,Z2188⟩,⟨Z2874,Z6654,Z2874,Z2874⟩⟩,⟨⟨Z546,(R Z4392 u103 103),Z7525,Z546⟩,⟨(R u29 Z1477 29),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z6046,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,(R Z7000 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4736 u72 72),(R Z7674 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5418,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2483 u80 80),(R (R Z6300 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3579,Z7137,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R Z7341 u88 88),(R u65 Z125 65)⟩,⟨Z1154,(R (R (R (R Z4875 u63 63) u72 72) u102 102) u127 127),(R Z7802 u64 64),Z1154⟩,⟨Z2042,(R Z5562 u103 103),Z2042,Z2042⟩,⟨Z2734,Z6516,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z441 65),Z4163,(R (R Z7449 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1374,Z5066,Z1374,Z1374⟩,⟨Z2221,(R (R (R Z5724 u63 63) u102 102) u127 127),Z2221,Z2221⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z6886 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z565,Z4498,Z7589,Z565⟩,⟨(R u93 Z1497 93),Z5216,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),(R Z6098 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3417,(R Z7052 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4759 u72 72) u102 102),Z7706,(R u84 Z922 84)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5439,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2513 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3639,(R (R Z7188 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3881,(R (R Z7398 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1209,(R (R Z4920 u63 63) u127 127),Z7833,Z1209⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R Z5597 u63 63) u127 127),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R (R Z2786 u102 102) u126 126),Z6560,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z492,Z4227,(R (R Z7465 u16 16) u80 80),Z492⟩,⟨Z1409,(R Z5106 u102 102),Z1409,Z1409⟩,⟨Z2242,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z2242,Z2242⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6938 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u68 Z611 68),(R Z4574 u100 100),(R Z7629 u64 64),(R u68 Z611 68)⟩,⟨(R u93 Z1529 93),Z5240,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6150,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3463,(R (R Z7080 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z980,(R Z4800 u72 72),Z7734,Z980⟩,⟨Z1820,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1820,Z1820⟩,⟨(R u49 Z2531 49),Z6366,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3679,(R Z7228 u88 88),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3738,Z7266,(R u65 Z34 65)⟩,⟨Z1095,(R Z4826 u72 72),Z7756,Z1095⟩,⟨Z1940,Z5514,Z1940,Z1940⟩,⟨(R u49 Z2588 49),Z6426,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z303,(R Z4031 u72 72),(R (R Z7420 u16 16) u80 80),Z303⟩,⟨Z1307,Z4991,Z1307,Z1307⟩,⟨Z2166,Z5633,Z2166,Z2166⟩,⟨Z2850,Z6608,Z2850,Z2850⟩⟩,⟨⟨Z522,(R (R Z4365 u63 63) u127 127),(R (R Z7486 u16 16) u80 80),Z522⟩,⟨(R u84 Z1447 84),Z5144,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2264,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2264,Z2264⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z6975 u88 88),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z724,Z4655,(R Z7662 u88 88),Z724⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5284 u63 63) u102 102) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6248 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3534,(R Z7114 u88 88),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R (R Z7305 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1131,(R Z4852 u72 72),(R Z7781 u64 64),Z1131⟩,⟨Z2030,Z5538,Z2030,Z2030⟩,⟨(R u60 Z2645 60),(R Z6472 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4118 u63 63) u127 127),(R (R Z7436 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1353,Z5037,Z1353,Z1353⟩,⟨Z2199,(R Z5682 u103 103),Z2199,Z2199⟩,⟨Z2883,Z6662,Z2883,Z2883⟩⟩,⟨⟨Z551,(R (R Z4420 u63 63) u127 127),Z7547,Z551⟩,⟨(R u93 Z1485 93),Z5178,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),Z6058,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3335,(R Z7008 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4740 u72 72),(R (R Z7684 u64 64) u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5423 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2487 u80 80),(R (R Z6308 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3613,(R Z7144 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,Z7353,(R u65 Z129 65)⟩,⟨Z1167,(R Z4884 u72 72),Z7808,Z1167⟩,⟨Z2046,Z5568,Z2046,Z2046⟩,⟨(R u62 Z2749 62),Z6534,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z459,(R (R Z4186 u63 63) u127 127),(R (R Z7453 u16 16) u80 80),Z459⟩,⟨Z1383,Z5088,Z1383,Z1383⟩,⟨Z2225,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2225,Z2225⟩,⟨Z2992,Z6896,Z2992,Z2992⟩⟩,⟨⟨Z581,(R Z4519 u102 102),(R Z7604 u64 64),Z581⟩,⟨(R u29 Z1501 29),Z5224,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3433,(R (R Z7068 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z927,(R (R (R Z4767 u63 63) u72 72) u127 127),(R Z7711 u64 64),Z927⟩,⟨Z1770,Z5450,Z1770,Z1770⟩,⟨(R u113 Z2517 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3645,(R (R Z7192 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z247,(R Z3989 u72 72),(R (R Z7402 u16 16) u80 80),Z247⟩,⟨Z1216,Z4952,(R Z7852 u64 64),Z1216⟩,⟨(R u109 Z2121 109),Z5601,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2809 u63 63),Z6570,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z499,(R (R Z4251 u63 63) u127 127),(R (R Z7469 u16 16) u80 80),Z499⟩,⟨Z1413,(R (R Z5114 u63 63) u127 127),Z1413,Z1413⟩,⟨Z2246,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2246,Z2246⟩,⟨(R Z3051 u127 127),(R (R Z6943 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4591 u102 102) u103 103),(R Z7637 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z5254,Z1553,Z1553⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6173 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3488,Z7085,Z3488,Z3488⟩⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R (R Z4804 u72 72) u102 102),Z7739,(R u84 (R u68 Z1023 68) 84)⟩,⟨Z1826,(R Z5476 u102 102),Z1826,Z1826⟩,⟨(R u113 Z2551 113),Z6380,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3688,(R Z7232 u88 88),Z3688,Z3688⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32899 ok32899)
