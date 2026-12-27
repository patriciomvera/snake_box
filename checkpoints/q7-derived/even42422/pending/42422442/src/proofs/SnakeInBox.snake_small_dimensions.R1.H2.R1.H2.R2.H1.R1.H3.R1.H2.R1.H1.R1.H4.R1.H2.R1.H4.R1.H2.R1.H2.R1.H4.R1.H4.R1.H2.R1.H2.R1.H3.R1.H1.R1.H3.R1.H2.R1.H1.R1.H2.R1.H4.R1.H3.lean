import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s13778 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 114361021104148) (lf 155653) (lf 155653)) (lf 110514274869385) (lf 140204444672231) (lf 6442876944)) (node (node (lf 10035389073414974177288) (lf 15570763880) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1761367) (lf 3195173) (lf 95661807009838)) (node (lf 1333088032240467976) (lf 1585320401457315920) (lf 3342691) (lf 117654187327552)) (node (lf 516139) (lf 68726792233005) (lf 4496818228) (lf 7674728314962298044424))) (node (node (node (lf 4630618117) (lf 7305658340891777351716) (lf 4630618117) (lf 4630618117)) (lf 630859) (lf 136905775456441) (lf 1117004865827602448)) (node (node (lf 5838921751) (lf 129756331606096) (lf 5838921751) (lf 5838921751)) (lf 729175) (lf 3424565) (lf 1080959575597514798)) (node (lf 59926403964965) (lf 7315693605) (lf 3441021) (lf 1080976069077368908)) (node (lf 2621505) (lf 140203907735727) (lf 117653516083264) (lf 738668406630367244))) (node (node (node (lf 11208417415) (lf 8560262117887677497380) (lf 11208417415) (lf 11208417415)) (lf 7449747471) (lf 14093884496544902529086) (lf 92363272126504)) (node (lf 1826959) (lf 136354006221000) (lf 3547567) (lf 109957605818420)) (node (lf 132503030849705) (lf 16577847527) (lf 4496818192) (lf 1144050653250683000)) (node (lf 5839069255) (lf 1085498367919587504) (lf 117656066375747) (lf 738668406630416398))) (node (node (node (lf 24740152582149) (lf 13288996934) (lf 24740152582149) (lf 24740152582149)) (lf 53331750363153) (lf 3416479) (lf 100059853537324)) (node (lf 125355399856260) (lf 8389402717) (lf 3359063) (lf 918834385984782390)) (node (lf 11437512784544503578646) (lf 128108474212521) (lf 6442811427) (lf 828740405888663560)) (node (lf 48933166964745) (lf 136355885498596) (lf 139651063988348) (lf 1098979473678565390)))) (node (node (node (node (lf 1138821) (lf 1441812) (lf 1138821) (lf 1138821)) (lf 119310502109321) (lf 136905775440055) (lf 139646432870416)) (node (node (lf 1543675923) (lf 7674737355146901635140) (lf 1543675923) (lf 1543675923)) (lf 103367511432038939215151174) (lf 3309863) (lf 1144009971319865390)) (node (lf 97318121808009) (lf 1892581) (lf 3408241) (lf 136347495694400)) (node (lf 11585104751532353863706) (lf 131957302051020) (lf 13087014964) (lf 7674737322161552801800))) (node (node (node (lf 13221798021) (lf 1098975077108449316) (lf 13221798021) (lf 13221798021)) (lf 44535388872717) (lf 136904835801273) (lf 1080981565829988368)) (node (lf 963870385950048390) (lf 8120901719) (lf 3424567) (lf 1144009971320455214)) (node (lf 1351139264859291660) (lf 15906676933) (lf 3359103) (lf 1117010363385905238)) (node (lf 680003) (lf 62129856946281) (lf 131952334995520) (lf 96768029392908))) (node (node (node (lf 1140924421) (lf 101166882275366) (lf 1140924421) (lf 1140924421)) (lf 12322920488879407054862) (lf 140204243271902) (lf 92365419708456)) (node (lf 352291) (lf 761931) (lf 3342663) (lf 131948912312372)) (node (lf 3691421747) (lf 16577781927) (lf 10939531280) (lf 96768029392923)) (node (lf 1035937878814244998) (lf 1085497268139327664) (lf 136347495694403) (lf 8560027918612425900046))) (node (node (node (lf 1171471) (lf 14496956504) (lf 1171471) (lf 1171471)) (lf 16107839692) (lf 3547567) (lf 6442975276)) (node (lf 88859811084653856798556166) (lf 794719) (lf 3391835) (lf 1080963973644025910)) (node (lf 135802102669463) (lf 136904835670185) (lf 95668450787374) (lf 7674521149379438624776)) (node (lf 44535120437257) (lf 2023543) (lf 131948911886352) (lf 8560181040999756775438)))) (node (node (node (node (lf 1204359) (lf 16375513108) (lf 1204359) (lf 1204359)) (lf 128107668906121) (lf 2039929) (lf 112155286831120)) (node (node (lf 3556941843) (lf 8560226106682844512324) (lf 3556941843) (lf 3556941843)) (lf 135804250415255) (lf 3391789) (lf 9371765740242601426990)) (node (lf 128105521160329) (lf 1876131) (lf 3424633) (lf 136347764326464)) (node (lf 4228309039) (lf 7584210991) (lf 100066497396790) (lf 7969930263337716285448))) (node (node (node (lf 2617434119) (lf 7305793448880598712356) (lf 2617434119) (lf 2617434119)) (lf 100344827939109294114947084) (lf 1121530463204868280) (lf 8322285584)) (node (lf 5972860937) (lf 991321) (lf 3391803) (lf 109955995140148)) (node (lf 97318524477583) (lf 15369543845) (lf 3473791) (lf 1144031961553010774)) (node (lf 1728707) (lf 1657386792662171728) (lf 8322023459) (lf 12349472780))) (node (node (node (lf 92368171745412) (lf 936849888703545382) (lf 92368171745412) (lf 92368171745412)) (lf 5436448785) (lf 140204243271902) (lf 92367299018792)) (node (lf 1351717) (lf 680011) (lf 3490125) (lf 131949717749812)) (node (lf 64324987412501) (lf 108807751488355205487820840) (lf 10939760656) (lf 1507355)) (node (lf 44535120453701) (lf 68727329415221) (lf 13087244384) (lf 828753600431046670))) (node (node (node (lf 11745222795) (lf 16376004724) (lf 11745222795) (lf 11745222795)) (lf 16309182611) (lf 3490065) (lf 139646432968748)) (node (lf 127005875364007) (lf 1040479) (lf 3440993) (lf 109957605818432)) (node (lf 135252279746710) (lf 1941613) (lf 95668451147822) (lf 101166882029576)) (node (lf 57730333810761) (lf 69826975260759) (lf 95661806960656) (lf 8560262105793049591822)))) (node (node (node (node (lf 1335435) (lf 972874286602321942) (lf 1335435) (lf 1335435)) (lf 8560262138234951729288) (lf 136905775554793) (lf 136347495432208)) (node (node (lf 434197) (lf 8560226107782356140102) (lf 434197) (lf 434197)) (lf 9076798002144061472918) (lf 3457327) (lf 1144009971319963694)) (node (lf 8560118005452542083208) (lf 8929278100447367282850) (lf 3219847) (lf 963882478765523020)) (node (lf 21475369022) (lf 140203907735787) (lf 109955995164736) (lf 8560262102494514708488))) (node (node (node (lf 11208302727) (lf 8560181053094384680996) (lf 11208302727) (lf 11208302727)) (lf 129756332400842) (lf 1711436586065756252) (lf 139646433460240)) (node (lf 153937533648904) (lf 136903762043081) (lf 3440961) (lf 131948912050228)) (node (lf 96768768655502) (lf 7449927719) (lf 95668450738192) (lf 136347764326496)) (node (lf 112713432342661) (lf 132507191877809) (lf 139648916504640) (lf 134152230699020))) (node (node (node (lf 1006739467) (lf 118759605272664) (lf 1006739467) (lf 1006739467)) (lf 7583965201) (lf 3219847) (lf 95663954444332)) (node (lf 88255274414894044026257412) (lf 1728715) (lf 3539279) (lf 918834384642506806)) (node (lf 1387172460461703188) (lf 132506789404873) (lf 92369916493864) (lf 972891874627551259)) (node (lf 48933703852103) (lf 8389566565) (lf 1117024659922944112) (lf 1044931880103510030))) (node (node (node (lf 44531361898509) (lf 972891881070067792) (lf 44531361898509) (lf 44531361898509)) (lf 7852302357) (lf 3408153) (lf 8322285612)) (node (lf 1384489) (lf 12986944728738600517712) (lf 3539297) (lf 1080976068271767616)) (node (lf 12416630952) (lf 68727060930605) (lf 1144009973803499566) (lf 936849886690279432)) (node (lf 99135164195684672269221896) (lf 69826975031351) (lf 1116988373152940048) (lf 96768029392916))))) (node (node (node (node (node (lf 155659) (lf 118759067680788) (lf 155659) (lf 155659)) (lf 119310502125705) (lf 140204444672215) (lf 131948911951888)) (node (node (lf 1225023080250851340) (lf 15839199340) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 65426915254355) (lf 3326245) (lf 918829986595897390)) (node (lf 1333122667058069512) (lf 1585320401323098192) (lf 3178857) (lf 117656066375744)) (node (lf 516123) (lf 132507057873101) (lf 6442876963) (lf 7969876220142187741192))) (node (node (node (lf 2483200005) (lf 91270471270436) (lf 2483200005) (lf 2483200005)) (lf 15772262603) (lf 136905775325369) (lf 112158508154896)) (node (node (lf 12282159251) (lf 134154915053656) (lf 12282159251) (lf 12282159251)) (lf 66526963769431) (lf 3506485) (lf 95665833902126)) (node (lf 59926403964941) (lf 7852564517) (lf 3473789) (lf 1117004866096398412)) (node (lf 565315) (lf 140203773485231) (lf 10939531328) (lf 96766552817676))) (node (node (node (lf 13355901063) (lf 8781623046772594769956) (lf 13355901063) (lf 13355901063)) (lf 7449698375) (lf 14093884496544902398014) (lf 92365419610152)) (node (lf 14899396750) (lf 16644776136) (lf 3178821) (lf 112156629106740)) (node (lf 11879694504) (lf 16040911047) (lf 13086752784) (lf 882780298318929928)) (node (lf 98531217821732469624815622) (lf 8892402629997261095088) (lf 131948912312355) (lf 792723703900438542))) (node (node (node (lf 42332338626565) (lf 1044949474571255888) (lf 42332338626565) (lf 42332338626565)) (lf 62128917192721) (lf 3449251) (lf 100062001020972)) (node (lf 1368103) (lf 1024093) (lf 3490135) (lf 8855355989767643299894)) (node (lf 11437512780695877238806) (lf 136905372803273) (lf 10939531308) (lf 96766150213640)) (node (lf 57729259986953) (lf 16645005554) (lf 4295327760) (lf 12349194254)))) (node (node (node (node (lf 1204357) (lf 1507348) (lf 1204357) (lf 1204357)) (lf 128106595131529) (lf 136905775308983) (lf 918834384642424848)) (node (node (lf 82814444134824463330082835) (lf 8560181070686570725444) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103366625961301253300994070) (lf 3326247) (lf 7527091332868290822190)) (node (lf 101716705222793) (lf 1925349) (lf 3457393) (lf 8322285632)) (node (lf 4362592311) (lf 131957302001868) (lf 10939760692) (lf 7969885227341442498568))) (node (node (node (lf 107763146489989) (lf 11812503588) (lf 107763146489989) (lf 107763146489989)) (lf 59928820162573) (lf 1121531563521933528) (lf 117656066375696)) (node (lf 1543675913) (lf 8120967257) (lf 3473719) (lf 100059853537332)) (node (lf 1351139264859242508) (lf 15906676901) (lf 3383707) (lf 117656066457686)) (node (lf 1614019) (lf 62129856946257) (lf 131954482479168) (lf 891802890870751244))) (node (node (node (lf 2751602697) (lf 936845490657034278) (lf 2751602697) (lf 2751602697)) (lf 12322920488879004368910) (lf 17114775790) (lf 92367298756648)) (node (lf 417827) (lf 761883) (lf 3457353) (lf 136347495694388)) (node (lf 3557187603) (lf 15503777959) (lf 13087014928) (lf 96768030105636)) (node (lf 8486466154191170060422) (lf 16577896691) (lf 8322285603) (lf 8781388847497343172622))) (node (node (node (lf 1140973579) (lf 15570698344) (lf 1140973579) (lf 1140973579)) (lf 16107839688) (lf 3383707) (lf 131948912050220)) (node (lf 88859811120685952352403462) (lf 8523620447) (lf 3318163) (lf 100063880413238)) (node (lf 135801968320663) (lf 9150634525732254580904) (lf 95668450885678) (lf 792723703497785352)) (node (lf 57730333745221) (lf 69827109511271) (lf 8321859600) (lf 7969930266636251168782)))) (node (node (node (node (lf 1335431) (lf 7305649325995941199894) (lf 1335431) (lf 1335431)) (lf 8560262142083443769540) (lf 66528440295513) (lf 117653516058640)) (node (node (lf 172051) (lf 8560262135479863541828) (lf 172051) (lf 172051)) (lf 135804116066455) (lf 3457325) (lf 918829986595995694)) (node (lf 6789194545579406164104) (lf 1892515) (lf 3449251) (lf 139646433460288)) (node (lf 8523341879) (lf 8523735147) (lf 100066497658934) (lf 8560226073697495678984))) (node (node (node (lf 4765048839) (lf 7969876235535350530084) (lf 4765048839) (lf 4765048839)) (lf 130305886871749) (lf 1024123) (lf 139646433230864)) (node (lf 153933104447496) (lf 6510288969) (lf 3350935) (lf 112155286831156)) (node (lf 131403519221927) (lf 9003074085041038983332) (lf 3506559) (lf 1117024657037197408)) (node (lf 1613893) (lf 1657386792662138960) (lf 10939760704) (lf 108863462883340))) (node (node (node (lf 109960357789828) (lf 12349390886) (lf 109960357789828) (lf 109960357789828)) (lf 5436416017) (lf 3162371) (lf 1144006672785342504)) (node (lf 29140078370853) (lf 104576584825608356753915930) (lf 3539277) (lf 1144046255204073524)) (node (lf 64324987297813) (lf 108807456308923179341512744) (lf 139648916504592) (lf 891820483057057819)) (node (lf 48933166964805) (lf 8389599349) (lf 139648916504672) (lf 101166882078734))) (node (node (node (lf 11745222791) (lf 13154844740) (lf 11745222791) (lf 11745222791)) (lf 7852466245) (lf 3522833) (lf 112156629106732)) (node (lf 6715398561535624495238) (lf 17114587351) (lf 3473761) (lf 109959484866624)) (node (lf 1107986675685179542) (lf 68726792478797) (lf 107214061436974) (lf 936845488643768328)) (node (lf 48933703852041) (lf 69826975260727) (lf 918829986595848208) (lf 130851414065166)))) (node (node (node (node (lf 1335443) (lf 11812388886) (lf 1335443) (lf 1335443)) (lf 8560262142083443769480) (lf 136905775554777) (lf 8322023440)) (node (node (lf 1237015) (lf 8560262136579375169606) (lf 1237015) (lf 1237015)) (lf 1777753) (lf 3506479) (lf 918829987938271278)) (node (lf 8560118009301034123400) (lf 7315726437) (lf 3375485) (lf 1117004865827766348)) (node (lf 21475369022) (lf 132507192090799) (lf 109964249595968) (lf 9002983960264349253640))) (node (node (node (lf 13355786375) (lf 8781541981979301953572) (lf 13355786375) (lf 13355786375)) (lf 129756131049668) (lf 1711436586065690716) (lf 92363272060968)) (node (lf 153937533632520) (lf 14564376776) (lf 3473729) (lf 136347495432244)) (node (lf 130853696299174) (lf 7986798663) (lf 10939170832) (lf 1144050653250650208)) (node (lf 1026930679425286276) (lf 132507057856689) (lf 139651063988288) (lf 1441804))) (node (node (node (lf 13557153931) (lf 127555698294888) (lf 13557153931) (lf 13557153931)) (lf 44535388905489) (lf 3293443) (lf 1144009971319816236)) (node (lf 92370051022980) (lf 14899888330) (lf 3375445) (lf 100062001102902)) (node (lf 1387172460461588500) (lf 132506789388489) (lf 4295327779) (lf 96766150148104)) (node (lf 57729796874311) (lf 68727329300533) (lf 136350381604984) (lf 1107982274886811662))) (node (node (node (lf 44531361898505) (lf 13960151120) (lf 44531361898505) (lf 44531361898505)) (lf 12544308438262711205956) (lf 3424537) (lf 139646433230892)) (node (lf 22542605918217) (lf 12986944728738600517712) (lf 3162467) (lf 1117004865827602496)) (node (lf 16644513974) (lf 62129722466349) (lf 100066497314868) (lf 972878683709308936)) (node (lf 99135754527527676485861384) (lf 140204444672243) (lf 95665833492496) (lf 891802890870751252))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 129754184122388) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 128106595147913) (lf 140204444672183) (lf 136347495333904)) (node (node (lf 1225023080250851336) (lf 15973417070) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 65426781003847) (lf 3162407) (lf 95663954493486)) (node (lf 101716168335497) (lf 843877) (lf 3211625) (lf 1144031961552699456)) (node (lf 1007679) (lf 132507057823949) (lf 10939531316) (lf 8560172030501967134728))) (node (node (node (lf 11074084997) (lf 101166882258980) (lf 11074084997) (lf 11074084997)) (lf 13758980235) (lf 136905641238713) (lf 1144026463994478608)) (node (lf 12282159239) (lf 6510288983) (lf 3522869) (lf 1144009971320225838)) (node (lf 59926403915789) (lf 15638241477) (lf 3506557) (lf 9372062994310682837068)) (node (lf 581699) (lf 1144045712696983726) (lf 6442999872) (lf 101164599328780))) (node (node (node (lf 13356032135) (lf 8781695104366632828964) (lf 13356032135) (lf 13356032135)) (lf 12322920488879407054918) (lf 14093884496544365527102) (lf 819747497601056808)) (node (lf 303139) (lf 778333) (lf 3195205) (lf 1144026463994478644)) (node (lf 16107577518) (lf 16040911015) (lf 117658683621392) (lf 891787497707888648)) (node (lf 1035945575462789314) (lf 1085498367919390896) (lf 131948912312387) (lf 7231862345302922264590))) (node (node (node (lf 42334217707533) (lf 1107999869354557520) (lf 42334217707533) (lf 42334217707533)) (lf 132505178579145) (lf 3482023) (lf 1116992771199516716)) (node (lf 30239724216359) (lf 8389369933) (lf 3539287) (lf 9150503894947532996662)) (node (lf 11437512784544503480342) (lf 136905372803241) (lf 10939760684) (lf 936823494652624904)) (node (lf 48933703852101) (lf 16443654372) (lf 112155286667280) (lf 7674737325460087685134)))) (node (node (node (node (lf 1335429) (lf 972891874627551252) (lf 1335429) (lf 1335429)) (lf 119311039013001) (lf 140204310192311) (lf 100063880069136)) (node (node (lf 14161207443) (lf 108864805060676) (lf 14161207443) (lf 14161207443)) (lf 103367511432038939215151126) (lf 3457321) (lf 819750796135940142)) (node (lf 128105521225897) (lf 1990885) (lf 3482023) (lf 139646433230912)) (node (lf 4362592303) (lf 1957999) (lf 139648916504628) (lf 8560181037701221892104))) (node (node (node (lf 1543626759) (lf 891813892295540772) (lf 1543626759) (lf 1543626759)) (lf 59928551661581) (lf 1121531563521933496) (lf 1144031961552699408)) (node (lf 5972877333) (lf 794713) (lf 3506487) (lf 100062001020980)) (node (lf 1433647) (lf 16443547845) (lf 3408255) (lf 1080981566635507798)) (node (lf 1630403) (lf 62129856913489) (lf 136350381572160) (lf 972867685371379724))) (node (node (node (lf 4899086345) (lf 1044931881714122790) (lf 4899086345) (lf 4899086345)) (lf 1712209) (lf 17114775774) (lf 918826689403387944)) (node (lf 1351843) (lf 778323) (lf 3391821) (lf 8322285620)) (node (lf 7717953587) (lf 1908841) (lf 131952334995472) (lf 1441819)) (node (lf 1035945575395639430) (lf 2007157) (lf 10939760736) (lf 90169483231246))) (node (node (node (lf 1140973575) (lf 1099008063262589036) (lf 1140973575) (lf 1140973575)) (lf 712787) (lf 3244301) (lf 136347495432236)) (node (lf 100617059377319) (lf 778327) (lf 3375457) (lf 1144014369366736950)) (node (lf 101167352037526) (lf 7449976939) (lf 963865983540813870) (lf 90169080578056)) (node (lf 48933166948361) (lf 69827109511255) (lf 95661001654288) (lf 8560226076996030562318)))) (node (node (node (node (lf 1597575) (lf 101166882144278) (lf 1597575) (lf 1597575)) (lf 7969930299079227113608) (lf 1693419988264583256) (lf 6442975248)) (node (node (lf 3556941829) (lf 118760409858116) (lf 3556941829) (lf 3556941829)) (lf 9076798002144061571222) (lf 3522861) (lf 95663954591790)) (node (lf 8560118009301034123428) (lf 1925283) (lf 3539321) (lf 1080973869248675912)) (node (lf 8523341871) (lf 8523735143) (lf 100066497888310) (lf 9002947931467330224136))) (node (node (node (lf 9597689991) (lf 8781532974780047196196) (lf 9597689991) (lf 9597689991)) (lf 1062963875027697860) (lf 1040507) (lf 131949717749776)) (node (lf 1261056275651919880) (lf 8120967257) (lf 3375425) (lf 117653516058676)) (node (lf 131403519221903) (lf 7449944167) (lf 92369915805712) (lf 131949717749856)) (node (lf 97926681079912863791333380) (lf 132507192107185) (lf 8322048064) (lf 114361021104140))) (node (node (node (lf 109962438189190) (lf 127554489745446) (lf 109962438189190) (lf 109962438189190)) (lf 7584096337) (lf 3187075) (lf 819750793317302316)) (node (lf 88255274378863047984037892) (lf 1827027) (lf 3359055) (lf 136347764326452)) (node (lf 1387137825643986964) (lf 108807751488355205487591464) (lf 92369916002344) (lf 972885277557686299)) (node (lf 57729259987013) (lf 68727597867061) (lf 139646433230915) (lf 882802293517877262))) (node (node (node (lf 95667109314694) (lf 972886383511928902) (lf 95667109314694) (lf 95667109314694)) (lf 5973254165) (lf 3391763) (lf 131948912312364)) (node (lf 8486285992611741450374) (lf 1827031) (lf 3490145) (lf 963882476215304256)) (node (lf 135252212498582) (lf 68726792478765) (lf 1116988376039227438) (lf 972874285662797832)) (node (lf 57729796874249) (lf 69826975162455) (lf 963865983540641808) (lf 96767089754132)))) (node (node (node (node (lf 7158066364012550996100) (lf 936849887629803542) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8560262142083443753096) (lf 136905775554745) (lf 139646432968720)) (node (node (lf 5838659603) (lf 118760544075846) (lf 5838659603) (lf 5838659603)) (lf 6510288983) (lf 3522863) (lf 918829989817319470)) (node (lf 3154485291) (lf 7047258181) (lf 3391869) (lf 112158508318796)) (node (lf 21475369022) (lf 140203907735783) (lf 112155286831139) (lf 118756383326216))) (node (node (node (lf 11208351879) (lf 108862657576996) (lf 11208351879) (lf 11208351879)) (lf 129756332400836) (lf 14020088513050675347548) (lf 92365419544616)) (node (lf 221203) (lf 16644776150) (lf 3506497) (lf 8322023476)) (node (lf 1071953480082833550) (lf 7986798631) (lf 100066497314832) (lf 139646433460320)) (node (lf 1026932878448541828) (lf 132507057660081) (lf 112156629106723) (lf 114361557975052))) (node (node (node (lf 24740152582155) (lf 1507504) (lf 24740152582155) (lf 24740152582155)) (lf 62128917192781) (lf 3326211) (lf 4295393324)) (node (lf 125355601207458) (lf 794717) (lf 3391829) (lf 100063880151094)) (node (lf 1499191) (lf 132506789388457) (lf 10939269164) (lf 101164196659208)) (node (lf 44535120453641) (lf 8389566517) (lf 139648916504700) (lf 11812323342))) (node (node (node (lf 44531361882121) (lf 1098997068683182168) (lf 44531361882121) (lf 44531361882121)) (lf 12544200349672228290580) (lf 3490073) (lf 136347764326444)) (node (lf 57727112241189) (lf 1585320401457348696) (lf 3195235) (lf 112158508154944)) (node (lf 16644513960) (lf 68726792429645) (lf 4295393315) (lf 12349145096)) (node (lf 114912455614661) (lf 136905775538391) (lf 1144009971319816208) (lf 1071946878649925652))))) (node (node (node (node (node (lf 1106053) (lf 134152230699028) (lf 1106053) (lf 1106053)) (lf 114912455598217) (lf 136905775440087) (lf 8321925136)) (node (node (lf 1225023080250834952) (lf 16376070260) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 65426780905495) (lf 3211559) (lf 95665833541678)) (node (lf 101716705222821) (lf 106994141370981130044981282) (lf 3375473) (lf 131948912312384)) (node (lf 417835) (lf 131957302051044) (lf 6442999860) (lf 107761266884616))) (node (node (node (lf 13221568645) (lf 1062946280089419812) (lf 13221568645) (lf 13221568645)) (lf 1053954476615417994) (lf 136905641107641) (lf 117654187327504)) (node (lf 14429905047) (lf 5973401673) (lf 3359031) (lf 1116988373421981742)) (node (lf 1351139264859291684) (lf 15638241445) (lf 3539325) (lf 1144026463994871884)) (node (lf 614467) (lf 1974385) (lf 13087014976) (lf 11811323916))) (node (node (node (lf 1122313) (lf 9076870031144286797860) (lf 1122313) (lf 1122313)) (lf 12322848423588385046542) (lf 115457101795695841518534718) (lf 918826688061112360)) (node (lf 319523) (lf 761939) (lf 3227973) (lf 117654187327540)) (node (lf 16107577512) (lf 16577781959) (lf 117653516083216) (lf 972852292208517128)) (node (lf 963880284776317062) (lf 1085498367650955440) (lf 136350381572192) (lf 7969732108252646506510))) (node (node (node (lf 9887797105876965343236) (lf 13960085584) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 14027423944) (lf 3514795) (lf 112155286831148)) (node (lf 88859811120685952419553314) (lf 6510338135) (lf 3359067) (lf 918834387863830582)) (node (lf 101717107859607) (lf 132506789159081) (lf 139648916504620) (lf 792716006916276232)) (node (lf 57729796874309) (lf 16645005540) (lf 6442811408) (lf 7969885230639977381902)))) (node (node (node (node (lf 1597573) (lf 1098997064119549972) (lf 1597573) (lf 1597573)) (lf 128107132035209) (lf 9150697582724241866934) (lf 1144014369366392848)) (node (node (lf 14094090387) (lf 7969930296323065118788) (lf 14094090387) (lf 14094090387)) (lf 103367511432038939215052822) (lf 3375405) (lf 819750798014988334)) (node (lf 128104984289417) (lf 1876163) (lf 3252619) (lf 131949717749824)) (node (lf 8523358271) (lf 8523751535) (lf 139646432993332) (lf 108860778528776))) (node (node (node (lf 2617368583) (lf 12349374500) (lf 2617368583) (lf 2617368583)) (lf 100344237589254090412032012) (lf 1121531562716496056) (lf 131948912312336)) (node (lf 5972877321) (lf 729161) (lf 3359035) (lf 100063880069172)) (node (lf 11142328850567594852366) (lf 16443547813) (lf 3441023) (lf 1117010363654537302)) (node (lf 1663171) (lf 62129722695761) (lf 136347495456832) (lf 96768163627020))) (node (node (node (lf 110512261111941) (lf 11812519974) (lf 110512261111941) (lf 110512261111941)) (lf 6510223437) (lf 17114710238) (lf 1116985074618466344)) (node (lf 1368227) (lf 778315) (lf 3457357) (lf 139646433230900)) (node (lf 64324987412517) (lf 108807751488355205487820872) (lf 136350381572112) (lf 114361557975067)) (node (lf 1646665) (lf 8389566579) (lf 8322285635) (lf 792724803412082702))) (node (node (node (lf 3154255887) (lf 15839133804) (lf 3154255887) (lf 3154255887)) (lf 5839151123) (lf 3457297) (lf 8322023468)) (node (lf 100617059360903) (lf 8523604055) (lf 3408225) (lf 1116992771468492854)) (node (lf 135252279746726) (lf 16040960235) (lf 95663954444323) (lf 91268592222216)) (node (lf 57729259970569) (lf 69827109511223) (lf 819750793317302288) (lf 114358739402766)))) (node (node (node (node (lf 1204363) (lf 936845489583292438) (lf 1204363) (lf 1204363)) (lf 8560226109437932765320) (lf 1693419988264484952) (lf 131948912050192)) (node (node (lf 172037) (lf 7969930297422576746566) (lf 172037) (lf 172037)) (lf 9076770979996205891734) (lf 3359023) (lf 95665833639982)) (node (lf 8560081976655523119240) (lf 1990819) (lf 3187075) (lf 109959485063240)) (node (lf 21475369022) (lf 8523735087) (lf 1144014371850010678) (lf 114358336749576))) (node (node (node (lf 10134560903) (lf 7969885242734605287460) (lf 10134560903) (lf 10134560903)) (lf 114362968260804) (lf 1711436586065756268) (lf 136347764326416)) (node (lf 153937533648916) (lf 8120901705) (lf 3408193) (lf 6442975284)) (node (lf 131403384938639) (lf 7047274535) (lf 10939105296) (lf 1144046255204073568)) (node (lf 125907840344261) (lf 132507192074417) (lf 13087244352) (lf 127555160834060))) (node (node (node (lf 109962438189188) (lf 114361558761552) (lf 109962438189188) (lf 109962438189188)) (lf 6510223377) (lf 3195139) (lf 95661806960684)) (node (lf 88255274414891845003001860) (lf 1827019) (lf 3457359) (lf 139646433460276)) (node (lf 1387172460461703204) (lf 108807751488355205353373736) (lf 92369916264488) (lf 972886377069330459)) (node (lf 40136939708425) (lf 8121131061) (lf 139651063988320) (lf 936845489046421518))) (node (node (node (lf 9346855575561) (lf 13289062470) (lf 9346855575561) (lf 9346855575561)) (lf 7852466197) (lf 3522835) (lf 136347495694380)) (node (lf 8486322024707295297670) (lf 2089183) (lf 3514795) (lf 112156629106752)) (node (lf 136901614297257) (lf 68727060930637) (lf 95668451377198) (lf 11812274184)) (node (lf 57730333745161) (lf 69826975162423) (lf 95663954444304) (lf 936831191234035732)))) (node (node (node (node (lf 2483134469) (lf 7969930271034297679894) (lf 2483134469) (lf 2483134469)) (lf 1663051) (lf 136905775456473) (lf 1080976068271767568)) (node (node (lf 5838659591) (lf 8560262142076933308496) (lf 5838659591) (lf 5838659591)) (lf 8120901719) (lf 3391797) (lf 963865986091106350)) (node (lf 7181017131) (lf 7047258149) (lf 3416479) (lf 1144026463994642508)) (node (lf 21475369022) (lf 132507192058031) (lf 112163272884288) (lf 134149546344456))) (node (node (node (lf 13355835527) (lf 114360215797796) (lf 13355835527) (lf 13355835527)) (lf 5436399631) (lf 14093884496544902529118) (lf 783718700582027304)) (node (lf 1237135) (lf 136354006221000) (lf 3522881) (lf 139646432968756)) (node (lf 130853629116558) (lf 6912794663) (lf 10939269136) (lf 1117024657305698416)) (node (lf 1630279) (lf 132506789224625) (lf 1080981565829988419) (lf 1507340))) (node (node (node (lf 42332338626571) (lf 13154779204) (lf 42332338626571) (lf 42332338626571)) (lf 53331750395921) (lf 3350935) (lf 6442876972)) (node (lf 1026913085091496068) (lf 6510321741) (lf 3424597) (lf 900819987475267638)) (node (lf 11437260579116744491030) (lf 136904835899561) (lf 13086752812) (lf 792711608869699592)) (node (lf 57730333745223) (lf 7852564533) (lf 139646433460291) (lf 936849887092932622))) (node (node (node (lf 1224988445433233416) (lf 14497022040) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 12544308438262711205908) (lf 3178789) (lf 1144050653250650156)) (node (lf 57727112241161) (lf 1585320401457348688) (lf 3309923) (lf 1144026463994478656)) (node (lf 516147) (lf 68726792429613) (lf 10939269172) (lf 7305793433487435923464)) (node (lf 119310502125765) (lf 136905775538359) (lf 4295393296) (lf 12349472788))))))
set_option maxRecDepth 524288 in
private def p13778 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x71226bc3970889135646381588993111426b8248898f0b8c262c3d3087112ce17883b6893b118c297441387f2110a1dbc193075b0fbc2214357893a13621aac4630a410d162718532868712cc292433f865e0372198c523099a08c2193c0ed0271071e19380dc8087010c0e340e9867e03a207ac03d01e9008601e802084830cc401481bc8013002402941c38992070a09bc20d00a9037e19880de81b7009406d40f5826e0d144694021826e03d2000c7cd107e08fc010883f047e0002082c2fd08ea13ba000c4c70a02000412081050072131c1a18050848309044164343804e13541094241800200e426a420591960d3a000c82b0f9a000441f823f0043131c102883c8003000411f883e8003208c41f84c706ae008400082411072080c42042418686090410188130ff602241aa87aa848320dc01d85168003000403c87ad04061eaa010c83f107a00ec1204001868606cc01b83ad04061eac0108000875b145c41b43438686080c2894343906e08044194241848213fc4688413068e0d0c4234357898e0d5c108820b075a1f1c3e282750f810eb62638357040a143441f84f5076e051a1aac1a3005e031c1aa43578f9a0eb41ab883e875f0c6c1d7834e875b208c26382010076073c41f84eb0f921f1419b831d0f4206d42628505069e0eb43e5834311a113ae263803b040620fc2758517848223441a1884289d720fc275803b048223441a182750ff913ae2638201107e00ec2754513841220c2286c82b021620ba280c203107913fe12088d106862112275c24111a20d0c41a435580b200841aa41b5804206d2263c7cd00aa20ac263883f021608fc4164357847e20f21aac4eb03690c161ab830506a913de281834e89eb090411f883a898f00ec0e344c385ee030a02dc22500b511b622d8488800308fc41c87ab1062208402c81a3036a031c01784c3098e0014236800089d7001426141b5845206d2274c431079610ba264c4c9091603a207ac34501e9139e06788d6865b06ac196445988661162268c2ef11b110f6219843c81b3031406c40d7818a035a075c0c701d5070e0d281c281d3031c07440e7818e039a220c4350881111e21a8446888710d4221443f886a10fa260c433119110e62198438887710cc21d4445886a1112045c4c1011511ce2608472899f13dc27a44b389ee134223ec4f708f91176259845c88b713ac22d44cd8a1a133a265c50d09951236286848c88df143423744a18a26128223ac51f08e9062628f818888a7147c22944b18a3e1332169c52b05a5129e29584a6800b145c00243078a020c1a23bc4ff060d0b4e27382d288eb13a4169418989620622045c4770115114e23a808a800b114c002445b88b6001222ec45d000907260d681c88643033447540d58642035207ac0cf01e9089e0d7822681c3033407040dd819a037206fc0cd01bd03ce06780f2837b06ac0de41cb835a072a06dc0cd01b523ee01b8050891712cc24548f9844a08e247bc0510013002403a48f58152002c02844dd85e61142213c4ef057f147c26e416b884e0afa07bc041019e05ac07b48f3807e2342022c04509a923c624583070966140246ac2eb11a912be29584af031123be10588ee8a330fec18c44fd8a3213f418348ef864a0daa14cc10b00a906ee0d6820103750a5e14b82d5053122d602288b4865b0f2c196831887cf0f2c20e840e838b06b40e241c9807e07221f1c40508950e2e1f3830d07c50e261c5830b071104a621982e500ca11641c081290927148c2868492892b130424a48ed823a04ba475c33101c122ce1e583e0869304bc21a88b281ab031400f812501a903de1a480f691d30ddc45048e782c214bc254c5130951239600983188a3b09ec29084df8a26137a288c1ab041206ee01381ba88c3147423084ef05f9118e231851091c700dc0294437886610da0dac1a3063a079c0da48e185ee113a46fc05705f92376179840d0899236e0c6819c91b310d41f6843e88b30e0421d406785fe015e0ce800389ea13dc25e400180060004114806680ab015c003805488af001422c8456839b010c0e648d585fe1114241c8af09d911ee27882938a2611ea0e6c1ad05260d1c0e644818a32120222fc45f0905071e0d681c686970d0c1a5813a916b06b446a44d7916a135a46bc0f7068a0d2422848d586960722469c0cf01ed23460d681cc8a1f233c17f44d5835a0d2c0e6446d8a1e11b2252c52b09a911a623484a4898b146426244e18a561382232c46509ad124628f8490919f22c427744e389ee138a466c4e309ee12b2465c4c50a321412464c3d508710dbe1b783868a5314a41d848c78942144c29045298a5214ac283450b88ca142a462c43505e20e3c21f48ab886a0e3c45548c3831622da460c8ad033111c625e808308cf119c23848bf82b212dc24fc51f093d06c60d781b105b522f6136828c91770de409448b988660f540cc8437115b22c425b446b88660de41d885070a1211ac23084d50a3a10ec16288ac916f05240b0447f88fe121628b848489f7066425fc469097d1276234849c88ab115427d8306916722cc22248b58a1a14c2459c5310933143424c44978a56125a458c51f0a3922be2958528915b0b2412448ab831e0bc422288a9833a229e294852b0969229612a830385d20bfa180c303058a0c020cfc18b033d) (q (ReplayFast.packedGroup 6 0x1a4068838d087e0fa40ba40d1828203b4068811683930504178870907aa0f041e4838d073e072413286f7068619a20e4c7090de20adc19583e907da1c04053844b03920a5a195c415093a10fa0b6c2f10e120f540b68371086e146c4578445071a04ea0b6c2f107820f241c6824d088a14b429785311162118c2328439014a0b2422580690491046e49287090d6e1c2c1ea80ed0282221c19788e6822b047428340e180ee2494012c36502ee0504076811b022a009441080e108620cac1e4820d11c605b236fc09910451426184894e822f0f1c12681170109123e1ea843688db013436f446b872e25320b6c17702d9053e2488189029e049a0c0c8b101bd01de38586b70e0e1c34334837900ee1c241ea84370a46142c23640a592621c2203bc70b0e0e19a41bc870d126e0bc4052838f04b205dc0c0846b0762123c28488af092222c421f88bb086e0fa403b83cd085a1df4087885c92ab052426a4117808e045a4a9c14902ad13ae0c784ea86d30da408944d587ba0b8c04c84d4926324c438083ed0829254606680cf0229253e18583a4929b0884128824892970e5c1c786a0894702842514033834a00ca4a4c18b031e1bb2238c4710341251e09184ae928704544a1811a92831adc45586c8919b0f5c4a0446d871e2332019c03308da03a24a2c12102ad0cbe1e583e106ba0cbc08a4943804a2082473c173017e0c9a251c19307f2239c209447d817611f4251494181320562461c3790f9512a625488c28023002c0088050927f0b5c11b493d8a1a19d249bc6db0e1a24dc383493b8f7a1de403b87de9273063c28642338f7e08cc3f1471584b21c5249bc193014924d6090843690bf217c13a88688e2b094c38a491d831e0bc4275c8a9088902961c7825909d5028e05280a300391d6e3ad891d00ee01ec3da4933806e014a259c1a1096a22bc25949318e120aa4380436986d2014a492c6950cd202f438644938f8a124c0954507832a01bc1cb82f104a208841ab412b80ca0e04095448f86f2123c2838924925f063c0ce492d809602ea495c03500a124a617a80c2924f0bb425284e105a30924168828c8ffb065403787fc924b22ec03c83b088970bd405380c2873b0e74225476180fa1d82491c2f703612486128806f0105132617884c8923f1ddc42780fb105523fe128804b0ef107560ea8788806f00dc47f491d8ebe1e8c03e87d68eb71d7c3ad80790ee5246e0ca850091ef00d447b47d181ca01bc3e84919809a1bc248bc037015111e615f847891eb00dc47a41718816029c0b844f7809a0abc05d43f7831e067425a88af09ad08ae172822b08750fce1f983f708aa13da48ac253010900f617b803c9227103422843998f7601dc3ee423380ee1df2020c8e1073208ca01ec03d0082112226bc2f109ad05be076816e84770b6411d48d788ce0212273c3e9089901c6039807086871f141a180f481ef01d426140f585ca0e0446b403d81ee139c01e84c2808303d427380410185126609784990976065a47ec1b71201137610c88fd043501c6038801c8807100c26e491187a60ac420a490f9202001c01388d10435119e23384bc921b012c4754907831a241a485c1a1097611bc025808492130ed4470490783161a32482c18b1207066c25b88b1098d240610e821300762342079c03901e523fe01a84c291fb06dc134444985ee1122475c06f11cb094404248d984d223a246bc0650f8309443e048d580ca020a469c18b1181233612c83b09197101422648bd917a2382464c38d11c122f61c688bc82531f140948527030213ea463c09b017122f6037812e866706dc19948ad8a4e12fc0d04409809602e21ffc3ff08120c6243ec0a1017121be128883b80ca20ca1cdc39b073e0c623d0c43511a90d26173883a81af0c8c06b40bd85e20d22045c0bd0115114e05e84528827064c20940e9806603a206fc2e30f4100a601480de864300a4190416d81da05b2209c2ef0825211e1ff84091071211617582fc90870e844704841854a0c0241ec2fd0906110a41dc29d1179113617b844c8a33100428c423385ee2384226839d0a31059611982da82c705940bf816281af054c06b450f802a239223fc50f0875035623f80d490730e0c1c28318906f0b8428f429585ea102c05382948953066c161c4a909710a5e1618296906b0bac1d6848305f920ce02580868693047403783488e0b0b9c1758704869306541cb8348875b064c1d648318602020c239c47309f104f60a0813c905b22443c981d7113104f6076813c904709b4150827e887b0b94198843c90430cbc07044f588060bcc226445985be13d422c417381da05ca227c3a1089d204e1c588708ffb0e5c09747fb8332229c22147f385c213023e6c11d0251137e26f852082b7034c0ad4357825e0d5c12447cb905621bc3e4c32b01b91f1e202844c875b0bac1d6443d87020b9421e47c585ca11621f1c3a107c51f06110823089d70bc427544df89be09fa280c2ef0a011eb60c784428f570e5c3f9450d85e214323d0c3dd08710d161a2828c8a6700840b9423985ae08e2295c38b10f914a6460843886ab10541aa84388a3f0664456843a82c323340b0451785b208e226ac4d50871145645784448a2712fc28a450d871e1112280c3ed088513fe110824889eb149426782f889d714a422241c5868e) (ReplayFast.packedGroup 6 0x76007801c840b0b84175846083630b8c1a0416b82d612da0d7c257060506ae15682a10e01031e177843504da0b7417c84ed115e1384221843f0512060c063400f883a0ab426e843d09ba16dc170820509de22c40d781ab0a0216ac0d8855f081e1f141b8859f046a0994007859a8a03248c2db85bb05d603642af41b185ea06c226fc263056513760eb89230bc20b8414b820483af0a5c0eb44d784c60c0218ec397061d06d618e81b4875b0aac41a41d585d607520e9c1d307591326156830089530ab4418448f891e2092251c195072e01bc264446188c210ea250c1db03ea1dfa24ec2e304da02641a0448f909203f442d448b83261e82241c269114111fe17482fa82e705dc0b941e383c61e02236c24f05fd11ae0328920801f0aec007443d84ae150a20ec41d0b11108605d82930972066a20fc3dd100d107620e85a7083e10642e8441f831a063c2b988430bad107600b854a8833230406f41ef877223820c0c18109dd075612f82fe83a7120c17c41ad87ca10c2007c00f035606b40e9401583de0752007c1cf002a003c029420585d20bf20dac1b503ce081220bc379081f0b8421d43fb85ba0bf2121c2b500ad00e601c8050818f090c1694033818e00ca1f5c48b01d50f2e17082b687530c6c1d48350867b09741bb833c86470c8c31a83810c3d0c8e1bd83790c45015e0c782e100ad075e16e884481b30de419e402380460c8c06c41d383a61e3c44681ed1139074e0e9879d03ae22520e9c1d303c21e1a1d1c18f05de1fea139c41f08321084192887f10e609cc44343998292128a02bc05710890dbe12a838f06bf22941d8850b09e50d7615a8300826b066c09a84bc85470b9c15182fc8683037c1ee84de867f065426b40d78046035a19ec2e108fd0c3e175830f05f90ce60c7818d03161a42197c78303ce1e62195c7c50bc5072e18481ca861f145427642b785d6063c03342b386020a5e00181a08523085c0d581b7063109d60c787a084d707bc4474261831e237a119c18f0a51089e175883c82270334089420d85c20b7c3114113819e044a103c897113e078c3c841c9817e023a0e1c8490ee203fc42d416d85c20b7c37e40e581ca21420b5c8b10f89054640c87750156200a09ac4cf060104ce15a841682470acc026826103f1043e46b81a0820f0e0421e40d5831e22a4280408d80521f2411e407787a60f5c366403790f61efc03e877c802f01dc00b844d006e21740bd88dd02d2206c40480ad057a21a201bc01700ee113401b881b101202b442e842310d100de05f801700ee232c27a87dd07321eec404877700f200dc48b88670016014c106820710bd005e00b8146805f232c27a80a8802f01dc17b88e1089a051409a80c3002e00bc027c16902f500be03b814511c204d41198077028a113417b88e1026a030c0e68133025a03e4084802f06de20bc42987bf10ee220c06a80e8805f043c03b844d05ee238409a80c3039a04cc09680f906820c34027840f05020a4443f87e310a6220443b81df005e0cdc0e1404f80ee0bdc470813501860344188830f04d609a4027805b0145005e03b8145089a0bdc47081350186073404d83a306820fa446584f5036202341af8017020e042c211841d09ba09ac38a883f02a2048c23641518f261d943c487910f2a054c0ef86c08247013448c811f0d8102361fd85190a1e006c054401780ee0bdc4708145026a030c46584f50466245c005807705ee23840a281350186232c27a83a3006e014c48b8017011a0b6c11381b70246034606887e282470834439880b04ea21fa08fc18b0951046e178806f08d5045e0698648814b22a42094077814a01dc0a386cf0ca619ec069873711861cf2086c17d10b903463df807910f502964a08077014a063c0ce84b7116212d44578147086a047c49e874d01a21944069882b0f961eec19f812310e220240a8818881a322c41bc87cb086e054c40440a58d6e01dc32481470e0e19a406987cb06f21c2a03bc0d100ee029436787370e76068425b88b10cf61cf41bc848e814b03e405240e182f62172052c0a501a2068425a88af021a24e43a681a1096e22c424f84b5115e063c21a86c90b8a1cd43998675098222e4162837506fe03841db87ad088a1ba41f5894b072e03b4088884e821b029406881a1096a22bc0c7850d028a04b40d084b71162127c25a88af031e10d436485c30b8a1cd43998675117213041bf8375058a0b2c1db87ad01c21ba41f5811701da046c088810b021a141442a876f009a0d4a068c0d1014a1b3c39e814f8342060425b40d1814a034445586e9033e12dc45886c9023f037c39a40d181a202940d084b5115e05dc178811e822f22ac08b411f81da063c3d6844507d20e340b980bf027d045e076885302ba063c21a86c90e6a066c25a84b7115e045c09680e7090e22c424f85c5018e1d4433a811b086e0f6c1e8814f023e044208dc37f06ea038427e411786720cf42204111818e23c407340e1829a0f444a284ae81a302940c781a1096a22bc28688af031e135c35040a5814a1c2c36d89550d6d029603b80e10236249438686b70e121c2c1ea80ed014a0d741b381110de224643cf82b707c21e741e5816b014e05d2052c0ed02820bc435b870907aa05b40bf81c906e210dc28d85210a4622bc250846308de055c05280a70896))) (q (ReplayFast.packedGroup 6 0xb741778281034a06ec15d87570076072c3a341bb84960a2416e82ef034a06ec0e5c2fd034606a40d284ed09de138415f828b015609f20ddc1bb0eae08243a241bb83fe08043a3403b8076072c0dd428985ba0bbc21a81a9034e0412125c28904950be617182b30b1d0b3612b854085130b8c15984330352069c2c0858705ce0fec08284f9030613ea125c1a9034a069c2e785df05ce0fec27684a509c20a2c144809b07d2130c2248069071a092a13bc1a3035209da159c1a30352037c1ee851c85230fa408fc0a1023d09ee0d181a907a60b8c28e84c684ef0f4c171827a846b01bc0c6825705d2136403341d585d212d425e84a5099e092416482fa82d30ad40b441b1856a0aca0a9c1530592128a06bc2ad01be06c429282cd01ad01de03b86cb07ba1ce20a9c19504ae05161cb87a082770b7c0ea412f897a133c25a88af031e0bac17083ab106d00360068290801f00340074071801a01c2020c00d008103ee0068340819f003418c40cd801a0c0a05ec00d05f10226006832c80eb003411a401d801a0072029c0ad1029014605680b10ecd0036028800d1012135442e8053084a10a4438827710d1014e02880cf001a033448f84d501f20c4c188836b11de084442f4051801a014c29a85550aae0da42ac401b856a237a00cc853105e03ec3be40139102214c07e882e801b02f400680890aa60bc449784bd099e03dc2a4400d817a022403a800d06d2174a006c00d0026006400d814100a201d4067892f031e0bc425a84bd115e133c3d6844503ce0fa41c68557027e012c05f877d02ea05e205ec5a300ea006400d855d0282155429f800d0026033417081e704ae13bc27988b108de10ec028804b106604943b640898032210c00d40758032006c42185dd0b9a006400d85b3031e065c25a88af028215642a880cf05d611141c6813f00d2095c485401b80360e6c2d9804f85d200b200dc01b073616a429f855d05d2054a00dc39b05c2068425e84cf03ce22942a640198036168c00d856b003614fc00d80130032051403a813b04ae01bc47083b90fdd006e027801b0a720da42bb404f8036013c29b83690ac9013e0c6819d096a125c08e83f7009e006c1b48088809f154445e85dc803717342b888db096a125c2b1811d031a1524009801900ea132405e85d3098604bc1c683150892006c02740898a7206340444057855a015a18ac31100260c5c00c831505ee01d4061801b07c20ea426485010fc10ea617081e705d2095c277806711620634211856907aa15d21d2c18d005f0f54294401b8026006c01743158af2174c08988da83cf0b840d7415384c6036209dc5b9062a0c4c00980190ad60e9403a806f0f5502a6034810e8113067425b88b101be14ea016c13b03410016044802d0009002e2828152800f002c00380a8802b079c00a4153866a0ea2011c15300450fbe1f783f289b3063416282c9049213ec26c44d5819e141c42780fd10d513260378570890312f426784c888cf0f6c1e8830681d3139c074435591a610e214fc2e307a60a7c1aa42a3919e0a8a211c2e108710ffe0cd813b897a035e26780f680a7035c2a484230276035c02980cf0aa20ad4170817b0a7613041ff852507d2133c0ba82a3014e1512211c13b01ae153a155c2ab07f5107e45887f287cb0b8417e413b80a605dc06b853b0a7a052426a855081af014c06b813b0b6615fc0bb89550b210c9e211844c827704ec188831707c904ee02980d702ee0c9c233813b0af6162c1c3c18b05c20ab40b4c2e911bd04ee09d85950132107a09dc2f7062a0c44009801b019a062c0a484f50152030c0b4819f096a04ec26e838682d310642b2413b82d204ec0a9874b0e921ea44a3882688cf16142c985cd03161062193c05301ae05dc19384410b1a165c4aa85dc8883063c0cd84bd099e090a193c5850b9a252420c411385c2044a121c2eb01ef0ab41fd40e9882a144c0d040d781ae05ec02940d781ae15fc2d68311062e16cc1f083d510e1035e02980d701d203da0b4c50f10d903de07b851482771fe43d38125100903de1888317019a20ac1f0880910e2054c280858b04861632074c013003211340b480f681af145407c8313019e004c0968327027602fc1c6817507d2110420688d1019e218442780e9090e1204066882b08ce21c406b88088883146c0d084b5097a22bc2678441031e174c2ee82b505c211fe12b847e888311042c68311062e03341f085190bb9146e2b3818f0342229c220451987aa143c45c45158bb6171c1b4c2e1041f0684089c4bd099e06ba029c36902262544006801300a614641b3820f0a9e14542ec451982262544006801300a6084415888588a2b096442b43ab888a0eac17f450f8f7204944144507819a20aa280c5c70b0a0f542e64369819e003400980cd06d2254226ec0130032210c03a4473831e1062233c3111165107620e81a088a30e842284323864617942f483770bd5091e25d81a0845f095c10cc297099106fe110825108de13342328081045e091c02381b3037e0862230c4730109110e15282fc887b0b9c1fd441d80060bf213fc42704fd103e233808687ff0f541aa439b802e1522190c23d064220fa051c1b9046d003e00780a280e3003c0384041801e01021a0c00f108d0c66007839a8607003c1ff42f9801e20e211ac00f0631) (q (ReplayFast.packedGroup 6 0x82412a4105816e13d408241bf85be19bc335837706bd041605b82f5037e09a41c488dd11420c8c0d882df020a04a41bd873e837f0bd41348389062206fc03288a1028a0cc61bd870e862319bc474866a85eb02dc104c3ab00cd04160828664837f0cac1048618816f02dc1748297084505ce240819a816f02dc12a80b7071205cc0df8065028a1c3c1bd8482837f1874175833082e70e2433588d90cdd02de1f78173084a107c16f82eb05fe0c4419884f309e2019423782931066192c1b282ad05ea0b7c35e8099016e13dc04d83fd01860ae403481be83a70524466417382e6102c0e9841f8e261874032814483a70b7c17582ff062213bc45882cf03a61c42205c67105be0bac17f84ef11620b3c0e9866c82e7019c17480a705be0bfc19884f308de107c2058173084a0c441cf44258cde035c32e441f85be0bfc279846f089601a446a82df083e19ba00dc2eb031e006a1cfc83b0c950cae195861a816b0e7c05a433d86220cf4335425d84ba11621b5c3d5020d051616f814486b301bc1b540b586b20f1a049c0930169108e16f846c84ab095c12a4415853a10f20d3c2e9034d101e150849c818f0a74063424f831a062c3454067849e101c033842308290e6e12b839a884713d412b85f307ee0e6a20ac24f00ce101c12b82e90be618840c682dd00350c76156831c849f093c033440780ce0fbe12b84148663101c30842cf8dba1f14330414586221f141c082cf0661019e1f780670d3a035c3414067828a0ba40c6806687df05141f7842305be0ba423684f9097e1094188892f0cb5109649786a887df051421482df05d211b427684f9094a12fc1f7843f0622109221fc19f0d1d10a62118144884b067c32a4135856a04d2033c2dd00cd108e16f82e908da0ede27c84bf11b505160b683b7084605143494423876e0ba4201c403080f186c18885e2876f13d40b682e9076e1bf437d82ff09de22c426243b785d205b4211846d09da22bc2038403076d108e2118406883f0ba4236831109de19b420f865c884705b421182e902da0ab417d84f108c60c4433684e71221108e17487110cde0ad417d84f308de11ac30d4145828a1bfa1f7c2f51226112c1c683ee828b06540a243ef80d20fba0e9c2b505d6074a15bc423084a0adc214812903621d02212c425079606c433f442f8cae019434944038806054c203c4070d2d10a60d88724880f195c203869288470b8416f8422884b06c433e442383621c8a20ac24f0c21101e174831088071c4c34c86710f9a1bfa1fec6f301ae1ac21fdc2890a090d861b0883e87e706e410b43ef85d213fa1f0c7c30fb203f43e74361909603f443142f385e6244a0dec361037903fe36280d70e4d00d6440877d01fe214a004c035001106b627481ac87a70a4c46340ab901a1e44055881e80eb01d4217431981320ab418c82fa83d707dc0f58780878b0ab404c82fb02aa11a427c43b7867e18721d5c2f3089d0ea60c5818d0bdd0e6e127862486d70e344a6425584aa093c30f435d91460d1e1a386bb07ba1c421a3c3d707a61af21a0c46106010a663cb8867053221ea0f1c82d002a078c44440d78132035a19dc6fd01be1aca0e6c18f05d60732196c3a1080500fe01f801c863311ec49642b1855a0ac439440cf819e0f1218bc09305450c5615184888627026405b431185c20bfc46787c48077013448a400580760012183c03b08cd044601d8110860700ec1f742f98076117216ac03b08ed0b3601d84fc856700ec18342ab80761152151c03b08b50a2601d8456846b084c1a38900843308643958701029e1b1a10cc219046a0da402b4235846a086213dc191116d08d611a805684eb0e5421f833b048908d60f384ef1162037c35a421980ae1c0c11a872d04c6086211ac70304ea1cc411a88430d3d08d6464823484ef063408e849884eb095c13a41c9839201c213ac2dd056d080617482b50401092e12b81b08413233c1ae415384ae054a09bc87f0efa04dc43d41ff80b6007202bc05705d2189a02bc6270c560b8430980570c5207f614b88a480af015c0fe85f480af015c421862c83fb18ac30982e1031a073615688de80af18ac02b86128377131c46782aa835309541c78274834f095406c41a5876e229c0cf412f825e24ba0c2c3470309068e1ad83c8830b23440e6803f098501d620383fd00e900ee01d85a5030a173a0cec2d5011d061601d814f0b0d048e17784ea820b06bc001c003033d00ee156803b033a06ec104843505c2061417581a3035206940d3810505fa13bc27982bf099609dc0ff85af0a82048c2cc82b90eaa1d5c0fe82cd0eb107fe17081fe830b0bac17081850b4108260ce81bb088216d20ffc2eb030906ee0dd819d833a07fc2e782dd033a07fc2da82e9030908060c588de83ff07fc13d85ae83ff07fc2ea85c90b4a161c1ea81a10b9212e423184e70829067601d8209033a13d42d0419d833a13d42e0419d833a13d42a3419d840213d40ce85bf108623842b6838d0469067617084330352069c26b84f9097e06740c182e902090806100858684130be42ef41ff85d207fa100c2e3056507fe170818483970b8415184c0830b06a40d388df03060614082403b849600ec0ddc5cf0b4a11cc2c3403b84960bbc14081a3034a0b74144803b0eaa1d4c15d820303961d0a01dc24b0512) (ReplayFast.packedGroup 6 0x1b7205ec1810c35015e06b80570e2202f446e86ef0c6e062c08240bd8e221cbc31b82570265015e0a9805711ba06c405e8149033e12dc24f88cc82a707b410c4057856a054c46e86dd0c36095c02b415383da1c0a02bc30109de127c0e94049872207941d8821f06e208ec16d40338432061c17082a5006611fc27782bf041900ce15282e7014205840c8815308fe015c27684f100d6129c270829302c60a341478113017209bc024803282c302840a48160830f0b9c34b86dd00de064412b82a50142061a0eac2a504ae047c347818d00de07540cb416182c20d220c3c209116d037606e8509030d083609a86dc80af0b9c02b4209895612b423284e305a106160c2844c840310041ce41ff87160af41ae41ed85ce03dc16e83d7084e1b7a0f2c2e903c901d607c807482df05dc0b741a3870a068a0b6c29b02d904d6171813483d7000c34241e785ba0f120e6c2dd0631071e069895283871c3c0c0c181082905be202816e835f0c240f340ef826203bc0ff40cf83ba226a05ec2570c1902d613280b5017a068c0674005800a205a0a9c2570be1000e0a980030d01054e00181530d7606bc35e415382a6000c32e85ff09ea23844658219071a1aac15281cc82a7000c0a94075891e036c0e14035857201d200cc019038e00d20a9c5ff02a61afa0f3c35b11f9079612b806f049107360c881cc834709940d141cd823a0ba4037825711da0d5c24d82c9099e11fa0b9c19505ba0c720b4c28305a5000e0b98169000617e42fd81af85d206ea0b9c1690006092c1b486a682d305cc30382e1000618140c6816882e70edc001824b03ce1b52082c25702e5000e0828607020a000c46581af0d0d000e08281cd0bf618341fb863909ea08640018414839b041434381cd09f212fc0cf86ae839b105410c84f5035f054c36b4105839a17b40e681af1196041434441cd835e232c17088db097a133c12181cc835f06bc27a8219012b0b8404a41af86720e1c170819b097a133c12181af0c1d07360d786088397052425b81cb093e254a0e5c433096a12dc25788b1126906fe1c983950599061e3e481c70781060e41f87c9064105160a2816d82da07ac07f416d83ca07c40f9878482a31e4c10381df0f1105161978790827701dc443405182a201443fa80af0ec504be15082b0822322fc0cd40cb81a61912052c18f0149032606480cb095d03fe448889f03da1e4a05bc8730f7e08a443d405785f6249c276401b803602dc033805704320a941738111014203fc0c5819f11be12d416384e109ce0a32088c6e70db2182c17084df11be1b8c421824e81ff1bd437e84070d6502de03388cb00ae006c10c80ff054a0b9c08880b70496188a05bc2e705c202da088c723052e0f9207fc13b0d6502de15a841c80cf019c02b80fe813f0a94175819307f202dc163822680cf015c04f801b00ce0b843908719054a05b426f820c80cf027c00d821900ae019c27c84bf0222068437e411180ae019c15284ef1162044420b812f0ccd044617582610df1027e16e809e816f104c05080b6813f027c00d8110813f015c37f8057003608640a286b300ce13b445784130db2199c37e82a5040a0dd403384ef116210e4308859d09da22bc20984f1052613cc2468183025a009432380d3009610240808103013e0cdc1f583068307019c27688af067e1a4a0a2c057041104ee37d81cb0df904d61ee86de8223025410c406785ce110a02bc0570222006c10c405780ce0b7c00d805704be086417382a505f613b427784a5096222c412f82df044204d409d80650f8a0cc4118413b919206fa09ac84311c20d6409a4137814209ea02bc01b00ae0a9416f805705ce060a093c0a10625019e033801b024e086412f8133852e2102093c01b00ce015c088c2df012b0b9c152841c8103034c093818702a9019e00d8219054a1c14033861d04be1c4c22c867080cf020400d82190e0a0b7c152809504be04ec19e84ed09de019c38740958bc6185c12e861a8103006c10c81cd0e0a04cc09d84ed115e104c279846f09de22c412f82a5059e091409b8025010211641cf408184be04ec27688af094a088413a812d027613b4457841309de22c4167841109e20a4c279846f04be0e9c15282df0ab619bc102843906e60df41e883070556140c040863b02220d441b2814101da2132040c04b125a02e404a8091013e0be402f806b010104de12f8402826b097c2178697028a195a099c01b0432073409d84ed115e13c423184ef0962097c1528705026a08041f684d1026e0e3409982458cba116435e413385be072c099866f0c960d34032814107820dc43e042018cda116438841cd8036086438282df054a060e17e84ef11620caa033c8af094a019a09bc91b0d02246c0e58696826b03e4025817d026d044e0508408816f0fe41a24067886a08841c788c50a1a0914142818308e9006e00d84f5016e019c16e81cd01fd006e08980b700ce006c125820d0401044e05b80670036188439186e50226067a00dc067016e237412a801b0c4a0e6c15b401b831e006c09a82570419095631087230e4a041612b83ca80cf02dc08283ef016e019c12a832d0dfe0bac0b682ff09de22c419d42f580960d0212ac0b704131bec15a83ef060213bc45884c70df9080630582010c41041637e8667034e1be205bc0b7020a)))) (q (q (ReplayFast.packedGroup 6 0x12d425d814106ca22bc237803b01fe0ae404183c7071a111c1f48099022210aa041c24d04ca020c032820c834b03640e681a5041d0206040820c83d303640e683f7045d078e0e6811711c2210c1c6822f00de09dc0bf41dd873203640e8c2910899054600b8226819f05440e880cf03ba1e2a0c1c2e50f8a13040b6415583661f140d840b3886e10ec1ea82e50409022e00b81168103012c0d084bb08de239202ec099054224b2018c1a1097611bc437820d0116064c069804b01f209340468031045e050c037876b11ee1f0a018c259043e064c069804b034212ec237848d0202038c018807f00d207a409f40318096064c0698259043e068425d848d0202040c25c8293096e127c248825300ba018442180d90062083c09e84b303ad00c619b80d30486104404c8155016602040a5803107f60eba045c19301a6012c07c8833010a0164030806900de01b40c1808b091a091a045c22f009603e40c9810302020d3419b80e3011605e403a8147077204fa045c22f0486057400b813d089603ac13283e30432121c07f80d905de0a240e082a70296024404e826f0516022c272413d839a005c0f9814103d2068409e81e3097601a4237803b01fe0d9c1e341f3839a05fc0c9813b01a6012c0be81a1097612340818101069a00660718018827b04f40f4c38d0742247406c41e3849a04f40bf8069021e11c4026806501fe0994106405390b2014c3ff41e1835207344aa81e4832b0784082819501ed07860c7818d019504461e6811082d705ac0cd41dd83a2076c3cc41d182a2033c0f881d90f19033e0fa81f3019d05460a8820703ee078444c401583a2078c00a84a083a3078c0ee81e903a21e320eec78503ba222a12fc18f0ff5097620381a88033006406d801284af05b406981a684ab037c063834301b1093e203821880ef0c9419483c88007000c03b424b80062522124c003120d091600185608487000c2e5423b800617da118c0030cb108be00186a28453000c2b74227800618ba10fc0030e69083e0018738841b000c38e420980061852102c0030e3507fe00185bc83fb000c34641ed80061ab20f3c0030dc1079600186da83af000c37541d580061bb20e9c0030e550736001870a8397000c37b41c380061bc20dfc0030e1106ee00185828367000c32f41b180061b0a0d5c0030c0106a600186b6834f000c365419380061b320c8c0030d9d061e00185e68303000c331417f800619e20b9c0030ce505be001866882db000c33b41638006190a0b0c0030c7d0566001863c82a7000c32241458006192209dc0030ca104ce0018652824f000c32641258006193a08bc0030c610456001869a820b000c34a40ff80061c5a07bc0030e19037e001871e81b3000c39e40d7800618ca065c0030d49031e001867a817b000c360409f8716204204bc0030e3a1cf408a86a2812b000c32f80df0cf1024e001865f083219e203ec14502da01f407f81e9112501f60fa826a80cf000c1c5813a80af1dc442b807d0f61013e0018669022e1ada024c0030c02037c31840178006005a019c18b033214a416581ca805b000c37087cd0cc5006e00180cb0cc5000e156805703ae0ab4027805705d6006c033802d0066024c10c857d0cba1af416e80f70376095c10284ef09e613c435d837f06ea22c4237829308720f3c00186ab0326122c113839500920b54358804d007602ec036806b012e0c5a001c04f0066000c01682570896009404a409380ae027c02782eb000600b4019857d0cba1af435580f704ae08140dd84f309e2031c1bf83750d7611bc14983f507e20b54012864100960bd4419806d00d60184151809d0125025603482f50c81015e00d80330c121afc1b486d6805b0ab404a82eb005a015a04ac09500ae006c01984df0da5025602b80330036182430182dd0351015e027803300ae0bac35c82630d7a036432e405780361afa027c5ff0067013c0194049874e073c04a403381ae006c0338049074e00cc17580570b621b7416e809f032605241d682ad013203dc381830f044e1c4427784f1093e0a4c30d815909ee095c1c983df0de60256181826505720d8c44f40578006012401982eb055a026407b84f10526186c496864b028200941a388128093012430d80330e1e1b7416e8263071e122a024c61b00660bac02482190896095c034870f05ba19bc1c784a906de1e84092817f03cd012630d803305d60a04152870f05ba07fc13182ff0092073427684f3079a192c457850b02ee0e3c46283b307d20d34216403381ae006c389400380ae1104001803280af006c00186990d520b8410785fc801706fc005400382e6000c06b82e900ad012604c804880af006c389818d07fd00ce00180d70d2d006e00d80331086000a019c057003600cc36882e1041e180a019c03300af006c35c86bd034e1972024c2dd082a09b414e827e8037015c00d80491086238427a88cb089a0e3410c83e9012a02f2024c0d7003608bc024801a817b07541d485fb0c1a066c1618136809318d4019c2dd03f9006e00d84f500ad006e10c805705ee02f40d5801b0386210c47087c7089a0e341f480328037015c16e82e705fa13c414980bd05ee098c00d8181039a192c0b781048037006c0c0809904c60b7417382fd09e6142c27782bf09da129434b826d04fa06cc0244105824e) (q (ReplayFast.packedGroup 6 0x4e00d802302fa02b4016804900961df405b820b004e00a401c80128047012400d804b0432006402e81a90362017c05681bb08220e9c465819303220b940c783a3125e026c1f883f5024608cc28f84bb06da0df424682b3059a117c28282a103821084011810280bf06c4024804b02be061c465819303220b940c783a3125e147c0e184bb097208b42658293013a0a1c043405d80be012400d821900ba083202fc01b0432017c00c406380ba073202fc04904a2232c025806f0342043c0e184b700be019403188b1012205fc12280c705ca01ac21c837307460fd4183806d05f101be0e6806b070205ba035c2e50876148c293846f097e20ec0d0816e805f049c0a280490252056200cc019003705140d084b7096204d40244019815a05e4024804b00360064017806b02861dc2035c04911ee03cc12887d1022900be0bc8049009601ac00d83a700621de407980e5010607aa00cc019039602b400d81b1034212dc24f83a7006205cc1ee81c6803301240bc80ad00de006c1d3803104a20b94096806b0092012c3bc80550166036c0c5819f0f7a20fc25d8065036600bc07184f50031006e1d380310092079c06484d30302006c24a812a80df012402580ad02f2086403580cb007609240cb84b5097622bc237806f03ce23ac0fe406f80d6012402580a10826033c01981d100dd033e3bc88f5103900ee0f2803b010202843ef80bf1039032e03583a7006201240598843074e00c4219824b032e12d425b84b9115e12c414980c90226104c06f819100de0b9408f822105da1d3c0b440c9874e03d401840b382de013c06b4093832a025c0548093083204ea049c0d3012502a61fb81ea814b065406e882b012e0bc44158093033212d44578445072e07ac0698160812f031c09980d30321010e45a81c5008605d204ac215037a033a043c15f009a02e2040c251039501be12880de80d700b41334061839a020409d403384a206c2016c02d00c20434132802d012e00cc42181a109760934096801986c60062030c03310860994016809700660efc096824d048e0066024846f091a133409a804b010a021c0348059003205e40ae844b043201ac032806103fe06c406f80d300da24bc1d18101096e0fd40758091062901ae0d9817f08e6031a00cc019115a025200cc04b00ca06c40698019020100ce0168265012e00cc0f78195032e01ac08a83f701bd01ae02484b509761294237806b023604e4117406b81962434099403384ca01240168097049a01ac09381150066012c03788d680d700b41328049012e01ac025816302c206340cb84b5094a129c08d8133089a04ec1f482e5005e049446584f502a604dc10c406b805a09940248097049a0294054877100921d7c035806d00de02ca052c02d04ca012404b824d11ee0294035806d00de2174059c22903d601240bc817d0896232c10c822f032a032c172819b04660e8c28f84b707a20f6c0e183f506e6024416a8063054502960878048812f072c024816f009e124c0e6403391b60452016c04904ca09340168033012e0504070824d04ca012401683670066025c0a0812d01f20e9c0ae80ed027a068405284b702e606cc4588182814b0684435884f025212dc19b80e7036222c424280b30a060dfc0d74097812e029408a8129045d029646d84bb08de032425b88b10252055405283d504090326235820c814b236c25b88b1096a125c08e818d08720b24162806f0ffa0d5c4648254812f05cc0b681b302fe08c417283a480670124126816f039606fc0d4806504420dac0e6402d84ca0124126802d02de072c0d481cd00ca08841ee8106805b0994024802d074e00c40bf80251196025a016c04904ca10441b380f9074e10cc0168255031e24bc25a84b7093e12c44588155006603d40bb88810ea221740d580c907720ef4282888511060cd418d836d059a0f440a6852902ae0624172812102e500ce132818f06ce029410c82b900660f3421583e9029100ce294803305ca05ca0a4c2f104bd00b60248843119613d4226802d04320fa40cf811f096e22c40aa40f583ce03d40c0413987ee053c0f5413582b2049c07a813a80bb017423c8134822f052408b87ed02721fa208bc11702961f920a4c7eb0fce05243f841cf8eb6012206cc22f067e03620e1c40f034107060e7834e835f073c1a941ab839e0c1204ec1f9013906960fd809c830f096c04e416b84a602720afc2a70139052e0ef809c8293076c04e413983b2027208bc1f1013903fe1a580fe822309940d740b1829e058a057c2af013902b600b8048809b013404e402d805a07f203dc93b00f61d843d240ab815602bc05680b10ed102be40687f7015e1d9203ec07d043a027207fc04511e604e2074c1c10139038e12b812480f701ec03c875c819f086c067809c81af124c0e540bd8362037c15483d501d1005610b80150139012602480d7041206ac23981168093045c0248151030e06ac1ee8379041222b421b4049908608ec10488db096e22c4024409d838602f40a780fe8137063c0b54091813a052c048826f08a5020e0a781048037006c0f6403b80de0412018c15103ae07340c58117032605240ee81d303c607a401d80691252026c0bf8031033e04ec25a8141094e057c07181388077073408b819301b20bc40d28149031605fc018819f0276) (ReplayFast.packedGroup 5 0x3ec04b87db00320fd41f081b5007206e43ea400f8f62215c03c87d28003005c00d8049000205f406840018026005c0a1801b004600740a383b5027e0e0c1c283bb00b60044225804500020fcc02a80ef001e0672000c0130092051c0118017003600741dd83850706004422582190086050c1da813f01e224240468047000200e404b80a3121e063c16b829b032e030c1e984b8802301240bc807b035a00d400889170a2224fc06140178026006c011801d011a012405f8017037200ac051804711ee088c010814712120eec09883a7070a00cc0258179006206b401a829b0432010c125819709720a4c05c80a1080e07b2010c10d0026006c046882b009e008c00b80a304460b640dc802b11ee02fc014802f042202b442181a3078e025c0108019009605e403a402f804e084a014c20301fe014c14a8178802f02fc0098023003624ac00b823705b2023c0388143005e00a4112803e8053009c00a4017802624ac05f801b004600740468049036e00dc415802f009e00a402b8051064e029400b40298026006c04680490046007405f892b036e00dc415804f018205940388271016a00a201bc049028e050c1c181310066012c0bc8036803b23e411c8517047a06e400e81430392015602480c3001e23ec02a401d847a06e428b82390092017400e805f039e23ec061405f811a0124415804f047a06dc0dc8073125600a40178041012500be01780488053054412c80290ee50176008808f017e1d6a02ac17900f5012e06681748087051403181a8806705f4033402f82fa015a014c08b009602c2011c0130092006c046802302d620fa011c023028e050c0278029031e210c04b4029809205ac027804d00aa006c0cb8779097605e4237808500d2112c10c80e900861e22011c01b0092013402a816b0ee5006e024801b009a008c0a281a9039a05bc04c83dd015e11f40ad40238092006c02a804d049a043c3be806902f2112c10c815f05761e7200dc02d015900660b184730275004e00c80130896029c00d802301be13d4179840d02fa14ca011c01b0362072c239820c80370064009844b00d2012400d804700c202cc0d084b7097622c4237807f0456021200dc02302fa004c00d80290032112c034804900c223fc01740238036008c014c02d04d1009e1b180ac8047004c00c801b0572029c2258069009201840558033029e020200dc049009a061c13382988027012410c801b0096008c0be8027002601540af82c10ef5009e011817d0092006c02582190032072c10280d50052009c3b84029803606c4011817301a6081410c80490396035400c80db1056009e0a180bd0279))) (q (ReplayFast.packedGroup 4 0x1c0c98099101d001e10c82f7000a1f1c003824f034e240c14f818d07d211440f5400784ba0862002c3a70062003c0088001089a0104139830b061a210c01e8185040208640248009079a001c218829b057600b40068047002600141c281090665004e01d8249032e12dc25c84b1052621f407a400d802a04640068240800f0004226804104e606141008843064e005c026815f000e1e72004c00f00220004226804104e6061410088430432012400983e7064e002400bc02d121e084c0888095021601da004c04d02be1e6c003c0091266001c2614013801e0044000844d008209cc1858843007a06141008219110e250c044841b03de01f411a800902be045c43c823f10e900460bd82bd025e000c295400f89ea07841d38031029e069c48281ec800b068c0204001815a0004024801b00221ed400b87d700b2004c046882b0046013c007817d004e218c18f801f100205e422582190822031400e83a7070a010407d809710ca00641fa83610382059c00285028023005c009804900360004046882b009e003c0bc844b02fa008c013801d00420e140208011012e1edc3d1801901fa1ebc022823f0f650086024825902a1004600b80010046004c024801b011a20ac027800f02fa009c03c87d902f2112c10c8411039e00741d383850082) (q (ReplayFast.packedGroup 3 0x7b417180091206066c1aa8365096e12ec25c83d9079e22c4265829308760fdc48e8371001607ac1c6814107860934016804d015e02ec13c81a4800f00140c980050352000c0c8818f000e00260d48903034d001e00281a9000606440008025015100160028009000205dc00381710431001e00380050012073400183dd05c6026407b882309b6125c0008025020a01240b7811d0ff9002600383470132027a003c001029e001400181a1096a22bc003802501b1001e0d084b5115e053c0028049000604f406c400580060e9c01881e1000a0e9c4aa8030800b11cc0ea4003800a237417b80050f8e0e2c00182bd025e) (ReplayFast.packedGroup 0 0x15a000c1d38049000a06440dd81a9031e000407c80070062)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13778 : (runProg 6 (evenMask 217) (s13778,get4 s13778 0) p13778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h39 h42 h64 h72 h76 h78 h79 h80 h94 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u74 := (R u94 (R u80 (R u78 Z709 78) 80) 94)
  have u70 := (R u94 (R u80 (R u78 Z711 78) 80) 94)
  have u110 := (R u94 (R u80 (R u78 Z713 78) 80) 94)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u90 := (R u94 (R u93 (R u78 Z1532 78) 93) 94)
  have u86 := (R u94 (R u93 (R u78 Z1534 78) 93) 94)
  have u126 := (R u94 (R u93 (R u78 Z1536 78) 93) 94)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13778 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7230 u24 24) u74 74),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1848,Z3030,(R (R (R Z4833 u72 72) u90 90) u112 112)⟩,⟨⟨(R Z375 u16 16),(R (R (R Z7722 u28 28) u64 64) u128 128),(R Z375 u16 16),(R Z375 u16 16)⟩,Z2189,Z3489,(R (R Z5510 u90 90) u96 96)⟩,⟨(R (R Z1010 u24 24) u28 28),(R (R Z2460 u16 16) u64 64),Z3774,(R (R Z5738 u96 96) u112 112)⟩,⟨(R u29 Z1474 29),Z2754,(R (R Z4427 u90 90) u96 96),Z6840⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7492,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u45 (R u39 Z1873 39) 45),Z3087,(R Z4873 u72 72)⟩,⟨⟨(R u12 Z522 12),(R (R Z7811 u64 64) u128 128),(R u12 Z522 12),(R u12 Z522 12)⟩,(R u42 (R u12 Z2246 12) 42),Z3566,(R Z5577 u112 112)⟩,⟨Z1102,(R u49 Z2529 49),Z3876,(R Z5812 u126 126)⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),Z2822,(R Z4531 u96 96),(R Z6887 u70 70)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7546,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u39 Z1987 39),(R Z3233 u64 64),(R (R Z5341 u90 90) u96 96)⟩,⟨(R u80 (R u79 Z759 79) 80),(R (R Z2293 u76 76) u112 112),Z3620,(R (R Z5612 u90 90) u112 112)⟩,⟨Z1234,(R u113 Z2612 113),(R (R Z4007 u72 72) u96 96),(R Z5872 u126 126)⟩,⟨(R u39 Z1770 39),(R Z2888 u128 128),(R Z4687 u126 126),(R Z7039 u74 74)⟩⟩,⟨⟨⟨Z259,(R (R (R Z7659 u24 24) u64 64) u128 128),Z259,Z259⟩,Z2048,Z3331,(R (R Z5443 u86 86) u96 96)⟩,⟨(R (R Z934 u86 86) u90 90),(R u45 Z2332 45),Z3716,(R Z5675 u112 112)⟩,⟨(R Z1383 u28 28),Z2670,(R (R Z4349 u86 86) u112 112),(R Z6737 u28 28)⟩,⟨Z1827,(R (R Z2994 u90 90) u126 126),(R Z4732 u126 126),(R Z7125 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z7237 u24 24) u64 64) u74 74) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1859,Z3034,(R (R Z4837 u72 72) u90 90)⟩,⟨⟨(R u1 Z408 1),Z7733,(R u1 Z408 1),(R u1 Z408 1)⟩,Z2210,Z3505,(R Z5520 u90 90)⟩,⟨Z1027,(R u113 Z2506 113),Z3827,(R (R Z5744 u96 96) u112 112)⟩,⟨(R (R u29 Z1483 29) u30 30),(R (R Z2784 u86 86) u126 126),(R (R Z4452 u90 90) u112 112),Z6848⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7509 u24 24),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1937,Z3098,(R Z4890 u72 72)⟩,⟨(R Z562 u76 76),(R u12 Z2252 12),Z3575,(R Z5586 u126 126)⟩,⟨(R (R Z1119 u24 24) u30 30),(R u113 Z2554 113),Z3880,(R Z5854 u112 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z2841,(R Z4538 u96 96),(R (R Z6947 u24 24) u70 70)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z7567 u24 24) u28 28),(R u12 Z152 12),(R u12 Z152 12)⟩,(R u39 Z2001 39),(R (R Z3258 u125 125) u128 128),(R (R Z5368 u96 96) u112 112)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u45 Z2299 45),Z3651,(R (R Z5643 u90 90) u112 112)⟩,⟨(R u29 Z1255 29),(R u113 Z2616 113),(R (R Z4030 u72 72) u112 112),(R Z6353 u24 24)⟩,⟨(R Z1814 u103 103),(R Z2892 u128 128),(R Z4699 u112 112),Z7089⟩⟩,⟨⟨⟨Z300,(R (R (R Z7672 u24 24) u64 64) u128 128),Z300,Z300⟩,(R (R (R Z2080 u72 72) u103 103) u112 112),Z3339,(R (R (R Z5459 u86 86) u96 96) u112 112)⟩,⟨Z959,(R u45 (R u39 Z2384 39) 45),Z3735,(R Z5698 u112 112)⟩,⟨Z1396,Z2674,(R Z4370 u90 90),Z6771⟩,⟨Z1831,Z2999,(R (R Z4809 u72 72) u86 86),Z7139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z7291 u64 64) u74 74) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1864,Z3052,(R (R Z4850 u72 72) u96 96)⟩,⟨⟨(R u12 Z462 12),Z7742,(R u12 Z462 12),(R u12 Z462 12)⟩,Z2225,Z3528,Z5531⟩,⟨Z1035,(R u113 Z2510 113),Z3860,(R (R Z5750 u96 96) u126 126)⟩,⟨(R u29 Z1564 29),(R u39 Z2797 39),(R Z4470 u96 96),Z6856⟩⟩,⟨⟨⟨(R u1 Z102 1),Z7522,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1948,(R Z3104 u128 128),(R (R (R Z4896 u72 72) u112 112) u126 126)⟩,⟨(R u12 Z580 12),(R u42 (R u12 Z2258 12) 42),Z3591,(R (R Z5598 u90 90) u96 96)⟩,⟨Z1180,(R u113 Z2558 113),Z3884,(R Z5862 u126 126)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z2864 u24 24) u64 64),(R (R Z4545 u96 96) u126 126),(R (R (R Z6971 u24 24) u28 28) u70 70)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z7580 u28 28),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,(R u39 Z2034 39),(R (R Z3263 u95 95) u125 125),(R (R Z5410 u112 112) u126 126)⟩,⟨Z883,(R u45 Z2306 45),Z3677,(R (R Z5648 u90 90) u126 126)⟩,⟨Z1317,Z2650,(R (R Z4042 u72 72) u126 126),(R (R (R Z6529 u28 28) u64 64) u128 128)⟩,⟨Z1819,Z2953,(R (R Z4704 u112 112) u126 126),(R Z7096 u28 28)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u109 Z2128 109),Z3397,(R (R Z5463 u86 86) u96 96)⟩,⟨Z980,(R u45 (R u39 Z2396 39) 45),Z3760,(R (R Z5712 u96 96) u112 112)⟩,⟨(R (R Z1409 u89 89) u95 95),Z2734,(R Z4402 u112 112),(R (R Z6818 u24 24) u28 28)⟩,⟨Z1835,Z3011,(R (R Z4815 u72 72) u96 96),Z7152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7336 u24 24),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1868,Z3080,(R (R Z4856 u72 72) u96 96)⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z7770,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,Z2240,Z3540,(R Z5541 u96 96)⟩,⟨Z1039,(R u113 Z2521 113),Z3868,(R Z5805 u126 126)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z2815,(R Z4515 u96 96),Z6863⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7533,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1974 u70 70) u110 110),(R (R Z3181 u30 30) u64 64),(R (R Z4903 u72 72) u126 126)⟩,⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z2276,Z3616,(R (R Z5604 u90 90) u96 96)⟩,⟨(R (R Z1195 u85 85) u95 95),(R u49 Z2588 49),(R Z3994 u72 72),(R (R Z5866 u112 112) u126 126)⟩,⟨Z1751,Z2876,(R Z4550 u96 96),(R (R Z6979 u24 24) u70 70)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7636 u24 24) u28 28),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u39 Z2040 39),Z3320,(R (R Z5426 u86 86) u112 112)⟩,⟨Z908,(R u109 Z2322 109),Z3688,(R Z5654 u96 96)⟩,⟨(R (R Z1330 u28 28) u30 30),Z2660,(R Z4306 u126 126),Z6601⟩,⟨Z1823,(R u42 Z2963 42),Z4710,(R Z7112 u24 24)⟩⟩,⟨⟨⟨Z357,(R Z7705 u28 28),Z357,Z357⟩,(R u42 Z2156 42),Z3433,(R (R (R Z5501 u86 86) u112 112) u126 126)⟩,⟨Z989,(R Z2456 u64 64),Z3764,(R Z5721 u96 96)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),Z2749,Z4418,(R Z6831 u28 28)⟩,⟨Z1840,Z3018,(R Z4823 u72 72),(R (R Z7203 u24 24) u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7231 u24 24) u74 74),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1853,Z3031,(R (R Z4834 u72 72) u90 90)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z7726 u28 28) u64 64) u128 128),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z2192,Z3496,(R Z5512 u90 90)⟩,⟨(R (R Z1015 u24 24) u28 28),(R (R Z2461 u16 16) u64 64),Z3793,(R (R Z5741 u96 96) u126 126)⟩,⟨(R u29 Z1475 29),Z2763,(R (R Z4449 u90 90) u112 112),Z6841⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7500 u64 64) u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u109 Z1905 109),Z3088,(R (R Z4874 u72 72) u126 126)⟩,⟨⟨(R u79 Z550 79),(R (R Z7831 u64 64) u128 128),(R u79 Z550 79),(R u79 Z550 79)⟩,Z2248,Z3569,(R (R Z5579 u112 112) u126 126)⟩,⟨Z1105,(R u49 Z2531 49),Z3877,(R Z5814 u126 126)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z2828,(R (R Z4534 u96 96) u112 112),(R (R Z6889 u24 24) u70 70)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7548,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u39 Z1989 39),(R Z3234 u64 64),(R (R Z5347 u90 90) u112 112)⟩,⟨(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R (R Z2294 u76 76) u106 106) u112 112),Z3632,(R (R Z5620 u90 90) u112 112)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u96 96),(R u113 Z2613 113),(R (R Z4008 u72 72) u96 96),Z5989⟩,⟨Z1789,Z2889,(R Z4693 u112 112),(R Z7083 u24 24)⟩⟩,⟨⟨⟨Z260,(R Z7661 u24 24),Z260,Z260⟩,Z2050,Z3333,(R (R Z5449 u86 86) u112 112)⟩,⟨Z936,(R u45 (R u42 Z2335 42) 45),Z3722,Z5676⟩,⟨(R Z1384 u28 28),Z2671,(R (R Z4350 u86 86) u112 112),(R (R Z6752 u24 24) u74 74)⟩,⟨Z1828,(R (R (R Z2995 u90 90) u106 106) u126 126),(R (R (R Z4802 u72 72) u86 86) u96 96),(R (R (R Z7127 u28 28) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z7247 u28 28) u64 64) u74 74) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1860,Z3035,(R Z4840 u72 72)⟩,⟨⟨Z429,Z7735,Z429,Z429⟩,Z2211,Z3506,Z5523⟩,⟨Z1032,(R u113 Z2507 113),Z3829,(R (R (R Z5745 u96 96) u112 112) u126 126)⟩,⟨(R u29 Z1554 29),(R (R Z2786 u86 86) u126 126),(R (R Z4462 u90 90) u126 126),Z6849⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),(R (R (R Z7511 u24 24) u64 64) u128 128),(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,Z1940,(R Z3099 u128 128),(R (R Z4892 u72 72) u126 126)⟩,⟨(R u12 Z567 12),(R u42 Z2254 42),Z3577,(R (R Z5587 u90 90) u96 96)⟩,⟨(R (R Z1121 u24 24) u30 30),(R u113 Z2555 113),Z3881,(R (R Z5855 u112 112) u126 126)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z2843,(R Z4540 u96 96),(R Z6950 u70 70)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z7570 u24 24),(R u12 Z158 12),(R u12 Z158 12)⟩,(R u39 Z2003 39),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R Z5371 u96 96) u126 126)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 Z2301 45),Z3656,(R (R Z5644 u90 90) u112 112)⟩,⟨(R u29 Z1260 29),(R u113 Z2617 113),(R (R Z4032 u72 72) u112 112),(R Z6355 u24 24)⟩,⟨Z1815,(R u113 Z2921 113),(R (R Z4701 u112 112) u126 126),Z7091⟩⟩,⟨⟨⟨(R u39 Z304 39),(R (R (R Z7677 u24 24) u64 64) u128 128),(R u39 Z304 39),(R u39 Z304 39)⟩,(R (R (R Z2081 u72 72) u103 103) u112 112),Z3341,(R (R Z5460 u86 86) u96 96)⟩,⟨Z962,(R u45 Z2385 45),Z3756,(R (R Z5700 u112 112) u126 126)⟩,⟨Z1406,Z2678,(R Z4378 u96 96),(R Z6794 u24 24)⟩,⟨Z1832,Z3004,(R (R (R Z4811 u72 72) u86 86) u126 126),Z7145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7311,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1865,Z3060,(R (R Z4853 u72 72) u96 96)⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z7748,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,Z2235,Z3531,(R Z5533 u96 96)⟩,⟨Z1036,(R u113 Z2514 113),Z3861,(R (R Z5752 u96 96) u126 126)⟩,⟨(R u29 Z1566 29),(R u39 Z2801 39),(R Z4494 u112 112),Z6857⟩⟩,⟨⟨⟨(R u1 Z104 1),Z7524,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1956,(R u45 (R u29 Z3115 29) 45),(R (R Z4897 u72 72) u112 112)⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R u12 Z2260 12),Z3613,(R (R Z5599 u90 90) u96 96)⟩,⟨Z1181,Z2574,Z3885,(R Z5863 u112 112)⟩,⟨Z1712,(R (R Z2865 u24 24) u64 64),(R (R Z4546 u96 96) u126 126),(R (R Z6973 u24 24) u70 70)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R Z7587 u28 28) u64 64) u128 128),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R u39 Z2037 39),Z3317,(R Z5411 u112 112)⟩,⟨Z894,(R u45 Z2312 45),Z3679,(R Z5649 u90 90)⟩,⟨Z1327,Z2651,(R Z4046 u72 72),Z6533⟩,⟨Z1820,(R u42 Z2958 42),(R Z4706 u112 112),(R (R Z7107 u24 24) u28 28)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u42 Z2150 42),Z3399,(R (R Z5476 u86 86) u112 112)⟩,⟨Z983,(R u109 Z2420 109),Z3761,(R (R Z5715 u96 96) u126 126)⟩,⟨(R Z1410 u89 89),Z2742,(R Z4404 u112 112),(R Z6821 u24 24)⟩,⟨Z1836,Z3012,(R Z4817 u72 72),(R (R Z7169 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z7342 u24 24) u64 64) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1869,Z3081,(R (R (R Z4857 u72 72) u96 96) u126 126)⟩,⟨⟨Z512,Z7776,Z512,Z512⟩,Z2242,Z3542,(R Z5554 u112 112)⟩,⟨Z1040,(R u49 Z2523 49),Z3873,(R Z5808 u112 112)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2817,(R Z4516 u96 96),Z6866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7535,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1975 u70 70) u110 110),(R (R Z3182 u30 30) u64 64),(R (R Z5316 u86 86) u96 96)⟩,⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R Z2290 u76 76) u106 106) u112 112),Z3617,(R (R Z5605 u90 90) u96 96)⟩,⟨(R (R Z1196 u85 85) u95 95),(R u49 Z2589 49),(R (R Z3998 u72 72) u90 90),(R Z5867 u112 112)⟩,⟨(R Z1762 u106 106),Z2879,(R Z4552 u96 96),(R (R (R (R Z6981 u24 24) u64 64) u70 70) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u77 77) u85 85),(R (R Z7637 u24 24) u28 28),(R (R (R Z244 u70 70) u77 77) u85 85),(R (R (R Z244 u70 70) u77 77) u85 85)⟩,Z2043,Z3325,(R Z5430 u86 86)⟩,⟨(R (R Z930 u86 86) u90 90),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3707,(R (R Z5658 u96 96) u112 112)⟩,⟨(R (R Z1333 u28 28) u30 30),Z2666,(R (R Z4325 u86 86) u96 96),(R (R Z6719 u24 24) u70 70)⟩,⟨Z1824,Z2964,(R Z4722 u126 126),(R Z7116 u24 24)⟩⟩,⟨⟨⟨Z360,(R (R (R Z7711 u28 28) u64 64) u128 128),Z360,Z360⟩,(R u42 Z2157 42),Z3434,(R (R Z5502 u86 86) u112 112)⟩,⟨Z992,(R Z2457 u16 16),Z3765,(R Z5722 u96 96)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),Z2750,(R Z4422 u90 90),(R Z6832 u28 28)⟩,⟨Z1844,Z3026,(R (R Z4824 u72 72) u126 126),(R Z7206 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7233 u24 24) u74 74),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1854,Z3032,(R (R Z4835 u72 72) u90 90)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z7729 u28 28) u64 64) u128 128),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z2203,Z3498,(R (R Z5516 u90 90) u112 112)⟩,⟨Z1023,(R u49 Z2490 49),Z3794,(R Z5742 u96 96)⟩,⟨(R u29 Z1476 29),Z2772,(R (R Z4450 u90 90) u112 112),Z6842⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7501 u24 24) u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u109 Z1906 109),Z3093,(R Z4875 u72 72)⟩,⟨(R u79 Z555 79),(R u12 Z2249 12),Z3570,(R Z5580 u112 112)⟩,⟨Z1114,(R u113 Z2551 113),Z3878,Z5815⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z2839 u103 103),(R (R Z4535 u96 96) u112 112),(R (R Z6890 u28 28) u70 70)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7553,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u39 Z1998 39),(R Z3235 u64 64),(R Z5358 u112 112)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 Z2297 45),Z3633,(R Z5624 u90 90)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u96 96),(R u113 Z2614 113),(R Z4026 u72 72),Z5993⟩,⟨(R Z1812 u103 103),(R Z2890 u128 128),(R Z4695 u112 112),Z7085⟩⟩,⟨⟨⟨Z263,(R Z7665 u24 24),Z263,Z263⟩,Z2068,Z3335,(R Z5451 u86 86)⟩,⟨Z941,(R u45 Z2337 45),Z3724,Z5677⟩,⟨(R Z1385 u28 28),Z2672,(R (R Z4362 u86 86) u126 126),(R Z6756 u74 74)⟩,⟨Z1829,(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R Z4804 u72 72) u86 86),Z7137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7265 u74 74),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1862,Z3044,(R (R Z4847 u72 72) u126 126)⟩,⟨⟨(R u65 Z447 65),(R (R Z7740 u64 64) u128 128),(R u65 Z447 65),(R u65 Z447 65)⟩,Z2212,Z3512,(R Z5527 u112 112)⟩,⟨Z1033,(R u113 Z2508 113),Z3830,(R (R Z5746 u96 96) u112 112)⟩,⟨(R u29 Z1555 29),Z2787,(R Z4466 u90 90),Z6850⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z7513 u28 28),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1943,(R Z3100 u128 128),(R Z4893 u72 72)⟩,⟨(R u12 Z569 12),(R u42 (R u12 Z2255 12) 42),Z3578,(R (R Z5593 u90 90) u112 112)⟩,⟨Z1148,(R u113 Z2556 113),Z3882,(R Z5858 u126 126)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z2846,(R Z4542 u96 96),(R Z6952 u70 70)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z7572 u24 24),(R u12 Z159 12),(R u12 Z159 12)⟩,Z2030,(R (R (R Z3260 u95 95) u125 125) u128 128),(R Z5385 u112 112)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2302 45),Z3672,(R (R (R Z5645 u90 90) u112 112) u126 126)⟩,⟨(R u29 Z1261 29),Z2628,(R Z4034 u72 72),(R (R (R Z6489 u24 24) u64 64) u128 128)⟩,⟨(R Z1817 u103 103),Z2946,(R (R Z4702 u112 112) u126 126),(R (R Z7094 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u39 Z307 39),(R Z7679 u24 24),(R u39 Z307 39),(R u39 Z307 39)⟩,(R u45 (R u42 Z2084 42) 45),Z3375,(R (R Z5461 u86 86) u96 96)⟩,⟨Z967,(R u45 (R u39 Z2393 39) 45),Z3758,(R Z5701 u112 112)⟩,⟨(R (R Z1407 u89 89) u95 95),(R u49 Z2682 49),Z4399,(R (R Z6805 u64 64) u128 128)⟩,⟨Z1833,Z3005,(R (R Z4813 u72 72) u90 90),Z7146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7332 u24 24) u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1866,(R (R Z3075 u28 28) u64 64),(R (R (R Z4854 u72 72) u96 96) u112 112)⟩,⟨⟨(R u12 Z473 12),(R (R Z7753 u64 64) u128 128),(R u12 Z473 12),(R u12 Z473 12)⟩,Z2238,Z3534,(R (R Z5537 u96 96) u112 112)⟩,⟨Z1037,(R u113 Z2517 113),Z3864,(R Z5779 u112 112)⟩,⟨(R u29 Z1568 29),(R u39 Z2804 39),(R Z4506 u126 126),Z6860⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7527,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1971 u110 110),(R u45 (R u29 Z3121 29) 45),(R (R Z4899 u72 72) u126 126)⟩,⟨(R (R u12 Z587 12) u16 16),(R u12 Z2261 12),Z3614,(R (R Z5602 u90 90) u96 96)⟩,⟨Z1184,(R u49 Z2576 49),(R Z3986 u72 72),(R (R Z5864 u112 112) u126 126)⟩,⟨Z1735,Z2870,(R (R Z4547 u96 96) u126 126),(R (R Z6974 u24 24) u70 70)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z7622 u64 64) u128 128),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,(R u39 Z2038 39),Z3318,(R Z5419 u86 86)⟩,⟨Z906,(R u109 Z2318 109),Z3680,(R (R Z5650 u90 90) u126 126)⟩,⟨(R (R Z1328 u28 28) u30 30),Z2653,(R Z4270 u96 96),Z6541⟩,⟨Z1821,Z2959,(R Z4707 u112 112),(R Z7108 u24 24)⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),(R Z7698 u28 28),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u42 Z2151 42),Z3403,(R (R Z5499 u86 86) u112 112)⟩,⟨Z985,(R u109 (R u79 Z2421 79) 109),Z3762,(R Z5719 u96 96)⟩,⟨(R (R Z1412 u89 89) u95 95),Z2743,Z4410,(R Z6822 u24 24)⟩,⟨Z1837,Z3016,(R Z4820 u72 72),(R (R Z7176 u24 24) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7345 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1870,Z3082,(R (R Z4858 u72 72) u96 96)⟩,⟨⟨(R u12 Z516 12),(R (R Z7781 u64 64) u128 128),(R u12 Z516 12),(R u12 Z516 12)⟩,(R u42 Z2243 42),Z3543,(R Z5557 u126 126)⟩,⟨(R u29 Z1044 29),(R u49 Z2525 49),Z3874,(R (R Z5809 u112 112) u126 126)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z2818,(R Z4517 u96 96),(R (R Z6868 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7538 u64 64) u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1976 u70 70) u110 110),(R Z3183 u30 30),(R (R Z5322 u86 86) u112 112)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z2291 u76 76) u106 106) u112 112),Z3618,(R (R (R Z5606 u90 90) u96 96) u126 126)⟩,⟨(R Z1199 u95 95),(R u49 Z2590 49),(R Z4002 u72 72),(R (R Z5868 u112 112) u126 126)⟩,⟨(R Z1763 u106 106),Z2882,(R Z4601 u112 112),(R (R Z6984 u28 28) u70 70)⟩⟩,⟨⟨⟨Z250,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),Z250,Z250⟩,Z2044,Z3327,(R (R (R Z5432 u86 86) u90 90) u96 96)⟩,⟨(R (R Z931 u86 86) u90 90),(R u45 (R u42 Z2330 42) 45),Z3708,(R (R Z5661 u96 96) u126 126)⟩,⟨Z1360,Z2667,(R (R Z4326 u86 86) u96 96),(R (R Z6720 u28 28) u70 70)⟩,⟨Z1825,(R u42 Z2965 42),(R Z4730 u126 126),(R (R (R Z7117 u24 24) u64 64) u128 128)⟩⟩,⟨⟨⟨Z366,(R Z7715 u28 28),Z366,Z366⟩,(R u42 Z2158 42),Z3437,(R (R Z5506 u86 86) u126 126)⟩,⟨Z993,(R (R Z2458 u16 16) u64 64),Z3767,(R (R Z5723 u96 96) u126 126)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),Z2751,(R (R Z4425 u90 90) u96 96),(R (R (R Z6838 u28 28) u64 64) u128 128)⟩,⟨Z1845,Z3028,(R Z4825 u72 72),(R Z7211 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7235 u24 24) u74 74),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1857,Z3033,(R (R (R Z4836 u72 72) u90 90) u126 126)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z7731 u28 28) u64 64) u128 128),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,Z2209,Z3500,(R (R Z5519 u90 90) u126 126)⟩,⟨Z1026,(R u49 Z2505 49),Z3826,(R (R Z5743 u96 96) u112 112)⟩,⟨(R u29 Z1477 29),(R (R Z2782 u86 86) u126 126),(R (R Z4451 u90 90) u112 112),(R (R Z6847 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7507 u24 24),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1920 u103 103),Z3094,(R (R Z4889 u72 72) u112 112)⟩,⟨(R u79 Z557 79),(R u12 Z2251 12),Z3572,(R Z5584 u126 126)⟩,⟨(R (R Z1117 u24 24) u30 30),(R u113 Z2552 113),Z3879,(R Z5816 u126 126)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z2840,(R (R Z4536 u96 96) u112 112),(R (R (R Z6905 u24 24) u70 70) u74 74)⟩⟩,⟨⟨⟨Z141,Z7562,Z141,Z141⟩,(R u39 Z1999 39),Z3237,(R Z5364 u96 96)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2298 45),Z3635,(R (R Z5638 u90 90) u112 112)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u96 96),(R u113 Z2615 113),(R Z4027 u72 72),Z6001⟩,⟨(R Z1813 u103 103),(R Z2891 u128 128),(R Z4698 u112 112),Z7088⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R (R Z7666 u24 24) u64 64) u128 128),(R Z269 u14 14),(R Z269 u14 14)⟩,(R (R (R Z2078 u72 72) u103 103) u112 112),Z3337,(R (R Z5455 u86 86) u96 96)⟩,⟨Z958,(R u45 Z2383 45),Z3733,(R Z5678 u126 126)⟩,⟨Z1394,Z2673,(R Z4366 u86 86),(R Z6767 u24 24)⟩,⟨Z1830,(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z4808 u72 72) u86 86) u112 112),Z7138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7275 u74 74),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1863,Z3049,(R Z4848 u72 72)⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z7741,(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,Z2214,Z3527,(R Z5530 u126 126)⟩,⟨Z1034,(R u113 Z2509 113),Z3854,(R (R Z5748 u96 96) u126 126)⟩,⟨(R u29 Z1557 29),(R u39 Z2795 39),(R Z4467 u90 90),(R (R Z6855 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z7521 u28 28) u64 64) u128 128),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1946,(R Z3103 u128 128),(R (R Z4894 u72 72) u112 112)⟩,⟨(R u12 Z574 12),(R u42 (R u12 Z2257 12) 42),Z3589,(R (R Z5596 u90 90) u126 126)⟩,⟨(R Z1172 u24 24),(R u113 Z2557 113),Z3883,(R Z5860 u126 126)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z2852,(R Z4543 u96 96),(R (R Z6959 u24 24) u70 70)⟩⟩,⟨⟨⟨Z183,(R (R (R Z7577 u24 24) u64 64) u128 128),Z183,Z183⟩,(R u39 Z2032 39),(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z5409 u112 112)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2303 45),Z3675,(R (R Z5646 u90 90) u112 112)⟩,⟨Z1316,Z2649,(R Z4038 u72 72),(R Z6501 u28 28)⟩,⟨Z1818,(R u42 Z2952 42),(R (R Z4703 u112 112) u126 126),(R Z7095 u24 24)⟩⟩,⟨⟨⟨(R u39 Z310 39),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u39 Z310 39),(R u39 Z310 39)⟩,(R u45 Z2096 45),Z3395,(R (R (R Z5462 u86 86) u96 96) u126 126)⟩,⟨Z979,(R u45 Z2394 45),Z3759,(R Z5705 u126 126)⟩,⟨(R (R Z1408 u89 89) u95 95),(R u113 Z2708 113),(R Z4401 u112 112),(R (R Z6817 u64 64) u128 128)⟩,⟨Z1834,Z3006,(R Z4814 u72 72),(R (R Z7151 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7335 u24 24),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1867,(R (R Z3077 u28 28) u64 64),(R (R Z4855 u72 72) u96 96)⟩,⟨⟨(R u42 (R u12 Z474 12) 42),Z7769,(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,Z2239,Z3536,(R (R Z5540 u96 96) u126 126)⟩,⟨Z1038,(R u113 Z2519 113),Z3866,(R (R Z5781 u112 112) u126 126)⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u28 28) u30 30),(R u39 Z2807 39),Z4510,(R (R Z6862 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7532,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1972 u70 70) u110 110),(R (R Z3180 u30 30) u64 64),(R (R Z4901 u72 72) u126 126)⟩,⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R u12 Z2262 12),Z3615,(R (R (R Z5603 u90 90) u96 96) u112 112)⟩,⟨Z1193,(R u49 Z2579 49),(R (R Z3990 u72 72) u86 86),(R Z5865 u112 112)⟩,⟨Z1750,Z2873,(R (R Z4548 u96 96) u126 126),(R (R Z6976 u24 24) u70 70)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z7635 u24 24) u28 28),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,(R u39 Z2039 39),Z3319,(R (R Z5420 u86 86) u96 96)⟩,⟨Z907,(R u109 Z2319 109),Z3684,(R (R Z5652 u90 90) u126 126)⟩,⟨(R (R Z1329 u28 28) u30 30),Z2654,(R Z4294 u112 112),Z6573⟩,⟨Z1822,(R u42 Z2962 42),(R Z4708 u112 112),(R Z7110 u24 24)⟩⟩,⟨⟨⟨Z354,(R (R (R Z7704 u28 28) u64 64) u128 128),Z354,Z354⟩,(R u42 Z2152 42),Z3410,(R (R Z5500 u86 86) u112 112)⟩,⟨Z988,(R u109 (R u79 Z2424 79) 109),Z3763,(R (R Z5720 u96 96) u112 112)⟩,⟨Z1448,Z2748,(R Z4414 u126 126),(R (R (R Z6828 u24 24) u64 64) u128 128)⟩,⟨Z1838,Z3017,(R (R Z4821 u72 72) u112 112),(R Z7180 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7370,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1871,Z3086,(R Z4872 u72 72)⟩,⟨⟨(R u12 Z521 12),Z7797,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u42 Z2245 42),Z3564,(R Z5575 u126 126)⟩,⟨(R u29 Z1051 29),(R u49 Z2526 49),Z3875,(R Z5810 u112 112)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z2820,(R Z4520 u96 96),(R (R Z6882 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7545 u64 64) u128 128),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u39 Z1984 39),(R Z3232 u64 64),(R Z5335 u112 112)⟩,⟨(R u80 (R u79 Z755 79) 80),(R (R Z2292 u76 76) u106 106),Z3619,(R (R Z5607 u90 90) u96 96)⟩,⟨(R (R Z1200 u85 85) u95 95),(R u49 Z2591 49),(R (R Z4006 u72 72) u96 96),(R Z5869 u126 126)⟩,⟨Z1765,Z2885,Z4679,(R (R (R (R Z6991 u28 28) u64 64) u70 70) u128 128)⟩⟩,⟨⟨⟨Z251,(R (R (R Z7651 u24 24) u64 64) u128 128),Z251,Z251⟩,Z2045,Z3328,(R (R (R Z5438 u86 86) u90 90) u112 112)⟩,⟨(R Z932 u86 86),(R u45 Z2331 45),Z3710,(R Z5667 u112 112)⟩,⟨(R Z1381 u28 28),Z2669,(R (R Z4328 u86 86) u96 96),(R Z6736 u24 24)⟩,⟨Z1826,(R u42 Z2966 42),(R Z4731 u126 126),(R Z7120 u28 28)⟩⟩,⟨⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z7717 u28 28) u64 64) u128 128),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R u42 Z2159 42),Z3488,(R Z5507 u86 86)⟩,⟨Z999,(R (R Z2459 u16 16) u64 64),Z3773,(R Z5724 u96 96)⟩,⟨(R u29 Z1473 29),Z2752,(R (R Z4426 u90 90) u96 96),Z6839⟩,⟨Z1846,Z3029,(R (R (R Z4827 u72 72) u90 90) u96 96),(R (R (R Z7227 u24 24) u28 28) u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13778 ok13778)
