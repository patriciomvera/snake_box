import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s35532 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 9076545764274534137878) (lf 57349)) (node (lf 6509813777) (lf 117653516173379) (lf 6509813777) (lf 6509813777)) (node (lf 4228309023) (lf 7527136367765052981292) (lf 4228309023) (lf 4228309023)) (node (lf 15101305049) (lf 130852286480432) (lf 15101305049) (lf 15101305049))) (node (node (lf 13356032135) (lf 3187075) (lf 130856380121136) (lf 13356032135)) (node (lf 101716168319113) (lf 7822230214356251344912) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638012103) (lf 8265096218100487585864) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 1099005862830047336) (lf 1908841) (lf 1908841))) (node (node (lf 43433863667727) (lf 1008889885857701912) (lf 1062977069904658536) (lf 43433863667727)) (node (lf 1369129474381430828) (lf 8265105198911463276568) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16309199059) (lf 1071941932861472780) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 1153030365385375752) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47832447049751) (lf 107213927071788) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558581) (lf 963882476215304222) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622493337) (lf 1130512368188047382) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293449) (lf 1071975467966119948) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3539277) (lf 9002839860469435924516) (lf 1204363)) (node (lf 1466531) (lf 7084234350616960499728) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 7084369475098456277038) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 1130533261190987832) (lf 1990891) (lf 1990891))) (node (node (lf 110512261111943) (lf 734170311808974864) (lf 9076680890955053170744) (lf 110512261111943)) (node (lf 15772000427) (lf 900799095546380304) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 1130485978969063432) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 1108019659154571380) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973577) (lf 105557613084702) (lf 1153056760107286632) (lf 1140973577)) (node (lf 31339638579237) (lf 819749693805658142) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262509764628) (lf 1130504671069667342) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1112522164304265398) (lf 7305550241306580729868) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026202252887867526) (lf 954858789453594670) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973658265) (lf 900814494748966956) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810643) (lf 828752501791981604) (lf 1810643) (lf 1810643)) (node (lf 3473693) (lf 882783596853985294) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 9002839861568947552294) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 79170071937040) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926090784102505085681668) (lf 8264961099116549947444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 1130534361507938372) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793767399556) (lf 878301992559493136) (lf 972886384317087812) (lf 7379454317793767399556)) (node (lf 130304812884133) (lf 819738698689265688) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980237) (lf 1130531058946473992) (lf 13758980237) (lf 13758980237)) (node (lf 16040960233) (lf 7305550239107557474312) (lf 16040960233) (lf 16040960233))) (node (node (lf 14161191059) (lf 107213927809068) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 1135002771930857502) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 1130485979774369812) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436585126035516) (lf 7231862344203410636812) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 119307280507029) (lf 1135006073083625524) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564827) (lf 1135006073419169844) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 140754334023716) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 1098997065864609806) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3342697) (lf 1153055656166457382) (lf 4764803079)) (node (lf 127004935774343) (lf 6420241635954756255760) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035945575462789314) (lf 8265006136212335362102) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 1107994370387132486) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743115) (lf 107212584501272) (lf 1153052359644790852) (lf 95117487743115)) (node (lf 61026049777679) (lf 8264916047727113371672) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879339945998) (lf 747682759690207244) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9224480056519836713138) (lf 882780298319101960) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136283269) (lf 123156577935456) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 1135007169977434142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 1062934734143586324) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248821441) (lf 1062926485121531916) (lf 17248821441) (lf 17248821441))) (node (node (lf 172045) (lf 963875879145463872) (lf 172045) (lf 172045)) (node (lf 8389107765) (lf 1135023665605214292) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 1130537658029604902) (lf 6510338135) (lf 6510338135)) (node (lf 3522869) (lf 972878684514353172) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 972886381230080022) (lf 548871)) (node (lf 794649) (lf 1008922877850550356) (lf 794649) (lf 794649)) (node (lf 516127) (lf 8265042159511796252716) (lf 516127) (lf 516127)) (node (lf 843877) (lf 135250333057072) (lf 843877) (lf 843877))) (node (node (lf 40133852209157) (lf 3416479) (lf 1099005860212703280) (lf 40133852209157)) (node (lf 828755251310133384) (lf 7084369458605781860368) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595147913) (lf 9298167931624653324364) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638012073) (lf 140754334580840) (lf 15638012073) (lf 15638012073))) (node (node (lf 96216999387275) (lf 11275624478) (lf 140753059381352) (lf 96216999387275)) (node (lf 1466419) (lf 98967321215006) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 1107970729880502284) (lf 16309182611) (lf 16309182611)) (node (lf 974935) (lf 140751984984072) (lf 974935) (lf 974935))) (node (node (lf 84023517546404981246148614) (lf 1008900885470511148) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 117653516173342) (lf 3825655833) (lf 3825655833)) (node (lf 1008925627905638552) (lf 1130531059885998102) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3244301) (lf 1153049057351761932) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3539279) (lf 1044953871812460580) (lf 1597587)) (node (lf 10773348923200854310916) (lf 7822104113566684741648) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 565315) (lf 8264961095818015064110) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1130538758749208632) (lf 1990819) (lf 1990819))) (node (node (lf 92919001325701) (lf 79169333739536) (lf 9076689898154307928120) (lf 92919001325701)) (node (lf 1417261) (lf 8265060158517142978576) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 1130494775062216712) (lf 15772246155) (lf 15772246155)) (node (lf 15906480301) (lf 5239505895649074839560) (lf 15906480301) (lf 15906480301))) (node (node (lf 26939175837705) (lf 5235040286) (lf 1153056760375722092) (lf 26939175837705)) (node (lf 64325255864357) (lf 94563234840606) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 1130512367651176462) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852597305) (lf 8781289767206029213708) (lf 7852597305) (lf 7852597305))) (node (node (lf 1677910037) (lf 1135002774548742190) (lf 1677910037) (lf 1677910037)) (node (lf 833265998702641304) (lf 1008900885806055468) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827027) (lf 1130512369127571492) (lf 1827027) (lf 1827027)) (node (lf 3408159) (lf 1062927584633159694) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 1153030367398641702) (lf 13221568645)) (node (lf 1368103) (lf 1134986279256309776) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 8265042163909842763828) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 140750642962500) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 900809545336029200) (lf 1153030369411907652) (lf 13624254603)) (node (lf 1062944631225090188) (lf 83568118448152) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758931085) (lf 1130534357481406472) (lf 13758931085) (lf 13758931085)) (node (lf 1958121) (lf 8781289765007005958152) (lf 1958121) (lf 1958121))) (node (node (lf 3556941843) (lf 100066833752118) (lf 3556941843) (lf 3556941843)) (node (lf 9002839869819446395028) (lf 918833285130780702) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 47834326425623) (lf 1130494775867523092) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872513900345131196) (lf 1153011673955860492) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 101715094446217) (lf 963870386754863158) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056371) (lf 963870387090407478) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 882796796832153638) (lf 8389369941) (lf 8389369941)) (node (lf 3457325) (lf 1153052356020912142) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617434119) (lf 3162479) (lf 1071957873766367280) (lf 2617434119)) (node (lf 127005875298439) (lf 7527046280379342618640) (lf 127005875298439) (lf 127005875298439)) (node (lf 1035945575395639430) (lf 8265060179407863906358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 138004280311912) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552868493) (lf 878296495538143256) (lf 1062968272603676742) (lf 112711552868493)) (node (lf 131403384938639) (lf 8264952076524132401176) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758963857) (lf 828747552983023628) (lf 13758963857) (lf 13758963857)) (node (lf 8389566517) (lf 1062924286098276360) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230218758660702340) (lf 783720896249823267) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 954868679756480542) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 1130537656821645332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195139) (lf 972878683977482252) (lf 3195139) (lf 3195139))) (node (node (lf 1279072875734794252) (lf 1008913531800387648) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12953559221) (lf 7084333445201925619756) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 101165472088112) (lf 6376054863) (lf 6376054863)) (node (lf 3277113) (lf 972885281584218132) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1153049058022850582) (lf 1138821)) (node (lf 6509764625) (lf 1135030262339436640) (lf 6509764625) (lf 6509764625)) (node (lf 105565935550638) (lf 8265060173910305767468) (lf 105565935550638) (lf 105565935550638)) (node (lf 1925349) (lf 882806692436803640) (lf 1925349) (lf 1925349))) (node (node (lf 9740205143286557491204) (lf 3539325) (lf 1108016358136594480) (lf 9740205143286557491204)) (node (lf 1044936279962468488) (lf 7379562399781945344016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668906181) (lf 9298167937122211463254) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 1130537662727225452) (lf 16040943819) (lf 16040943819))) (node (node (lf 783705509597364358) (lf 95668450738206) (lf 140753462034542) (lf 783705509597364358)) (node (lf 12282405043) (lf 112161460944926) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158293) (lf 698139315632504846) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 9076861008551869251592) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615582834823) (lf 819750800632234030) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719541) (lf 1008922871206674462) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 1130534358420930582) (lf 778333) (lf 778333)) (node (lf 3244303) (lf 1153052355886694412) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 9076861023945032040484) (lf 1409359877)) (node (lf 125905692598437) (lf 92368640655376) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 8265060175009817395246) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1130512371275055172) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187435657) (lf 774708755769425936) (lf 1108004267937939512) (lf 110511187435657)) (node (lf 59926672416805) (lf 9298113855443775946768) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 1130504670667014152) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960527) (lf 7305541231908302716936) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956877) (lf 123151745048606) (lf 1153056760912593012) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 810743593928343582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307415701) (lf 1130531059349127182) (lf 119311307415701) (lf 119311307415701)) (node (lf 206715971502136) (lf 666609713886167052) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 3825410071) (lf 878307492533633076) (lf 3825410071) (lf 3825410071)) (node (lf 1414164371881738282) (lf 95668786544686) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1728715) (lf 1130531060825522212) (lf 1728715) (lf 1728715)) (node (lf 3227941) (lf 972878684111699982) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 1108004266729979942) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 819747500822282256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670170696942895236) (lf 1008905279020580916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1044943975603830854) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 79170072240144) (lf 1098997069488488516) (lf 1155085)) (node (lf 1433647) (lf 1134990677302820888) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 140754333794312) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105581) (lf 8707529810309797806088) (lf 2105581) (lf 2105581))) (node (node (lf 3556941829) (lf 109964250382408) (lf 3556941829) (lf 3556941829)) (node (lf 31339772698647) (lf 1135006070465789982) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 882790749048438804) (lf 119311441748167) (lf 119311441748167)) (node (lf 210014640652382) (lf 972868788372684812) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 828746454143238280) (lf 1008913531129298998) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150015983770) (lf 109962437705800) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1024093) (lf 118758397141030) (lf 1024093) (lf 1024093)) (node (lf 3178801) (lf 8707538824106122330132) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134560903) (lf 3342703) (lf 1044942872669356080) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 783705505234534416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 9298167919530025418806) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 138004682965102) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891648401546) (lf 864774695835664408) (lf 140751985492038) (lf 918828891648401546)) (node (lf 1071961176664260750) (lf 7527136356769936703512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1843401) (lf 891797947766325260) (lf 1843401) (lf 1843401)) (node (lf 139104664576213) (lf 7305739390291907379208) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 17044108140563) (lf 810742501865848876) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968320663) (lf 918844280247222302) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 747682760361295894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3350935) (lf 8707745985290935238668) (lf 3350935) (lf 3350935))) (node (node (lf 253977) (lf 1008916280780783688) (lf 253977) (lf 253977)) (node (lf 16980091061) (lf 9297942734051098345516) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 108862053597232) (lf 6375989279) (lf 6375989279)) (node (lf 3473723) (lf 1062968269248233492) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 118758262046756) (lf 1138823)) (node (lf 417827) (lf 756688309945827344) (lf 417827) (lf 417827)) (node (lf 141300197744825) (lf 9298167914032467279916) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925351) (lf 138003206307896) (lf 1925351) (lf 1925351))) (node (node (lf 92918464454791) (lf 3441023) (lf 140753998102576) (lf 92918464454791)) (node (lf 3020251147) (lf 7896071233846752313360) (lf 3020251147) (lf 3020251147)) (node (lf 14564270217) (lf 1130481580922486792) (lf 14564270217) (lf 14564270217)) (node (lf 68726792233005) (lf 1130537662861443182) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187857) (lf 100066497314846) (lf 9076861061328427384936) (lf 1187857)) (node (lf 16308953267) (lf 123156577386526) (lf 16308953267) (lf 16308953267)) (node (lf 12544200348022960848916) (lf 747682759824424974) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 135805928259766) (lf 6051171644292049518604) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118209782145159) (lf 918829992434565166) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719513) (lf 1135030259721961502) (lf 106115288719513) (lf 106115288719513)) (node (lf 778315) (lf 140754333909014) (lf 778315) (lf 778315)) (node (lf 3277079) (lf 738668407435853838) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 1062940778772693030) (lf 2483134469)) (node (lf 99517413499013) (lf 819734300642754576) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 8265096203806836424750) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1130531062973005892) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379382255801213173892) (lf 783705504496336912) (lf 9003083065844430651448) (lf 7379382255801213173892)) (node (lf 90673421238059478307651596) (lf 92369177526296) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285601153036) (lf 1130512367248523272) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13503516619794991923246) (lf 9076428662987640897544) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 138549404860446) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 95662746484766) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 1130538755930636302) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 675616913140924428) (lf 2072701) (lf 2072701))) (node (node (lf 31337759285257) (lf 963869287243235380) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548443) (lf 864790095776448564) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 1130534359360454692) (lf 1663131) (lf 1663131)) (node (lf 3162407) (lf 1153030365788028942) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3178857) (lf 1153051258119880742) (lf 1105927)) (node (lf 96218610196615) (lf 92368641048592) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217785703672605851654) (lf 7379562420672666271798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986815079) (lf 1071965573368102982) (lf 7986815079) (lf 7986815079))) (node (node (lf 5167521805) (lf 1134996725959720976) (lf 8781695121958818873412) (lf 5167521805)) (node (lf 61026184060943) (lf 1008898685709058072) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232104501263) (lf 698140415009931276) (lf 52232104501263) (lf 52232104501263)) (node (lf 7986913395) (lf 8707601867903835865096) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108257235091) (lf 13087604814) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633258023) (lf 100060793061406) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 118757658886164) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720439936224313406) (lf 882782497342357516) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 972878684850667656) (lf 918839882200670272) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 532541) (lf 1135017068535447624) (lf 532541) (lf 532541)) (node (lf 14832804045) (lf 1062940781927301158) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 972868788909555732) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 3408249) (lf 1044943972181000240) (lf 11208351879)) (node (lf 128104447402149) (lf 6715425569931664982032) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125765) (lf 8265096213702441074752) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 1062977065811017832) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603766799) (lf 954852741401444376) (lf 9076861042636729712710) (lf 25840603766799)) (node (lf 26941189365777) (lf 8265060162915189489688) (lf 26941189365777) (lf 26941189365777)) (node (lf 123158994157712) (lf 1044920335097200652) (lf 123158994157712) (lf 123158994157712)) (node (lf 139104664330421) (lf 8707745983091911983112) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447000599) (lf 900827139401121836) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 1008916274136809502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 1130504671606538262) (lf 123709622509769) (lf 123709622509769)) (node (lf 3547567) (lf 9076689873965052117004) (lf 3547567) (lf 3547567))) (node (node (lf 2080579601) (lf 1008918477656555596) (lf 2080579601) (lf 2080579601)) (node (lf 4362592303) (lf 8264952087519248678956) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 127553751547952) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 9076861015148939018260) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 1107967979624464406) (lf 90117)) (node (lf 6510092319) (lf 123151745400899) (lf 6510092319) (lf 6510092319)) (node (lf 516151) (lf 8265006130714777223212) (lf 516151) (lf 516151)) (node (lf 17248821469) (lf 138004682096688) (lf 17248821469) (lf 17248821469))) (node (node (lf 7305658333200028598407) (lf 3219847) (lf 134154915053616) (lf 7305658333200028598407)) (node (lf 128105521160357) (lf 7896017190651223769104) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490512009) (lf 8265105225299742343240) (lf 13490512009) (lf 13490512009)) (node (lf 1621353597059760200) (lf 1130537662458789992) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 81604190059559036492267526) (lf 1008913529116033048) (lf 1071984269159415912) (lf 81604190059559036492267526)) (node (lf 1369121227842879504) (lf 9298167903037351002136) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916691) (lf 1130534357749841932) (lf 14295916691) (lf 14295916691)) (node (lf 1135041811574325428) (lf 1044953869933412360) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47832446984199) (lf 954857689941966892) (lf 47832446984199) (lf 47832446984199)) (node (lf 31339772813337) (lf 1008918473160097822) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311307448473) (lf 118757658902550) (lf 119311307448473) (lf 119311307448473)) (node (lf 3326217) (lf 1098997065730392076) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3359055) (lf 972885282657959972) (lf 1335435)) (node (lf 1351717) (lf 7379382255796850196496) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 7379517380278345973806) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925315) (lf 1071957876786708536) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432581) (lf 684626312694005776) (lf 1153029269094957112) (lf 84122371432581)) (node (lf 11745452171) (lf 7822320286348798918672) (lf 11745452171) (lf 11745452171)) (node (lf 5302214667) (lf 738675560167014408) (lf 5302214667) (lf 5302214667)) (node (lf 15906676909) (lf 1130538762775740532) (lf 15906676909) (lf 15906676909))) (node (node (lf 26939175854089) (lf 107215269134366) (lf 9076870070726705397868) (lf 26939175854089)) (node (lf 31339638579221) (lf 864785690750451742) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307530437) (lf 882790748645785614) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986913385) (lf 972855594232954892) (lf 7986913385) (lf 7986913385))) (node (node (lf 963870386017198214) (lf 963865983540813870) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 106115288604825) (lf 918828893258481708) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810635) (lf 1130504672546062372) (lf 1810635) (lf 1810635)) (node (lf 3490077) (lf 891790796242944014) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 972885282792177702) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 954842291477135376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 7822284277342989189172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1130537660042870852) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 864780748316999696) (lf 8707755023276515573828) (lf 1138699)) (node (lf 130303739076749) (lf 864774695634059288) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 1062934733338279944) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248936173) (lf 972855593964519432) (lf 17248936173) (lf 17248936173))) (node (node (lf 7748434236364146507923) (lf 95668787241006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 819754091852234782) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 738675560972320788) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088509751603462204) (lf 972867688861040652) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 101715094462601) (lf 900827140072210486) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056383) (lf 864791195288076342) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 91269867372582) (lf 8389402717) (lf 8389402717)) (node (lf 3326247) (lf 1153049057485979662) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543626759) (lf 3195245) (lf 882806686598234160) (lf 1543626759)) (node (lf 100617059360903) (lf 6641602564839673528336) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 9298023804341949300790) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 1130538759688732742) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835723) (lf 92369916723224) (lf 1153055658179723332) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 7084333434206809341976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920488879339913230) (lf 1130494775330652172) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2007157) (lf 891787497708060680) (lf 2007157) (lf 2007157))) (node (node (lf 810731505810817156) (lf 123158389915744) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957927) (lf 900825483422728222) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164759) (lf 1130533258775068692) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304157438144) (lf 1071933684510490636) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 761877) (lf 963877535526600768) (lf 761877) (lf 761877)) (node (lf 499757) (lf 1008923975550238806) (lf 499757) (lf 499757)) (node (lf 6510338127) (lf 1107976778201088038) (lf 6510338127) (lf 6510338127)) (node (lf 3359031) (lf 8707691946493453205524) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 9076689879462610255894) (lf 155659)) (node (lf 532497) (lf 1135023665269669972) (lf 532497) (lf 532497)) (node (lf 12953575607) (lf 918828887218683948) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 138005219033136) (lf 843843) (lf 843843))) (node (node (lf 40133852274697) (lf 3441021) (lf 140753058463792) (lf 40133852274697)) (node (lf 1044936279962468516) (lf 7379517363785671557136) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14564270277) (lf 1008923970718318670) (lf 14564270277) (lf 14564270277)) (node (lf 1049465172316979368) (lf 1071986464089030764) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96216999387271) (lf 13087604766) (lf 1071986468182671468) (lf 96216999387271)) (node (lf 3691421747) (lf 100066832859166) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 1130538755796418572) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 974903) (lf 8707908112678497615880) (lf 974903) (lf 974903))) (node (node (lf 84023517546408279848181766) (lf 1008913530458210348) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362543157) (lf 123151745400862) (lf 4362543157) (lf 4362543157)) (node (lf 977398781112287384) (lf 1062934734277804054) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293453) (lf 8781713105571002810380) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 1062968270321975332) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 7895891089861657165840) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 581699) (lf 7379562416274619760686) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 140749837656120) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370117) (lf 107212047630352) (lf 1153030368606601272) (lf 110511187370117)) (node (lf 26941055131685) (lf 1134986279256702992) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053954476615417994) (lf 85221278351368) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590573) (lf 5534653800828964536328) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3288473613) (lf 13086867486) (lf 9076897093423981297774) (lf 3288473613)) (node (lf 64325255864341) (lf 954857684640038942) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510599237829) (lf 118757658837006) (lf 121510599237829) (lf 121510599237829)) (node (lf 1693418338862825528) (lf 9076437672385918910476) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 13745439023113) (lf 1135014320159031342) (lf 13745439023113) (lf 13745439023113)) (node (lf 516147) (lf 819750800967778350) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 118758262923300) (lf 1827019) (lf 1827019)) (node (lf 3490079) (lf 1098956382188994574) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 1044953871946678310) (lf 10000375941)) (node (lf 30239724199943) (lf 774711504548495376) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670172896167502018) (lf 7822338320538517733428) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 140754334285892) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 900827137522073616) (lf 1044953873959944260) (lf 13624270987)) (node (lf 1062952877763674252) (lf 954846689523646488) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15906480269) (lf 1130537656016338952) (lf 15906480269) (lf 15906480269)) (node (lf 2105583) (lf 9002650693891923230728) (lf 2105583) (lf 2105583))) (node (node (lf 3556974613) (lf 107215269986368) (lf 3556974613) (lf 3556974613)) (node (lf 9002857884217955877012) (lf 954862082686615582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 85222083657748) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345000124) (lf 747674507178983436) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 119307280490633) (lf 963877534855512118) (lf 119307280490633) (lf 119307280490633)) (node (lf 1400987) (lf 1008906383364194358) (lf 1400987) (lf 1400987)) (node (lf 761941) (lf 1130511269750145062) (lf 761941) (lf 761941)) (node (lf 3359023) (lf 1153055654555844622) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764917767) (lf 3211631) (lf 1098979471933243440) (lf 4764917767)) (node (lf 6715398561535624495238) (lf 6715398548333900709904) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1646665) (lf 1008906378532208694) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 129756868862060) (lf 16040927463) (lf 16040927463))) (node (node (lf 774698310208405636) (lf 783715955561054232) (lf 1071975471858434118) (lf 774698310208405636)) (node (lf 855780147877691534) (lf 7084369463003828371480) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1843405) (lf 1130504670935449612) (lf 1843405) (lf 1843405)) (node (lf 7852564533) (lf 1098953083654111240) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087049461892) (lf 783720904101576748) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669463) (lf 963875879145439262) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 1130538756333289492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3219847) (lf 8707691942095406694412) (lf 3219847) (lf 3219847))) (node (node (lf 2080563215) (lf 1135014321366990912) (lf 2080563215) (lf 2080563215)) (node (lf 12953559213) (lf 7527055302971760164908) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 138001057775664) (lf 778327) (lf 778327)) (node (lf 3359035) (lf 972886381095862292) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 9076861016248450646038) (lf 1204357)) (node (lf 6510092305) (lf 1135030259721961539) (lf 6510092305) (lf 6510092305)) (node (lf 1581121) (lf 9298077842039919706156) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1130511270958104632) (lf 1990885) (lf 1990885))) (node (node (lf 9740205143287027277830) (lf 3359103) (lf 140753461166128) (lf 9740205143287027277830)) (node (lf 1044936279962452104) (lf 7527136352371890192400) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119310502109321) (lf 698134917183275016) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 1108015261108060268) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95667176464522) (lf 107214061027358) (lf 1108019663248212084) (lf 95667176464522)) (node (lf 12148170899) (lf 11274928158) (lf 12148170899) (lf 12148170899)) (node (lf 51132995510293) (lf 698140415144149006) (lf 51132995510293) (lf 51132995510293)) (node (lf 135805995245751) (lf 1153051256106614792) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118207768879239) (lf 900815593925050414) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974313) (lf 1135023662652096542) (lf 101717107974313) (lf 101717107974313)) (node (lf 761939) (lf 1130537656955863062) (lf 761939) (lf 761939)) (node (lf 3277077) (lf 1153055654421626892) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 1153055656032239652) (lf 2483101701)) (node (lf 99517145063557) (lf 774698303697960976) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 963865983540903982) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 118760410406980) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261177481) (lf 774698305241579536) (lf 140751985377336) (lf 110512261177481)) (node (lf 59926672416781) (lf 8265105194513416765456) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124504285601153092) (lf 882790748243132424) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449960495) (lf 972854494452875272) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731956873) (lf 123156241842206) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593337364) (lf 819750793317302302) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 1062934733740933134) (lf 134704738771093) (lf 134704738771093)) (node (lf 2072827) (lf 7305577262904345001996) (lf 2072827) (lf 2072827))) (node (node (lf 31337759301641) (lf 918833290969448500) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 963865989043896366) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1062939682415673380) (lf 2056403) (lf 2056403)) (node (lf 3260709) (lf 9002839848374808018958) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 140751985229862) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 864783497096069136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 8265096207105371308084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 1130531063107223622) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140957195) (lf 963877532305375248) (lf 1108004268743245892) (lf 1140957195)) (node (lf 26941189349415) (lf 774711505085366296) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197556295) (lf 698136016963354636) (lf 61028197556295) (lf 61028197556295)) (node (lf 2105577) (lf 972859992011096072) (lf 2105577) (lf 2105577))) (node (node (lf 5704687637) (lf 112161461657676) (lf 5704687637) (lf 5704687637)) (node (lf 65424767508519) (lf 864791188308672542) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 1130511268542185492) (lf 119311441748119) (lf 119311441748119)) (node (lf 210014640652350) (lf 8707610877302113878028) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 972861642219094152) (lf 1135007172595253302) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548349) (lf 954873083440300104) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 138003206160422) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 8707601874500905631764) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 1062957271447273520) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 7822203192758487072784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 8265042170506912530496) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 138005085618292) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891447050372) (lf 878307490654584856) (lf 8707908146763358076998) (lf 918828891447050372)) (node (lf 1071961176664227982) (lf 864774696573861912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101141137) (lf 1130512367516958732) (lf 15101141137) (lf 15101141137)) (node (lf 139104664576181) (lf 8560117987306438590472) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30238247673875) (lf 810742495423397932) (lf 30238247673875) (lf 30238247673875)) (node (lf 7010591510958326464662) (lf 109956397858846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1130494776001740822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 9076680866765797359628) (lf 3449251) (lf 3449251))) (node (node (lf 253969) (lf 112155421147203) (lf 253969) (lf 253969)) (node (lf 16980091053) (lf 7379508371979579588652) (lf 16980091053) (lf 16980091053)) (node (lf 778271) (lf 138001997414448) (lf 778271) (lf 778271)) (node (lf 3522875) (lf 1108004265522020372) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 1062939679261065252) (lf 1204359)) (node (lf 1351843) (lf 6346364587667236257808) (lf 1351843) (lf 1351843)) (node (lf 141300197728441) (lf 7527082325669036064814) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990887) (lf 1044936279022436408) (lf 1990887) (lf 1990887))) (node (node (lf 110510650499207) (lf 3473791) (lf 7305793459875714990136) (lf 110510650499207)) (node (lf 7181017131) (lf 8265006115321614434320) (lf 7181017131) (lf 7181017131)) (node (lf 15638012041) (lf 698139315229851656) (lf 15638012041) (lf 15638012041)) (node (lf 13429720636300764741676) (lf 1108016360619688046) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9346855575561) (lf 100060054863902) (lf 1153051262549065832) (lf 9346855575561)) (node (lf 16308920467) (lf 138549740404766) (lf 16308920467) (lf 16308920467)) (node (lf 12544308438262509879316) (lf 1130494775464869902) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 135805928128694) (lf 6124958620587021942796) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 819738705199775878) (lf 918829986596020270) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107875993) (lf 783720904437121068) (lf 101717107875993) (lf 101717107875993)) (node (lf 680011) (lf 747687708499165220) (lf 680011) (lf 680011)) (node (lf 3375389) (lf 747675606690611214) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 1107976775717486630) (lf 4630618117)) (node (lf 125906229502117) (lf 864770297587548176) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 8265105211006091182126) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 1062957274601717828) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454313395251101828) (lf 878297594512916496) (lf 1153052358839484472) (lf 7379454313395251101828)) (node (lf 90673421238057828838834188) (lf 774702701744472088) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939107644646129676) (lf 118757658787848) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 1152998479547695112) (lf 16040943791) (lf 16040943791))) (node (node (lf 1543675923) (lf 138546787147806) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 954858784151683102) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 140747891392526) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711436585663037532) (lf 9076473701182937939980) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 3825410057) (lf 1008905283517022260) (lf 3825410057) (lf 3825410057)) (node (lf 2056381) (lf 900818892795478068) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 1130537657895387172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211559) (lf 1044953870336065550) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 9076870032243798425638) (lf 1006706695)) (node (lf 127005338443943) (lf 963862688898400272) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 7527136373262611120182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 1130534361642156102) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217707533) (lf 1134986279256612880) (lf 1153049061109858372) (lf 42334217707533)) (node (lf 25841409253391) (lf 6420241640352802766872) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197523471) (lf 1130485979237498892) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577896691) (lf 1153011673687425032) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190661) (lf 116559508168788) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 954863182198259742) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 138003206012948) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249050849) (lf 891789696731316236) (lf 17249050849) (lf 17249050849))) (node (node (lf 972878684850651272) (lf 918841539252813888) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8389140541) (lf 1008918477992099916) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 1130533259983028262) (lf 16980353237) (lf 16980353237)) (node (lf 3391797) (lf 1062930883168043028) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 140750776483888) (lf 13355835527)) (node (lf 101716168335497) (lf 7379508356586416799760) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147973) (lf 9298113881832055013440) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 1130533264412213352) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789811215) (lf 954846689523949592) (lf 1153051260267364422) (lf 43432789811215)) (node (lf 35737416622097) (lf 963853888912998424) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728595) (lf 1130531059214909452) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980628) (lf 1153029265873731592) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 30238650327059) (lf 918828892922937388) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651826838) (lf 1135017065582231582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509721) (lf 882790749182656534) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178761) (lf 1153030365653811212) (lf 3178761) (lf 3178761))) (node (node (lf 4362330137) (lf 1008918473160097859) (lf 4362330137) (lf 4362330137)) (node (lf 4362592287) (lf 7527091331768779194412) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818524) (lf 138004279394352) (lf 193520556818524) (lf 193520556818524)) (node (lf 3440961) (lf 1153051256911921172) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 7231952421693516349462) (lf 90119)) (node (lf 204817) (lf 123158389325902) (lf 204817) (lf 204817)) (node (lf 4228243487) (lf 7527172396562072010796) (lf 4228243487) (lf 4228243487)) (node (lf 17248821465) (lf 134150821412912) (lf 17248821465) (lf 17248821465))) (node (node (lf 1122313) (lf 3375485) (lf 17181638704) (lf 1122313)) (node (lf 128104447385737) (lf 8264952072126085890064) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906183) (lf 9298167929425630068808) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257833) (lf 1108013062084804712) (lf 15638257833) (lf 15638257833))) (node (node (lf 81605370723237347941498886) (lf 1134996726496591896) (lf 1099005866923688040) (lf 81605370723237347941498886)) (node (lf 1369129474381430800) (lf 94569274638366) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16309215443) (lf 1098963530625744908) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 1062968268442927112) (lf 2023543) (lf 2023543))) (node (node (lf 84022336846697872777953286) (lf 963864889196724268) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825655861) (lf 1135019264605519902) (lf 3825655861) (lf 3825655861)) (node (lf 123709622395033) (lf 138003206029334) (lf 123709622395033) (lf 123709622395033)) (node (lf 3178765) (lf 1108004264985149452) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3408207) (lf 972886382169604132) (lf 1597579)) (node (lf 10773132750418740527108) (lf 7526956208386795044880) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140750441922744) (lf 819750794927980590) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925283) (lf 1130534360702631992) (lf 1925283) (lf 1925283))) (node (node (lf 92918464454789) (lf 878285499884830736) (lf 972886383511781432) (lf 92918464454789)) (node (lf 15772016811) (lf 7896107262643771342864) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 1130493675550572552) (lf 15772262603) (lf 15772262603)) (node (lf 16980484301) (lf 140754334679156) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473615) (lf 112155286855710) (lf 9076897092324469669996) (lf 3288473615)) (node (lf 29140480991253) (lf 900814488306286622) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771155) (lf 1130511268139532302) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986913337) (lf 8559928838321111941132) (lf 7986913337) (lf 7986913337))) (node (node (lf 963870385950048390) (lf 1008901984982138926) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 864792845495992488) (lf 94569274916908) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056413) (lf 882795697320525860) (lf 2056413) (lf 2056413)) (node (lf 3522845) (lf 118756785651726) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 1153029267886997542) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 963849490866094096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 8265006135112823734324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 1107993270875504708) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 864770297789153296) (lf 8781541999571487998020) (lf 1006739467)) (node (lf 846771849111306380) (lf 900803493189894168) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832738501) (lf 1130533257969762312) (lf 14832738501) (lf 14832738501)) (node (lf 1958125) (lf 8559928836122088685576) (lf 1958125) (lf 1958125))) (node (node (lf 1220629) (lf 107214062026798) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 864790088797028382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 1130493676355878932) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141304224719085) (lf 8707601870102859120652) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119307280507017) (lf 100066497511478) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466539) (lf 900819992307105846) (lf 1466539) (lf 1466539)) (node (lf 794717) (lf 137999849750566) (lf 794717) (lf 794717)) (node (lf 3375405) (lf 9076861011850404134926) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617368583) (lf 3244397) (lf 118759604289584) (lf 2617368583)) (node (lf 127005875364007) (lf 7084324422609508073488) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 7896107283534492270646) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 140754334302278) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743109) (lf 107213659242520) (lf 1153056757691367492) (lf 95117487743109)) (node (lf 91277957943850287122169870) (lf 783709903281045528) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101173961) (lf 85221546786828) (lf 15101173961) (lf 15101173961)) (node (lf 7852679221) (lf 118756382998536) (lf 7852679221) (lf 7852679221))) (node (node (lf 954846693886673028) (lf 138549740724348) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091751) (lf 918839882200645662) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 1071941933398343700) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162371) (lf 1098955282677366796) (lf 3162371) (lf 3162371))) (node (node (lf 499725) (lf 1008911880586788928) (lf 499725) (lf 499725)) (node (lf 8389107757) (lf 1135030262674980960) (lf 8389107757) (lf 8389107757)) (node (lf 794719) (lf 1130538757541249062) (lf 794719) (lf 794719)) (node (lf 3408183) (lf 9002839851673342902292) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 1044953870872936470) (lf 77978150488493595035746308)) (node (lf 794641) (lf 1008923970718318659) (lf 794641) (lf 794641)) (node (lf 12953575599) (lf 7822338316140471222316) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 17181138992) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9739988966106397196292) (lf 3473789) (lf 1099008059235991600) (lf 9739988966106397196292)) (node (lf 1044928033423917192) (lf 7896026197850478526480) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15638012101) (lf 1135030259721961550) (lf 15638012101) (lf 15638012101)) (node (lf 7449976939) (lf 1130534364192292972) (lf 7449976939) (lf 7449976939))) (node (node (lf 783705509597364358) (lf 94568939094046) (lf 1108015265201700972) (lf 783705509597364358)) (node (lf 7717953587) (lf 105564391079966) (lf 7717953587) (lf 7717953587)) (node (lf 1744981) (lf 140747891376140) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 1153049057083326472) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615582834835) (lf 1135001675037114412) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825639449) (lf 138546787237918) (lf 3825639449) (lf 3825639449)) (node (lf 1008925627905540248) (lf 1130533258909286422) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162383) (lf 9076861010750892507148) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3391829) (lf 140751985213476) (lf 1089541)) (node (lf 99517413531813) (lf 8264825971336519286800) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 8265006131814288850990) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 140754334187576) (lf 1876069) (lf 1876069))) (node (node (lf 110512261111941) (lf 92369916657680) (lf 1044953873154637880) (lf 110512261111941)) (node (lf 59926672416811) (lf 7896161305839299887120) (lf 59926672416811) (lf 59926672416811)) (node (lf 1679437) (lf 137997836484616) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 630578717843881992) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3288473609) (lf 116553870237726) (lf 1153055660998295662) (lf 3288473609)) (node (lf 64324987297813) (lf 1008900880973791262) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007239381) (lf 138003205963790) (lf 134705007239381) (lf 134705007239381)) (node (lf 206716105818168) (lf 1152999579327774732) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 31337759301653) (lf 819754099167117364) (lf 31337759301653) (lf 31337759301653)) (node (lf 516139) (lf 864786797241565230) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 138003206144036) (lf 2056415) (lf 2056415)) (node (lf 3178789) (lf 1107963581577953294) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 1062968270456193062) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 783718703803252752) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7822338331541218279556) (lf 7896125296833490157620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 118760544624710) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624500363) (lf 918813493921603600) (lf 1062968272469459012) (lf 13624500363)) (node (lf 8707709974640019669132) (lf 963853888912605208) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 1130538755527983112) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248919785) (lf 1152999579059339272) (lf 17248919785) (lf 17248919785))) (node (node (lf 5704458261) (lf 109962437656611) (lf 5704458261) (lf 5704458261)) (node (lf 9002857885867424645268) (lf 963869282075574302) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248672326) (lf 137998641790996) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445872513899808129212) (lf 7231871351402665394188) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119309428007061) (lf 1008906383028650038) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056363) (lf 105564391194688) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 891803996086911014) (lf 8389369933) (lf 8389369933)) (node (lf 3457327) (lf 1153056754067488782) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3244399) (lf 891820483057057840) (lf 4765048839)) (node (lf 8486322024707362447522) (lf 7084333429808762830864) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259987013) (lf 1135007169977630774) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 138004548747372) (lf 16577798375) (lf 16577798375))) (node (node (lf 918813498284261508) (lf 810737553325326360) (lf 1098997069622706246) (lf 918813498284261508)) (node (lf 1071961176664260774) (lf 8264961083723387158552) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101173905) (lf 882790748511567884) (lf 15101173905) (lf 15101173905)) (node (lf 7852433461) (lf 140746615554056) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087250813060) (lf 783720897659125804) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135801968418983) (lf 1008911876090232862) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 140754333892628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293443) (lf 9076626823570268815372) (lf 3293443) (lf 3293443))) (node (node (lf 4228112399) (lf 918844288233209928) (lf 4228112399) (lf 4228112399)) (node (lf 16980123837) (lf 783720898397323308) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 107762541953072) (lf 6376054815) (lf 6376054815)) (node (lf 3391803) (lf 8707754996888236507156) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 1153056754604359702) (lf 1335429)) (node (lf 303139) (lf 1135030264486920288) (lf 303139) (lf 303139)) (node (lf 4362543153) (lf 1008900880974069804) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 891813891691561016) (lf 1876163) (lf 1876163))) (node (node (lf 9740205143287027277828) (lf 3383707) (lf 1108019656671526960) (lf 9740205143287027277828)) (node (lf 1400875) (lf 864770298527350800) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 1130480481410842632) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1130538762238869612) (lf 1941613) (lf 1941613))) (node (node (lf 95667176464518) (lf 98966985670686) (lf 140753864687732) (lf 95667176464518)) (node (lf 16308936883) (lf 116559507521566) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 1130485979371716622) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805189939383) (lf 1153052355618258952) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782161559) (lf 900827139535339566) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974297) (lf 1008923970718318622) (lf 101717107974297) (lf 101717107974297)) (node (lf 761931) (lf 1107970730551590934) (lf 761931) (lf 761931)) (node (lf 3162391) (lf 1153056753933271052) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 1153056755543883812) (lf 4630585349)) (node (lf 125906229469349) (lf 783705503086919696) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 1008901980485697582) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 138003206406212) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261243017) (lf 878296495001272336) (lf 9003074058645175894072) (lf 110512261243017)) (node (lf 59926403915789) (lf 9298122862643030704144) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249052438445024641036) (lf 1130511267736879112) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449927727) (lf 8559919828922833928200) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940489) (lf 123151745310750) (lf 9731940489) (lf 9731940489)) (node (lf 93091568025198314593222676) (lf 864786790262095902) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007206597) (lf 1071941932995690510) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056435) (lf 8707529812508821061644) (lf 2056435) (lf 2056435))) (node (node (lf 1677893641) (lf 98966985883700) (lf 1677893641) (lf 1677893641)) (node (lf 1548467) (lf 1008901985317683246) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 1130533259848810532) (lf 1728667) (lf 1728667)) (node (lf 3309861) (lf 972885281181564942) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3195235) (lf 1153049059096592422) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 900812294115098640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 8265105214304626065460) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1062958374113345606) (lf 1892455) (lf 1892455))) (node (node (lf 5167489035) (lf 1008895936393117712) (lf 140751985475652) (lf 5167489035)) (node (lf 26941189316623) (lf 783718704340123672) (lf 26941189316623) (lf 26941189316623)) (node (lf 43435743043599) (lf 698139315498287116) (lf 43435743043599) (lf 43435743043599)) (node (lf 140753462198504) (lf 8707538817509052563464) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 83418980840614172431630340) (lf 112163273637964) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508503) (lf 900819985864507422) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881991) (lf 891797948303196180) (lf 122610110881991) (lf 122610110881991)) (node (lf 210014640521278) (lf 1153012773467504652) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 972878684850667668) (lf 1135014320695902262) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575925) (lf 963880282695057480) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 1044926383417786406) (lf 15101305037) (lf 15101305037)) (node (lf 3244337) (lf 9002749779680795328532) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 140750642249776) (lf 13355786375)) (node (lf 101716168335525) (lf 7895990169053459496976) (lf 101716168335525) (lf 101716168335525)) (node (lf 1477220814650114056) (lf 8265060184905422045248) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040911047) (lf 138005219836022) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401540) (lf 900803493190197272) (lf 8781695123058330501190) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 8265006119719660945432) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1646737) (lf 118757658820620) (lf 1646737) (lf 1646737)) (node (lf 139104664461525) (lf 1153022668803866632) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 30238650343447) (lf 819749701120606252) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 954873077803057182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 85222217875478) (lf 123709622509781) (lf 123709622509781)) (node (lf 3482023) (lf 1153029266142167052) (lf 3482023) (lf 3482023))) (node (node (lf 532511) (lf 954875276826345539) (lf 532511) (lf 532511)) (node (lf 1564735) (lf 7527082324569524437036) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 14496784432) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 8707908119275567382548) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1098968476816900132) (lf 1335431)) (node (lf 1368227) (lf 6420151563962208682000) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 810743595673223214) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 1130531062167699512) (lf 1892547) (lf 1892547))) (node (node (lf 92919001325703) (lf 3506559) (lf 972885284000137272) (lf 92919001325703)) (node (lf 11745468587) (lf 9298023783451228373008) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906121) (lf 1130484879457419272) (lf 128107668906121) (lf 128107668906121)) (node (lf 16980484331) (lf 1130538762373087342) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140973581) (lf 107214597963806) (lf 1153052362060709992) (lf 1140973581)) (node (lf 8929043885775664726162) (lf 783720896249823262) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308434414017740820) (lf 85221681004558) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1112522164304265398) (lf 639588116121894924) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963853893275631750) (lf 918841538044854318) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106115288703145) (lf 810742502201393196) (lf 106115288703145) (lf 106115288703145)) (node (lf 1558297154291384394) (lf 90170355744804) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3391773) (lf 972868788506902542) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 140748628820006) (lf 2483200005)) (node (lf 125905692565637) (lf 900799095143383056) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336097181701) (lf 9298167915131978907694) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852564517) (lf 1130533261996294212) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454317793297612932) (lf 810737552788455440) (lf 9076897063737167347768) (lf 7379454317793297612932)) (node (lf 130303739125925) (lf 783709901133430808) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285601103884) (lf 138003205914632) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040911023) (lf 639585917098639368) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422740499) (lf 138551552344094) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025301) (lf 963865983540641822) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 140754333843470) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1711436585663037500) (lf 738667307924226060) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 84122774184073) (lf 1008905279020490804) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 954862088324022324) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 1130538757407031332) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 1062968268845580302) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543577607) (lf 3228009) (lf 1153052357631524902) (lf 1543577607)) (node (lf 100616656707719) (lf 1008898685172187152) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217821735768159698950) (lf 7822284278442500816950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 1098987171132375110) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167751181) (lf 89620398456856) (lf 9076861041537218084932) (lf 5167751181)) (node (lf 61026049810471) (lf 6641602569237720039448) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920488879339946054) (lf 738675560435449868) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880275) (lf 8707610875103090622472) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108257235077) (lf 117659019796566) (lf 117108257235077) (lf 117108257235077)) (node (lf 93694038668630720082395158) (lf 963870381587218462) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415255) (lf 1044920335634071572) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249050817) (lf 118756651433996) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269907) (lf 107215269249088) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 123156577386574) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 1071947981182058534) (lf 16980353229) (lf 16980353229)) (node (lf 3424565) (lf 1098959680723877908) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 127557845188656) (lf 11208417415)) (node (lf 128105521160359) (lf 7527082309176361648144) (lf 128105521160359) (lf 128105521160359)) (node (lf 110514274869385) (lf 8265105220901695832128) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 1071984265065775208) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863553039) (lf 963859940656201752) (lf 1153052359779008582) (lf 43433863553039)) (node (lf 35737416605713) (lf 1008889885857792024) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 1062934733606715404) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513980596) (lf 972886380290555912) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47832446984211) (lf 918841537910636588) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653868811560468630) (lf 112155421147166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441666201) (lf 1130511268676403222) (lf 119311441666201) (lf 119311441666201)) (node (lf 3211529) (lf 1044953870201847820) (lf 3211529) (lf 3211529))) (node (node (lf 6509813785) (lf 1135019264605519939) (lf 6509813785) (lf 6509813785)) (node (lf 532543) (lf 7896026213243641315372) (lf 532543) (lf 532543)) (node (lf 15101321433) (lf 129752774836272) (lf 15101321433) (lf 15101321433)) (node (lf 3522881) (lf 1153055654958497812) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 972885281718435862) (lf 155655)) (node (lf 532505) (lf 1008922871206674499) (lf 532505) (lf 532505)) (node (lf 516143) (lf 900814488709169196) (lf 516143) (lf 516143)) (node (lf 1153045214564942040) (lf 138005084799024) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 40133852209159) (lf 3391869) (lf 1062977062656868400) (lf 40133852209159)) (node (lf 128105521160329) (lf 9297969740255699828752) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125705) (lf 1008918473160114252) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241449) (lf 1130538761970434152) (lf 15638241449) (lf 15638241449))) (node (node (lf 81605370723245044590043142) (lf 1134990677303123992) (lf 1108013066178445416) (lf 81605370723245044590043142)) (node (lf 1369129474381414416) (lf 95668786282526) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14430134419) (lf 1130537656284774412) (lf 14430134419) (lf 14430134419)) (node (lf 974963) (lf 1108004264716713992) (lf 974963) (lf 974963))) (node (node (lf 84023517546408279848181778) (lf 963864884029186092) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 4362543159) (lf 116553870327838) (lf 4362543159) (lf 4362543159)) (node (lf 1008925627905638600) (lf 1044920335768289302) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3195149) (lf 140751985016844) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3457359) (lf 1153030367264423972) (lf 1335443)) (node (lf 10773348927599370608674) (lf 684626313432203280) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 140750441906360) (lf 7896026214343152943150) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990851) (lf 1130537659237564472) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499205) (lf 89619861585936) (lf 8560181064089500958776) (lf 110510650499205)) (node (lf 15771984011) (lf 9298059812248247402512) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 747682759421771784) (lf 13758980235) (lf 13758980235)) (node (lf 16980484269) (lf 140754334695542) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140957193) (lf 112163272884254) (lf 1153055660864077932) (lf 1140957193)) (node (lf 31339638464533) (lf 918828887084204062) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 891797947900542990) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986815033) (lf 8707502790911056789516) (lf 7986815033) (lf 7986815033))) (node (node (lf 1253401) (lf 1008913530592428078) (lf 1253401) (lf 1253401)) (node (lf 864792845495992472) (lf 963864889532268588) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810587) (lf 891802896575283236) (lf 1810587) (lf 1810587)) (node (lf 3359007) (lf 1044913185855242254) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 972886382303821862) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 1008885487810887696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 9298023803242437673012) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 1130538759554515012) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 878307490117713936) (lf 9076689904751377694788) (lf 9597722763)) (node (lf 1062952877763674276) (lf 918817891967811608) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906480325) (lf 1071941932593037320) (lf 15906480325) (lf 15906480325)) (node (lf 17248936169) (lf 8707502788712033533960) (lf 17248936169) (lf 17248936169))) (node (node (lf 1677893651) (lf 98967322124340) (lf 1677893651) (lf 1677893651)) (node (lf 9002857885867424759956) (lf 900818886352863262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 747682760227078164) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131228) (lf 9002749775282748817420) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 119309428007063) (lf 954863187500105782) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466523) (lf 100066833055798) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 1130504672680280102) (lf 6241820749) (lf 6241820749)) (node (lf 3391789) (lf 9076870019049658892302) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764852231) (lf 3309933) (lf 1062950674377408560) (lf 4764852231)) (node (lf 127005338427527) (lf 7379472327789397770256) (lf 127005338427527) (lf 127005338427527)) (node (lf 8486466154191170060422) (lf 8265042165009354391606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 127557845606504) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787525) (lf 774708756306296856) (lf 1044953874094161990) (lf 112709673787525)) (node (lf 91277957943849737030778894) (lf 8264925054926368129048) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679561) (lf 137998104920076) (lf 1679561) (lf 1679561)) (node (lf 8389566549) (lf 1044909887320358920) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087250813074) (lf 138551552704636) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717107859607) (lf 105558351282206) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1130534358286712852) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 140746883989516) (lf 3187075) (lf 3187075))) (node (node (lf 761869) (lf 1008911876090257472) (lf 761869) (lf 761869)) (node (lf 1024061) (lf 6641611587432091074604) (lf 1024061) (lf 1024061)) (node (lf 6510338079) (lf 140754334040102) (lf 6510338079) (lf 6510338079)) (node (lf 3424567) (lf 9076626827968315326484) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1062968269382451222) (lf 1106053)) (node (lf 794689) (lf 1008923977362178134) (lf 794689) (lf 794689)) (node (lf 12819292335) (lf 7896125292435443646508) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 17181925424) (lf 1892581) (lf 1892581))) (node (node (lf 9740205138888510980100) (lf 3506557) (lf 1108015258624950320) (lf 9740205138888510980100)) (node (lf 8560118005452542083208) (lf 8264961079325340647440) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13490495625) (lf 9298167936022699835476) (lf 13490495625) (lf 13490495625)) (node (lf 16040960235) (lf 1099008061853302892) (lf 16040960235) (lf 16040960235))) (node (node (lf 79174434898054) (lf 107213926793246) (lf 140753327816812) (lf 79174434898054)) (node (lf 7717969971) (lf 109962437656606) (lf 7717969971) (lf 7717969971)) (node (lf 46734814781461) (lf 140754333827084) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896983) (lf 9003074032256896827400) (lf 7986896983) (lf 7986896983))) (node (node (lf 118207768879251) (lf 810743601377476654) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511056563710617616408) (lf 963886874261880862) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1008925627771322520) (lf 1071941933532561430) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3211535) (lf 1153051256375050252) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3424597) (lf 9003074047650059616292) (lf 872488965)) (node (lf 95119098552453) (lf 9297843639466133225488) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 8265042160611307880494) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 891820488761327684) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001391241) (lf 107213659176976) (lf 1098997068683182136) (lf 92919001391241)) (node (lf 26941055082509) (lf 8265096187314162008080) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 828747552714588168) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 7231754255613330292744) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 117653516083230) (lf 1153056760509939822) (lf 79724190736521)) (node (lf 93089501971846011145191444) (lf 1135001672419213342) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771141) (lf 1044920335231418382) (lf 134704738771141) (lf 134704738771141)) (node (lf 206716105719864) (lf 6051198665889813790732) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1677910025) (lf 878301994975412276) (lf 1677910025) (lf 1677910025)) (node (lf 417835) (lf 900815594260594734) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 1044925283906158628) (lf 1826971) (lf 1826971)) (node (lf 3195173) (lf 140747018207246) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 1071975469710950438) (lf 13221601413)) (node (lf 10847144912193109418018) (lf 810740301567524880) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412634141899923931268) (lf 8265060178308352278580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 138003206422598) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 918841536031588368) (lf 1071975471724216388) (lf 7453250302387237781643)) (node (lf 1062952877763625100) (lf 1008889885857398808) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 140747891343368) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941737) (lf 972858892499451912) (lf 1941737) (lf 1941737))) (node (node (lf 46732801155093) (lf 109962438402120) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 1008905279020367902) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 1130504671472320532) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9335178535360133824700) (lf 7305658327697637818380) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 119309428007049) (lf 1008906378532118582) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056347) (lf 1008911880922333248) (lf 2056347) (lf 2056347)) (node (lf 761933) (lf 1130512369261789222) (lf 761933) (lf 761933)) (node (lf 3522863) (lf 972859992816402452) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 118760409694256) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 7379481334988652527632) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 8265105215404137693238) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 130856380489838) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046280383705464964) (lf 819744752580083736) (lf 1108004268877463622) (lf 7527046280383705464964)) (node (lf 1071952929991475342) (lf 7379562404179991855128) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1679505) (lf 1130511268005314572) (lf 1679505) (lf 1679505)) (node (lf 68727329169461) (lf 7231952413996934955016) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 878297596391964716) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 1135012667535654942) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 738675561106538518) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326211) (lf 972885281047347212) (lf 3326211) (lf 3326211))) (node (node (lf 10551960982613777367054) (lf 963880284506996808) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12685058221) (lf 8264925065921484406828) (lf 12685058221) (lf 12685058221)) (node (lf 778319) (lf 138001863180336) (lf 778319) (lf 778319)) (node (lf 3440955) (lf 1044953870738718740) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 828752495148138532) (lf 1597573)) (node (lf 319523) (lf 684626310210977808) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 9298113870836938735660) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876131) (lf 1130512370469748792) (lf 1876131) (lf 1876131))) (node (node (lf 84122371432583) (lf 3408255) (lf 140753863868464) (lf 84122371432583)) (node (lf 3154485291) (lf 7822284257551779889168) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 698136016694919176) (lf 15638143177) (lf 15638143177)) (node (lf 59930162339885) (lf 140754334613612) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 95667109314694) (lf 98960543219742) (lf 140753998905462) (lf 95667109314694)) (node (lf 12282388627) (lf 117659019165726) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879364) (lf 738675560569667598) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 135805928259798) (lf 1153055654153191432) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118209782145171) (lf 918829986595848227) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719529) (lf 1135024762163740702) (lf 106115288719529) (lf 106115288719529)) (node (lf 778323) (lf 1130538756467507222) (lf 778323) (lf 778323)) (node (lf 3211543) (lf 675618012652552206) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 118758396264486) (lf 1409392645)) (node (lf 125905424130181) (lf 810727101253795856) (lf 125905424130181) (lf 125905424130181)) (node (lf 1728707) (lf 1135002771931119662) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 1044942876092203076) (lf 7315693637) (lf 7315693637))) (node (node (lf 6198790635083801870468) (lf 783715955024183312) (lf 9076861034940148318264) (lf 6198790635083801870468)) (node (lf 90671650296583557193433100) (lf 9298167898639304491024) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124496039062568972) (lf 891797947497889800) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449731119) (lf 8707493781512778776584) (lf 7449731119) (lf 7449731119))) (node (node (lf 79724123619464) (lf 123158389325854) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973740197) (lf 900815587817930782) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 1130534357884059662) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056427) (lf 9002677717688710758412) (lf 2056427) (lf 2056427))) (node (node (lf 3825410069) (lf 954862087988478004) (lf 3825410069) (lf 3825410069)) (node (lf 1548459) (lf 819754099502661684) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1071946881670430756) (lf 2056395) (lf 2056395)) (node (lf 3326245) (lf 972886380693209102) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 9076861025044543668262) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 918826692624613392) (lf 100617059377319) (lf 100617059377319)) (node (lf 47834058006599) (lf 9298167918430513791028) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944167) (lf 1130533262130511942) (lf 7449944167) (lf 7449944167))) (node (node (lf 3020038157) (lf 1008913528579162128) (lf 8707908145663846449220) (lf 3020038157)) (node (lf 61026184060967) (lf 900812294651969560) (lf 61026184060967) (lf 61026184060967)) (node (lf 61029271330887) (lf 1130484879725854732) (lf 61029271330887) (lf 61029271330887)) (node (lf 1990771) (lf 1153003977105915912) (lf 1990771) (lf 1990771))) (node (node (lf 99516071190675) (lf 11275624526) (lf 99516071190675) (lf 99516071190675)) (node (lf 30239992635415) (lf 918834384642424862) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881943) (lf 1130512368053829652) (lf 122610110881943) (lf 122610110881943)) (node (lf 210014103650366) (lf 828739301008605196) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 7969822186296669536392) (lf 900827140743299136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575917) (lf 1008916278968844360) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 1130531060959739942) (lf 16980386013) (lf 16980386013)) (node (lf 3309873) (lf 1153011674492731412) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10134610055) (lf 3375481) (lf 118760543928368) (lf 10134610055)) (node (lf 92919941079177) (lf 9297942718657935556624) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512069) (lf 1008911876090347584) (lf 13490512069) (lf 13490512069)) (node (lf 16040911015) (lf 17181925592) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 918817891968114712) (lf 1153049061244076102) (lf 1171471)) (node (lf 35737416622125) (lf 8265042148516679974936) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843345) (lf 138003205947404) (lf 1843345) (lf 1843345)) (node (lf 139104664461493) (lf 972885280778911752) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47830836387863) (lf 878307491996762156) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 963880277192015902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441764505) (lf 137998776008726) (lf 119311441764505) (lf 119311441764505)) (node (lf 3514795) (lf 972886380558991372) (lf 3514795) (lf 3514795))) (node (node (lf 794655) (lf 963882476215304259) (lf 794655) (lf 794655)) (node (lf 4362592311) (lf 7822230229749414133804) (lf 4362592311) (lf 4362592311)) (node (lf 15034212566) (lf 16846094384) (lf 15034212566) (lf 15034212566)) (node (lf 3375425) (lf 9003074038853966594068) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 8707691955289546227748) (lf 1597575)) (node (lf 1400995) (lf 6715299469142098378768) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 8264952088618760306734) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 1062950677531951160) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370119) (lf 3539327) (lf 8560172056890246201400) (lf 110511187370119)) (node (lf 11611234443) (lf 7527172381168909221904) (lf 11611234443) (lf 11611234443)) (node (lf 8560262138234951729288) (lf 698140414741495816) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726061) (lf 140754334629998) (lf 15906726061) (lf 15906726061))) (node (node (lf 26939175854093) (lf 105564055535646) (lf 1153055660595642472) (lf 26939175854093)) (node (lf 1482805) (lf 810742494416699422) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 137998239137806) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135805122822326) (lf 7231763265011608305676) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 963870386017198226) (lf 107214061289518) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 106115288703129) (lf 864785697729937452) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827037) (lf 137999715532836) (lf 1827037) (lf 1827037)) (node (lf 3440925) (lf 1153012773601722382) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 972878685722312742) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 918813493921300496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943860034904130) (lf 7527091336166825705524) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 1071964473856475204) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793767399558) (lf 819744752043212816) (lf 1153056756886061112) (lf 7379454317793767399558)) (node (lf 103915460010125) (lf 810731499300306968) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980293) (lf 1044920334828765192) (lf 13758980293) (lf 13758980293)) (node (lf 131407344877742) (lf 7231763262812585050120) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659219) (lf 94569275613228) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 1008901980485435422) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406036) (lf 698140415546802196) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436585662906428) (lf 6789140486433576091660) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 101715094462613) (lf 1008913530995081268) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564843) (lf 1008905283852566580) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 140748495478820) (lf 6510321749) (lf 6510321749)) (node (lf 3260711) (lf 1071975468100337678) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 9076897053841562697766) (lf 2617319431)) (node (lf 127005875314855) (lf 1134999474738790416) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023044231) (lf 7896071254737473241142) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986864231) (lf 1130537660177088582) (lf 7986864231) (lf 7986864231))) (node (node (lf 81000834017446539126980612) (lf 83567380250648) (lf 1153051260133146692) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 7527046284777389129752) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322848423038629232654) (lf 1130493675819008012) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577880243) (lf 1153012773199069192) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136316053) (lf 123156577386531) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855654) (lf 1008906378532012062) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164807) (lf 1130531059751780372) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224555201) (lf 1044912086343614476) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1269899) (lf 954870336271843392) (lf 1269899) (lf 1269899)) (node (lf 499765) (lf 1008922876038611028) (lf 499765) (lf 499765)) (node (lf 1135030266232471756) (lf 1130534359494672422) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3506485) (lf 140747420860436) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355901063) (lf 3539321) (lf 129756868476976) (lf 13355901063)) (node (lf 128104447402121) (lf 810727102998806544) (lf 128104447402121) (lf 128104447402121)) (node (lf 14564270279) (lf 9298167925027583557696) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266164902) (lf 1130534363923857512) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 25840603750411) (lf 1008895936929988632) (lf 1153055658313941062) (lf 25840603750411)) (node (lf 11215908654132681342992) (lf 8265096191712208519192) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430150867) (lf 1130533258238197772) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513849524) (lf 8707754990291166740488) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 30238650327047) (lf 94568939372588) (lf 30238650327047) (lf 30238650327047)) (node (lf 1515577) (lf 954875276826345502) (lf 1515577) (lf 1515577)) (node (lf 123709622493385) (lf 891797948437413910) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227913) (lf 1062968268711362572) (lf 3227913) (lf 3227913))) (node (node (lf 4362330129) (lf 1135019269370642508) (lf 4362330129) (lf 4362330129)) (node (lf 4228309039) (lf 8264961094718503436332) (lf 4228309039) (lf 4228309039)) (node (lf 17248821471) (lf 138004547862576) (lf 17248821471) (lf 17248821471)) (node (lf 3547567) (lf 1153056754470141972) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p35532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a8e10b866706b6094a950c6db0e2d4a7e20a838ea537014c94d529d842e19a412951d58ce2475294dc49108a1484610b81b306a24844049529985aa094294bc2d1022d4a56408928d04a1477602591dca527003c00f864f0a5e1142948c80b036622043bd8090a51f14c40b2528d90921f02945c6730e424a2631086be8aaf155c2a985ba8ae30b5c128456f8ade16a42b85287810246ca942c4ff0ad94a0e36d864f0c5547e6327852f23f145162189144a5030d6c934527f8cca152c22d527d90be02443c0c8490f0149ee0e2807101790dee33c807508cd0de61bc83bd06f549e6021812f249d49de321868aa3c308548f05269842e49a293ac21705aa0944939c10324e31ef43c8c8750f2149be2ad8466a4db004c007819aa4d7085c128920f012149a632e806904a511862198460835b085c09d81ad06a2094c437c1890f7e1e664378798a4cf0a1c24e80be869b01ec2324349869a0ed41a4519d810246720d1c55908c1067e0d1801b033d1c0e10d804d047d1bfe38186130dfd49962e680db097a1a6415c9263911a1f2643987c898f71ba43768c7aa4c3194c12345298a5216ea92fc0c701d5497636d86fca4b71b6c92cc64f0df9495e2078372a4ab18a40154fb19f823ec2929c13f03393f067dd87291f8121863fa88608453085401c82b504514946063810ca49f031c077524d827e031c015524b8e661d8a38fc6db0e011c6e38d861b0e3d492610e82738cf609ca923c40d235549161df82c6a47b083491e5243876e0efc211489f913e1fce1d887ff0fe549061b0923f91321f9e43e87e6a47b08140f98acea4771c6438b83710ad548e61b5856a8bbb08342ee5237841608140f98ac2a46b031c076523383be03b2918c5010dc148be063810ea45b087c14f802aa40f0184903522ba26e0e8c0b1522986a6094a913c40d0839489600e862aa44719a4910c42b08b1444e218844f002212aa858d1130e5242c290fc42b00da116a90ec31107a1486e39290aca43307340b2521787720f2c1625215843a19dc3155213842e06bc1ad808d2423094c907c1150ef52ac65588a870dce2a02558c6e90dda2ac2906c08f0f5f1ebc441877c8fab21d43ea520b8d060944904c11510b11f4644087d0a40f10ac22c808f101622043bd489391262254415520583ee28c2901c7231c15480671383271ad147fe3738bbca3fb145c8fdc88b105f21f441751f98862124c0248450a3ef18ac39a86dd0b7547d60fa8a30a3e70fe420b487b91161cb43b9c77310f547c62148442a3df220440551ed86a62f128f5c215045147a603880b8a3cf285c0fa8a20a3cb07ac51851e3a3c6327c0d48c9aa3c706d40d78d3ea3c30c9c31a803d0455477e37c874aa3bb04fc0b240f58942170425a40f181e2004407a474d8dea1bc431545958e121d4225ec3e50d321d0225bc4b70b2a12f22eec20504162bd2213c5dd0e9905b6399874b0e9a1b6c324862a82cf059c009816c884b086c023865106760a0412240c1884e0ecc21240bf8182003c05f476b80a611323b4c00d0ed61da28edc691095511a603f8468a3b344e442544698866159c33c8468a3af191422551d5843a0d9c13e8270a3a718d411451bb886646ea29ac55908cd149e29385350b751c761b8871ca3a30c641e850518e4e41428e7c31106e9473609f81a08fd321bc3f444638866118a8e5c4310436015401551c9853a0b12434c88110d1471e69b8d350b7547168e0885aa387194c02a844e900f212440351c191061eba38ec6db0e39118e2ad847f08c546fe24091bd8cde46da8ddc55b08fe119a3dbc13f00a20d040b447718ee21eda067c1df019d46e62198462a36f10cc23251b58cfa0bb28d9c4332365450e01081a4904f450c41351b38cfa11928d8c67b04e146be10e8272a35b04fc0cd415d82b2057401551ab853a0bc28d4c43308d1469e10e867d04e54696402878990ea1e228d1c3ed0845208e44a88228f2721bc3c9486590ea21923f0c6db0df51de63bc87e0a3431ccc3a6519f9106200a8cec67d04e1002600480010c6e1a6c221886510ea201241bc895106d466e3ce884c8eeb1dd441347c791121f1a8ccc887109920f6428883ca32f1dcc41d5195900e21243da519387d645b28c8c7dd10fa1e7a8c7c8031106216a8c6c1df021d462e37483e10e7d46263ee887d1115461e44988950fb1461614e82eca307183c38c51818eee223a8bfc6730e3145f63aa917ba27222128bcc897110e458a8bbc3eb0839458e1ef9162a2eb0fac8b9c3a3083945c61cf9134a2df087c11083d0a2db0a74165516b832a074a8b4c3b705d9459e03780bb0022043a8b2c077021d458e2e886e90e7d45861fb914c8f3b22243ce515f845a0fbc16247db91121f6a8aec435086e16ea8adc4fd0a35456627e854ea2af0cdc8a951558622454e14e83ef07a1454610581f51479453e103820b144545361858360a2970e6c0ec51498ba21cfa8a3c15f03b54516327845090a71eb408ac8810f71044e089801902291ff644f84170ef21ff23e7c7790f9d1d9e3b388530c19450e439889aa2831d5c172889b0f9b21cc3e6513f8be61d5a3e5c8950f9544f627f853e910f222444347a7912a1e9a89dc89d0f5721443d55139912a224a89bc39d226b0fa420e47a387de0b1a3bbc7770f4544ce34983cb0b75) (ReplayFast.packedGroup 6 0x19c4323934584e209bc122915504854d0e3298244954b2a94511817714794d0650e8a2105ee286a99fc3eb083a4cf61df82caa677012424780baa673194c121533780e2070c05b5335a38208aa244c07509111ece2a381ad20251e4e3c987b2a6670dfc1bc835117914cc63029128818719a40368217085604548f7932f253a116c061817d00194cbe334806d256b045495a82508e3b19ec38e532d87321072995c40b083d1fb63e487ec901f019c96682d9101d0a96152862aa653050c015532783d6152c5c4410780c6041a992c50d0b11469631b80c500760acc06f91a523e14c8e29d8168820f07ac08352bb80d24aea990c40d08414c7e2e9853c887f12b421f531d8d1e215a98dc63b25ed4c66298845095af2b5c5ea8177161d4c5e319850ea62b0ecc1be531380924c46322844ea4e30b54938530f8cda1a2a986c1f718912f5e0fb8bd6a61730cc0c08c24a61319b495053078c1247c229cc53922894c1603a91b8894f129c06752fd9b4e36a42dd52f38eda1f02965d28d0c6600fc42d919f25ed4ace03292f2a52b1974128528d8c661a0a941d28d253949fe325844ea4eb1d840605271820a49c4128526b8ba6150a932caf503ea2b3a91dc67d08cd486e3378466a42719ec91d51df80ba484a8e9c06f236d45860329274a267017c935450f8cba143a828c62f0d0540fe3309294912b0f949324889a0a240fa441c7372265220621892fc90fb016c979487380be4a6242bc4312505214603692b2909f10ac93f484980da4b2a423c7232435211610a91d290831ccc8ef45958bd61652113c215044d089610a822484570854115443f885210fa220c4290881111e21484468fff0e048b04255842e0952126c2170499116e215845a84a3085c128424f842e093a22ec42b08b91e963ff87a48fe321443f8483390a2213a40fc85110651fd6428881e8edf1fd43b747838fea1e0a3b6c8490ed9204642488108f1721243c5481d90e620723eec87d0fb91fbe44487ee8ecb22243b248199112206241fc895107d1f8e44a87e28f0f220c3c3400d91020032306c8570c191676422859c907f20fc2ce47f1908e16723f7c8410b390ec63f783b08fdb1fc41d847658fda0ec2006c76500191db63b6800c8edf1dbc00653038cea1182966c0672599499e0e79266a53b01b494e434d88660d32930c21b24c148c639a9230845318e4114522380da488a8edc43523b5109e39984268ed710c43b55301881a45da231c07f08c5475e21891d6a37701fc8dd414383ba050a370c7350dc109be10e826e84db087413644ab886a12aa123c21b048d091610d82448483086c12042438436090a135c21d04d51136218844c88a710c422946938e6e1a4a3a5c7330e951d2639987488e8f1ccc3a344678866119a18ec2210639142e21b850a847f086c11f474f8e661d3a97fc3e72291113e218844e889710c422551b180fa46c296fc67925bd475603e91d4a34f02048d351c38862470a97ec4c9089d4bee1e283bf06e90b3e27f856885930b241db82cea3cb04948f252ab890e482e03a92098cea46da1bdc487086615641bd44cd8c9613328aac40f22a9202e3ea8304900701cc13d92aa8f871fd43e145138b4215a21b1c36307a1143e10b82d7241511669048682888b0124249927a888700fc215885b10b2220c44088031016110c222845b08b2144c28785e9094220ee2ce883b0a9d4be60088110a36308741b891b0a557087495541a38cf2068a416c889105914de0a085ba8a5314dc29452f788521112129c21704a54aee10b865d25754a5610b92cd05c24a5297ac11b011d09ce03e821d06e209ca953c649254d467610e919c8ae3085c2b848438a6207342c5483b907621f4421519d86ce4672979c65d25314bc631992ef8cae1a0a976c129011d48a636d864f24514aae33d92aaa5d719ec38b48618f06218434152e990c21e0a969c1c925a54ac6907808c8acb159495852e78f8618343fa8856a5cb19bc971c46b236d49be03f926ea5c306bc04652df886601fc2b38466835b01a40d648758bb214fa232c43300ea1192431c88310c51e36440878c90db21d443652dd856618dc258869aa5b706d4046486f80c206ac09d886ea5b31ee418152d78042045a437c35b0a9621bc94e47d1842e1f4296ac1cb25a7011405e52d18a5e162a438c6b90f861fd4438529b8c8a4a6a0c2c2b30962037a005c00b03094b3e20a8304a53714c494d47eb912a1fac1d85299842e4a62966c66109b64882965c35125394b260e5804501714b1e36d8718891310cc337848908c94b1610e919c8a8b06f405e45418a8216842a252c387d60b12228c43108a1203e0828791101d1f4612883050f731f443dc52c1832a1c5a95fc6130e2d4af62058373076a1072956c67104fe1254956479591021e5295dc35104a51336218804f0999025610b80948d371a3434d52b982760622937c66f0866121493752b78c3a187c01552b585a20442959c42b06b649fc94e928da51a2042266c4cf089d130e26684c30b754ac62af85ba8a6b10cc33684850a694abe0ca81d886db0db41b783d090ab220c42a860c84e3087413852ad8c8a1a2a914c539067a1c0204ac6672451024e049800101294aae1b48270a55310a401a8444837f06fc8e6529b88624a6a953c6db0e8a1bea952c2a507a1)) (q (ReplayFast.packedGroup 6 0x30c7889123020e446432b85391f8a136c3c28121240d14e60618f110a7200d48f44539a246030c7888061020e446432b90b72442135c269845b01a214e47fc81b501221df48cf92ab23d3437426492348a73448c08391190cae030c7888061216e116c2a3922109ae134c06891e9221a14cc29c90dd255620243c18091034e4cc42c44539891614e2955c633269947a689180c31e22018408391190cae42dc91084d709a6116c88681072232449431880d123d2216c8cf934d21ba132424592718a621daa8f4c1072232449431892ef224542de0618f1100c2204c3c18785011e04b4847478581863c44019803520624374329938b09164432083c0c31e22423c0968106893b1914246938a820f041c847912301863c4474a8e9324e243e403092ab08d612742378f8d221a4374017929b1ff24e5c3be877b238204542b890570ce201e43c29031055e4ddc112863d064e44948f490b6a72f4a6c7fc80c31e223e3401792daa557448c93890f90cc2030c7888061211e4aac86e8645272e415c16b82510f8212343c0938b011e00bc7c65397a556437493890f901863c4403081071d2a3a4c03c93970f0b01543c253978c8a12349c58f8d211e030c78890310066023c3be91c105920abc9bb8225174218f413e9125216e0c9c7fc939580a614e29c5c04f11014aae891927121f219840618f1100c2423c01a9207011e134c26b877d0ef6467c8e0811523de15c422d9057255640c431f9377269b4bdc8f885c709fa12e49a3c81d0b394aae338864704f24d32938c481020d47a613e92768f0b09e49a345718cc615c2083d08f2246030c7888fc505b2048c9c590b70f0a04543c6938f20ae4754809810709b643e404091be8f0b4e2c85b939501863c44847812300b6448c3bd8785011e02349cb8f8d018a47a47fc92ab035643e4809866109b647549389056a3d34e5c7c6846b01863c449cc90dd08de47a487c5399a72a19140299393089e40c425682af01bd4e5e24e90f901863c448f4d10d24de47a29cac0c31e2200b4019803120623fe49c9c2830c8e4e4619c8244a717030c788938b006a00c486e8ff9253644329c7c66310e54e161949384a717423c89182d901863c44091805b27161dfc9c6c7d5259d4e2e0618f11011e02340d981b9221a404c7fc926f253643e423790dca71301fc8de53878c7e47c2240c66f09014db6331802f02364db29c2c63d04554e0e25286928f2701dc99741558f26055224ec0c31e221274237804f21b94e06322937f89221a2a9b9c35117894db6170934f811e483c128534da21a125c345448189020d329a4c66f090a1a2a955c0c31e2206ac809926f221947a60d790128f6719f4137449d81863c44235846f269d030e0618043221a1ecc85b81cf093a43e403a8487255512760618043221a1ecc85b81cf23d2196c334911920ae12741438073017947a6061910d0f6642dc8f49119026a499a8f4c0c3008644343d990b7039e423c8f4801900e601bc82b8fc525661eec8e08499026a02fc1409031269211b486e84c9089a03bc29882a91ff200f44225349a21a423c8f4807320ae01bc7e292b309321f0440880590f6642dc0e7845b0a8e4cc42c651e98186010c88687b3216e073c8f492ab826a02e28f4c4992219030e3d990b7221a423c7c691e920264aac140828704f640c488c9057055e00e432e8069108a1eb408a92991f8a01bc9a4846b090e02cc06190f8a6934aac3d990b704f6415c84791e9202601a414391190cba0a048188f8d00720abc42287ad022a4a647e2806f04a20b4488681cf25f304cc964d2f901714aae8f490131f1a44343d990b7039e423c24c80bf023204cc7e280c503d64aac03a807321f2415c3349160a55744343d990b709324aac7c651e9a21a12647c691e900e21ecc85b92aba5a64d228f4c7b3216e423c140828704f640c488c90570c6a19749bb87ad022a4acc7e2910d093204cc9b9846321f1202e0e291e88f674d3488691190e5244948fc90dd0f6643e4236880a8f671ecc82b8073221a12648d9480b8f66415c0399119225244343028729224a47e486e92ab101604cc964480b90163f122abc52d0aad202e3d9905700e64464894910d0c0a1ca489291f921ba4db484792ab2592046420a86cb0d06448c42e82d910154b26886849926da4b2427c8ff9095a00fc9bdd35523e11ece88c9129221a1ca489291f921ba4dfc3d9805900ea01bc87c8fc508da40fc9bd537fa11e04640998fc526fb10549a847b3a23244a488684990e5244948fc90dd26da423c9648ff90f6643e4236806d0a1e4dee3659122a6d701949b547b3a21a126495584630f664c129bcc415060d4aae886934d2232195c32d9123255643e29bbc039055e47aa9bac03f064e08aa9b9c06d00e244340e2908f017200440168047008640c47c682af23d64ad695a87aca6e301a41a88252a6df156c982536da21a18cc31890dd23f244929b5c0c5023e49c29b4c65104894d9e188840f06ed4d962cf856ca6c7183c8db536182be44f29afc18f02854d7603881c301794d6e3238242a6b3103489b4063a3824d4a005c0630f1a1e540058102a6af01b43348570a6ab467c9a9c85b0d054d4603282d50cba1f429a7d0dd0c8a22029a6c6d32251465631f91eb232a4bda9a5c12b211d4d260f08ff8a68f) (ReplayFast.packedGroup 6 0x1ba4a13545b95162d8c51e820528b32b1493a945787462c3aa2acb750dc650345a35453a26a4f4c5aa5451872e1072a27c22d06260d0aa26c5e527a5224e27e87090a36224c3aa544b881250baa24c5ed08121c248bed17d27d151160729444a88f08b41a1544581c200aaa21c22d051151063bc8834a87f44e4a1ec5f327a54f2e2e4872d27961cfaa1dc7f5096550261f99408a84f0c2c1f09426a813175ca0454398c9e113aa1ac82309c12a2e5459435286f07d40f98a90a86b2a2c27b93fe8a07140c0a15433826a0b2aa18c7a5106950263ad9408a85f1c243aa542d910a462aa15c5f1020207baa14c2c50c9a0912a13c3330fba222c39f5425874602740ec5423845a50843a282c6a84308b41a2541d87d64f72a0cc4ff0ad52a2e5458a23283203041d18bd6a8331d745458a2328320e641cf941b283e5072a0cd41d28320fac20e840b2836507e2f993d3112e221c0fb9163189150661f5841d0816506ca0c941d83ee3212a0dc1f718cd50661f5841d077a17cc9e98897110e4fa40fb8c8199024bfca0bc15f0dc60d1a545ca230ec207cc1f584210be6505c27b8a8b154e4f4c93a85d1112e0e7c443918b14f5505e1f585d7281150562fa857b0c0d504e0af83bd068d504625084e0a81f0f9c3a0540d82be0d1aa05c07900552bde169835e944707c457b81f314452bde0f884f715ed502635391a095ef07dc57b4833911e20cc2fd54078e164f8c9e954058d5203a416554038b92462aa00c70b06c14ffe0fb81f518e54f7e18593dea7fb101c2048b36a7f70fb49ee53f98cf211829f8c5ef09424fc29fbc6b70ead46268c48332a7eb225c9f9c88723154fc63ab8827904e13829f7c439238612d406882c8a7db1d548bd92fea7d71724373873ea75f1a649d753e98dce4bfa9f3c439028a14f29f2d17b0e7d4f8e396877311314f8627e87590fe222729efc89f0eb14f762068422a7b7103417853d98e221d529ebd13927a54f562f793d388061c2c3aa48298bea20a29e8c3dd0b8e03749e7c15303d14f361d180c0a7934f240f448298aea181a3e7c7cf10514f2e3b9888aa79320743d0483d907a22729e3c67908c94f1638287548feb1fd444753c38ca209029e0cfbb03d640329dfc4ab0b754ec634c93b0a77b223440e84b8a4ff014c93f4fe983c23fa289ac40b072244d29ddc5330dfd4ee6028823ea76f10240f7875502de4ed63828376a767095c17553b1897a223440e93af81ba12e29d6c07f23711086205839908414eae31f9376a4a706f492953a9944e28740808a16a74f191c9d2c04704854e8e02d812301194dd60dc93750f5e024a9d0c66904a1147e415851ea73f4ddc094920ca73b0aa417f52d780ee4b5c0d2539b806604a490690b6a733049c049539780f6482298dc51526354e4e31886828947467c02f8217006a18cc3b492f723e2128c2e384e10eea16729a5c4c90ed54cc631a80330cba016c3be877b23820454422822b10fa4a54129830b07ba0b6c16f87eb0f8a0ae298cc31f25eb07340b352ef809a090a970c32704493fe63298ff8a33b18f4196808d0f5e08aa894c0512725448e0078244a23301f41b38270a2270144328834104894436027844ca1f311e498c50dd8992122c8e150b78c6a4dda229c65300aa114a847c40b22e1030e06186cb2251002e0f5800aa0631f541814f8d8cb611c401984c58c6a3a52221c0350121041e32d86828187448c083911908863e3426280c32062423c82bc6350cae018c9bb5013805e016c97a4f11827e0ce40b440c3a21a030c3c0885f216d14ae13a919c818714ac80980c31e22437402f806120ae444c87c51258ab611e491d51138cfa46ec88650dd898a030c78884431f1a00bc7e2c127011d14ae26280c31e22110c7c6802f00ba3f14886878110be14ac81890b7898a448c08391190cae1a0c946862d0c624374892848b0a5e3fe602a84509f8b06bc0484e9590c2023a295c0c31e22110c7c68127020e446431a80c31e22017426284431f1a00bc047877d23824ddc84744c5820e446485b9013098a40c431a852a898b030c78890b7202601742218f8d08d6041c88c847121f2443423990dd269600bc74a8e930ca6470c02a84bf098a11442aa85311ff206ac04691b90ef604547e250b7820e44640618f1108e243e4231910c8a57110c7c680c31e224d2c017805d25c2030c7888107223211cc86e910d08e243e423584431f1a00bc74a8e930efa1dec8e0811504563f1485b852b0aaa12fc8db860f0c32444a295c4c50a56112c3b5864f1ff20cb48924fc5820e4464891808100f63f1285bc0c31e22041c88c847121f211ac8dc4fc5a0ae42dc7e245558aaa15442dd4443820e44640618f11088611ac238847321f2443486e804f099214e48e1844d0c5a183c32790310a1a14c48dd912500663fe4809832d035604ec0aac15504551e1625691f088871e140618f1125de3f1402d84430242023a221c44321f2448c08391190cae1e0442f928d0d0643743168538a5df110c87c807b23d304c491750b785c24a523c2c44321f2030c7888033006a40c486e86530a7311dc9c54443a246041c88c865701863c4422181190a721e14903453989b604c47e2444381863c440309123020e446432b8539005a013c02590dd1ff218cc341885f0f02110c0d580908a73))) (q (q (ReplayFast.packedGroup 6 0x19a42188e3b007618540ef8243048e12bc73c8285198604a4237808f0ef64a5e08a896fa532138612892971a6512be6ec84331caa01b433484311c7600ec1e583c108da18cca499499100e204497b91f12442116c2e384af09fa17a43f7882509c203dc16a82eb01ba25baa4cc06d0cd2077c3e092b304a234cc168949782660432a49c4311c7610cc72a846d0d023764036803b19860a4409483390676023c6b08e8f0efa467c98d54878b7207742d381df043a00ac21884330c2a1344a438cfd1c76395401d94931b66090c13b8279198639e4094847300c2196ca4ac6331d29524e2188e3b00760abc4be80d9291e52463648e78a91310c471d863f055e00ec2198e55128209fc661846f2911523e45a84331caa10c471d846d108a25e44a087b501661e04661948d80c2023aa43c5a70b7210c42688433290a0ac431c897d290e33b467880410d9233e432d846d2917018c42254878962521aa44c061273d521e21886cb1c91521630a843308625214159897d096203646d28e2f116a090c13b8279196638dc23884f512f152160ee8ced19e2337431b824304ea09dc13c8ce9192633e401a847300c2196c341885b10be467c3c092f7012214340d381b902ca3352a39c3b907960b2c67e8ce51a0251cca41cd0119fa18bc1dc83cb059633940ee83c103be338417682d728fe0ac466e821b239600ac676843319e25206036846d0a1d51fe0ee81df12de25ac01554738cae18bc0ee81df043a00ac218843319da33c4236868310b247bca3c947328fb0ac466e547983be07748e58ced0cae0874a3a802b08661854678824308da4b3413b868319a6324c42f803500c21e04047947782324632a3ac1df03ba472c676802d008e01446498cd508e64b2c341851510be34143c0865128ea06e46748275048151d60ef8093274604640878cd2a8e710cc678846d259a25e4669947189ea4632420c5db07e22102120c33b048151a612b839b0521516621b84330ad5515e10f821d05d551562f285c50fdd097e12f828ca86f0d04a1b544b85460bc29ffc5c109711a76350869d0c551bde37986f70c55450614b80fd22814ef630d860f0e01450617c84070d6e450251ec1f71475288e2e693bd28d91f3e2048a3c87571f3c1d58a2327fd4c361eb82f7261950de3288246a837096414442f38736097414442ef85e60efc17744bd8b8220cc25e530d852e0ae297dc5ed2895321612b837899031c141ba4bd784ae4bec1764a8b9072221c9f44a238f9e0eac27b94368f9f2a2c1d58a2317ae13dc54583ab14461f3c0f98a5496ab175c5aa4c2f8d5e092420682ec97af2f5c3e7c3a3185e49d43e74c2f874630bca0f946519020fa49864c8187464cb420e83bd07ea4c341f1941b03ee17cc3858c850eaa225c44393eb1901514e14b82f9112930be617941f8ec24f32641c6ef066530be0fb8c2e98cf141c0a14c2f863e0e8ca328c85081217cc61783b50766507c8b1941b110a44e43aa87050e120ddc0ca8c82985f0f748b9932d185e319c14b889ea2e710348b953fd808a02ea8a8c3ed0ebe108289fc3ed23412c3e2f984090e222c3a89dd46911153026204913e96f7193412147cf83ee3022172c2e50f9e13825bbc40d22e12dd61f193d10dde1e94448946c96ab1d7c8d0489f8e160c2c44f8754968f0aac1974b3786ce01f48d64a2394460eaa592c87b25fd2c3e0c08ac58eb228f689d81ee90ff193412043b18fce0ec21d5d15116c60eac1bf887f28e62b1243fc3ab06fe45445b1947107562cdc5bd915116c6170c1bf85e510fe2d1c1f49453112e221ca2a487f86fe462c1c2888516aa2c3c89c840b265a0ed41db94790eaa1d449fe86af28dd0eae5458b25166e2dec1f2915116c621fc562945916f2515ca3a85e528ee221444591390fba4f4c5aa840b161e45c45a386e9041a28f4057947d06620cd41d5814502a61d540ed8b750e1215dc5bb547d84461b4c149547b864a07a2a3cc7050e120ddc0ca8b76a8ef45445b18b3716f621fc562945916f2515c2e1918b168e0fa4a2a5475a2a22d8c43f8ac528ae030243fd15116c621fca39c20928e349d45bc5181a8da46040f4487fa2a22d8c43f947116a921fe8a88b6315162c9459b8b7b07ca1c2c43f8b47073a2c3a43fc14b0dd20c2c43f48298ba620a2a38c397161d51be12b82ec966f2a2c59283e3166d51963ae80c0966f45445b1875d166d51762df85fa96e70e7c0604b37966e45445b183ed16e31a942134b37a2a22dc4a32889728de2de45b1875f07da51745aa84030e16108c2068b370ea61adc5b9546fa8ca225c8a88b6304122b141f6932d289a2d52a32d15116c61d748a88b630182515c56294650bae08245bc546595162c948a88b6328ca2de48a88b630182515c1048ac4a8cb1e741f6875f01ba173c0f480c128ae2b140a5814d168e21045ba5151a8ca4542a36c6990b9a1d0aa35c5cd0979516e1d782ab066112e625084b89517516c8a8945b1516519627b946490ff0ccc396877910fd51a6417851aa8cf098c92b5465841e2de2a31c6a30d3e18aaa17c5eb285d518637192fea8bf0ff43aa545b95162d8c1f5945b16f20824562932d16aa100c2f285c50e161d5444b888728ae5156060841d0eba0ef45bd918b25fe4fa4a2a532d88164cb2a2ec40b0845516e27b945aa84f) (ReplayFast.packedGroup 6 0x11ec25780ff28fa08a43d888650faa351c96e81df28e6045c691547388f6014c0ef811703c2344232fcc0b07720f2c165847b095e03fca3e85a70b5e16e42da8883005a3374649863923d61eb408a94730cbe33844b9c05f0ae1197e3468cdd0c7200b48f591c110b61eb43ca8215002a005ca418cf90ce209f44b98ced0852197c3b386d70d0e18aa32fc65f0cc23424678853519e925ce6748cdd042a005400b83b9078e014c3228cd5068618ac19386d712e62f9c35a8766a907195c341846b08e611c46768cf119ea014c892923b234e335466c8547069e51d602e81ab257151ce1dc83cb0596077ca468b9a98170ee41e582cb08f612bc07f947d1816337431c802d23d61ec43ea929719a60b6458e81f306054a5e0ef94969817169c2dc847b009213441dc83cb059612bc07f947d03be302c11487b110ca1f5496e8d47292e348a6a3c2d9023e0c0a605c04903be36942588beb17460b64052810d1a2d03fea3e8db701fe34042dc85a71816359402984d11c7e12c45d14c0b83c2340207fc6391a0200b411487b10f6a1e243c0880701fe01240298cc71aca26762dc85af0b4e16d40ef81b52746233e08b91c681ff340401685b90b4e134471f84b117d62c9c8f8844701fe331c02280a91aca053456f40ff8b7216bc2d385b5025211bc23980df1cb239f407f8481238d12be23d8051095e34040f08d64895f169c2dc81df03ba472c268847b00a2011c01683b907960b2c34688cf133a33b46498cd50c6e12bc670826f0caa19c4a3a8cf8933b0acc4ce84b117d61adc605499d856632cc094897b1b9209bc33e86711c5e38dc2388ba109ea292a4bdc2d71735233e028804703be07748e5802d0466233c159897b19663544094899d1b9226ae16b866300be0c0c3dc8250933b077c0ee91cb04ea09e47088e370372195c4ce905125d24e624cec3c1078e11ac2388e2f1c66469c91d867d237626062ac837692f70acc258863725ba2fac5fa886705ae201c8f8844702a6351c64d827908e63572467c68d00a2011c0ef81dd239600b46768c9319aa18dc2578ce104f233e432b9474895f077c16b866300be09443de87c110da1e0435c8cf5022e334c26d93a319e206ac2318cd888f70ee41e582cb0b7207741e085a703be11ec257821b0446472c4d588cf00561344219897b13020acca428d0119da33c4670948305da0b5c67c82850d12324c2378994930310cc2d385b909a20f2c1e08cfd1d1638ec72a898105da376416b898b81ba26724c0c661007609dc13c8cc31cf204a42378061292925ee1dc83cb059612bc0ef81dd043600ac30a824713560f04a50890e895f11ec1dc83cb059607741e081df095e4a5ca3e897b13020bb410e802b131651cc67c86d31a19262e48780d9116a13dc0fb898a930351f40ee81df28fe52444c08e8b1b660b5c16c80391bb234cc10e810d00560464a4794891cf12606a3f81df022e07740ef9487043a00ac2188980a92351fc0ef8d01291b0b6408b8cd2a8fb5234a3e8cfca52f12bc23d83b907960b2c2dc81dd0782169c0ef84d1086200ac10e82ed12fa521ca3f948d252e33f2a46c2af056636caa43d48705b20b546ee54878b7216bc2d385b51a3227b616b91c692fb077c08b44af88f60ee41e582cb0b7207741e085a703be37f46728e011b3a25f415a84d1086200ac10e82ed1b8651fc17081171a3911ee1dc83cb059616e40ee85a703be12bc6fe8ce5119e367415a897d09a210c4015821d0c3e24346e1893f08f608a46f887ad0cd201b408a825105a2045c4bf81011a3925f66ce82b503ba077c4bd84b11bda10c4015821d0c2e524422748cf99ca37f41dc83cb059616e40ee85a703be086c8e589ab005613446f68433096218dc01d8df112fa035c467948713da47c4059880919561e0ca46548788da11bc6fc828519554a5e6708cd319ba0b54158947e935707740ef9492895f12bc1dc83cb0596521c0ee81df252e0ac41598cdd043600ac159843319e2077c0ee82b119ba472c67685a70b72134467083cb0782527c1758cd313560b5434c899ca93f01b4334896f192600d4237949a935733841e583b90782169c1758cd305aa1b2c8d089aaa937077c08b918d05a204649a754938486086c30a802aa52f0ee41e582cb290e12bc94b85a70b721344a4981dd0782077ca4d949f043600ac30a890f1282091ca50d13703ea25daa4fc1dd03be527c015949d1281527e49f949d8d920a324bdc1dd03be25ec4be802aa93746340ee81df293600ac4878941015e23a60f888e8a937243449f80af293307c44735493879607741e081df05d651fc4c0802b12fe2434a49897a930326044be890f2927040469184b119a55246246848f051a24fa94bc3b907960b2ca4381df03ba10c4015893f121a25fc8e583c10d920a344b7945728fe1b2c0808d3a92df04cc8c644af87720f2c165948703ba077c67e8dd9095e00ac10d861f1b660abc49f92971c7611ec72a896f0f76470485b949088f746dc23e847b05194a5e1dc83cb0596376410d8db319fa0abc49f861f0b72169c21c93ab09a21eb44bd811501b222c44b78e55236e46fc059828c92df077c334806d12dd12be1dc83cb0596521c6ec8cfd0d5e077c21884331c76395401d866900da12bc6d982af0c7e47ac94b87ac895f37642198e5500da)) (q (ReplayFast.packedGroup 6 0x18432d808f0f02045ca4d885f1bb24bc41748e8a89c300141dc83cb059611ec0838e3b005a33f42138db300a2121473c84730c6634cc809877b0f0239ac08a885f2566376427086828eff11fc90444e18cb2196c7498e550ab211fc91d44859c761214235846f237a3952242ce3b084e36cc3238d610252219c3be877b0efe467c08a87d526363a3c96d84851caa13846ec82790ce209bc12082d1259e387a270c1df0cd221cc27044858c8e19bc73584850a6a1a2c06182790506376404a8e1ea5b7018402e8e551b1649bc7354867825211e40478e6b1b1601849378e54884f04a49d587b50f02219c73c84271caa0184237808e90cf4eac3da8781025211cc809808f20ae34cc02f8e8b12fa0ba46ec4427a7561ed43c092e520261204699410799fa00b402a804900a651f46d98cc31ac204a408384271cd611e46c588671cf221143d6811525b64e64046847100be39548928dd8a5b707740d381b924da067470f834f0ab60d9c72a929d1bb1219e01684791b1649bc72a806125b511e602e81ab0119109e67e877d238247ac11290b70c5a18f418f8e791d1e39ac1dc852f08961bfc3698426820f0124661812900aa36cc01681070efa470485b8e79092239aa083c46b011e018473584791ca9001623d800510ce4de4a428045020e07846ac5485a6f2219c65d40df818a047c06f537990ce0ee41e582cb08f6001408382b30b72169c9bc84390962134459383b9078207dc0fa8c1118021814211537987720f2c165847b000a219c9bc81071966014ca3cc1e1193551de4298228a6f3041c024804526f207846a853798092011415981e10962169c2dc84d1093248246028d5508da1b246ae4107805a324c024804719da51f466e94770c6e21148e0885b19ea12649048cf108da041a433c00510ce4de46788675236e11fc67a537990ce001423d802d26f2334c0918e9528ef1b2467c5379a8ee0184016897d05a20ba4670866904a2527c3e08ced0f02014c04681b519a9219e002847b005a0ee41e582cb0252219c9bc806128f23a54697897d05a20ba46ea866904a2526c3dd846f238238dc11480551b5d3a56030862f08e2196c74a547980c210ac094802d018a51e4a428e3700aa014c6d78d5d042a08a43d687b5001a1e040a3808ca90b04a423786d6a8f318bc238865b28e721848095379805a4de409482b31ca251cc3be87bb0fa60c0c168947900a635544be8d2725664e8c6e681ab037219dc8d78d7f06ce3852a3cc5b90b4e134471784b108e629a427a8c04a8e718bc2dc81dd0b5e169c2da81df233e470411492fd239638bc258847323e14de609482b30b72169c0ef8675236e11ac23b847f09a24de4a398117231a0ba427994790962520e59381f7182151e671b91a51b9151ce1598d23096213d4534537982521b5c71951a580be1974a4d4e238f6a1e049cc4c138dce304a6d0c5a70b6a054c0a58c0d15be160c29e4d6f8a2a30325fdc1df05d2045a433c6c900091b5e25891a48cbf07846ae418590ce201c8f840ff8dae1d9a002c3cb078203fc17882d108f60ee416581df000a002401681850cbe324c024804719da51f466e8637060647ac3ebd1c10fa5197e15983030fa6218c8e092dd0452197c02a80491945197e65980471b4906162dc85a71a02331c159804909a238fc2588ba3014a29a2002c3cb078203fc17682f105a211ec016800528fa197c31c91eb0f621f5418183cb078251dc178400587960f0407f82ed05e211ec1dc82cb0b7207742d381df2396134400280098232043a002c05103be07748e582d1005a0014004818517f60acc18187d30fae218c3c092dd011a35440d381ab037235ec7088c0b86ce49b25fdcced08de36820c2c1df03ba472c047877d0ef61dfc8cf91ef0faa0c0c1598ced19aa18dc98d8cf51a0a51e467c82790ce2125c93b40099a0238fc15984b1174608cc12b827517ea2fec1c28e22800b077c0ee91cb000a302c6b780930efa1dfc3c387d5001234040c28e3e80130174030800906060acc678867d237633d26b7c05d00c2077c0ee91cb034e35bc004819d03364de41b38d55037238529bcc05d001214ac9bc855b03723562004c68d19b200246bd53798d1a33a47088009856612c40044d6f80ba01846b28e591b1e06e42958e22981701842358da11ade302c72c4da188d6302c6784d6f85660c0c3e9886325ba38bc605c67d0699197e01685b90b5e169c2da947d19ba36dc094948506061f4c3eb88630f024b746d280531a8612bc9cc808d08d60184a4444af83ba069c0dc81ab1b4235bc1b3819a81ff11ec1dc83cb059612bca3e80ff1816197ca398ca302524de44d58d9aa6f312bc60594730cbe328c09483b907960b2c23d80ff28fa00b4a419485235e523413e8da1291e1dfc3ea9378a91f04a401685b90b5e169c2da948f011e018402e92fd1ade49bc6d5548f825200b42dc85af0b4e16d4a4793a3011a345c030848125f9523e0dc81b31a8636ac6b7805324de36942378da6a91b00b46518129290a0a4c6d783671ade0174a46808f011a11cc0d58da500a6350aa46c6570c5e16e42d785a70b6a1dfc3c087d510be351c3418d1708d611c4a44c34d25f9521632a867d0ce2369c6d780610c5e11c474a52e9a5d2023aa41c1df17360b6408b8d16a8e7197c1dc83cb0596) (q (ReplayFast.packedGroup 6 0x31402d82d912d225b45f381490ed13986094802f0efa1f4c23c8d470606344c89294869cbb04a401785b90b5e169c2da92fd1c5e396472682af216e192c3c884c700a6112c3d887b51aaa14bc3ea87811cba0c0c23c872305a20b5c6bf8e6104e6373274dca810009392624280051502077c0ee91cb000a11cc3688e489c470f2c1e081df022e46d41a64e0d8efa0232704d2f1259a348a702c117026d37a669a8d651b1e21f409d81ab1bba06241a791ae9bc739bc9788e329b43016c02e8d2b2376344a6b7ce330efe38ba6a5c52f0895304e12f8d7a981b38bc5db8da4966f097c66c4771806a5252242c77100122cdc09680050da21b1400485b90b5e169c2da848517ee303497e90571cb130365db8dbe97ef33746788bb780c23e32242c0050d8a00240ee81df239612146768d0119e200d4978806125d112160ef81dd23962edc71f8e590cb612125dbc1df03ba472c32b84851c5e2024691810f174313d41d54485805e18cc946885b10be467c3c092f72732023c28681a700c212140da8d54966f001436280090ee207740ef843312e633d4737865720ae36ac10d91cb005638cc028928d1ab2217c3c081b527312b7e091812919a52a063688cce8ee31dc465d897388fe0eaa3b8c0090ee2331c6498cb71012325c433d4710755203e036850e9013031408f87af89b6203a3b8c0050d86333a38fc71f0cee19cc6f1471f9d3619ec6ee465980c2116a242c1dd00a20592223c68f24290ba632584e0820f0da438c40ff9bda11b44414009820a37e4004871f01fe00b46fa8ce5000a0f2c1dc85a7020e11ac1748cab08e611c46f68df100aa014c26382c51b3a352c225852f090a08ac3da8781088e186435686d10e95097e0ee855b0339041e6fa8883020a37e4004871f01fe00b46fa8ce5000a32ac0838fc504be19646f4471f8c6618d46f680551b3919663be91c1233e00b432c8e090ee21c7c6f687af00a2352c98d8e050db60cec38047af805a367402b931904551c7e016805500a636746a5822b063e0cb438f8e048ee347048cf802d0a1a4bdc6f680551b3a121411546598f02217c32c868284bf1df48e0919f005a097c6f6863325ee14343b887271c111dc63948e05254e383212fc05500a636748f08d4a820f0774030805f00ba37c46e18d750ab606941b883671c121c9c6f440ff801200b400a80171bea04146fc8ce5000a0f2c1dc81df0c5a183c325864d0c9237b41628d9d1c0a03fc655805708e6097c286815d25ee20243c18771270a37a4093808f00be0174083425f9bf232ac2398d9d04be1ed41159385063e4bd46f4425f8f02201c8f880d9011e018402e8df1237635d207fce051b3a37b41dc85a7078e16d40228d4b0a860d2c28a832d177a2fdc05280d7150100266fa81dd03be03fc015861503be07746fa80ff005610cc6f881051bf200143c88ded08da220c65580610c66339401d825f0a1a4bdc404878303be404c04780091a39097e6fa81051bf200143c88ded03be077407f802b0f5e33944338e05086637c46fa846d110632ac030803b03ba049c047877d233e4c6c3948d4b243237a207fc0050f2237b40b081051bf233941e583b9043608741628dc304be11ac2368df123761dfc1a68d751c02347408e806901fd097e10d821d11060a344a7825f127d220e24c83aa90cf1bec3a28e0c8f5f07740ef862724a91e46325848b09c3131c22744858a6214bc6a5832d1c0911ee49981f513c9097e06e80d712a613a4456416183ba077c95b41079aea2cdc6e141058d9e001207fc663018a0b8412887bd0f22041426d91b71be1034e1a98bb6800b0ee41e582cb08f600146fe8ce5020e37b46fa805500a6352c024802d01fe37e46ce82290f6a1e0410a8cab0916097c2238df1085601842388161011e051c069876c888f46ec1a6844684bf37e46ce82290f5a0454655865504be11c46f8867d0cf2370c704805f0e16094a12fcd9d056a32ac0ee81611742069c0d5825f033635d207fc0551b3a37f467282290f6a1e043d6811500a6352c0248cab005a005400b848501fe37c4338866d00c2370c704929d10de02541a78d751bd2071c93640ff8c8a36746fe82290f6a1e043d68639042a352c2428df10d9210ac6fe85b90b5e169c2da88831c0218ac346866101fd12169378481088f35d468e811b08f1109e3d7808c82c3388c1144107800a33946fe847b02c20ad46ce8051020d05862d385b9087213440028ce51bfa12c423d83b907960b2c0b0804700a232ac6a584271bd206e456f844717ea08cc5d144479a9610e42d385b51b42054c6028c0d08e611bc29e85771bf2486c6f84427884e19446a58439067609045fa82831b4237e42398c04884f352c21c85a70b6a38142a18d6e82c3169c2dc843909a200146728dfd096211ec01683b907960b2c6ce82e900ae111c2138161067a30343a78c131c09111e6558d9d096218dc1148ba30f6a0a4c40391f108d611bc8de8df0884f109c0e68df4884f12c431b81670a1a111c404877104510ba6022810783c2352a002c47b000a33f40838cc3008a07846b04107800a0ee41e582cb08f6041c71d8cfd005a04a42138db300a2121473c847309c2219c72a82e91d164bc496788590cfa04544b98dd885d325f417491a51bb14b3e1a68e9388fe39aa433c47303be) (ReplayFast.packedGroup 6 0xeac4c5929719a6266409288b6933313bc270498b800a035408280a707960f044cc82f105da388c4c54999800a035408280a707960f044b7920905d6262e13f865e916f001406a8105014e002494b8cd3116e0b6445dc6c51a0122de0ee81df117628d445b81f1005602a450e44e1800a035408280a700120f2c1dc84e1008e011405280a9058a1b144c592971332340466982d9024a28740f88a34933304ac6a182af146607c450d498b875600141dc83cb01aa138402382c50d8a041405380a500120f0417882ed1c4609fc13d865f083a04ac4c59215055e4adc2368dae931729944acc1f51465253e9a081f11465197e6768cf908da33c2274ce331cce11b472644e1800a1b3c27481df03ba1384015800501aa0414053800907720f0432f86c50da2253c13d8277083e36fc7158976929f0f2c1e082ed252e521c4c5947e8cbf13a40ef81dd09c200ac219800501aa0414053800907960ee41e082a9058a09dc4ac865f1c5e372436282ed1c7e4a5c16b894f1a45256636284331ca237541e583c105da39f494b82d71a5e253e26d899e8cbf10cc1e583c10d8a0bb494b9487132a11b46e68d271cb24acc3dc8d4689d3077c0ee84e1005610cc00280d519e2041467686cf224a33e2270c00501aa00241e583b90782086c10e82c50d8a1b441769297290e51fc4cc80dd1a1904163258049091e1382053c10501aa00241e583b9014e086c162893f242a13a4157896f043a33841e0945719a60b544a144e98c3e086c66e80dd01ae254c45684e9236e25644a740a781aa197c0238045234a035432f83b90796011c16292e5008a002405382af19a9029e06a865f020a00240f08ced014e4c6405583ab08da33c467a92091c46071466991e519b14c6605f849919e9029e08280d500120f2c1e08133014e028c66983ab08da33c467a920904be34041788cd905b206a456a52e5960a07c40f98ad30146292a8d2cd4319b9197e0ee81df0cbe00aa5f6c1f31245266e0f8820704122db24acc46d1b4d197e30a80d50782242c32f824512b222bc4cd80bd22e207d44a5499b921613cc972495981aa046405d890b09ce25544b7895901b203ec669465f921610cc082800907960ee416291a5242a4adc236895109ea07cc45741058cbe041467c800907960ee410d8015058a36bc15791a48cbf266c0828cf901aa002432f9319020a39f400483cb07820bc469782d917d94c664b780d497db041473e8cf901aa00241e583b9252e1ecc1378d2f1ca2058426d8047058a36bc1578bec8cbf39f41e583c11baa0bb416b81dd03be251432f4d4383c2350a32fc02b008a197a97accf9055e36ba974c1530455485690a8ceca5cb07dc4b152e381621a2a96dc1f713d1495692a947ea59f07c447152b78b7216bc2d385b519e20abc97e52b19a5e0b546ea527f9b360b5468b525594c202945cd521994ae03745255215855e36928dac90b03e22392481c90303e224da474c0af236600ac474890ea367526448651a583ba077c49f89410055449623683aaa0af0abc5304dbf855e36fa467c5b9079616bc1e085a70b6a077c17688ce9f1b06ec0494d4b832a075a5fac6cd199d219e047920f0ae1121602f92b10ae1035624280091336041467c8e7d197e00bc09480d517ea219c6ea805f0ae21eec3e091c10f02023c2358e231a5e352c0b0805300a238dc9d58dae90cf10cc0ee81df043a19f4015805300a238dc6d793ab0f6a1e046a58d2f10ce388a6a5d2e320252fd606a8485020a32fc0048cf90252266c73e83cb03ba0ee41e081df10ce388c1788d2f05b22fd48e582c51b5e0abc09b8a6097eb00242428105197e03544cd88671c4633e46978e7d1aba38dc5fa91b31ba92fd621480c500b600bc10b85710f76399c3b484630276361a4bdc1371499219e23f8e6681ab12140828cbf001233e44cd8005079607741dc83c103be39444bd82ed05e2087406a8e51197e38dc237886692fb07740288339039a058a4bdc485020a32fc4cd8e7d19f200244bd821d17ea38dc237880912fa34ba5fac00919f200141e581dd0772077c06ac4310c96472c263802b058a014c06a8e67028f122c6a540d59aba36bc157821500c210ac094802f07720f1c740834b0c7a0cb48ce937717ea051c3d680d5001925ee4cd8485020a39f43308cbf00c2002467c8129005e0f2c0ee83b903be375416b82510f821e04047846f1c6e472c1628daf051a0abc4bd4e9b99c237746e688091a313986017803519d9392660181f7164538ae20a8e2a9c1b13a48c64dab83ea0bfa6b7c85304a1306e019802f19b92cde235846f2412394256fc051286d267608a88731a5d266e3628004890b00143628484932f11ac904896908e611c46b74969996e11b46594485890a11ac004800507960ee472482c51d3611cc238896919ea33746768cf10066192c263927f0896388c66a852f15be334c682805b233a069c0d58b3692d30f2c1e0802f1cba388c17889691b6e38fc85b84c724fe1ed46b28781133925a6711899b12d236ac4cb8d2a933736944cb8d2292d3388c1dc83c70c961e442638053089614bc1a589691a8634444cbc2af216e1f5c6a3496987960f0471182f1025200bc4b482af1a2e031402d82d901ba306c4cb814b1c19265e06e8149132e266c3b44969805e39848e090b71a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x143409d81ab1b66055631e832d02a900de8ce8dd9075636fc71d8161001e0f2c1dc83c1078e03dc01b8d8b00e201fc6618e5508e239e4735849d25364a4c6b08e8f027a36cc166834b065a37f417582d528fa2f9a09ed29b093a0f2c1dc813d05964ce209ec3cb07720f1c14182cb068e498201bcdbf1c760584007813d006e330c019802f1b6633f43298880806f04f46df8e3b02c2003c1e583b9006e026409a8cfd059600e46a1403782c204f494b8dbf1c76003c9478e1f19fa027401b9318827b36fc71d91e523be46746ec82171b7e38ec0b080590772169c970928f19fa03140f588a903ca07840f38d61272a1d3c5248979013a330c972877d0ef61da4006813d05be0b6c3f988910e8125e66df8e3b251e33f40f08d6102c2003c4bc52e59b7e38ec0b08059001e4d02970d1df233a36fc71d8161001e026497292e0a683023423c81a7263335844bcc9791cd54b9624e88810ca60a32970c16123be026407b81369c3f05bc8ce8dd91b7e38ec1e083c7251e02fc67e81eb03c235840e48e1f06e60d4451c52979b7e38ec8f2c119251e047467e51df81ee46746ec83cb078237f417591cb85aa07ac583519d875636fc71d816100b201e4040807300fa34cc72a8cc31b1611c473c8e6b093a1914338929b252633f46b08e8f005e046c0d5937f04f246746d95195822a09426dfc3ab1b7e330c23780351caa39ac0b0807b1a6637f4091816100fe362c00f800f1c5637640d180c31d17199c8ef4dbf82c2003c1e583b900de01cc03a80711a66376472a8d8b0cd211b473c8dbf050a4d6c1658285026a47946fe4dbf9b1637641e583b903be36fc67e8135058e03aa6dfc1eb018a04748b08dfc82c3058400241478c9e051a0b0d1951cf20f2c0ee83b903be058409a8cc3075611cc71d91cb009e13246df4161a32a39e49478e3b02c2010c661878d88e60eaa0b0d1951cf24a5c72a92091d16195c219928f1c7618cc0ee81df02c203ac715802b069a0aa46ec821b1a6636cc03282e100821e3294bd1951cf24a5c1d5528f809e4a3a94bc47108da330c71d8043251f1324919525587960ee40ef80ed01e20134163520d88de48828cad195198646fc72a8009093a38ec8fac46f075546568ca8005234b04d402180baa32b0f2c1dc81df050a00241638135008603aa715c1dd03be0874040802a9b7f0b1c0794d6f8c7e010490691ea8f1b35bc8f5460b8366024a0bdc3390a7d003610b878d022a094412681030c1605ec0064d958b0a15ec2304d8382c246da6a3c1190225350e99c8db299bb51f415a8d9c999f07dc5b24caf80f2045a64fcbcf03ea2c6264dc1f1148d2fde2e8940e97eb06043888d9497d737e42388df0974b041403a8d2308da349a582c4731c651ece04087b2933f29b40fa8a34933305dc6c1498b83ea294a4bcc1dd251d25be5fb8cf8922742dc474c7d7060522d65828101174902b62588bea8107029c00480591956324c0418c9700f202b445a8cc3056623a43638cce91d3329c65582ff198d22d65fa80ac85ff0b5c96c8570815b00240418c9700f2329c65580a7192602b416b8cc70d96333a056cc9700f2329c6558cbf00f632dc3348059001e09443de87d5042a330c056829105fe2e844b4879119750bfe64b8079194e016403d8cb70cd209443de87d5042a330c3dd91c1216e328c326800f05fe0aa4123833928f10bfe64b8079194e016403d8cb70cd209443de87d505fe333c0fa820f148e181465d40ad80f2329c02c807b196e19a412887bd0faa0854661800f015a0bfc45a810b23e922d60fa8b068daf0dcc1a88baa810700240418cb700fe327c6558081194e0b541e080f707960bac45a421585660c0a041c913010632ac47482d9198e32ec22a842b192603140538009001e0f2c1dc83c7042a09d436b86530f22122c2289293059614c41a382468daf115436b4215801201f464f8c93195601640078ca3055e00e410a8c9b12de1b24149496f83ba073413e8165197e14342988969232a32ca10ac039055e085409d800d0f5a42dc9708cbf04fa32ba489c009010601f464f80f7122632aa474c009010601f464f80f7195623a412c8913826e479236bccb30d8a1b246618cbf12d21b5a056c2a9015923a6004808300fa327c45ac0f7014e04dc06ac1eb1469020e65d845501ee32ac00483cb0782329c175808305aa324c0538137146a07840f88c9b03822872056c2af16f6328a053c009014e3394093811d195601bc68e40a7825a04ac0928c9300de334a004c0ad01aa00240028105014e02d491b800507720f043c5c6d1084502b600280d5020a029c00480b5016602b40ee81df0f1600ac45381f111411e2e06a8009000a041405380b50166138645281f11155002600284e10d52138400280d5020a029c00481dd0782077c3c5821b0c9a011c1428247005610cc45a913711d204ac32f48e993ae0bf44bc48b5878244dc27788b4916f07dc48948b5915607d4463478b89c2001406a8105014e002445b812b0f1622d415788e9008a350a474c3ab00120abc0028161236e4adc23686cf1b5d22d60ee81df116a029447448b583ba077c4588a33116a00ac0f880a914351e2e004812b095a001406a8105014e369490a896f00720f2c1e08d2301be1e2c3da90b71c6e09fc1758dc905aa495245bc0d50012) (ReplayFast.packedGroup 6 0x2edc0be804f009a30320bec4cb03be22ec09880ec8007087400281dd03be00b400180350066233c45a87af117601e40158431181a0b0c0be48b58b7216bc2d385b503be4bf445a8e2e919f077c71f88b51b6d22ee0ef8d23116a345a433c4d5001a00140ef88671c3e00b445d486780f21526098918c89ab00341e583c105da135402f85491be2380481f88671a3922ee01a80331bda367445ac4cf058603ca433c1310225202602f800f005a526a2a4c4d500be003406885491012003c016804d011e36dc99888ce9013152402f80d1000a077c265888101e604c41618d351b6e00cc998808e8a93017c00281df0ae20bfc3e082a90f02023c016817c89ab003400281df1b9a2edc6cd84a3858601340bec4cb01e500360028009014e003c02c800d09aa01e46ec88b502fa3384017808f0f02217c71d87911ba105f600484d500f23764002800d116a219c03b8059014e19740be8e61005e00c46728cf119b220246808cd5101e48443188ce9245234120bec65d0012016400780a7000a023c3bd8781022a217c94a817d05ae37d43c8928d1bd905f600480590cba029c047877b022a094c8f7877d00ee03dc00780051cb2363c737842b240e116c2f4854902fa1e442518e3e90cf002402c80a71bf233e46ea8e7d005e219a45ac009001e25bc4bd88bb1ca1202667c8cd919c23424238885089ab003445a84d51ca20014004800f0d8a33c469380051cb2202445dc46b08e637f47174809800a404c3c0885f25e238bc3c88e4c89ab0014006800900b2003c053880908e2196c45d807d09aa00bc04792070ef61e048f7885f1a7634ac6698d350f223822669c6af19a534ee00484db19a7001426c8cd30d8a39ba669c00f000a1e443628e3e89b3196c94644d58cb611c40028cd31b161df43bd919f23de488422d84d509b233d43c88e61255633b245dc471001201640028d3b005e334c670903f117534ee004847100b2029c00285b90b5e169c2da808f0ef604546d98d1d1a3215c48e386c31a7536ce238800900b2029c047877b23de045400292cd1b6611c400292b30d8a3a6a6dfc4ad183718cc8f848099bf234bc67c8009000a003c4bd88091b7d22d6006800900b2029c00283cb0782306c4b7808f0efa470472e88b51bb20bc272ece511be24adc4228da6916b002445a80a700b2306c002800d12de023c3bd91ef1cba37645db8e6a9cbb0024042828d04c201f4053805918360014006896f011e1dec8f7877d238200746fc8daf19f234bc6c393ab273e20244278e370c7a39f47428beba63a3a024b7c009001e2fac4bd846b1ca233c423986c51cb922d660d9217001a002400780a7000a376470f896f12f64adc69388b5173525ee238846f1cce1e4471b496f814e003460d8dd90b7216bc042800900b2169c2da808f0ef647bc4bd896f1cd64bf24b7c0a71836387c90b800900b2029c4b7939b055e22d46974e6b9a2e4b346db4e1f97d637c468e8df91c02195c26d9206801b02140048081001a0a341e0807b07960bac02c800f000a1b141748e1f1baa366c6e18ce11cd63722174c47705d1387e00480591c3e380473e8db71a0238fc735c4732735387e60d9217001201640538e0d0f821e040478e1f05c22e6c72a921508e64bd272acdf908e637b2706c6630ae2094443ec2e11a390036004807b010201fc02c80a7010a001470682910d8a25f40068e011bda370c68e8df919ca11cc9b6400d801a21f469a8d2f1a324c5c691487d9b161dec3c0811510be38ec43e938f1cf938ee6ea8ddd25e237224bec4771bf90036002846b1bfa398470f800d08e62c146e48d7b12fa21f46a887c10f0211e2006ce1f1cc233e46c38dd5256203140064e1f9a5e11cc691400d801a399c3bd897d08f235726c5c0932026362a706ce0d1bf23394004807b1a3a02046e18059000a387c9b68dd91c01387e23584731bfa37b2706c009078201ec1e5808105d6029c0428dd9290e25ea6fec4c72385376636280049b7f1b1473e4db38d8a380267ec04d19f9324e08e8c929b1706bc66c4d618242049c6694d43832a0752699c881014d33f632682c30485330e0fa92da97cf248c107893692f307cc49b4881899648ca430c12f00110b6e08284e883cb136c993416185c2136c9858b38827b003c0218008806f48dc8f34005806e07940b08e5500c204f471d80051b66010401b846b05b6024416fc205011d0b6e0028db3006e39ac24b8e7902c2395432d813d1c7618fc0f3c46b10c105867498036800b0584007804d0009058601b81611cf2125c7354161806e05840f2ccc3093239aa0b0c03702c23a4c72a41618cb604f471d8633006e11ac0b0947301a200dc09e80610cb638ec01a842908d634cc0f28119011e481c004877d0ef61e0403b8079022a47bc42f8d8b1bb2196497892690a9217a40be84a283cb018409e8e3b006a00dc23581e50ef63f120f2c061022a4634089807905a209446ec416180c204f471d8035006e11ac0ef8cfd02c234cc09880ed1c1a12b403c91f10226376440082d12329058609e8e3b006e11ac0b081231bf905860308035011e481c3be877b09b213548cf91ef269a196209ec037091639aa01bc161001e36fc71d83ab006e34cc03d806f00ee39546618d8b08e239e4735849d0c8a4a6c9498cfd08a23584747813d005e)) (q (ReplayFast.packedGroup 6 0x196c1d5846d0cbe37242dc8d7a8c130ba400180051bf232fc728813d095e06240048cf900e601bc0388dd51a5e361c33485b9818a07ac8b0454980da40fa26bc46b05d2000c00284d70932020c6558cb7197e329c03684f5251e1b146599317198d135e00281dd03be087426b80730012010c440802b016602c48da44d788d60ba40018005010632dc65f865b09ea4a3c2658881196603c4026928d0552328c42d91c10945135605383cb077229845268285058912be09a88808947010431f91ea88f337c40368e0100de01c468e8e0d1aea136c17087c116722ec4408809d08ba05dc57242e98d9e001212fc6a901d9000e00286cf0005062608c8d3282fb007c91240938cc219a46ee400d84fa4d22001c085000a0f2c1e0800d000611ac2668e55012611c42398b05099638bc0be800f005a012c02689971aa2369471f8e2305e218d4691805b0246097c04684850efa1dec6e491c10f2a19f491d91a7045646ec2a3834f029206246bd425f834e06ac609417d886600140ef8e2b110203cc6e4813105520b0c32e8d231b4a21cc01988531089024e001800d000a11ac2668e55010a0f2c1e081df1c6e00d42378e510866132c0498e2b02fa22040798dd502620b0c17592b1051a1b145838e7d03e21212049ce6708de394401a846b07960f04007804b09462cdc6ae8e7d1c4634bc178805b01260234242877b1baa1e5433e923b234e46ec2a3834f2572361a049c1a70356097c6c34003801a000c6fc80931c6e00d423c8dd5095e3944174812d0cd2017c0478809133a1dea174c00308f2375402f800d1bf2024c71b8035010a00140be82e9011e36bc3be864d19fa0b0c123919f05220ce419d8d5d26363a02257c00308f2375402f800d1bf2024c71b8035000a077c257800f00f605f41748d2f011e36bc3be877b0586467c08a80f3253212b498344af8866000c00681dd03be12bc6d784c58436013401544af801a11e40018dd51bf2017c0498e37006a128c047877d2382467c31f82e925ee08ac02581531ab9128e08c8123231a34ba23cc003001a37e423c89731ccd11e600281df1ca211e42518dae88f301840498e3705d2012c6ae812d0c7e018401a8005011e4dd43be877b1c36467c8e091ef25ee4c6c115850d1d02399c18f86490e021b6c742884f1b0e071c60542e9812638dc31f8035000a077c0be808f1ade1df4154919f0f0a03ca049c00503ba077c218804f099e03cc91982a9058604646d780330126375410e8e2b0056394402c807900fa023c6978d870efa1dec8e091ef23d64b34427863d1cfa3a1438f8bea812700cc08c805f011e1df43bd91c1022a47ac3048873026234ba001c00d010a00140018433012600b401a8033006238ac26a84c481270014362800d0006024c1748433095e38ac027804b009a37b423c81190246463469144af801a000c04982e9000a13546e4854900be37b46918123095e023a26ac64b0a7112be6f6948709a90ba600284cb01a2077c0078059010201ec0799233058604641748da5011e37249988d228127000c006800503be10e404984af001e016403d84cb0d8a2204079811905520b0c0478d6f1b3a49fc26a44af800a1b1404986330872000c219800d010a0f2c1e082ed095e370c700805f09ae01341468df508fe388c43e8bae89af001426581dd03be220401580f30232086c1548d6f1b3912be2a49487095e016c26a8123011d13563bd8781022a217c94a8e3a895f346426b805f0a1d024e0018433001a0204715804b0126046426a8123095e463468844d5823202048c681211a3912be26a8119086638ac026867d010218cc09184d70b72195c42d885f259647043c084af012246346d044d581022fec3bf8d2b024637d2049c00d000610cc715804d009618cc00284d501264bc43628d648127000c2198e2b001a012c026863309aa024c3be877b233e470408a879525ee376404084331c560134319804b010a0f2c1e0854905e21ecc8d3829306ce1ebc9748d9c8f5f19f46d0808108724bc46f18de908fe151c91d45b9a5e2135a049c1b50125135e2dc85af0b4e16d42a491c689ab003c42d885f233e47043c092f7011e024c02e81a7095e34fc12f8d58895f135425744799b4a354431a8e3f0cae1a0c42d885f23821e048f0809308f238440d38c0b1af513560a7822a898b36946a8864d19fa0b0c12383390521000e6ec800282fb04644404003801a0014001811902fa37c47008061110200b432d80d1000a013c0268ded1b3a132c07882a9108a1eb43da91ef100e13120bec119000a16e42d785a70b6a048c0be84d5238e2204007918c89ab196c00284d5099648cc078802d009e01341548da50c6a522a26ac65b00c2034401a92f110b621648cf91ef098b488422d84d709a64aaa0bec0051cb2132c440928f01e200b40268e2f0552369c97891c51089000e00681dd09aa0874433800302fa396432b84c525e218cc42d885f233e1e0497b808f0126143402c805d034e35fc0cd83671c2a06e48ee8d54898b00140ee81df1c5e10c4027802b116a0164262417d81a200140ef80610cb6481c047877d0ef61e048cf91c123de217c22d817d11761ebc71f88cf099e211415480f28f5f17a431987af23e122ee2f480d1009e013471f8db70c664e1c3d7c4a1269905f600284db25e2) (q (ReplayFast.packedGroup 6 0x10ac74d50af876e385281fc40b072e107a372c6e50dd61832818c1530dda0cca80bc66f0c5539be3718e6e8fdb0e1c6204323864e0c8c3f682b686430f7419050138db64ef438c4fc5864a0ada74dc06d25e6265a749c2ed07360f143ca47a1862e1e523b7c39701810c863cd87a10fd61f2419043af85da0edc20e4321875e0c8415b415188061c449208784829305240a8876e9d1f098c1754e85862e0f422cac6af0b293a0614e916d1cfb0b1c0268e798c8e0912737c223066139ae8b18e61a2f650ba641c153190537466e891629cbb183c37e4e598ba239569fa943c9ca301549a14e3f8c861bf271dd191066502de009801b016d38de16582c71c5f01349b4404b809a012c1a14c6f8e1631ba715c40d0b71387e31a822a9c37003c0b24cb387e232cc3a74e1585e20bb403c922e9c231c6c85f4d1184663442706c3f10df2176c3a745d98bb213442d885429c13378c02383429c030fa49134df98c8e190c1a44df598ee036c63a4df1843e08741764ded84c6519c03b82ee9bd3419c80b82b51ead378e1a18da70485377693182ba9bb3096c1774dd58e6e4a926e8c8850bde4f5a5fdc73517f5373617882eb0cee09c26e4c6db23061bea6e1c16f04920dca6dbcda725de0d0a6d9d1350ec536be44393ea9b4f0d0c328834685cb101c07e86b70bde12841724da587ca0ae4931874299670d143268cb28f970a2c1498073235d0b8e20387cb05c50b761ff91390fc60b743f54d5d9aba0ada6d0c6790e31153e38684fd0302153a6cec67b0e31366e2cf853c9aeb16cc2d2853c9a5f35d40218d2e9abb088c6ae4d8f8322519a6c5d245083d169e39983ef066e0b1c2d3833b0e9d0d763f1835c9b0f1d7435386d498df1c246374d83912e1d526bfc31106e535ee448874284bf097c1624d75808602da6b8c6850c5535be02180b89acb19ec03c826e9abb05141a14d598cda1c626aac50b0b75354644e88089a7f101ca174d3b8eb21adc63b4d3580e609c2699cf5d1dca046c7d24d2f803203b2695c293051601cc9244d2782ea0d8216ec2dd0ea5348e0af83489a3b08b41644d19872a350a68bc66b0c55344e1f894229a23056c1a146a98d520b1a684c5ef27ed3416037807703a50d661108caa85c70d641714d0180de02ea678c1db03aa01c405d42dd875e0b741af4ce983ba0c4c8a94ce18dce4f2a06dd46b0fea036a66cc223068509ce139828e99ab1bec1a344b98d1212e206dc5cd0d32036a669c025021d331e1c38b5e854b0f141db83cb054932fe0ab802a996f0c543704cb3868a0d1c028824299570c4c0154ca7894231da651c2ed18260bc2152d16f054a0f421fdc3fb07ee2d7a609c07904e13036116828c97f70c541e84ad595aa0d2a19bc3ef066d2fd603b811097d701cc1354ba5853a0fbc001915705890cde163833707a112e612b80b50521036e06d84b896ab1f249864b39845a16bc1a14b3782be1502582c23505252b5e15185b495ab0f141664aa5853a0b1a540c6bb0d7a18aa53ac65d20a129c61ee945a8c7b17848ac413d8c7a04f2530c06124190bce04e82f2943317bc8a0499d87de50824ccc065253120262f988088f0b100c3c242e980ea0ba24cbc06d27410906328824092f700fc98d496f80e2494a4b4c3e528d91c762ae871c91a7014c87c41a38866068a427c06b109d233e26d866105b21a3435c48c1a1621c8c39390ae88f3193423c48bb80aa4ce245ac3ed16a9220614293a690fb12549894867810248ea430c05524c113368e184cd0589202620487548f5f0fc40af86f9068d1e5612b92568f0b17ac9ec471f84b61af48c2465f99ee33d42dd4359a2721d4c1ac87ea8c130efc1d982c68b731d748d145b5881e4eca2d7c3c5076a08b416344d585da0bc4063940a87b70f6c9f544c58d520b2a257c22d052511e602682c3048d116602f929485d3120c8d242db80e204fc0de81a0831307740ef84c482ef156438d413d865a08aa050c515065a2ef204dc45904a1026603b8116810707d463a40038006020c174409387460a22041c0a1010601bc43040838142020c00283cb0782026c09e807500e6026404b82eb02ee10e427486c10126521c56a81f1160d05de0028083020a38ca09ec13d02ed026e050813d010600140bb83cb0b5e0f042da8075013601cc0388099012e0bac2b58baf15ae11e2050c13d000a02840bbc4af0011028616d813d010600142d785b500ea01cc050809f00de01c42b5818907820f2c1758a4d143228c452d817708f318246ba42db810637d404185b90012029c1e08073079601bc17584d508f201d42d785b500e215ac00282db0c12295404e8aa48c1335c416a8d1289ab01d42d785b500e215ac5268a75146a02744cc8a1c88f316e400480750b5e16d404180710ad60f0403983cb00de0bac05380050d82024ca4384d5050a2932049c3c100e60f2c03782eb00ea37c46e1809308f11356004807500de0f0403983cb05d6029ca4384d514de29d45388457256d16e609e84af0009135e45588d317ea2302041c4d7010601d4243813d1b05135e00182e99502001207fc1252061020e001800509ae182407f8083099a25a41d540ff827a182426b82e9000a0414257818900121c7c2dc80ff1be116e603880730cbe37346788d7f0cba16e238fc06f174a0eaa32fc07100e6) (ReplayFast.packedGroup 6 0xac47c74a7b980a301c11391eb094612842e783df007a4f2425a48219ef611b44108f8694df0ac47a14a6780e6011c13b80ba91970ac418384a2904320840248f74919347ac183c7d7060d208603980b90b0211347ba4771809202e42c0844c8d771b2c7b3455589ee13ac07886cb1ece2edc27b84eb01e21b2436286cb09e2155435d88c9025a196c030808501e2299c5508a9f14aa12841f1828d23861dc42e784b51ee2208474a87a5006207a2464c4eb09ee1b2c36480f11f111aee2388f888aab13dc27580f10d921b2c27886bb1ef619d490484610032003c8ed88c919f633e47be86010aa9232623988c90c0215d42268cef19da1552464c5f51ede33dc67a844d089e14a43a6c64f22791aee5db808509ee13ac07886c90d8a1b2c278812d1192232c5338a9f1f1e1a6455385d7234222d43a383b3076e0fc45488a7b05ee2954537828d0d761af41758adf0e9a4e5c799815315452ede27b84eb01e21b2c27892871ef613ac27b86cb01e23d9c27884eb09ee1b2c36286c901e23e240968471176e29545338a9f27ee09d47a28e950d3200d40188aa71e823cbc2eb93950e8d4fde042829323863e3c74a80351ee94f6623883aa8137197404d53d7806a18dc97b529f893246920d8c1b1253d4f3e28681669c5f0cec717527d806a196c93e928c887f161c27c850d087d151603880450a894f0e9e190f0a7970d3c94e53c39e1211bc86a47b980da0b5c2b887b906014ede1a7811525394ece03780b8a5db00bc97652dd80be023a90fc669243d0616258803b030a4b729d3c897110e2fda9d2c07306e54e862fa9418a73f4a949fe4e1b8036386a6c5c3eb1b154e3e2d48606a70f0fb43a451998ebe1d2a89ec5d30aea44f289dc5d10bf6466497f512386220e54a06506d87d64cb25b8c3ed0eba2dc2781c66f08c11ff61c587fc8bdb500c377913a83df10240f7426d9e0611cc238906c84d709b4135860f2245153e2f6854e89730e6c25c4e23a72e388a3d0c39b0f41322e2f28c8a9a13101c684413d807a04f21e5c3cb00061a541dc82ca9be317cc9db44d59be21352449c5eb1125227e201889ea66705bc999537f8806308218dc1dd06354c6e0fb820911c12ae60fb8209157142062ad8466a06f0d149ca83429f4b40dc7ce8fbf05ae3e9281bd04f210240da83cc5f920f1429e1d98376a13f083c98d450782ae141a83cccc3041e248a838c14503a1119e03f84669a6719f4315411f9a66047c76181291e453bc615386929ddf3bbc2368ef09e0741c423790789dfb427c23790a6809f013c2264ef7a6f23b8e77b8efd1e05252e7738ee108da3b8a4a2c60f08cd047e08f81231d6505961de83b3068905060a08164915f086c9bf42fb9296251417d88aea6bf0b5c9af5379a6f2432c23790e6a6ff087c1634efd88da3bf29bcc47108e64302993c64d0d59141e2839326a40b08349025377832a35fa95cd2b914654dd68e1844b0ed6193c1a4536d9c9e33dc65e8e6d259239a29b4c6430c8e0d129afc6630fa14d6e3228450a69b0e743b1404f80aa013a9a4c1f70bf248f41048a169aab08441008ab886270c4c1e483151aa94c4e10d931280af08cc02b5343889e00543155341809603ca99cc6170c4a1ab2998c64d27494c9e189935ea63b01242275317841e4c5a98dc1f7123d4c660ed81d902ae069298bc1f716194c4e10e8288999f083c667530b83ee083c1048ac2a60f192c2254cbf808a32fc05e52fd961a0e1c58552f589623012979c0090b754bbe54b86e715394ba603a804701754ac606e8a3e95ab011c6804a218bf2083c2ee82091441013e1f7804f00a62b5217ec2fd25614b9630d850aa56f1b9c59252ab8c8e4c3a03cc07700f235fa51ec20d041e28f25d6d2ab175932ae8b78cab07a14ac65918b3505f228ea5d6cbad256e2e7a827c2d905aa413a955d2b1255542061709080a5c3186c30786faa5b728c458682fb160d0bf617e8b1d05f628ca17ec2f705fa28d280ccf5d056a4062964c02f02523a521fbc3f706bd4ae6a358a48a56f0be45294cd59b4e3352955d2ab14994ac617e82fb1735288e34c83e514454aae17b8a4aa54b006c007816a8ffb0ff43fe942ea533189c30a8700a52f2cb40f88ae0a52b349c18592110fc91d068bd8740a51f0c2c90852258ca21bf28eed22523ba315a912c6e924494a2603792c8a4ff010c91a52638022003c0875261874208cc0548288a4a7176c8d0524587be172c9e7524184d62fac03e81d0a40f481ca1647a1831a1e8291dc20b03e62db2914c1f3167d21fe1cc80c08e0706040a84323832601bc0ec432186420c8c0f445d9a78621fc381886127721762912c6e718a540f6170903ca4430f541995217842e4b9c127520787c2061a8c4d189240d47de33c91f6a42b0e8ca325211852e0f743b2520d8b9a462a693c30b0706349a903c3e10e85479e307864d0f95479630d9288a3c30fcc1e851df84620b226b8c6871ae147763768c8ea38f1a9c71b8748a38b17bc5c547eda38a1fb462251c587160e1463051b586320dd28d1c30b0661467612b840f23090c6e39a831b07a1465601080ec991717ac2f78c8aa2af102ca28418b98d6061e18582dc800f062c0038186a2a708bc0548292a283086c10e828a9c77054c71d50f9808603b2858c3eb08450b7638582dc9d37)))) (q (q (ReplayFast.packedGroup 6 0xa0470e82771bae37ec0598d890e6a0b6c69882d500ca266412680950caa0d3c6118e8685b709dc1e683c328160bb49e540b38e6e01a49b883510ae219541268f751cfd019e53691ef022a0a0413b873707860f2467a806706e602cc32e846905b63612234d2b30cba11a46bc8d150c62365c1a9929d049e360416b8487272e3642318c37b1b0201b44cb921f0ae20b442a3928b1b2111a632e873705b701a49b8928104a215c47128e2905a2476a059c27707920f0c140806706e629b467a91ef079a1cd46b980b31e9e373c035884f08b637942a387210ce611a2059c2771ba6121c1d54067850a09dc1408a6d19ea18c442d919f00ce195432e82db1e9d019e13b828114da33d408a873500ce02cc959825104a60b441a78305180e19e4611c5670e41301e8f781150ae2094c1a7825105a21c6c39b854708b6308a182c34f14da04542b891ef05020c147148d211c4a502c70b88898e22487a182ca6d022a15c48f780951a723a74a058e63243e151c96b40b380ce09dc1408a6d19ea47bc0598dcf08b6151c44493c9060922261e683c308d30bb460393cb1a350c1613b82811e8502ce13b82811b8e02cc7a042db87920f0c13b828101660dd421980470e6e1cd42d285b3043646643158dcb0ca208d46f0897b1a920b6c0de813f0ab64c8a059c48325bd019e4448469111209dc1408a6d19ea045439b806700da02cc18282d71847476c72d430580da308c1dd83c3049e0d3c20e8415185606dc7278d570aba0b6a059c3cd0e6a0f0c16882ed049e19cc1a787210aba393a033c2770502308c4448001050a29b467a863110ba1f5442d919f079a0f0c6e780671a3602cc16882ed0ce646646e58c1b095a1054182830102560aa493c8ce28167373c1d580671a3602cc0894c2b985602d4571488984ee0a044448c231e8201b48f5c7271cc5308e70b806d1b8d222613b82811112308a39dc6e30d2a1cea444d1eb111247aca07936f1c51503e8f583531ce94f2e099811298470f241e1827705020dd45368cf5022a1cdc1e693cb05d6308ca0792b305ae4fdc69b540f8e6e346c16c93f71bbd4f2e1e483c304ee0a041ba83cd2796308c176940b89064e5a611c48318454f2e13b828114da33d439b82d12796379416b8e9d27ef19d435f53cb850247ac9b7c7271c3133d608a8cf51b8947ae243936e99eb37ac95d8d770e4e382c6fb837b0aba37cc9e5871a94db0a041428733100229b46fd8deb0e52381c32887271c1637dc8fc8def0fc218cc28692f70a6600fc6a64a6d90b20a0413b828507860f243188e1d1bae33d4729806d14da1c144288353012a0dd47348d890f820714408921f0a8e0b6c6af8e1d07760f0c20e8aeb882a06dc5754a6d850a09dc14088590c62375c67a8e530cd201b474391eb04a21f04408921f0a8e29b49e4c673271d29b66eb83cd07860bb473f85491a6201bc0998111018e33ec70e83bb07861074095841514d94e3e39a8716a56b183c38b51eb850a3a1c13b8dd70e6e0b4416b8e7f23b719cc35f51998e6e1cd410d84310ca618aa67ac28519ea3a1c1bd8e6899eb0a1413b82810866387439b873507860f2410d870506ea33d431586510e4a3a0a7bac2d10d7d33d66eb8353079a0f0c33a82ed1cfe0b5c61184871cd118c639b85b7079e16b42d2821b0c6210cc7a4865323ee33d27a4cf491b8e384c32e928c9e9310cc39b85b70e6a0f3c2d685a504363d248fb862b0cea3dd47bdc7271c8d3dd69788f718e4e3a727a6ce8d25e238f27a4c64d0ca23d2432e87291bc13d2682887291d2118c6023821b0c623d247a64f559cae1b447324f4d9e9a3d3e32d865d1b9d3d36828928d1c7a1b0c7254f498e6e1cd410d84310ca618ac3398cf49e87371c7a0c7271bc933d667a8e191c5247e4799c7231c4d33d63948cf51e5f1c9c73a4cf5a3f21c9c75146318c62385c72d92f10e5238c472f91f91c9d18c632d863120a23a343688e9e8c63196c97886830c5a18bc3188cf51e5b38f43688e4a99eb1cdc39a83c3079210c4315867f19ea01b42b887c11022487c2a3871b06e633e424981c5089e13ac2c64d0d820a388267cc1051cd933d66f091f91ba533b66038d291a36203c69b4c07a3de04549598ddf259a373a602ce531c7211bc6604bb78c6618c47214aa78cd22664410c85309451dc61f691988aab13ac27b86cb0d9203c42aa8f888d774ad425145558aaa13dc27580f10d963aec27b84eb01e21b2436286cb09e2482c41086bb1f1e03c43b8862f1ef63d54036809b05a2044a3b8c06f0ee22a8a3ebc7d706012a7e15891ea94f73ddc2368f6e8ee3470c024844f089a4cec3b880b90c9e174c14581c9271e14fa35dc82109e2482c27b84eb01e21aec36286cb14f63cb47c7920b1546470c54f8f4895473dec2368f74954304949a84a9fa4160ac47bd846d153e3d3495982d501ff03fc3de4a9f8092113c22686110ba6343c6868f870bfa1dc429185bb003212aa53dc4f709d603c42788aa10c6a2a8c32e8a9f0d063c9c42d82b1238229ea551c6351ea63d3c158865b00c629ea550c4eb09e22a847a98f271e8a2a7c8e186331ee12a863178aa11e9e3c8454fc065153d2a86796862f00ce3d5454fc2d501352086278920b09ee13ac07886bb0d8a1b2c53388211ef63d2432d80f10c6a1a0c42d91c114f6) (ReplayFast.packedGroup 6 0x37ec73f85710f821e04a1b8e3928a300d47ba54379bae017c6fd8e7f0ae21f04a16c78125da33ec86e8e68a8470ce4430524d80ee00bc0188cfb249a357aa07c24f0506019c6eb8dfb079a0f0c235940f1c723014734942105da39fc16b8dd70cc610a41e183c908c6068c6c4837d1d0e0d6c61287070d623a2490b86370da239eaa10c737079a0f0c33a939705d61afaa07c46b049e0a0c3298ff91cd214c49c5940b9abe078467d5283a1ba1e441654f75825a4b7229cc6531eea14e467d4f75879a0eec068897d059506ee0dd809093871cd438b87190a8e0d3c941424f849e019c148424f8d0a093a4cac7091d4d093e10d8647202e3dd44ca824f0e6e1cd48cc862b138644ce3698e648f9f20242f987ce93870f0c1e4940b006a11bca07837522660f241e183750d121c2c4e151339c163794334868913860e248998ea705ae1b1c74e540fa81611bc39a87170e32151c2ae834f1ba64a0e941921ea8171b4c7254f759eea019c9e48cc0a797157438b53c98da6334280bc7370e6a10cc80b41a1827e07040d0538f8e6e16dc1e785ad0b4a391c718843323ed4e363948e72a64706e46ad528b8ca61cd43998f40a4f31ca466552658e4e33328d6c7330e464dbc713852f25c126564ca8e1323323dd43428e1c932b019c1488067196246b470b846f0436191c3428deb1b8e1cdc1e68735078618ac93282ed1c4a0b5c3448994a4cb1b1c71651ad8e6e1cd410d84331eea387432390169eeb019c34082909e871c947418e691e8314bc37d4f339c9e38d473886752331110e23984429ad310cc39b8735043618ac3288d691e821c842ac87350b5a16cc38c856c9ad31cd474387210ab239a2686c47108e638c267ace6908e232f2127c06705221a141274aeb86b6152c67a49ef9c9611bc668424f84360f241e1837300ce0a4432380b30e6e1cd48cc862b052216b42d984330ae60f241e183730d12093c4f78aeb199a398c2378e4695d7272c1a9835b1af127be6548dcf08de372a4e5c7091395093e2d685b3086615cc1e483c306e6270c4f787111c5237941a88d96835b32f4727846f1c6902ce39a8d5880cf09dc140806708d602cc1278aeb278e06b41e483c306e616b42d981b18ad61c6a0d6c46b008e0eec1e4837b1e66194c7fc91f90a620d1c123837b1e6614c48fc8f4f07920f0c1b9846b079a0eec38d8547035a343434a81b0835b1ca46f08d69035a364a799cf4f07920f0c1b98f3308da35f46e58e130e6a1ccc39487190e36390c30785470df606b42998d529e673d3c1e483c306e61cd43998e171b9e360438d8547035a355c39487191cbe183c631c5330df52bae059806705022bac16d8f331e86318c3938e1698c711b46314f439cc611b47234f33a3f23ccc7148f418e523a8a799c7271e652bae127806708d616b42d98aeb1e5f15b49824cf585ae309a631ce470e4e384a575c07500ce11ac140804715d602e41e183bb083a11ac6118c2b8af64c12611ca3d2476291c0fa8a9a95d70a0457580b298434c2c9328c0783e2081c5b64aeb87760f0c20e84f7249629b671687271d4d093e033846b049e29b42ad93ac94db0a04033846b049e4b7c16d80b28c6313ac92586d4849f0f3413b83c3008e0a0403380b3049e29b48cc85ad0b6618c42b4867305da11ac329844f086201c42db83bb043604149c582cb048e13bc05c85070056044c067463188d6011c1278a6d1ff2202c298863094db01c41dd83c307920c140e2855d06ea10748d68aeb08da385c6f98dcf1cc629b46ab4aeb87760f0c20e83c906ea391c6e58e131bde354c536c35315d5093e1e183c9049e0dd416d81c5033d18c62358047079a0eec1e48653089e47e41a3824701d211a608282ca85b73cbc70c424f849e0c148cc82db1bed0c16727846d1c690b6e30786731c9e0f341e182ed08d60eec2368dd31c3239c471a82d7020a4e2c67c841d059633dc20a82b317d1093e7a7846b008e202c08c82db1c2e37cc6e7938f0ce6396c16b871b069e093c9c687bc85b711ac39a846d0e2e011c40581c50c1e163416d80471016046409984ed2386372c709937d1a490b6e6f784ed089d06c69c582ca8167019c1408277050a38746eb80b303620b6c1a783531d0e11a438d42db860a3a243658dfb1bae0f341e182ed1cfe0b5c16d43059bae394c334806d008e0f0c1e483750c6219cc73f8dfb1c3a11ac20a83050232202c73446318e6a1c5c234c55d1cd10c1616b87d083630a1413b8dd70166394c1408e1d07860f241b98d8910920d443df87e91bf6387439a83bb07861ccc20e84150362318c18f86e9244a3a0a059c2851bf609dc6eb806708d60a04059830505ae0b5473f93971a610c166eb8e1d1b120d441e483c306e611ac1e68305272e0bb416d43059bae38746c4835107920f0c1b983cd08d102ce14282771bae0a0470e806708d60f341e183c925be3a1c1ba835301660c14234c2eb05b737ec70e83bb07860b6a182c0b3050a09dc6eb82811c3a019c23592df1d0e0d4c1e483c306ea37ec1e683bb28160bb416dc41d082a3082059c2851bf609dc6eb82d705aa39fca058d3080cf0a1403380b305b6394a059c067050a29b408a82811c3a09dc6eb8dfb016636248f7806d0cd2265c94e921f0ae22664168834f060a151c9458e7e85b7019c1428a6d022a)) (q (ReplayFast.packedGroup 6 0x1e0e02a827900ce0934660827507760f24235846d196a32f4127c7831ff1093622a805504ea09e403383bb07920934127846b180a3fe473487838a5e14c41a38f3289b30eec1e184798c0a107492544418d963a22127c05504f2093439b8735049e195433286611d0e39fc38c82570d7d093e02a827904ea093470e8061049e19443298e831c721c9401a8e871cd204fc2a3855d0cb24a446c4424f80aa09e413a824d1c3a018422a87350b5a16cc1278e39006a110474187251d0e04fc2a3865910261e0c04892130aba06cc6c44441806a015413c82751c3a1cdc39a8733244a1bec11683410a1a357c0dc80910efa467c9eb84411cf612b4356424f80aa09e413a8e1d0e6a1ccc8cc867b1e863a1a126c055049a466433d824f0e521c9c73a928b1d45093e02a824d233219ec13a91ad1c510936238865b00c2015413a824d049e37ac7098e2708f208cc116928d099f00d442d885f233e1e0460d808f095a0464094812319d6493c690424f849a015412784cf1ce613640d98d930e4e3a8c38ec55d027d1366238806124f9133e03080550e6a1ccc32884790682133c221877d233e1bec28682c2899f06e40d98d5b1a821c743938d6a88f31cd43999224849f0934721824f034e06e40d98e351aa635f429987b6849f093472184710cb6018423c824f0cb111e640988110f06217c048939920a200c46778e3d1aa60d0423c424f8a8e0154238824f1afa3dec39a867b06e21c82127c5470e6a213c9758e46849b015413a824d0e52384a126c05504ea11c4030803509b2217c3c0808f0e5204b46f5413f8e6a4baa02ac067049e093402a8ca9099e372c239867f1e9e4a3442d919f00aa09340338ca9099e372c239824f0cfe373c6e988731bc225ec6a48051058614340e6833902d204fc6b9806110be1e040d784428f230144788467f9ba621cc6f086670e463792333c73504a1133e02a824f049a133c6e785ad0862086c32985a50e6e16dc1e791f71bca21cc318c7231bc1133e02a824d1b8a019c6548dd30ca6122c9c58dfd19c64b246ed41bf8e6a36820bbc46d12f501560df8859022a019c1278055195a09344398ccb0e46333465e8177069e0dac9348ca082ef1cd40bb917f19724d5c66441bf80ce093c02a8733037e32d465e8cd10c0a4d3479941bf80ce0154126865d037e332c65e87350e463334946846d1972094633c85590e2d06fe439824e80ab093c439824d037e045442c805508e22fd4126805508e206fc08a88590cba093c43982512726381a128c24d037e1f043c0811510b201542388811243e151c02f92ed14ea16dc2d685a50b6609447998e6d08f2197a128d19908aa093412782830726133c38d87230cfe1b140614055837e045442c824d049e0154128865d1c6a11cc94642c38c6611cc95442518e6a1ccc333825112fa393a128c25108d611dc53a8e5684a3194c1e683bb0b4a16cc7fc938b0a7e0b2ca114055849a093c141887304a201548cc8f3309161e441ce91c30c625084339936c84a71c8c0614251849e21cc0df811510b21f043c087bb233e017c12687370e660944235847f1be638c49768a75006a306c6798e57095a193416186ac84a32edc128803508e64aa4221808f0a1a069c2c78605025a383a128c7331c62390c3918e4b1c8e18140bb83970ec506fe02f824d049e06fc235847308e2094443991cd046a094c6f78e310ae23dd2129c4310cba017c129834f0e6a086c9018571250650848bf936d9cbe4cbe3918e62a5071cdc2db83cf0b5a169474c8e5b23ee49363918e9ca4071cdc2db83cf0b5a16946f98e0723ee480a8e6d1cd1e6637ba8e6c5711e6638c47bad4211c813cce4308d0b80aa0f341dd928284a337dc2b88f32837f093c39a87330cce093c126825111122fd442f878128a2017c127824d04a2222442f878125da21648f7857125661974129834f08b20b447208d2519de031c68592811afa01dc7ba8e31243e4cbc2a38119037e023c0188d529eeb1cdc9fb4d0b9c821cdc8ed8e4697eb2edc32e86829113197402f8def10e6381c9c9863310b6217c8cf8781255225ec221850d1a9a069c028833902d204fc0d78d7690e71cd4399866684a30934127825110e6197439a87332726199c703487390be1e0402f888910e6049c6734889811e00bc6738873a1ba37da267c6530e6e1ccc19d822d1d22341c26786ac8f2701dc8e6466786764892128c05f0ae20934959919908b20b44128885f0f024bb433386750ce61e4c6948e6319e64a0409880c717ea36023c9d199049a197402f857104a2216442f878125da199c339867523de094c127828300ce487c362879321ba1c346854793a56639d49b68d2d250204c406387931b09199e68190dd1ce1094602f857123320154126824f050629d412886731d1a1e44738425194ea017c2b891990cce19d41284667a33219fc4be8e8c84a3466433f86cb0d8a29d474b424d849e0a0c033821b1bf633046eb940f286e094421880552332195433a86731ca63a1c4288d890cce1f044398d31249a0932333c05f28590946127828300ce330471c8035286e503c6eb8dfb049a1f043c08f74849b017c39b824d1d0e199c128825305a21afc33a8e531112204c3c18f74849b1cdc39a867322fe1afc1a782d1049950dea07824f0506019c6608dd700be) (q (ReplayFast.packedGroup 6 0x19340bd8e53060a0794a1980be83cb01cc0388d811b9e01bc69483c30792025c0e7838f1c2d05ee02a81611ca2011c73c813900de01c4039846b0a7204d405f817b0fd235f20bdc3c3079a0bac2368dfb1a62375c73482d5039e1b5a0b0c13900de01c4039823708d601541e683bb02c202fc09a817b03ca11b43db87e908d222ea3f4c3c3079a0bac6e58d25239637ba3c1c0550f051ede02a8d851afa1e0e68588ba83cb08dc09c806f00e601c40b0805508d602fc09a83cd003e0eec0f28d8911021b3c16541e582f616b439b87350b66086c3c18dd71a36191c315866d0cd615cc6f281e51bbd1e0e0bd83c3079a0bac39b87350b5a0f242d9821b0f0634c468f86470c5619b4335837d0ae634e45758d368f071cdc39a821b03d61e0c16a82e11bf6380c3238d168f070f0c1e682eb00aa2c1a0bdc3c3079a0bac02a8d291b9e36048e58df282c30f0c09c806f00e201cc00f82370e6e0f3439a83c90436025c0b08d291b9e36040bd8e530c8e18ac1758df30cda0b541be8e6306b6309453580fb166505ee09c8071046e36040398dcf00de34a404b805507860f241c78e17039e05ea1c7c37f06a20dcc5288b0b01f62f1a0b0c139012e069c18f83c300e201cc02a83c902c211b43db837f06e61fa41c783bb079236143c18d7c8fd30eec1e48dd31b961e0e0e58782871f0d4495d8a5116161efc3f481ff071d1ede1dd83c902f6073c0e58e130f0747e41a3417b846e11ac2d285b3060a38647fc842502f5058609c8097078601bc2d6807100e608dc02a83cd079216cc17587830f6e19b4335837d0ae626045d88e031a3e37140b08d7697630f0c1e4837d193235cc6c88d1505aa136c5d84c999942346c6908c991a7132866508dc71bca377c2a5835505b2309a650c1611c4a3a7464cc54b266526062d685a5039e0e7c369860718451ede1e183cd05d634c46fd8dd71b120b5436b839f03d64b6a36bcd891bae0f0c1e486d71c391e0e1e183cd027201bc03982eb012e007c02a87370e6a086c3158647047637ec8b88bac8273011c11b846b00aa0f341dd8139086218541218245234a0b2c3c183050d9e39a23c1c46b017a0f0c05d861d22e204cc8d283bb079249ec96a81cf0f6e1b4493b8e890f0611b467981e11aad1e0e2188d251bde384c6be81eb082a248a09cc46b00aa011c05d83cd0b6e04e4128d1a5130104e602a804708d602f405d82370e6e0f342db8735077616b41e185a5079216cc10d802b027209448d281330a7232fc0a181c3031a38246d38dcd059618ac9208105060a393c7348df70cbe38d46968dd30cd6413c01d80c5042e3a6a29cc055079a0eec11f82450c9a0b2a128d27b25aa050a11bc237049e094471c824f00aa14e445d4251846e015412888bb23321e0c3938723235a21cc6858e728f0716b4219821b0b4a1cdc2db83cf0ca647dc02a88bb1a1639d2128c7351c6a1ac41288e468d631c9c3918e1310e6390a22fc7231d3109363918cca846f10cc39b83cd0b6e1cd41e785ad078616941e4821b085208dc31984730f0620448fb862b0caa19d4126805900fe01ec03a845f19420df417a8c9919523334664835b05c2085c6138c2504aa1ac438792e6849b08dc239821b0f0620442358ce319521cd439b84330c5619d42d685a50b6e0f3c8fb8ccd197a01541e183c908c632841be835b199232a41e683c305da09346564ce384361cd439b84330c5619d44088055079a16dc1e485b3008e4ba412182a912fa49ec96a8143005651144c0c133019d25f608c8e71026634b46fb8dd300ca0bfa3dbd2d5039e0d1a3c1c23708e611ac36cc6510c9a183c3198429069a4d8c02c807f010201d46508ca9197a33146658c990cba5084664868d05c21b643338ccc8db3085c36c835b0c1a1f0c12a44cf886601541e685b70776086c17480bd019e0b2c0158507047d08de127823684eb09141e685b7079216cc0998135019e00ac65f814324f639a2127c21b0c8e405a11bc46b00aa0f341e18e690cce3a1c2318d89046e4b146eb835b284239fc6fd82ed049b0b5c5d542378cce0f0c1e4928706f9019e962898110cd015602a823708d64a1c11b824d00aa09e40338cb91ca611cc727824f1c6108de26787b700aa09e412682371ca609d470b878312e6396c4be92f092e71b2c732477f93ae13d446344cf846e09346f9812d0f0508de3c1805504ea09e410d88110ca2133c11b460b80ba06cc22144cf899e04b46fd44cf825a133a11bc21b00aa2044328827504f208dc6fd84cf9bd61ca470342378436015440882370462194433e87b70f0609d413c8ce3099e015413c89731cd1133e040860b1af2017426792f11c4a1dfc70c460b8e52364c305878110be4bc474c877f1ce5338e8dd8e6917eb4e3470c47b797ea093402a827504f2086c7188e131c72204432887b697eb093402a827504f2086c3299199102219ec70b91eb1ca525f642f87811f19204639b8735086634ca3dbc7291c851e0e126805504ea09e403387370e6a086c6608cb1197210cc33e88110c55093612680670f6e32d43c1805504f2330432d827519621cd4399897d0e52332c91286fb068214349658c9c92fb015413c8067049a330413a8cb11023194493c47b780aa09e4033824d198209d465891990cf64992127c05504ea0eec1e4848b049d) (ReplayFast.packedGroup 6 0xeec1e182ed03761b441658ddb05d20b5c22c8cc4837703a402a8de705ae11645d7848319a104e639b8733264d02de3738bd8807f01cc99b8367026637345f54001816e000401f81390e52386209cc03f000202dc0dd81388383134c41f41bb816e136209cc7291c5900fe10882f51d0e39a471c80b701d21cd401f860f0e2e151c2ae8d890272220c660413980d638740748035036602443bd91ef08b619842208e7e807f084417a8e87016e38747348e39000203a402a87370e6a086c01f8051027219ec38e813f0c5605f46c48539198206cc0b4c9510afa239209cce1d01d201541e183c91bae04e466084990fd236241b99372827301b401a89c30ce639fc2a48d3102721dec0dd4139822a47bc424929d243e36241a7854703821e4a01fce1d1c721b8c02a83bb0b4a0f242d983470a86357c19585151779000600082f5016e39a474187330ca21cd41088e870df604e473d922500aa444c71c80e91bf614346af803f0c6e4bdc40287d5100247bc1dd83c91d12181492586cb082639fc0c292cd19f634c46db82a906020b4416b8d651bad04e63688e8880030004319862f1e59000605b821101d205a442d885910be467c8f78781027200047138e4305f6220c66542fb8cb600d4954860b0cb229848f884fd0bd212842e3883a800347bc05b821101d2015410d8651222600047238e131aa60bec24c8cb50373018401881b901210bee8f781150e6e1cd44a8862b0cf619cc6e58e4124461adc4cb400180aa444c328865b01d21cd439986fb0a1a4bdc1618001005a00fc01d845b0486327466b8547093233f409a843f0b0216220b4c65b12bd02de10882f501d221cc05b8e831d46196c5db816910b21a0a0b4c1071bc201b432d873523de116c2a387170ce63a644078e06816f02dc10882f502d23a1c7238177199a00d475386d11c1618ec061417781d2220a0b4c0b705ea03a402a810702d2375c0bb862d1abd05de17d8e3882d3041c074865b02ee372c1d481691a910ea60bb81071b9601542ee8339039a4ee432685891bb632a46e280350c75041e39a867b020d05de4398bb701d201541d486cb084a199440789c31c82183c0bb85dd1acd199607480551bde05dc6a6862d8bba183c4e144258cb64d521d4c87301d20ea4212921f0a8e1c6c1a7862d25391096212880c8c5b1eec212d19f0f6d0bee4bd8801022a47bc21286550cf619cc6eb8e7f00da487c911854705f61c6a212c7350e2e1c642a38369243e375a1d4c0e900aa177419c81cd0c1e0ea41b484248b13126411b80be884b270c6f340b785ea1154734865b016d0bee1a786b704a902de4398e731c6a39a407480b702d2356c07480550b4a1ccc2d99113067214ec73982df97b22f4c3778bba816f38d473480e900aa16942d984f5093e109429d8e73016e356c0b4c515259502de0238339039202dc0b4421185ea115410884c505be39a417d849e85bf131410882f510e6126416f824d19810b7e10884c5130213c433282f501d2015401a82df0bba0734316864d0b12257c42d8859233e47bc954884f0a1a1e446c68d770c7704b474a458980aa177431681cd0e0a115407485ad0b6616242b98d89109e20348cf9325255116264398e8300aa17743078339039a446431d8dd710024edc1d442df842213144c0887309e2199417a80e90b4a16cc2a182df1d06357c4bd880123de213c32c8d890a8e071c2c442df806a018433280e90c66257c42f878105be110a4afc0e90d0518ee31d80e912f64aa46af850d0f21084617a821126de39a209cce730ca204e2108c21105ea13647444211930218cc332842b01d20154946885b10b2217c8f78781109e1c9c6bc87e91962018401a86590886023c108870f1c5a1b4436586051c4238944af868d10a9260617a86b11c710bee21282fa8fd3011c24c927a8f6f3a9472581771ad9177602893908a7312640e580bc883f3a243918ea485f71c8c73942f5898a13d4262849705ea191c07482fb027238d4739841f1ab644a43928e18883f1994030897b100247bc384845a85f7131424b85b30c8e115402a8737079a1cd41dd85ad0786086c29c866d0e321c5c909862b28b21b24369836b05da107c17d8df68a731b4c753413980aa1cd439991130271131607483aa871f0b5c5d742f58d9e4f24323845500aa1cdc1e687350b5a0f0c2d980470936220473c86c9046e2b5405f80bb00e2299c17a817d0da619b42b989811762383a11bc3cd077650ca09ccd750df503a6235813901d20e3c8e184c5046e44cc074438f81d214e424e838e8a7303a411b9133027203a4262c6d313dd11a665c8e5b1be6017c09682fe871f01542db85a5071e22ec36784d0871f0f341dd84c481d303a409c823708d630147298ff919ea4374298940a83cb07846af40e9827208dc2358055077606b47288ff901d207942388e4f0a5e15dc72f91230e364cba0f2c1ad077632f429785771996448c38d8723199903a611b813901d2079465e860519a107962388e4f0c0a39920d6cd0d197211b465a40e981d205ee91e9349193628b20b0c5dd144228b41038a9a81d308dc09c846b00aa0f341dd8161035a22ec8e180e91bfa0b2a0b0c13902c211c423687831969058611b8139197211cc3c18e30827308dc2358055079a0eec023813902c239e411f8e51048a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42dc3d681152566410c7f4827104de06f41a782d10016401a21fc61d003e10c486590291efa3eec15793ab154e1ec482587d504de0b446d5890a886b40a41589100884b0abc7bf43cf88d6187430a868a87530ac4410857086cb41bc237907686c710c4219836326f21b4c9e1436386c61b4c1b2436988ae27721b2c43308623b8a1b1c43308624f0a181c435086e17fc30185ba85f701b416b88710ae10bd618883ef288d0b7e1ca937684eb44e4684426d8ba250ec5fb424f9a122812121c6e7227509061f48422847f1b3c164423d86ca0d8a11dc4151541085603992d28123046c046405d80ba024204dc65b0232011c11d8ba108d604d40998f6f20de3ed410a90430136427420a823d266208fc12190cd0c1e0acc69a9135173d026e7da845526ba200c80390d30ade07ac04d423d808e01cc05e8fb520de0dfc20a823d200e07ac58683eb26024cb45f5423da3621c9c8694215818a011c16a92b322c21ef40f587d5200e08549ae90cd213a2dec20a939c847741bc140909d04ee410c08c813326fa3ed2048c0330366024211bc31f0df9084627f8d9b2831073609681251d850616136894a82ef1be489141398c921d1492e40e985660bfa05bc53d287214fa04dc54b162d023e80481eb1f6d019e8cd85fa80ab4c5c64f403599862f9a018c5d70ee1000602a80011176023c02a8067222600d46ad80011ca20cec70c91990caa03a48e1848f091a11dc65e8e691c9e4c8c018806101221e0442f86830c5e39b43688e76811f0f341dd84c9098e0b2a033c03500aa000432985a50b66019c2ee853f1ff2139c2294067806a386400084c5091a00d49c68e69006b1e0c000402d94da3a22000c035000200b47298001226500b6127803500ce39fc71c802d0c6e03a402a83cd078637ec0c28cfb011e026c3d9808123d20bc204dcdfb1cfe0f341e18dd705da0b5c36b84631cd1023e01a824f1bf6019c73f80e900aa0f341e1808f1bae0bb416b8baf08fe39a2033c035049e110201ac03500ce39043658e4a80cf00d4033809b027233243658cd08137000465c81771c9d019e01a8067000225cc72d4067806a00b431780e900aa019c439809b1d321ccc0e68ddf14ea216c738919f08fe02dc9eb41cda58a0da4926409b8e6e19d435f82d1011e03a433f805f0135019e01a81cd08fe06ec23f868101d201541e183c91c4a08448dd806706e636445e283551ad1084633c8f70839b00d473886cb1ced00d6016862f01d201543468657006a073410882371bde32b46f5842904761a0c42f87810c1635dc6fb847f0ab6253496f8bd510aa1c3c705423b8cae18bc0749352846f08440e680e9195a023c4448dc4842300046f941cd800237cc09cc0e9027100d6016869500aa073401a804700ea120c9748133046e133c4a28242806b073432b802d0c5e03a401a8cb50d06216408a82111b9619f404091b708fe38d2108c2d708b1023e02a85ad0b6619f496280810a560da48db91a908fe15b201ac1cd005a18bc0748055030a084401a8c951c5e332c047919f10b64bc2047c0e900aa25ec64e85dd197a11fc36c403581d218bc0c286af0d2a0154399803525e2216c42e885f233e1f543c08c1b011e03a402a83cd07760b2c1208d0712f6335c19c93b8842300b4074862f030a0734978885f0f02084464a8ceb0c16336c2318cf6842303a4978885910d2073432b802d0d1a01541e683c3042208f435c823b08fe32f211ec2d105ae1ecc65442118e660154074802d25e221743ea885b233e00d460d86af039a217c3c0808f811e04b4108423b8d5e1adc94382ed175d084652f869914b21adc181408f879a0f0c08c813125ba023c178805b0f66346a0e6c02d0d5e18bc00080e91c62061467992f110b6216442f919f0f02084465c803527ae073411d81190262023c02d8d28839b03a402a8e2f1cbe25ec7278d57039a0ce49e7423b80aa0eec1e18e17083a10540968a5284230004016862f01d20154108929f1c9d0846037807319d900b6000802d1ea900ee3918e5e805b03a402a87370e6a086c219824f005a38e473d8cfd0c9a33ec408862b1bf600ec6eb86550cea39fc16b82111982011c03a848304ea4ba2108c12900be4d3a016c4330e6e1cd410d802d0cea18ac32686cb1d2d06ee94394208273120c1d5402d847606ec09c8dff0422463c016413981d2015411e8e8d19fa4cc409c8d031992139c277812914a908f6074805525e2216c42f919f0f0200b411e8035007633141748cfe847b00b431980e900aa4bdc11e8243047e183c3288e9112f6358c736833908fe46ec71086d90c16363211ec0e9008e01440268cc51ac633fc0a69398805b03a402a8b7b027200b46df423b8002086c71e864d0d624e3a0ddc43301d21cdc2db83cf0b5a169410d81bb1e9a4bc4326881123ee3d2474e887308bd084607492f11c0506ee0dd8dff0da2383a0ddc859022a10cc39b85b7079e16b42d2821b03763a34326881123ee377c74e92811b22118c73841bb90b6467c319843301d2015439b83cd0b6e1cd41e783bb0b5a1694399821b037619e48fb94630ca208ec1658e9105d233149548e6d0a1a11fc16f41bb90b204540dd843300aa0f3439a83bb0b5a0f0c2d9821b0f6619f496280811022518c11e928723520b2c26a847f032e15b20ddc055079a) (ReplayFast.packedGroup 6 0x19640b49387227e176c94c41698c2a189c37e801701820e8c122861d07321c6420981a7086205a4358868b13a91ac621886e9135e1a2e385820d0186439484c88cb206905a630e86270e3210cc218911f21c643fc898846d0db205a488a46598d921b2c358868b0cb2083c4d889eb0e8b1794332468b8d16083c00b802501e610cc21889db12ee083406e877f15463e2238ecefb0e3a3c02358c4ef0d611d063a08c088e3b11b4786470f9282255425e89668e07231c10288f28db31c2c4e546d780020b1a35cc001079a0eec16346b183ee1ac21b4c9e306d2275a358c20d11551a2e1f985af0d4e494c94c467f8aee2cda127c24f124e243c25e893c8ccb17ec9f9884c8cb3170c2e089fe849f178c2f3892a806b00d412789e8806b104c01a46558b961bb48ad45af87e61a9c3a445898b123bf4779424f849e16bc04d45398bb610de3ae86a7227d0c1e15781e8849f093ca328a14860745ec604424f860e26fc2e88303134e462c4429139049d0c0e21b8307137e0c0c30a8029002e189c32a8a150dfa1ba47fe853902c5195621b93fa8ca71a9c552443792c60c1c329830713a2103430e86270e321c2c21b83a3013510de20e83ed086d194e2068615002e0e5c12b841d26020edc12382ed0d8e0a2a183c3e912c60e7491389630c76258c183839d0c3a007c89a91af013602bc36982908c931d7442043038606026a31dc39d018118b61c8932a89d30fa42744303860600d22c4ceef08e211cc84d43038b1205141818307142a1874014801f0c4e16bc4b180af03a218b44e887190e1610dc1f49171077a06942bb8cd48c5b423c0ca89bf141e24dc305c7090bbb45e440445af8746258a2c4c75d0a734f344b14437942a185431389bf0dfa1ba41c290bc860700d421b8937028a1854313843106060c7c0a98a090dfa1502181c00b13e226fc1cf8302886f051421b8a0902a6002c4f889370a720c0e18180b103b514e64df839f006910de21884370a57176c29e45158b5e2672274c31107220d1a26dc40b06e5128e2518923040e2382269c69921bd133e38b89948997132c10689788997235c0fb88aa898b47642fd44a383ea07c4479448d850a091223bc01f002e48cc004445f88be049c0968f6088bf3ba40958eb688b304740908eb688a73b1c0938f26888346346b08c93192d10fe2788362886b0c2c38143cf8bea15aa1b1c00b07550c1e49b830383e6235a180c5f506d2278a13bcbed118d03fe10581f51155023e31c8a9e801709dc005836301fe0a14816808f060601b4180827701fe0c1c21890d5221e08ec3d681150ae21b24888430384ee0d8c00580ff04fe414a180d08504ef1b4c07f423b8562128a07fc307011e002c1b18431087e03fc8658fbb220218dc18086cb220641f4330868d09b60b6446782fb079e21ac825843d238209dc54f902881ff10fc183808f086211b47da90cd20de10d4218808f08da002c1b1865b087e3ed418390cd0c5e1104811845301fe410c13d909d047610cc27486150c4e1ec4113831f0652434486a86fd060609eca32803481ff10c483782d501fe2662229c08f08da10c41b1800b087e3ed418390cd0882408c158906e8883196c13b906f208626643de843590da233c21a90ce887f007c1b1813319a510d636590d4879f440434682fb0d72412c435827710c610d434d42fb8cc20bea1d4c9db0876277a183c6cf0da20c06884808f08da10c486a423b886610c41828e6881374c6c481408f886610c486083630016023c823827f21ce09dc812863f008241dc13d90a5002e009411d809b216e211454f8f7705520c0204dc43321e210cc1b184312182002c047904704f6429483b8277204a09fc873846b04761ec4432863f1c9e393436586d1060643ac87482b1013508ee08c81351eee10541578307216d023e219800b06c611ac00f8017011e40941e790a5050e41dc873865d075202e409981351f6e3ddc11d8998875310cc83b84312182070c804806921e21b2c36890eb075243a21e7c433011e002c83b837f08664094124843121820a2c20a863f00821b2436790eb21d20b5c15887d7153d0c0607784cb21d108ee42990b6811f10cc0058363050a439c83b8281214a11ac047843321ce41dc8528615002e08ec7db8301048e10cc8529077082a393c72690f10606007c01281111c02231c10689e8860310cc852907721ce105421890c10c66393c72682a921e21b2c368830321d643a416b83010fa6218c04dc69b095a13e2047c13304763eda005c46b0c3a1854345800b002e007c2358363017610c404783cf0136432a1e7c363002e007c23580bb0862023c09991a50016000430a861d086613a49a283cf017a0464236904b1efa19a47dd80c522c207849e081bd1fdd023e00b800b0002007c30a861d086210cc2749345079e0d8c23580bd0176046487390470cba46940998f771f6e07840628feb22c206f404743cf886610c41e7844120ed002e235861d0c2a10cc21f800b0d16439a005c433087e409400b801f06c611ac05e81a70176046430e91a502663ddc83b8fb7216e1eb408a92b3208e0784138826f1fd60d3c16881bd0016402221fc431087e0f3c220d07d08da41ba21fc46b0c3a18543458017003e0d8c23580bd034e02ec08c861d086610c48d28133087e11b453d90231f6a)) (q (ReplayFast.packedGroup 6 0x234c298860f0c961dac74b84ad0102343c01c82b504520d343d88d3d0f12037c707408180ba39dc298934a80fb108c61040778002370401e87350e6608ac09e831f24b23a9202ec3ab1c9639dc01680011b820174744847319a201d40e7920b1d3e018c68784650cfa379c70782d702561382031c1351add01760008dc11c96010473b926f1b32017466884810d9e34f474b8e0f04761ed43c081af274501763378e4b1cee00b40008dc1077616941e485b300ea0a1c96a92771ada0d2c7528543014101663338e76805b00b4716805901663a9c3928ea50c4639da02cce2d00021cd41dd873307923a243948a6d1cee3a9438c8dc90c1e0dea016c077005a399443380591d1229b42ac8e7680b301dc0168e650cfa01641e183c91cee14d48408376805b002c03b821d005a38b40008dc10e6e0f3439a83bb0792017474486710c56190c322864126d23a944f78e971c1e0b1c19482b117e5017622a80771c5a00046e0802d19a200cc39a85ad07860f242d984710c6a01f46cc837700ba1df48e0921300c608aa03ec07706e229b203bc34f1c5a00046e0802d19a200cc1e183c91bce0dd41b992df1cca4a743dd91c1270a3a9473b80630aba08ac98486351d11016671680011b8200b4668803307860f2402c834f00ee01f46f38373033201fc732929d0f7647049c28ea51cee4c240318e1f1d1101f602c802d19a21cdc39a825d010209a4732817d00fa4f64744407d9c5a00046e0802d07760f24321864526d23a944f78329177501de1e183c906ea01f41bb40599c5a00b466887370e6a16b42d98059010201f47328d9900ee3a9c2b983550a962f24632826113de11c40be86451d1101de39a8d9c80b301647538077037e399203bc0591d4e379c71687370cd202343e0899726e20b446cc80771a7a0b848ed8e9e811b379c33480591d4e38b40008dc1005a33440198735100e39dc0468ea5270a1eb408a899726e2366403b855d1a7a1c8417086731d3d02363998dc9252602cc2868e4b05863a2202ccde700b238b40008dc1005a334401980950f7647049c28ea5011a01dc03f8d3d1cca14cc2a486151d3e1b24147408d9c5a00046e0802d19a200cc6f38059012a1eec8e093851d4a1f043c08d9900ba06cc04685331cca01ec69e81231c1d14ce4f792931ced00b671683cd0b5a0f0c1e485b31c1e00b4037807300ea01c469e82eb1bce39946cc837305aa0d4432c8ea70ae6152c613402d9c5a39dc016868b0a6600041dd85a50e660f242d986231d4a0d1435892ad04fe4b545e0854323fd1ac639a83c307920dd41b9866d2795188e000873507761ccc1e486228d1700046e087350e660c7c1948e3f1d4914ce0168e7700020eec39a8733079214cc311c6430c4638fa299c0b31d4e38b43928ea4805b38b473b806300590dee92e85330685018e0008dc10e660c7c19483271d4a4eec6b6402d9d1239dc016837b1cca196c0008dc10c6a1a2c8fc8e4b008211b4031822a8d173a2471687291d49196600087351756356469546278d923a2230ec04500e206f405c461587860f24382837523d913467258e97000237041e685b70776169468782cd09a20ad497a407989fe15d429d404b8016103c14e831122aa33a40ef83cb009600ac03c8e8e8b7f0f9c06e918089c30abc489409b813639241b4c1f5165909de005864d088d06260058189001103fe36786d30e91020e66780831705026e0fb820f164500d60fb82091575005e1ca93668017002c07f84e10d15002e00584f504ed002e04d801713ae002c27080350af616044f189df0bd61c2427e8923101222648cb83690a99138600b907889af20bc40d41c18bd613f42df85fb109644e441b87510382153213bc01704ed026e26b809b002e082c38144d789c2026e27b809a89473ebc81e909282d310348c24025804a3eb2014d12b20be0b5c84a4025a0760b84848401f87d645ca00bc4a3002e0fac0b4861d265a007c206829d22e6328a00fc029006a005c25183eb265a135c00f8025022e196430e86270e3205a445b81f7123a1adc3858fc689af007c30e91af0c4e1c640b488b703ee2474495870b0d6e424416a905a89971314a2644a38052026a00bc029006a005c98d4363a3b2517200bc0170052132a127c6e92275005e30a8017049e02bc9e683a30da60a4c1b18b77048d0d8e12783a3015e187430a801f002e0a4c1488247211e46ba127c029006a13bc251836303ee093a1b1c4f50eba03040e78362894713bc00f8017004a128c71580f31c09128e01480350bca13bc387443f88da4dea014c43f0c0a00a2219c3cd0dad00a621f8601087e10cc251857b0051128e21f83a9839e49d2014c43f0c3a189c38b843308ee13dc012801709d603b42fe8029003e0ea48ae8441034a135a219c4f7086511de1cc9274886710cc47081f3114910ce0f88205115510c60f08ffa860345eca35416982d200d4275830102d200d43b0843f09ee18042fe847722ba0ea61e183bb08450c063588169006a10fc30e84330c4e10c449184a30af616042c289e30e2e277c1d489d728921c2486389eb1c8a391c18085d722b91ac607f81690d1713dc01a43a98752275a32cc1f71255188e631834282d341e40b483e90c4518b61f4862c82d305a498d46238d96188c30e93dd0d7d05a636286c90d96) (q (ReplayFast.packedGroup 6 0x50c03682d70c0a0bfc5f782130f7102ce0068095075604a401d8147020e1b2c23680590e6a02cc38c871b0c1e048c2ae8cf5060a04f44be80710386012405c4123879a0f0c17685ad0b6615ac30286d12496104c0be81cf0356048c03687b90ae201743de8135271621b49448e3d119e3492091c1231b9506ae72081238092113c277817a8167003404a83ab025200ec0a381070d9601641dd80b30c0a1b449258413265a0e5c091817d9952332404087b88247003436880bf026a01745d4820915a502ce1e683c305da33d46e9813d1ce20b5c0598b9a820f32e473186cb027e373c1e685ad078616cc1768e5b05ae2e6c059871b020e2b6c0e181cf0ad5041e727860517de07f458e40b3872e0e6c0598be8812b003409483ab028e00ec7a78001079a0f0c04a8107024636a431a813f0d961b441768e5b1cae1a3416b896d0e161c1c90b413f800236a415886d11cad048e3828129001a16b42d98123027a18140e7813e827b00046d682b10279051e1dd86d10865050e2d685b3056204f4302813f8da2163402e857300e2018a09eccf90609048e236800d025200ec0838723027a1814365924b08261ee474c81231c8104f62db85ad0b4a16cc1828e730c9e4e549c58d5b03c2197a083cdcf08da374c01fcdcb024618c201dc00d020e00fc943803b199a02541d5403b801a4a1c01f8107075611c40d68e4f1cc6048c01d4095835a32f4091824c807f09ec01f813d027e02fc0e78095060a0eaa09fc00b079209ec10a85b3027a050c039803f020e08741e685b70b5a0f0c09982510056028c09f87b30ae60eac18286050b1904fe36582f0827b09ec0a3412980b200340948dc5027a04fc65641478386302c9ae413f84f608546a68073234a0784673403f801609ec10a8073043a0f342db83c3079216cc024933b007e0944994413d875611c49438df282530004124813d051a37dc094813d195a00cc1dd860524964f646f986671c1604fc0e3932d1aee3a2c1ad8119240a2f2a09fce0b04920f0c1e4858d0ab635dc1be8e8b06b635545e5413d825219741d5813f0d961b447018dff1bee073c2c6858f0a8e051c6f9806d08da37bc09185311c0e353409e87ad022a47bc4cb86b708b9051e0e780750cce156c0318e0b1aee339ca3b9280827f18146fb41298002367a091c7350e66193c7a040bd85b2023468d40b3963a07ec56d40958b5a16cc401856d10cd02362db85ad0b4a16cc16a89ec8103000465282b119890176000808100ba36d2040c2b1055e33fa03ec3cd07864e5c176867d23a501de31b80410562522a02ec2b319bd00b66c8802d1b190166369800c805b0b5c1588b9a801b01dc02c8e89001a399401680011b8216b42d9807d0cda041c059808d1bce0d3c1b5929d0ad61eec02e91c1261e4e0432089ef1d2e499c11481351a1d01f603b80591d120034732802d077616b41e185b3012a02042b485731bce071c02e80bd13de499c27b807c817b01b49c084450cd6334474f86cf093a383c74b8d0f025203a202ec00d1cca01b403b80591d1200b40008dc1050e33444f78e0f0066191494d938b1ada343c15780bd0f5a045402e40bd8002370439a8733027a089411b8ea4812b3a9c03b80591d120034732802d012a366473b80bd04fa0a1c6f38cd113de21bc4218d6c817b00b40068e6500b23a2403b80bd1d4e025473b83c307921c2c5e4837d0ce24e044f781cf24ce13dc2c6409580b23a240068e65005a47546f3870b253a1eec8e08e7700ee0164744800d1cca00b40e3858d012a27bc27b9266812b00b400080951b8102f602c8e890a8e02344ca4095a5a2210c752813d1ad9023639a866d0e2d01de03b8547011a379c09f8994811b01647448077011a3a7c33585470e6a133a046c08d0d5e09241e683c31c1e0bb41c7408d80161abc12480591d121cdc1e687350786383c17682d7132635c203bc0591d120034732802d00ee023474f8661012a204c3e180811bce01b42b88e0e81431adc5e840818b5a16cc0404095a43e116c6f3806b23aa3662046c0590c4d02068ea81070ae501de02c8e89001a39940168bd504fa379c707806d243e204c3e1805d8ae21b2474f40599cee003473280011b8218d4340802d079a1cd41dd873300b2041c6f3805d19a202042368e4b23f204147528e0f1d2e0b1c15886d522fe0d3c94e87bb238201dc1138d6d0dd21bb42988c16810300b402c81071bce00046e08635001a39944e186731d3e203c707405d801a4f647324059801a399402c93d919a10166753802d039e016402e827b06ce49b493d405d801a39946f3806d00e200b40e780011b8218d4707805d0a1e3a7c04080630d8a1342040c681011901760068e650d0211b40468e4a80b33a9c0068e65000237041e683bb0b5a0f0c1e485b31b3215cc2a580591bce0df4428835b08da392c0828e0f058e3a5c1588bfc80b30034732802d04f601cc5ea80bd08da0124725400d80160164753802d0e6e1cd41e183c91cee01740408e890cde49bc322929b27023664006817d0c5635b41438de706fa486c00a8cd106b611440d5857711dd02368fc841e810339dc02e80011b8218d40408d6d00ee1ec443280591d4e06ec74f80950992023468740958d02051c20f408d8002370431a84ad098e3a5c15a869a810300046e0805d1cee) (ReplayFast.packedGroup 6 0x74013821b06d6010422f8f61203640e408e8fa9022241cc31f8371210e19741309141074648ac05c82511fb611ac0a34371802a126c68082870da60302088c015003a123c99d80b907460304369914080830054011811901d64ce41b8811d095a187c10e821f003a086c01186cf0d8a131c27382ed236e04447d18fa11f323e6c7d3866908da18fc020937a86e312b430f821d003a086c79e8f4b0d9e131c2738f5f1eb246dc31a865d008210fc7ad436b800645bc1f4836b002a008c08c80eb025604941b893390c3e087410f801d0436008c36786c5098e139c17691b702223c6c7928f211e323c7c794863529010dc60958371043a04ac7a9821f05da3e2c16b820d13490dc63658f8e86d70054011811901d6087410f801d06e20dac09581251e4e1554176811086e313ac99c436b8c2e18a437e8015004604640758f61211a035c1604367802a007401180eb00110d664dd86e914210d5646c86e911790c1684f847a85d30ba40d781b51f9d0ba676781a91da5097e1f58015043e086c011825f115d0b6e22c8452859f02bc98942cd843a088426d42c383ea07cc46142c192e21ba44c642bd91da1ba448242a592e2052c473427b928e09de374896484eb27043768a0a84db0ecc1b942698dce26da130c0d7127d094606b88e6849b02a4117828884771be49b0423784ae473a114c0030d2a3372083c2f1020e0baa113c28b127d089600c800f01d908560c083850e1a10048a641e588ae43ba0dfc4b50b3614620ddc5e908ae138a0d9c43b0b8e14820d8c3d50ff906b617b91f283571bb4449417d8c861f820b6c29d23560bac8b682770589057635b93f0829f0af416083d0812b19cc8d0868f0129051e01e86832596216c0a79334812301ec8dc402f80b600bc04841438bea0b3a005c00b268504fe0058358827b002c6554129801632fa091c00b0549045600584d4820f002c22340e98016518a06fc00b15010356005815c81a7002c34e40bd80161bda059c00b28890286005922c812b002c0b64081801618aa015c00b005501f614192aa80ef46dc30c84aa8077011c246402da29e2bbc1028a90801b003401684d9007501b62e485ec80cb0124226405f84ea221201dc05f007600b403287350b5a16cc90982da80cb4a1c02fc03b0d0200b4006800100be0a3c03b8dd31c32019465e8001079a16dc1dd85ad0b4a0f242d984731b5a39cc71a864f272a1b449c583431ab639b4166865f064e0ad45ce406580021a041478cbd00020f241dd86e3068a11c46d68e4f006601b49c280650f5a4b7c08a92bb1b0901de01d802d00021ccc00683bb07920b6c5fa8077272a0d0c92d4077800237dc6d68dd31c6a197403b809480bf00b4000803b0d020a2c00680a10a8a0f0c1dd841d0102017c70c84151bed017e00083c907760d0c1e185a50e6616cc5e18bb906ea01f402f4081877600041e4802d06860f0c20e80b301022ee2059c3871c3102861e183bb083a0004340828b07920dcc0508e190166105400083cd07760f0c36586d105da0b1c5d68b9f026a0172059cdc506a235da050cbc31616080c0ff8bcb09ee2942040c08100bd02362d685b3037e06c2040c7350b4a1ccc2d986fd0dfe193c29e407d8dfe496c29e406d9c320ca4739406587920f0c1ba8e191ba6034c73a40638b022ac202cc00b262635c201dc0590075017e000805f1b4636ec1958d4480bf4804194832d1a9d0176000805d1b3e339c15a8dfe807f19c413f8d34807700b400683bb078611e4734402d801a0164016803f1ca600ec6608dfb00be0194099806f000236c405f8063017209ec67d80110092375c1578e390cd201b435d405f9bf600ec66080011b620f341dd805f026a33ec16282af00fa13dc01a407d8392079202fc03b1982017c032c1cf1cd1017e6fd805f1a6200ec66080011b620f341dd83c3017e09ec6eb82eb05aa0194038806319f60b1482b40659a6203546c4405f824a34c201fc02d00b2003401d8cc1007e34c402f81251bf5017e0168059001a00ec660803f1a6206ec73f83cd078637ec94382ed017a375c02f8135016629ac0df870b1d0d017e6fd866313321eec8e0878700ca00046d883cd07761ccc67d82c500724dac15780df01d24eac250826d17e100fe2d685b3069a19e4982805f0ada073c01f405f838600fe03e8106807737ec0008db1006639a430286d1249604b473d8413056218e4464402d80b20034000812900760204042828d005a1b2c1e683c305da2ebc01f80a11bbd00fe000805f011a0b5c6dc939b025a340c0988a54805b021423884730246181436586d12496104c0168dcf027e11a2016c3cd07860bb4333802d007e3792016c001079a0eec163865d027a0b5c74e8db908c600cc0968e8b005904f602f812d0fa1048e23880011b5a374c727805f025a06ec73882ff056202563688e6c810302540068059025200ec0dd8123079a0f0c1768001077632a41468cc905ae1b4416380811735048e006803b025216b42d993c70246070c0e78f2e82470f341e181bb05da01d400083cd0776018c16281230ec248dc36884f700ba253a091c3cd0776000416280350da20172083c07525f100d601a9296816701d4174839b00c5025600681290756051c01d8001079a0f0c04a81070d960bb40598ccd1bca36f473a8e9d039e)))) (q (q (ReplayFast.packedGroup 6 0xfd407581b7279a051c4a441b78016102c1fa8419059e051c3ae89d2828f0c2c908893e823b263494789d281d703ac947811c81df17cc005840b07ea225c07789ad0e161d6435b89b481df002c20584f701dd04be0f888ee81df17cc0fb898901de273208ec98903fa239a075c9cd03fa23ba02ec6af09460b6416b8f9e80831b8c00583b300ba01044b886ed1306176c3ae874a8083017400586e30062103420583b300821d743a585db0bca03ac0fb891481d70f7437689a1002a271a020c933139a269402089ba80bb002c206840b0582017407586950816047409785f3274e4f4a075c40b081a03ac02e811d09d607dc1ac412f8dd226b208ec6e9122903be1ee801481d718a430f871900ba03ac34c80c30dd21c2c4d640eb8dd226ca02ec9c11272274c4d4804187ba17cc00ac297113d002e00a80230016010400680eb00ba139c27a80ee81d7002c1dd878a8083010430b862900161ccc37e82c11d4a1d84020800b0e6624fc4c6800d12e226242e185e50d12462c8a08885072e44e49e98974808344dc00583bb083a002c1c8804081730e748a04041929218a430f87190e160e7c4718ea70ec208244b0400b80160054011801d043e08841f683d100122dc4079400b8c2e18a4020812f023a094413483e900161bf400a821b004603ac0f18015003a0af40a381b70d3209d405c84ef09ee08244fc4275891e12642a041b783e224e2005c12f023a09a41f481e304a20104312861f0c2e18a40e786fd036e051c2a08275091e002a0dbc6170c521bf400a821b004603ae0db813501d509d608e83a3025e0074277933a84d304bc10f801d04420f44004813506cd094608e893f074646ca113cf6503c23f720f1c015004e07240b1411d883a04741f48971131a078c10e821b044d078e10e821f0442030493a86c71312458c17688850bca25ac89c8407289a1d546408974823b1074097804107a60fa406081e3023a18a48a08e3f043a087c93a86c705da09444dd820d117a02bc1934251802a086c0118251059e03ac0db8355041a0d62128c015004e058c128835911fe0e340a58fe484a308242f2821d04420af447592ff052e101c442889f227223bc640875483c7259493a8a11041a082446c80af120906de0db82b5056640720dbcf4705623d92097c041025e078c06083e9036e09ec30b862904361bf449f8215a12e0ac481941b78c2e005401386290436024c91586fd036e0b0415e82151fae0ac47ef4215842a0ac40da8eda842b06d477641b78436425c81981b71ff9078e0978422836f0ac4152412f843e088409783d1036e24240fb876112c106de097841d002a0074013913701260e5c915819b23c6241447788ed1cb223720a3c2750dd209a2097c41b2626047693a811192c207dc4844041800645bc1f480410222047420d9313036e4c4c4a3861f043a18a41108146823b0fa41e9811d0126251c049827701820e640498965129217443a1888522724f544ab411d87d20474013801502c603041bf83d3043a086c097828d072e0c94128830703c6241415e88ef0ba21d0c185888511161f8c3ee8c8311f220a447e821511b9078e367814b0c2e18a437e801500463fdc7ed835503c60abc1664325804e00540b186250c2e086c0118329064a22f44b884ed0d5a03cc4d980dd1e890ca610d86170c521bf415e9032864b185c31486fd0436052c7ea8fd306aa078c99c412f87d2251c4b2893f115a0cac471411d843a086c08e828d12c2087410d828d06510476060837f07d20f4c30b86290dfa04bc1cb8325023a082410e821b1e2e425c893903320c200cc24286c122590c964dd88ff06b228444e6814b0ba20c2c8c4412f8652258208ec20905790446001916f07d201041e98111083604740978325127e0dfc312861f0c2e18a437e832d016207240e7887f12ca25242e8830b0dd21d0c442888b0fc61f74641895b0a82002c43a84ff12ba0854484432d8652238c4b289610657052c2e886e90b7e13b44a943298412238a193c20911d90c961f48946825f000c8b783e900820f4c088841b023a0dfc00a8027015e0e5c91582510c2e18a437e800322de0f4c312821b060e04bc19282bd03c6052c3568fd2864b086c8194307931a0a944ba85d106161ba48c4412f8c4a185c00a8023025e0af41968fdf055e078c35682cd81e63cd20f1c20909da0d62097c6170c521bf4001916f07a604bc84684ef267104be30b86290dfa087410f82ab055e3e4c09782eb1ffa0c940a5890511de23ac0f183ff0fe635ea08ec617002a009c314821b004603ac45e88b1115a0e8c91588a10dfa0d540a58f371faa0abc7ee4111802a008c060811101d622b446c8bf7111e1ddc2e888b1117a18a410d91410d9a38fc13083550239098680f9067055e3daa088c0c1002a009c314821b022206dc8a080af0d9a38fc0b190b5203e3f8c196825191da07c448a41b78182185c10e821f0c52251c4b286fd0dd2410483590b50d860bb485c82d71285044630f821d0c5208840889141128e051e1c6838511c6252416692c106e90476846902f064e0c1a088c0c10c3e185c31486cd1c7e044405792e282230054013821b02c6047408888ed041249d44dd411d843606dc4768327065640ba088cfe31fee0ca47e94093843a086c0494041802a008c08c80eb043a) (ReplayFast.packedGroup 6 0x172c1a282d70af610a421785190a2e05343718031120d0d161dd892105ae15ec1dd81f111e10b5e16b85f509d610fc0f9892501b210a4217842d068a0c9a16bc3bb05ae13dc46242d78bea13ac21f8429085e10ac21684f7119a23441e385ef11b60b5c2ce8825103a137425984b50d6e1a5434c80d11172464c45944458bae1d7c303443f8b7a181c1dd843f0ebe173c4ec443f8ba2173c4fe44338bde20fa157c5f5055d107e00685ba883711848dc860f001e113a1ffc44f00f10d162f98344879b19e41a643c78bae0f1a1e4c44d0896003c9b143bb89ee0eea1e3c75b0c0d0eee0fa820b11510e3e214842b011611d21bec61109550dee2f9883e86eb112c983864f0e8d0dc625984d70a2d0dae008844e84eb09d422643258fde0c921b3c5d1085210bc373851686b3081448343558ba210a421793e90dce47f21a8c20511f50d162f78928865b1d84858432b81b212d2194c5c7064f4d1c25a4325912e50ba190c37f03b50c4e1a89046859f0c4c16742cd8fde0b32189d19711324bea166c83905990c1e28e85930a410c16118868705250c0e14e83b5062e0b1c8b6804d00550b9617290db08de43da172c47308e2432216bc42d085e1fba167c5930b220b36384854c8587170c9fa944c8583103c1cb8bd684bf0a5c17c82e4819f0a8c067416d826a49fa005c00b02d908ee005823a812b002c04a404b8016012a10fc00b202d04a6005812881d3002c07440df8016037a06ac00b01a9034e00580d2817b002c05e40b3801602ca10ec00b10ad020600580808057002c015406980d24a8a10dca9303ea28fa088c5c30bc6199200ec5f3280d002e088801d04be002a088c2c30222002c1f5821b043e0b1c10e82c10d9e0a32160c13505810b0e27b83048223242408881f31159044627b81108583087c10d92c300150af62e1883328050ad69f292fa855f13fc2ba856c854b08c455240478522011c145427b862e319a0dcc46f037109de04782b111d109d600791b884d3170c374887b231509461cc871a8477077405983ca846f05140f4416d881e0a7417582630e660fcc0b680b303ba3a120b6c3f30e66103c14e83cb23a205b2114cdaf1099053e000814e844315dc11d42158b9e16fa109c1530ca9080e0688228828715d40a1420187d64c8203cc5d300f105de1f8817683df17cc0f7410d877e04320fcc07b1c4500ee323803a83c70f8c190404fa60e013a0dbc3c7062506ae32091e682ff0f9c641412f841a48ea091c4011a4d04761d08d10821b0f3409140ef881616e2011c3190dc1007601182c3003a247a05cc05f22c5017602e8fc905aa4172049c73323c101061c0830b244100a61f98652804f142c9df402582a606aa011c023123e229c10989328047008c10182011185008e4f281ff11a9007627b81f50416229a00ac393046d002e314800b0816187c38c8023002a10341fa821d003a009c012839d073e066c01489090be6250c471870b02ea400416a82d7158900a648488e30e1605d480140258436002c1d9801504420d0c1a280251212519430b86290df6057c96740258436002c1d9801504420d0c1a286e300460fd430b862901721a04a3286fb02be009449c88dd0e160e2459240258be61c2c3aa88971132221c3b9872b0712241447383e52291008e00a800b08160ecc110821b123225241ce83450686519430b86290df6057c09740158016102c01289490046002c012840d1286242449f89470be60f9400a40258016102c2068029132226b44ba802500461ce402086170c521bf40778419228203bc10d8761139a1b34086838d040223bc04988be821b408483582b1216903be1f2821d0436425c830821505ae0c0c39e402980461ce4020800b081a102c30f86170c521c6437e8029131e0e1438590bd083244c2014c6170c52008c39c86fd0082002c314840b0c3e1c6410e870b226200a420c86c72281009601187390082002c206840b07ea243448a89191222009448c861f0c2e18a438c86fd0e164252012c30b052e0f9417c88a7012623741c187eb07ca0092011c0410016103420583f50046243449c89151232244414b830b07ba242490a88dd01d70e0c3f580258fb203ba011c041001610340128023023a25aa011c02501d6009c005840b003a066c2068023021a0fd430f86290e3205fc45f81f911dd05fe10e817f01f206dc17c81f911cd06de7cd8fad06b63e5a0bfc8bd116222843859294804b03ac005840b004a07cc45f40258c52002c205861f0e3217cc07581b7081a0074011810d07ea104c10e81e3117a22c438583850616484444b87e50eb20d841af86af02fe4d7c01241e38c52002c205861f0e3203ac0db840d003a008c086804101f2078c12882f9242a24fa128c70b1f59078e30b8629131a1bf438582f9212906de005840d1352103490a894281d70104005840d01d625ac08e809312850476205840d1322263c18583f511d605d41c1811d0fca500208ec40b081a26441c1830b07ba1f6c077c14b0665024e057809281d703bc005840d08160fd407581b7023a18a430f87190c4a185c00e802300621d7c38088290d7e045c0f189c513921adc08087091f8d078e185921112fe051c4c241b78c2e18a44e089ad00621d7c3808829136a26e40a3c6b702022c3a075c0eb03ee26ea075c00b0816)) (q (ReplayFast.packedGroup 6 0x19540fb8621158119560fe91350b8207dc55f8ad12316221489c8d091591194e2f186248c9b0834524464b880e4a3a323c3bf0b71190e05e8cb68a3f003c28f415d880e0572100c6cd040119061f7944e89c30fcc270463f853a16d200ac40f0029172e08c85ca8c730e7437f43378d720cda0aac03d02a9012e1f7804a88830464220463787e61a9c3a74631a3ca1c02315d1391a122d9a0d6c3d7035907f610781fc8c4702cc8af41fd8c4607f45b38b3516ca18a62f186278b82189620386b7098a1d5a311caf115c62bcc2658ac28c43170423a44a989523bc2181c29d0605187e05a86890bcd185e97086cd0f9518564609104899b1c4c8da44a3a3861334163405d80ba128a306c3eb0d4e361c14182c68a0b14142b745ed8d0e02022f4c28124860b1208dcfa71dce046c7af45e787460a42181c263060606241e8451f802608bc28f45cb8006029c34a925486070c6413283028b7f1bb45c9452b89fe14aa2dbc6132305141628287188b671bf430d87ca8b5b01c403a94188b5715dc29e40238a0a008a13dd287278e0de20cbc19704f5008e38980228b4b1b1c148459da3162e4a0cdd26d044a066a2c7c0f90b1d166e73e82ca833746540cd4593a71215a22c8c5ab2831163e07d8c368b1b03e407e8ac88ae70b2c32682c48443176c110457198ba316c21d8c588adb19b4963454d87de2ce2027c44b0c9e013a03fc4ff0ad201fc94244df8bc6128426f45499ff20b22050c0a101c600aa2a2c6910197032c25541998332065c01545358bce2df2299cc7b188e1b9c621451f863a186c138451d8b424d921edca4314760f6c52440a1814200aa28dc6e70a3514661fe840726fd129e8518ef508de42aa172c2e50e39028605084a68a2f4a1c9cb91848a1f141437044eda89a31b200bc195002d138e1d0822d013a506a0c7c193031d1386353916c81270c5c04944dd8956188430c871889ab07dc26a44db8326509226ac20d0bf2308c0bd83eb09aa135c52444d5a65a28e4a268897110e4fa426a92ff14860e7c26cd1710dc6504a26bc5b90d4e1d742d783bf058e4f34060833b1c6d135651b82c31471063e0c7802a89a31bb4267d44d0e160e149f144cb880a131e080815c89670d8c684406d8b2e01b224dd3c7250908f611e845901be0bb2246c051048d12163e383d507f20a5c7e2921088f71c2c62f4479881e51ba1ddc3bb085a117c1958761279a07cc58b44758bca132a236c225245d11a637f8f9288bf0cac105832b03e62daa22ec43b09690eee19583bb03e62e52215c42b167a03f45c4445b81b2035c60744598e6a4742229c22d0f450b3616686e482930b340a44447859a183221fc2cd0ecd10ce166876c885f0b343b4442d885a0cac0f98acc84031a54001864107d6080414e924702d21a7c13e86711826020439a823c885b0814195442b81f203ec6194429873a12ba1ddc20d06550e465d982f9174d0e3e06e8f9486f7461c404435994e2105a195c32b153207d4522432b86560d643af80c1148a07c451583a314b50d6655a85d107ce0d641bd8a8307d244d48b8839f151a0ef4522943d112e221c9f4873f282e2ab21bdca450656396423b8a8c86b328ac0f88a4486ab1fd49ff430381d20c0a195c32b15650d169f5917b28990cae0fb8a44864f1b8c43a42cf8c9e112a166c2cd0412083c0fb85c5085e10b449088df0bca51543f88897111e513448d82cf12760f9c8b192ff27d6245c371892d07d2448a167c2cd03ee082446f820f124210bc2169455112e51341b8891a859b0b3c16689e703ea24d2166c2cf06aa0b3c16689cf085a10bc1a28934859b0b3c1ac8901059a0c9c442832b140e15dc1cc8d4302be26f48b18a1306e30fb43ae8420859b0dc416782cd14190dc6167835486cf0e447004359859e07c449a43558ba2284c2e78b7113f50cae167832b120205342e58429085e0c9c4158518864f0b3c217842d064d0cae2e5832b059e10bc216840b126a273c1a2c5f30e161fc46a8432b859e0cac8b889bc8657172c16786ed02a624d4214842f06b2147a193c83f0bde280a16bc6810e5d0b3e1dd82d7064e0cac490842b059d0c9e16b832708560b341a282cf12490d1616b835516e20d121aac5d105990d1616b842b12760b3c16642d785ae0c9c27589f6864f173c1958327068a0b3416b85cf085e10ac216892f0be61fbc500882509be137407b81010d5e491c4d1434585ae0b344c3432b85ae0eec16689e0864f03742e782cd0b9e0b5c214842f085a24bc2f98326859b10bc215842d0bd60b3216bc2d70af60cac1aa8345029a0dc21aac2d70af615d41aa432b85ae15ec2ba832b06ab23ec0f8892c86570cac2e78429085e1464415834506ce0d5449d437186aa241a1a2c34506550d9e19585cf06b310bc1ac432b86560b5c2bd8367114607c4454436785ae15ec2ba8429085e10b427689f511ee172c0a68519105610cc4f94359885a0dea1a8c4b509ae1462195c2d70af615d41a88359065627d447b838f102a20b41b3432b86b20b5c2bd8575065623ec1c78815103210a421680d90b9e12d2195c5c7065620c41b3c367087d0cae214842d103a0caa1acc2d70af613c410288f4868b171c1a28429085e10b445a80310d2a1b8c1b8435185ae15d41ac857b06a10d661aa82d70af60d645b88344887f) (q (ReplayFast.packedGroup 6 0x6c68e2945e830707442ae81da82a30e8405783f10e3631bc85f86b118de0e8438d8f6d172a1e1444b88990f3a1f9c3b981e902a2051418481d122864d020a8c3f704920b5c148414986d20c7c3f681f5163202bc0fa83fd01ba173c1ea8b5f12620c2c385842d1722176c0a48b9509fe15dc0a8814503d21e6c3cf879d0fd61f743fc832f0556105a0a8c30b07aa074c29f816f0dc61ffc3f287e70fb61d943fd835882931c2c18583d50bd606c43c281510d1e225c44c818305320a6c155879d0fb61f9c3b991a303d20fdc37581490cba1cba00ac095007a078c10c837f081e07d45a78b1907e20c4405782570f420054a348795023a0b7c1448685032200ac38b81890546116210cc1f5169e05dc5c88055072a103c25c825707564dd416f843b0b0e42720f1c38b063e015405784b90736095ca3481e307560a24342819508ce218436984a683c702bc1cd825728d207441448687091900f601e818b83ea2cfa01ec09b03c6062c12f838705ee037414b83d90b9e06b43fb87f905ba0b8c3ce87c704320c3c35a86b303d24c3415b8697007a10fc3d6822a84bf31041f880dd052e0bdc1ec85cf07f20b341bf8c6b1a12225c3ce87c704be1d92166c1ad0fee44e46848c6a84bf0c24356418b83c6062c5ff838106160f541fc82dd0fee47cc3558c148317078c1ea838b035a1fdc89c8d090315078e04a81e306d207d406e83d907f22d3c0bb8b19072a173c0578b91171612842f78d0905b2225c5ca879d032a41c40f441e386d2173c1fc82f7052e03740f1825f0ff206b212fc2f707b21e7424281e88293052422382cd061a0cc20abc3a104be055c320458d87be40c228dc3df248a1bb471d4373859604dc1e2829f195e0dca271d2452862084a126c2570f4218fc1cd824c88d3025c015424d82160424126802a885b01048c8924486cf0fcc334425f853a097a020c15300810cee0ab815b00550106376804084bf138c311411581ba300a04ac1150d761174372836708d21bdc04a876110521b84373825f27ba50741f4842c84bf0d9c23486f7012a1d8441486e10dce044c12f858d07d60cb47e592751f5e0efc37f833b0c7204b41628d2f1d9911a6715940904bd0d9e04a87611052289c1b386f7142e1b8437393e9110a44e4684943d143a287ca0e9135085b03c433e846886cf289c7159409116a044c9d48a1d01e219f436286b71e51051e1c29206812b1b942168761028e0254196941d0816044c36c4095828e0254216876104be4f741f4851b08120d9c55d4147885a1d8450b8a270d720cb4a0e840b143a051c50f46b9942e102404a842d0dae286a04ac7610d72174c37b8e2b07da502408980f10cfa097c1958a272752287438486b71e56025479446d98b1a1c6c3848fcc8b1b163457280fb15791ae637286b9085a49d41bf86d88e033afc0928ee08db31b8438492b68d731bdc71594090d721b8412f86d90655097e0f98abd1592097c55d46d9942e289c50e840909421adc36c46fd8bd61c2454591588def28bc0f98ad08dcb28940f98ac68dc32b2c0f98a288db3171c38493e08d7317ac2f78afa8a37398435c44fd89fa146a36bc301285d1aee22e80368d731734a35918b15b91a6e17283aa8c1310ec850445d89ee045202fc05f28d50f8634c946b16aa22321abc5c70942117216cc5c70649045608a817a856b44dc1df8452847b0d5c0f74115959e308435d82d915f2173408a8aed287a225c443918b15d22b640cbc22d073a44dc304873b02c904561f58acf081644d420e8ae907c21ba48c582b5110a223c58091390eee30243578afd0d6e2b9c14e823d01a2039408a819703d10b6657c8c2115c20f9434c85cd0d362ba437486b912d2221444588910f4e44e43ee8ad905b22bb42008385061629c43f942d987ca102c8ab8397076a0edc6f8874101ee0b6435782f115cd1ae63748969110a44e435c86e912d2221489c83e50d32173436b829715ce1d0440486af0e0a0b0456c46d78d32173406e8da48d7730845818e2b0eba16e406083bf0c1a2c0c6108ae10eba030435d8ae9073a2b6235dcc210b72102c576870b1c562b9c56785f307ea192c44b87590d6e2bf235cd43d15d91aae2f78d09247e1aaa358c10b04b215ca356cd5d03d11aae38583850d1e0c2c57b469f872e49d234ed26327651a2e345846081a7034c8d0432589fa0c9234dd13515da1a46180943c8d1f0f7c44f468b812219d2049c29d081e024a33ac675250e0bba33ec0d901ba286a134c70d04d119c6151802a8cd70e4c6bf4669858e39bc3a7465f8546197a333cd3f160d14d62f185348c9307f4324466587ca0d12119c2330525065e0a281968cc702cc27041fd83fa4c2a1b3c0db159107f60fe8e2b03fa08240fb8ad10b82179423a913b15821ba41b38abe8cc31af46ec428f84ae0a3a32fc40f2439196606e8a328cab11d45b045a78212042c015430380020c0a2b9c6cb05dd041e67485a70d2a1aac0018ba517f602cc0858106847b0a748e483cb0ae6000411e464984121922328c4a10dd2288a0fec20903fa19260fb8ac683fb07f4318c20903ee2af20fec20903fa19543ae80c10b720efc30685f9006a0a5c2dc840b0bca07dc56083e3113e2afc3248acb09662b22306c75d07da16bc353853905960b1c7178651067618c430646558412) (ReplayFast.packedGroup 6 0x1fac3bb947a820f1014a1540eb8d3203746ee946a813315dc6a14029876a4c52012c013001e069200ac053089d001e003801507e61ccc0128029053a38042068106805300940c58014800f00947158025000e069c014825f0eba00542d78539000e069c809816702a2001c00a814b05321c2c0918fe680530054012840b0eba42c2012c99b000f13bc00a83f308ba135c00a845d000e00940148bce80b307a40a281d503a202c42c3402988ba001c0fa80288083076419e81d28053005458c80258d4e114c05783a100821452003c0150d4e001c014822300161fb402c85db013231146308b6d0e160f7c201830b004a202204cc0150c6e1b8c0fa8b5f17162d3c2f7809387aa1c2c8d1918728bd016600a80070016138406880eb03ea2d3c5af842d1721002e005810b0cc608ec0494007800e07d45e780070132034402c87ed0a32005435385f303ea31dc6168c4518c203ac35b830b07be1c2c2ed8759004b009444b4099800e005435383f305960a5402c85190be607d463b8c2d188a318438586b707be4f7a003cb6d000e2e0a02cc45d015e00541cd80590be602640688191010607440fa814518ee30b462284a102021adc1ef85cf03d250d43cd41918322078a04cc45d0736005405786a707e60b2c1df829f026e02641b941e3831a02ca003c007169d016602c8b6c83171d7406081238c8e1832075cc6118f21fb416e8c4480b3117420980151706001c02c401589de005200bc409052e1adc0808765047a0b9a00ac017002a069c01a4015802e3044075845d007a0054601403d8eba2dca00bc01701d61d745b980950c76086200bcc07024600f400b8b6d07c63184075884118f2117463a81150b8e1c2c2f984010eaa225c44c879d232e1dcc0c581e8807b048c00b8c6116da308438584010be61d5444c8773232e225c3ce8c7501d604541f185cf03d2062c01e8c788317051463a85cf022a20642a78c7d18ee12841ab87ef18e61444058857d06421cb200bc12316da301c63a83e301d60fc422e817718f2062c6168c7709420e542e784090be60c441928c7d002e065438281b11012051444b879d0545062e22e80eb02ee31e41f183f1072a10242f9831118ea062c63e81950362051414482a2836307440d6c0af1c11062e63a8ca705b1048e0c58c2081d703ac09181ad0eba4f345d441ad824603ac0d384ef18060054608412381d6048c0d6875d279a2efa0d6c12309de311407581a7002a313a091c1230bb603ac0d684130eba0fb40608b710b724f7489f932d279a0dfc1fa8bcb0d2a04645da870b06160f7414b864b0fd6225c3f28b1917b61f141af85f301ba0ae4125935f0eb106b627781ad03622db407581230fda078c63a80dd18c210041ee85f30e1613d463b84a103ca15dc6c185cf0f3a206415184b5028a10e429541e598e631dc630871b18fa1a2c0c0845703ca42a40e3900a83c706c40d68b6d185a318420085f30e16192c44b8d3a836303ac09181ad03161fb435283fb07ba06c40fa8b5f06161c2c5c585ef113e1d54156889701861f6c15b871b14e205142bb84ff064d06c61fd84170fee44e40fa8b5f0e1606c20d6c2cd035a30b409185db01d6078c5e742ab8212512a0f1c40f015e095ca3486d30d921b3c8b491a08317069c0c541ad835a0e2c5b684ef071631d42658c76835b03ac0918407035a2db427781e284db0ed41364159862e056428141e38be631d45e78c770d6e0aac3ac870918fa06542bb81e28557128435b81010be6209a0d6c1ad0fee44e468481f51715048e07581230eba0fb40608b710b724f7499693cd06fe0fd45df82ab186230a461c80dd05bb0c2c28d42ab852e0f745e5830b0fd61f642c68bde82470aac1ee81230fda0b3463c8b6d18c21bb40a9830b05af1c2c1bd8332859b03ac0d384ef0315048e09182ab988a06ce0fa8b4e82470aac07584ef034e048c0c58c7918ea1bb49e881530f3e20bc0d98bcf097231ca155c0eb09de069c0c58c7918ea4f44144c79b2272342463b418b802a020a091c18b185903ae01a82ab18422dc41f6875d0246176c3a586e304be02541ee830b08064f74144829701d5048e5b883ed0eba097c201809507ba0e0c18593dd0e160a2414b87eb02461f642c68b90855730845b8809505560a6215bc3dd0fb62d1c3b242ab81de3082151c1150b9e07a2091c30b0762048a14dc21915b10a660f88b5e82a30e0c0a8425f84be2ba2144c1f1167d097e0f88b4e843307c458c41e3815e452a0a8c38d1881052610994410b1901663538b4f16320e54229822d0a9a0bcc14f833a808312bc15086f300b1001e003801503ea052402040258fb600943b241498bb618dc371831f0fda0f545af8b3f0e16061c43b872c80830c7c3f683d516be2cfc5c881870fb20102012c29506cd001e00a81f516320254057839b167e0e2c2e7834f012a00940ca80070aee0762003c5470b9e0f5404a8b9102a61bb40ec81d10afa1dac5bc843b20c640142908007106a20b43cb87a50ef221e48e09245066a42dc398402587fa2e5401287091a7e176c44c86370ee61b8c3964025972a00945c84015802a0da201ec6d11c19005604a803d002a05240fa8b4f198e025458c80dd07ae2d7c1d080af0b9e05441108b910e16078c0ed81830afa0eac9ba860883c705140f4879b2272))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7440c84fb03d203d40a284390a861bd437880df05de0bc4132810c835b1a641aa946a826f14d41278b84817b07dc2778025030617e404d8ccf0b8a04dc05e4197a48a02f20c1c20f03ee2d120bbc16b03ba14da0a4c1f7055904fe92e931d0a8103ae14b80ea827b0e6c64241378bca019e03393d08253179415e40ff870a09a202bc30b070a0522012c5c5004a03fc02b8a2081ff13bc324805783ee009402b823d0ca602c205ec20f16d102c61078b6680af065c277802500ae0e8498b40a588ea2d4a02bc02503ee065c2fc809b00ae179405282a309ea00340d880b107e203ca058c18904ce076a052c1f7004a02c415685e500ae065c2fc809b0e3613d42fd8271014a4dd405e90b3222e421486a870d082a15c205ed317015e1ac498c40b1832e009405882a3262d02c602b81f7032e00942fc80b10442451c3b180af25fa42ca058c1f7032e015c27a83ab004a333c9ba80b12166421486a841508762da2058c1f700ae141c01280bd07e202c40e04057804a07dc0cb85f90136015c2f280ff09ea161c0d8817701e503fe02b85e50bf2009404d819703ee13d42c385fb04e2029637c8e0d027a348c998823280af17e4012809b032e07dc02b824b01fd015e012857703ee17e404d8057028a029405ec5f90252026a058c145004a17e404d8763014b02c42f280d10bf621343ce83e303d1015e0cb850700ae02bc04b80a30056042411b83bd0766378a02bc5770afa4dd401283ab0bf2026c0cb81f700ae07440c185530ab6029417284a71bf24bf434280bd01ff17940d880f3841e2dba05ec3f10d921b3c07f91a10de602f42d1810d0d2502960cb80250bf21d8c98b81310cc21b2c36986d1014a2c1407984a9041104a61078b6f16d2179411440b18a0e0fc4012819703ee06b40e0815b026e02bc04b80b1037a04a497e813f021215cc859413783b204dc084818e8383065c01281f703b602bc04b80a325fa382401590b3077a1b2c15541ad8afa0eac9ba81c1039606b409b41c18a0e015c05780970146382401583bd021208da02bc13703a20424231818f00ae4bf425386d30b1106b608581090675065e51e8025863e00940d69359157100961f4839f03824cb48b883c1077a2ddc1e18025047a065c0fb82e2838348140fb81970bca07041f2839f07d2455c8b883bd041a28e41a293d304be0b320e0c20d1465065e1cf83e903ee0c7c12c8b77032e00f48b8932d0e120ef41e083c3004a2e4c0e08b8c84b30aec1f481f7063e193412c875d16e2065c21080f10a8e1c6c1068a3f0e120e3a166c20d14850aee0fb803d165d08a61f282290bf506c625e8cce82a30c049e94025863e065c2a385f902be0d1c0d880251bc602bc8a3852d0a4a17dc96b85bb026e03240a8419183020642125c3f10e660e540c4824a827b0a8c05783a10e660fc44208e0d0f5e1b0c36686a10e360ef4155813c85470e8418882570f42363c930802b02122b5a138c84b109a44e4443827128d62d5c3c28b8084e32d843c28b9684b30fc41cf825884cf0c441ca81891c11096e06c80d7164d04fe962813f04ce15bc0fe8d9d258e167c18a8cb284b31d74990413fa58a04fc13841898622363c0c4833a846708840af8e0d0df207441a4802516f506260ef865e827f19ec2b7413d85220a4c12c8189014a0a44015813f027a096c6ea810d0a12190a052c0a5046508de3388dcc8413190c04041fd8a0a15aa0f2d27304a906b60cb81e50531065e15183e9032e44d40d6839f007a45c41de81f7172e2d741f38345289a097c5c741ad83ee08220cbc2a3059a07dc25681fd073e17041f48299057600f420e83bd0bca065c0af83470dc644ec16f4197895a07f401e908f073e0fa420e83bd07ea06b42f282370b820b645ad944d112e221c0cb8b1485b30f9c313834516b108de5c984b3171906b625681fd073e0fa40d6823705da2cba11bc4ad03fa0e7c2e083e9052e03741f182d9046e51aa16cc62116c10aee25681fd073e17041f4829909aa0b643268407041a0f9c51992b9052e037411bc88f0eee08dca3583e50d320aea176c3e716420d1459542d9895a00f40fe42cd83ee0a8c1f4829905b20e7c16682ed007a2e1489a841d16ae0ef4a268897110e4bfc9f486e3281a2dfa176c39f07d200f489a841d077a0efca0281ad0b8a0b8c16f41ad8aee057c0d642e38ca62ca45ac8665170d0b7e3298b8c859b0b341068a3e859b2dc4326820d059a290216ec0a308d10b6632484ef26910b362f285c30c490aee442888d0fd61f241848cd905750a8e0fb820f05462d9414c862916cd005e6848897113622743e687ab002d0a8e0fb82a28573040407c8aaa85470a6415182ad841e2daa151c20f054617e45b78c21055a13fc0af857710ea1b8c15bc5e522750ab61518b6f16d24fa431588848547083c3528e0d16d2179420382a306c61d5a151c6b716cd08261048acc853308f40fb8b30851302bca21425f912e057c4439461068d06b60d69146847b18c411e81f704be423c599425f8b8a11d2125c311032a06c211ec1f7041e2cd211dc3eb207d086630d8e5c829f0c740a741e58bc217142628d3e83c71c2423d41a58bc617ea0c8c7110f0a20f431e4151826e13bc079412384ae02bc9e69173076e0e8c20685a505d903ae2e883dd01ba03aca358885111e) (ReplayFast.packedGroup 6 0x1a54351800301d1074611291a483832dbc0ddc1bb03e62a720ddc00b09ee31fa0b5c7350e6e0202071c0d701b22e8a050c3b32679007e09783eb074645d483693cd003e0ef41df80a1045a344c0b283430f46057c30b40a1a79a0e8c118906d22ea007c1fa83a328ca07dc0e8915302d6038c1de811924a2070405a80a1041e06ec0928fb0841f083c0929082841f3f047d940a1823249440e5880b18ce028408c84f88383002c1d185e7249208342bb91dd0382083a0e8c6d3279905ae1d1801b013a064c26d81d10aee05aa071d3cd0746038c118c6d1267d038e8ba83f5279a0e8ca3281f70da6038a0fbc1190776002c0f98b4f1cd62e620d5c00b2451038e1d194650dfe0fac83693cd003e45d41df81ab244a140430d823124ba08bc08c857709b646bc148861f03ee07540c780e3089e14f42de81f30467002c59f8b5f169e051c5cc41f78aee18740fb41ab858e06ac36685b28453098415882b31e7d0886005821516da30b42028c7d000e31140058e6b18fd07a62e880dd28d61a64250888d111e20743bb84bb27ce07a210ac21509ee06cc005822103ea2e52110c00b07fa39ac0fa8b988367002c0d94215801613dc00341ff8a662ac40ff821384262d2c3738b5084271ba42df420f9dd604847d5420d8c2a1b8c42388c1220d08260058c031bea31fa100c4c9221907de232856e83bb002c58c41db83b62f843748bbc83b71b9c3768bc0838304b40928eca837f50a499f41bba0fa1ca483241a58016311463f8c7516da31842e68e5483231b7c35e8716831b002c5968b8301b62e2a0c5c2571d25061e1c28186814b002c07d80f91869015e0058c6e804b31dc005c0a52692002c26a8024807b1d7401e805681d30a74207845901be0a742078459230a099418180e9058d062652481891681060e2c78182831303f407c8b8c80af42c49e683bf00ad060e15c8a7682bb2d9c0dd8b6282934ef493b4137876a429a094cf7703c23faa052c4ef00161922033c1d503b2025c06a400b89ea009400685c5041e07dc094800b09de019c8368b77168618845a440678306012c052400b804a002c0fb85c500ce07dc107814916dd04a609b84ef03ee0a64012812920da05745be862116b105762f285c50c4904de00581f7004a17140948067a0da019c2f285c50bf6212c4269139110e458c276400b804a07dc10785c5026e38ac00580a4826f00940c581298bca07dc10785c516ce189459a404b872a012a05ec5c90179048e1ca818882232ae414d40ff87420a2204dc2390a3d01b6360820080b30a6460f405787e6471a012c057004a07dc0d2405783ee015a012c1f7004a01b402c80ff013617143a2864c8137485404d40ff80da0834518406d8136015c2e28025025213bc2f2811101fe048c0368137097a2e32094c02500ae13bc08885e5026e12f458d40ff8bca03fc25e8654822317945a884bd169101b608886531681019e088865480af026c02b802507da1d742ed932d279a1d2c371819102b9015e02b806703ee2caa033c1f700ae009458f86ed02a6019c0368b2e80cf009458f809b07da4cb42678b2080af015c03381f70599019e0fb806700ae00941068a49025228da033c1f7041a015c0c6806701362dc4078875d25623e1c271857d0655019e012806680db01b415e41b1873207620c6c20d031a015c01281f7146e29240888a40831b0eac02b820d01362dc401281b103ee4ac451f8153031906c60fb8a36835b06b480c82b314dd06b6815842520fd019e0fb8059841a28da02bc1f7036202bc04d83a3035a171402b802500b2019c0ca812303a205140df86e9022208542778b7c837f0b7c5a0406780ce052637482b680b30e8c5a88b4b00b20f9c0a485e5032a102c8ab8123110a0ed414c913906ee101c9e241b1835a07dc58d85e504862c520d6c09b004a0fb43ae932d279a05740fb8b150dda06462678b0a80cf2e4c2688b6080b32d445a586651685015e02b8059004a06440fb80670bc22e3c5ba8b9680cf170425e8067172506460fb8b4d0bc212f45a8405781360fb43ae932d279a00940ae81f7162a1bb402b81ac82bb07dc58440ff82ba2e1202cc09b004a064402c81b101fe07dc5c740ff8b8a07dc5c9859d01fe22145ad91391a7e2cec0918b14836307dc2f281b109de2e0202cc5c507c606fc02c81f7169506fe0fb8b4c80b307dc2fc8b510292222c447882f0eee13f40f0834516860e6402c816f0df906c6109882d109a51720c8c09b004a0fb45b88e2b0eba4cb49e6819103ee2e040d88b7e832330fc5a48c4b032231320d8c213105644e4333405780ae2c2a0d6c4cf16b906960128b1f165e04445944197832a452a0c6c5c10876063442685fb0b32165c1a8418d903220b40df415d85862d5a0acc39b051d05269f58b5081e70ecc85740bd8dde500c8fd8520816315dc8b5409b947a02f407b820f0b8a00940c181f702b2333c2fc809b01ba02c40c685e502ba06b459a80f30212042c2ed80d5174212840d2884b109a208c41f881909be13ec25a8457087216ac0a4418d832e1e7442681a482b313bc51e410d831a056207ac0af28d102f651e81f7017a13bc667820f0bca2cd431380b0817b13bc2fc809b004a060c1ee820f017a07dc66785c10bca2d9c06e84a1035a03cc2ed81a5014a212c426840f107e)) (q (ReplayFast.packedGroup 6 0xadc44b83e9073e221c9f4873f09b20c320fbc17b18460b341cc840b226a107415b83b507da07dc205839922c62214305913906562024124c195276908de2bd81d2841f07d409f4115822a0af207ec2a500ce083c07e809516e2082c16140fd80ce08dc1c140a5814a0ccc07e813e846f019c1079215025d084608c82c0841f037c0f9806682df07cc06f4067841e0d6410781f7061e0a9414782370532019c1728385086a037a033c20f054a0a3c18781f700ce0e8c121406781be100411b8299070a0c2c108827107ba17cc3858755113e225c44c8295052e1f6c3f3832f06be0d84206824902de0bac2c6810900ce0bca11bc21104e22ddc19780df04620f8c00b421187d608c42f7870b04222ddc8b8832f077e037c35b8809280a040444d83270eea5042108c299070a0c2c277870b08060fac11b832f081a0a7406f843510120b9444b88990fb61f9c2c6835f06c20bcc124816f0aee13d417585170946042408580d5042108de1ef838506161c2c20182310bde1adc3ac889711321d943f3835f0486092416983a3015e4f342d29068841f0a941928007041e001c90a8236864b001c19281f505990c760038c22819b03341e842c181b20c74a4142a583e2037c0f88007040a0b32123c67508c907be0d78ed08333184c95a40f789ee011a073c2192541011e07b80e70e0a44d402382d91012225c44384ef033241b40f78094808f13bc07b80e70e0a011c2ee82e2808f03dc906804701ce1c144429139101207720ccc2bb28d60ae2023c76f072e095c0739135081a107498092bd076e16d4a3781090ce61b1c1458047048e066495f40f7800e090c1cb825701ce1c148ab92bd076e05bc2da80f70f9e037a073c4f701cd08a62eb800683df458c1ff40e781ce0e5c1cc811081cf10fc91383b727b603dc20783b506ee05bc1f680c101ce1d8406f81ef0f56227497d82e5032a07c414740e789ee10fc91383b7081e0ed41bb93db01ee039c160816f22c622143d381ef03b9039e0608761087e489c1db93db01ee103c1da837702de0fb498082c1055644d414c82d9057607bc3d487ab110e227497f8bf728d6202497d8725068a1a5415c82a50bb208a40738198887f1b2c0604229845237a21ffc1f105b10c7606b80dd063901e61ff807900a644f2216cf7721d212c486044258d0a17b2156c5130c0d05360a682ac87271dac226804903ad0bd61c982f483f705740fd8332882f121c98243fb8e36015c89743f9872a352a04cc15f01310fde0f8809487e7081404a43f18bea15ec22243db890611921ecc3d908e211bc86c43d9a1ea11cc862436586ca3b921ebcee520ee11c483e43d58ac613742dd43cba60e15221d8c4f714c90eb62588f86871f07cc16f438d83e60c0a1c5c1f305b10e1e0f98268870707cc0ee438183e60b8a1b9c1f3027d0d5644a83ad0dad016e02d80611f710026004835507720dec0bd435586e60e8c1c0840d07320e7c2dc835487030ee41bdc76127b90dce20683b908390026085813100110da61f586a886cf03b416c810100b10d8e277809486b3037c0fa82be86af3bdc1d5435583ba090c1308e59049d019e2bb806684df025c057826e86a31b8c37486e705b219fc181400b892a012422840078016001a04ac00b012904560058114868b002c8ee434380161fb219ec00b151d0cd60058bee8667002c59f433180162b9a197c00b18790c9e0058c88864b002c54d43218016321a18ec00b15510c6e0058c288633002c6204317801631a218ac00b18c10c3e0058c70861b002c557430380162e42180c00b15fd0bde0058c7885e7002c64742ed80162e52172c00b19210b8e0058b8285bf002c5af42d980162d3a166c00b148d0b0e0058af4857f002c63f42bd801631d215dc00b17f10ae60058c4e856f002c54242b180162ba2156c00b18a50a960058c548537002c62242998016315a147c00b16050a260058bfe84e3002c60c426980162cb2133c00b182909960058be284c3002c5df425f80162ed212cc00b1751093e0058bca8497002c5e7424380162f9211ec00b17bd08e60058bda846f002c52e423180163232117c00b18d508b60058bdc841f002c51641f780162ada0cec00b186105ae0058c3a82c7002c61a415d801630b209fc00b171503b60058c5081bf002c5cc402d80163122014c58503b1000e8ce86c5081e000c1e5829d233a013406f845907d618fc0168109005203a62788c22805318fc016919d081e1c7c001804d02d6037c08483cb053a11641f580e90736457c01082c9045e058c14080190d92151412b939723860eac77b8c2300521b6c36e871324d6162a014c319005203b40ce86ff0a1d03b618c80292462155c0ce40e9805a008400c863f081e4674001804d01be095c266831924ae067425c829d22be0f2c22c83eb02121b24148896f236a071409f816f07761c1435780f70bd61d4444b889b113a221c3ba87ab03de0f6c105815c805b46743648003233a013406f83190c7e095c0169257052204cc8b2402d80060b2420783cb053a467402680df08b20fac31f839b05021b2c01680c789ee3082016c10f00f6308c27891c305ca00b2026c6a323bd000e8ce8003057e18fc0638257009a43e4a4e404d826218fa001c63f018e467414e840f00060b1c152804d01be03b418d85a68007) (q (ReplayFast.packedGroup 6 0xe0c8b980c104ae0edc95e8479037a169209ec13d025e007408c81f30666077471583a322e64d6406f80c1076e0e2c8b18187110a350c23c91390b2a0eea09ec12f00020be41c3401d803a161408c8c23003a1614000813d03170e1c17c81aa827b00742c28583023210340c5813d02560e34271838a827b00742be81190775007609e81e3038a00041c3838f05f203f40d5838326b20e8c1c580c10dd20e1400e8186838b04f40f1800107324cb40608387076a0edc17c81ab0706095c3ca8479038a16920f1c13d075204ac092812d027a15ec2c0811904a2078c27582b71d52498c048844d1d62449475742b78402089423691b91d7e44947604251823249d41cf81c70ec2507c2bd84eb0d9e3c0c1dd825104be03c47558eb10a963ae212fd0b107d60efc2cd41e39d8a078c75a413d827a04bc2bd825f0c0a04b408c845f030202441198f0084bf049409686051d99078e275846c8193032412f413d827a0464160419189d6074209ec119184604f408c857b08be064461581250c0a3ee20c8c233030307cc15b413d838a073c04e85810af6351c08c91b9245e04f427580650e36046422f812b03c63db47b98f3b1ef210542b8823303022d9a09ec097027a06443ca42e9a20e449486942c3874200f202cc12d02563aca016c02d00b1097e26084aa849b0934520424f8c1e11920f3c6330cb6079a104c00f08a105560aa820b14d1055627b9482827740548988fff206a04ec0d48154825307245b48b150252290c1818205283e2b2a0e4c1290416290a094c4f7060503760fa80dd07c20cca01fc6cb0c0d00f612784f10077097c1cf81c9049e070c1cc81cf0ec213dc8b384eb03a20aec982803f0c0e09442d482c3263e00ec01e8e2b116a1b3c094832b08560e4422d8f1c825304a4104403b89d607448b386ff007500fe12f824f039e13dc27581d122ce0e7c1cc85d70ba61bfc174803b85d61b3c364803f00760bbc16481ad1f4a2e6a175c76102990ba60e781c304be093c3b082bb04a10b9628e941485a70b245d642bba82a0ac62d0851d278e0f3a0ddc5f3081207d48be81ba84bf0aec160424b8496097c521424b83e60ac210dc21b0416092a094c129224a3fa47b742c185820b360f9898a85830b0451842c3809202dc22642c184162c3215fc1f303ea4bba15dc4f7049d02de2e980b6819f169c067409b8bea026ca0c42b784162d9a158c20b16d1093e127839900a90ab611990ee854b1d8c02e42618002458c15d424f80aa093c1c18066849f001c12185d1073e09841278e5503b90a8e2358682811302241d54299887a0eaa043c0870755024e1c28092841308248734295876239220b7c49102dd007e00f812e851f44341e5400b8c8a002a138c6450029026e2e985f5055e13fc89e86790a7a46dc007809a83130eac1b291d707ad060e0c1818884cb4a1427f859284bf07d454b425b83ea2a22126c1f51529092e0f98b648317019c8b8923c830f0b6416f818b000209a41ee81870495062e0c587628497221416c916301f909261f385d103e20b7c16c918b030e2212104d00d0a96441a0b7c0950b02475a0b5c5f50559022e04583aa824304847564163823205ac0b1820b0411058e08c816b073e0e1c1c0816328a605ba122d237040e074e0f88a3a828f074c0a34117a77a46da010c0210036045a114c2290bae05aa0c2c185075508ce22b83aa843b103c1d7402d805a0cba0fbc7090655078e10581e2837f015c708416b8e7203f40b0c16b226a05820c5c73901f905ae0338c23003e0e7c0b18a1906e505a621d83aa82c738040d5414da22a44243919116804f118430d8619004d02b68378fa5035a02b483f414b84b6196451f4027a372006400d8026828f0ba404a4115822a0ac40a98300822b052c0a640b99ff240da059c44f0e9a113204dd1450c9e087429384a5089d025e207818a8097001c3b1404789ea011c0068097049a012c10a824a812f13bc04d80470546025a04dc04709de001c125824304b208e413283fd0dad025e0038215057e009415e8e4905360454328402d805a0cc40f88332805b00b48b188852272025c18d840b07324cb41da83330c162024124816a812f4f540b1402d82ba07d4199401f82320e1c0bd80018002019c00f838280030fac8368001073e45c41de83f5005a025c07e816901420384059833b0a0e0d1c02b86e319164fb2016c001005a10a48b883bf07d650141fa8b7704be08b40ee84c7047100b636981f6800307dc36983eb03ee41b4000922722ee0efc04d84ef01fa17440038233028e179c8d386cb09ea1b4425180a1026200b402c8e59063500b605c8e5901da0d9c01686b707b23b220a3c14701f905a636881f6813700048bb83bf07d6028c0578135037d00060fb83eb04e20a7400086d1058d000613883a303ee106483681690d96000414e83eb27b6328c004860f07a2026c122416984e207dc365816884e341b407e85d10746051e127814704bd07de0fb806707d6108400393dd01820e7c138805906660c6c72c832e84e303041cf800707d6108413880b9061d09c6060839f000e4f3412193cd0ba2051e0a3826081730c6405c822e83ef4f341c141878e16100c1c2830b22721f8c0c387eb0ea60d7c1998295185d019e0fb806707ce17440fb833d02f6308c1668e55287a) (ReplayFast.packedGroup 6 0x692010c03303f607e402584f7000e1d8c01084ef01b60dfc02b81c9004a0c0c35b815d0006055c1a14057860a036c8e1938b047e0a4a019c1fb03f2012c27b80070ec6008427780db04f200cc77a839b00b60a3c8e180571e11016e7768f010552036c08c81dd1df6071c8928ed71e1a01ac13e82ff05e500ce27b80db09de008402580070ec607e40fd8279055200cc03091f500b61e3416a403383f607e402584f7000e13bc06d828f006604c400182210aee065a030c119031a053c86489ab27b2411413e90da806713dc06d84ef0042012c003876303f207ec13c82a9051e470c01990ab00ae43c2019c4f7006606fc2bb90b28067018406d93d909de470c0d384f70232015c8429109205a26ac367827d0066416202bc50d0a5e14c40e3857700ae1c6c09d4279860242ec870839b22220a3c2bb83fa83f713dc0258c2083f313dc02580af1841078e1a282ea83bb036c86a835700b63c220a7d0ab03c6428a098c0af0742057c25786cf0a99012e27b84ef000202540258397073a0772025c04b01821b443698d1d026a10a2025c4ef09ee000404a83eb22ae0772010c4f7000e036c943804b02620084a21829109020bbc02e802c804307ec06d928709ee008407f8c20804307ec27b802107363082010c1fb01b613dc00384ef074e053c010802c829f03f49438007053a4614177868b0212042c0bf83b3069a03542bb84a304321502010c4f701b604c40259287000e0b441528481069a07e436a828d0c361044010814e83f713dc2778001072e0e740424131809613bc06d84f7026604d409883eb0bd20302098c0af012a091c9438007054a07ea025c4f7000e1b4402581350592028414091770ec5012e06d92870da63034148804b09ee13bc0008397010b077404a404b89ee012a02dc2a901b647d43c6829b09ee001c27786cf0da6016c240928705de017401680ff08a6025492181fa80b71b4c36782a901b647d43c6829b010a13dc08c830120f643ec4d5904904fa09e46c582c9204e266c098805b00650b5608c911d211643dc4d5928720a90a6e06d81190d961b24884908b21ee118c0d19287272e404489090551f8601a416a92d8844f08f40b4823881db342407641c9882a0632047d0d5011e3c220dcc6e7047906ce147858706ad02960338113027a02947d5417f86861ce41a285d10366072417b831502a60c2c611817f0fbe13d440f84ef03720c1a0e4c22703ea0722113c153284e07d416f41b383660a6a08ac3450dfe045409e8226861f1b9c524430d897e014c294935a86074384180d0fd23ea3c5217ed0cd205643a47de8aa720990bae1758f1685f33af47d091f51f450bce82491f51dbd0bae87191f521fd023e8fa90f0806700cc213808e815b02b47ae42e78c06107a0e0c1f5038105560aa8c0085af005429481e78c1e079c00c91b6856f483c01742b1a20243a49ec8f0485473c4c87d91f521bd09467828207a19a1e3488040cd819a16ea0f7cf05219a47d487441a19c3606820f3c611089212aa0d4c1e7036a06a476a41e783de3f420e9c1e70baa092404a820704a2079c2ea8249012a44d491b81d284a313dc0f3424983ce15ec0ca839505620762114c0f105fa052c7ae421182d243520ddc1bb0495079e0b081e7032a0e54108928704f60de42ac81d88423079c11481950b3e16842b5857709de177a083c59f0b42041a0f3c1e7045236ca0f3c62d1841078e8fa8ef483730bdc0b482bc820f48e42b44101880a040435b8d09113622743e687ab05ce370c08341918b9a009425093ae822b1bfc08a8167068a3cdc0958fdc831b41d483d91f51dd905ee04a84eb06c605ea074d07d20de449483b40db81d2063427a84f109ce064406d80fd081616e412140db80ce06e406d82388373007c033419186e6019a0c6c4f109ea308c0c6839704a21a240c884f509e2019c27380f104223d7c7ab81e30d961b447b18f610cae18bc39482a31eba3d9442f8499091611fc3c082931d5a3d647ad8adf03723cc20f1c76f031b06341288689032213d4278806709ce03c41088f5f03c6025405a83a30c3e058c7568293234e21847ad8f5900c2079c22141e389ea13c40f1418d89e213d4273824904a2139c27884f5081a03f48b885d100ce06341c58e55071d094627a84f101d2139c033800107e503a627a80e8843b0e5c12b821c849302540f1c20500cd077612480fc8323139c27a84f100ce04f41f9412d89021b24177405983c6007408c812d024a04ac02c91671e4504b608c812d08da13ac09e412d827a04640c8812c838b3ed47db91251f7504b6092813d003a046409684eb044a07147da878d23ea3eec8de8fb6838b12749c5860f236e3eec9ec8fb6825b0074761406f827a007408c812d024a04ac0e2806f03ba078c12881cd007a010c67842519d5200f493a41dd83c601bc00e8d05023248bc0e2916700b101be0e2812b025a007408c806f03ba48bc0f193fd1d65078e278813c83bb01bc0e2813d09e2007408c93fd039901be037801d027a04ac09281191e4613ac112406f827a007408c806f00b2003c92f83eb06f6044a0e2d41f0279062e7b791251eed0516970820c827b04bc000818b038a04f40a2812f070610348b880fd074645cc06083d307160e3c18583850dd20b5c0c341c5827a04bc00083990316)))) (q (q (ReplayFast.packedGroup 6 0x16ec5d680a719ca080c5254021800e15ec00681950dfe010468c93950041015e003875b007d001e01f8057000e018437f908f0ec5018600381950aee1d8c84780f707324af40ec821904dd015e0b08057032a308c1cc932d257a0fb409b928700c1015e01f86ff0eba308a01fc03f00ae0e640018c2280af015c01f80031846102c12083710dfd015e01f81950aee015c943856f28321c4c38a859f0006018406983ed1845015e01f819504da0de438987150aee015ca0c859f01a6000c030c5770e26019c09e809924b638fc0744057832a15dc13d81d8807f20a401f839500ae1bfa01fc03f0af64aba01fc57b032a0aea015c1d3282a074c1ca857b1a86065413d85f5062211dc01f80030056025c6f693fc80571d6c2bd84eb00061b4c1c980e90226092c7d88183024a1b9c02f816921a100860ca857b072a09ec2b782bb067e0d04953812308ee008427580030da6074416980e8805315ec2fa8395032a057ca0c827b07f100862bd87150e260e54188819500c219ac1e083c30052074c010815f0135008608e8021005605940be828a805715ec2838235010207642bd85f5013a00fc01586d1095100a60ca8395005101861ca819500c200a605a802880c3141c188811d04ba00ac0ef836f0e261c5401084770af617d43828395001a074c1b680cd053e0a9c27f855f084a02e41ab80af09d606ec11440218eb6008202ac02500d6019c93a839f06fe01843b0805f0b9e019c02a81f70e36445c0318b2480ab019c4148a39146e0154094406b80c2019c3b083e7012a07c40358a390e160e246708829025101ae04a8a3906561c6c0fb80670ec205e40cf901480c3019c030847707ed0186033869f1461017e51f805f03ea2a4a02fc025147d016e164803480af175ca0a405582a6509a025c5750bea06541cc93a1250a076433c83da806b25645328025146500ce2bd82ba804b009427583f7005b000c01284eb005a00cca0f9219283e038a019c02d01a2009493a941f007a0e641cf80030ec213ac06d9409065a0faca0e8047077e128c0898033009601bc08d8ebd0f1a3e82019c025283e49d41cc8761283a0e7c01680d107d60cb41df82c504d602843628003022600cc02e8a4c805b009493a941f07320e7c001802d006a502402540478d9e097a01ac02d004a49d4a0f8399000613ac078803500aa015c0238a5080af49d41cc8e2b07e2044c38d81f71e550156078927507320e7c53f8a7914fa298c2f8870b02a22a1c71583f102261c6c7954035804a1d8493a941f000613ac078803d1d76009493a941f00060e7c0168399006a1b3c45a804b94a2293c023ce5914bd00d60f581ed01b6009493a941f00061d8427580f1073e155401a802d07320dfc20986d50d2a3e243c6935114ae294452784b706160d7440b403583d63ce40e38f5c805b009493a941f007a000c275806f005a00cc0788120806703ec07c927507320e7c3b09409283a060c6128e59183900b6012927500de507c01e80030ec213ac06d802d065a0faca0e83bf0946044c7d082f91d7a3c743c68225237e3e9a016c02500de000c3b084eb01e23d9a012c00303e6019a010c5d701a5005e1228094800713dc00384ef0042011c00b84f7000613bc0108032802f13dc00b802109de00b401282bd00be0572016c02109ee037400b84f709de020a010c4f7002e13bc04184f7004203f400184ef000e005c016803528d607d4446881d032100d6003802d023207d414a402d80960b8a00bc03509ee000c13484f7005a005c1a780fd28d6223440e8885227217349d7859927a500d600b84f7005a13bc001834f01fa0154019943f110a00d45bb826080ab0d3c34880fc805b005c27b800709de000c02a80f700961024019802d0462132c197402da8d6221489a9139005a03ac076404b8b9e037c134804b027d01562e780fd045e0a24025c4a12761005e27b84ef002e0084171831700960ae45bb83f68097001c72c8326802f13dc277832100060674a418297000e0c9c1f284071a12225c3b28309002e0c5c20582e3020207c41cc8094802f001c193948307ca005c171404784620c9c19784cb01bd00cea41826704d2132c19a40218096008407b800309ee001c27780db0ec6011c0ca80550d9e1b248eb8097006501560258021000613dc00384ef01b603d412181b904b208b411e8227047225a425085c90d3250ea019c2390486089c2698258804303dc27b8c2101b600cc0108247026a13dc08680a3008e0b740ca85770b22033a010c0f709ee012c010946900a90086364804b081e0aac01982ef04c60354010404b81ee031a019c0f709ee042c084803301aa3082010c4f7004100ce09980f709ee3084010c0b1008d000e27b802109ee0004001811080430154001c0210d961b1427b84ef0006000415a823b0109000e27b8c2109ee02bc01086c900060a441cd80fd01fe05fc27b80af00421b240018291073603f406d84ef051a470c11180ff000e00cc0d2820f03ea0d4416c82df0bde024a001c0db250e02bc01086c90d961b1427b84ef0096000c2bb8357032e470c16480e501c24e2c0c785b70add000e0038677250e02bc147800323ca1afc30882a10df6114c0f14003800e000c0ab817f01f9012e27b80af00421b2427780db036600ce27b800709de04c410a82210006) (ReplayFast.packedGroup 6 0xac21c802f04a20214789878d010a446a017c6d3005e0464337834d237a0b6c0498224805f00ac0018f03017a19bc1a6928701261b2402f812d02d20174539402b812600ac01780050072435c36990de8073106c05880630166004400791b700ee183c225852700f100be73d8e3d0c8a087a015c02b1df23c14017855b007249c40d48100807300bc0538ff91db218d42ad8ed50ab2030c2a880b1198a00142618eb7250e00e476e80690f764704115831f0e463c3c9498116805f040c29781071e1d00ae07f802b005e106c00280b6805f00bc002855b016e49c40d4402b81fe00bc0458087011200fc0588e6d000a024c015806385ae1daa01fc867209a19749d6841b01224c0c80784c91f7a442c7bf82e1018a0382015c02b1fe100be084802f10ce41349d693f90836024480780c309923ef403482b71efd00be0848e6d000a02c4017809d09fe16ec25f81e7089e00440078076805f0f24943904d04023dfc05885471cda001403184bf0b7615942b080c3201e0d6c03487bf0f821e643c09475005e3fc47de8053007e0d32084c005016e0402083c1a304a5040e8dc810308c1041605180a5019a46e4081c60f0411040604a80a5014609d205bc081015e12fc05b841f0aa2006e8dc846100364b9207fc681040e021486f40b5816a435c77c93d9218502d605a878d224a3bfa07ec49300c903e617490ee81c303840b8817303c9038610b8433085e1f043c7825502ea040a05dc085054502de04e80af0a46107a05ad0f323ea3c2a054c44b089a184c30880130a1602a2055c0850d3502a605780810022003c00684ab25e5027e78491090f1a435203ad07d1dca4f6483b40739e0e441c9ec90ee80c300cc852404580c241f201ec1ad0592055201bc245006d00ee1d1803a806742b4892909c8017060412640018126000400580b50152028c227844d049e00ca000c001001600f404980a301d601cc16180b10006011405a80d5008501ce05880a3008a02d406a80b68087086c1258169008501c610d82110495011605a80a3016213fc07081bd093500f6051803d09fe03840de80e4807b002c075800b016a028c001824b218205a4049821a8003002c05a80b10146000c3438285050e03ac06a86d3091202f406e80010fc206f41a4803c8047008c12540438dfe07fc868400b8016010a01ec1ff21d9002e005803d014601c41918075013e01cc003804501f2439a022c681038a429480480fd03d62c2a021c03d014602ec021804501563f840f08f688157028c01e80bb008a075402180ab000e000c07f92c50ace1224080810503c23df2082c1e10e4e3e12080cff31fb20d4c52881f3161503fe05180451fd6028c02181e11eed02ee00180db017503f61899008801702c40518003001616b499d400b8146000c07e803d214a002c051800301fa0124873848f228a1ca487640fd809201d423e80ba81f73eec2448fb681f315bc33680b103f903de27f80e081eb0afc187824a816f11949e381448067039427f81bd016d0006019800081e70b9c00040ef846e0002076c2bb000103aea0f800081cb4e8400040e385ca000205bc0b70001038698f800081bf05bc00040dd82d60002059c0b3000101e603c800081af0cb400040d5878e0002069c1430001033e2aa8000806300c400040cd9b2a0002063d409000102f64148000817349d400040b18bea0002057c5fd0001029e2ba8000814b160400040a38af6000204ec5d30001026e2c2800081331d6c00040978ec20002049c4eb0001021630280008107180c00040818c020002035c5ff0001019e2eb800080c717540004061a0de1e3477240578cde4a1c1a682ee807f183c228402b836a3c12014c029001a00043028585093215fc272809502ce33440da8d6c80530004302800d0b0a15e424c857f09e6139404a80170c5a1c6c0148ccd040a07da014c3bb0e1206d40d78d6b0342365a00fc49f06ad0006000800300cd00060f9812f003e035c91e80db005600045b8837301be17bc50c81ab00520e2c8b18dd1110a0e3c89c87510d5e08741c14001825e000409e811902c603c4171803f030e3d9a01fc13d025e03bc00380df06aa0bb2015d23d01b607cc384870b05da001c1c74029873e3804199402382d2086a003c1950056008c00380030362308a003c0230056015c0038577000600a420580670da61d74012813d22e20d1416c812901be3bac84481530f1a02f2011c02b00ae001c0118577039600a4274800300ce1b2c3ae932d068a045407980a480470654010827b0056015c00380230ade1c5401f84ff2832167c29f853b0006041401084f908921b2c04084a9270603541e283bf274900fe01580570052423c02b802b004200a400381951a86000c3ae92bd068a00fc9cf402b80ae003400381950bea15ec3018063004209ec6a19419079e0114015806080c7000c2bd819503b2065c1cc82c080c316c40bb405780060184414805680c3065403080570af65054172823703b2041c1248715254a46da030c1950066015e43f8c22809743448769125220900fe12b80a480530c743b14021873600f2003c0070052454402580208053000c003857b0bea00fc006819500ae00842e984ff055e00a4a0c87130e2a04e41e6925d278e4a1c8db86cb244a184427581970032089417784ab0592)) (q (ReplayFast.packedGroup 6 0xeb2005c001000a3c0c36786d30006024c005805f001a0b4404790d5221e4214142829904ee40b2006c00b0002001478186d3011e024c00180eb000a1b24367828504fe016c0b68fa5133d002e0758001000a3c0c36486cf0006024c005828504fe004c078803d01b210b47ae8f7f1f0200347a84013800a002c13f828500023c0c36486cf0da61a0404982a9059205b484282fd024a3efc07d8f9d001b1a3411982fa801700040028f030da6023a003c0050da64212002c007000200149fc809308364c14384910721a61e34783400781260004002841b260a000c22f832b00de0112002c00300020014003800d08bd001e00380050002000c049800d0e12086c00580f90466439c38d90c10582008401180610e5243c402580990da2039c216815f05ea03c2006c03b0171001e049800100060014024844f0c9e06640a680970e120ab4005400580060004002800708be01bc03a400780060034119800721e2025c160400d800a004c003c093003e0004003800c80272c4c016820b17990016000800306560014006c70900e500160028001003e024c003d1c303321c6c00a8159073609cc0eb4005800628c401682cc8003024c06d8001000a112c88682cf23ae001c05185b7029a083404b800d009e01341d2400d8002036c00280a30896183c226800f00224c1c88680652386000c08791b7031207340d68034800b02f427f809d0002036c00380a30006026404b86d1000a017c0098a49148228e42e683e7094207a400693d480270704001805f0b9e13fc04e83e70016096c3858809094207a4006c897006a20649f7400581b600340008007014602c404e85cb0072039406985b706d60f52000c0a30162035400d80930032036c00380a30006001437f92e1004e00a400f8001058600740198013082a017c54b816921961c9c96382e88053006400286ff25c2036c0518465236e064c02040278032001437f801d0126006405180db0006008c837401d873e02e2002c01b0146036c00e804501b6007401380050da2036c00d80a3013d009e06d80a30036007400f9287008e024c00c800301621a540138029272e0d3403d86d50c32020c04b80cb001a03cc2b080ef03b248bc7c1802b02ee0e84160402b82b6014414681da8053009c34a801d0052006c00c80a301b602c4023801f0126000c11291b72412186436a80c9012e03cc005824b0046086c27d84a10bde0ca2014c0270d2a006c00c80a300063e0c79181250052033c07a80970da900a600180a101ae03d2013c6950566034404980190146000c095805f006a12c405080d701ea434200ec01b0126006405180db0002115400e809701d2004c00180f50095007605180db0126006400180ed038602e4038401b8126006406d800701461b4c00d848901da03740de81c30cda1c6405c80b101aa122406e817d00061b7c01780428037028c06d86d3011e028c06d80030da61b24367809300324a1c24091bf2712015c11280e301de076403e92a5073e0e841648bad01590066051809d09fe14ec06d8007016200642b682648033028c06d80b10036035400c401b81ee000c072861d003d006605180f702be027427f853b0432036c00380b108ca46dc0238019032601fc049808d24ba0df42b2401388aa04ac09281c502da062c7be4009812601b4001809b014a028c004801d08be009c00d80311ff2113422582cf0ed644340088013001e184c30884ab0a161c240cc80af010200a4034802b08822ac47504031813602aa00dc0a308be026c05280cd020a46e49fc801b0c32006438484ab0436092c0b480af0102391420f40278132026c052806706ea1ccc051845f015e00c49fc80270e12086c12581691c8900c604c809b014a019c1ba809b0d350076004806d0146000c04d80a501d602e41cf805d004a01ac01893bd08c2061400e8a3080d7028c04d80a5015e0204014802500aa00742e5802703090026001809b014a01ac04b80eb01720e7c0a48031001203c401280550426052c00e8f6480d7028c001845f01363c0c0d380df014a092c042806a80bb026c02e406b80d6086a036c0a3082e029404980fd010a000c0e780b908be026c10d824b00d7002c0b482332191014e049814b019d011e65d8e670f1a38ca004c04707d6108c20583bf0182000c1cf800901b61b3c05f82cb058e066c19c814680130304001926700a60e7c04a8009018e125c012804f02520154588808b02d21c02004c06b00da0fac001840d00120a7470a807700f21b047404079853a103470086c1066d01de001806d053a498c91a930105060da2036c06b00da464a035c0030225018e5b8843701e1014e02980a502f6000c0f88a3080a7029401fc20502f500de0018036805f0d1c1a483ef110100ae2dd81b707720d2a002c02b000a00fc02982b1016a00bc0498069012900be04080af000a069c0da806324e214c425f802f083d01a60498081015e028c052844b089a184c3088011002612ac285841e80c73fd49ec8fec80bb024c05180a5040202a2029c02b00a602ec0f7405580aa2922029c09300ba00fc029849d0006470c093805b835a016a02ed29b010a10c4029c49d1efe02147c7403f807e00ac0f782b1093a3314002805d00a601ac789405d9d6e07847684053861a09c201fc0851e2500be02981408057) (q (ReplayFast.packedGroup 2 0xc04980050002005c04b8025146a290402a86b700ce031c031814b00a63e42002c03f0003036c004800300020eec00286cf0126000c00391c3093a016c0028093000e4c440088003001e043c24e887d023d001e006800b00b2001a006c00b0002001478186cf0da6000c049805f0006023c86a910f03a2) (ReplayFast.packedGroup 1 0x5000e103401280970002024c04a80db0006507471593dd01e2052c0298055076e022c178869d1d75001e0008036800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35532 : (runProg 6 (evenMask 217) (s35532,get4 s35532 0) p35532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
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
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h44 h60 h63 h64 h78 h79 h80 h88 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35532 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,Z7330,(R u1 Z3 1)⟩,⟨(R u16 Z786 16),(R Z4627 u103 103),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1565 29),Z5455,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u104 Z2472 104),(R Z6478 u88 88),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u65 Z130 65),Z3866,(R (R Z7669 u44 44) u88 88),(R u65 Z130 65)⟩,⟨Z1029,Z4831,Z1029,Z1029⟩,⟨(R u104 Z1850 104),Z5769,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2628,Z6662,Z2628,Z2628⟩⟩,⟨⟨Z320,Z4103,(R Z7818 u44 44),Z320⟩,⟨(R (R Z1223 u20 20) u56 56),Z5042,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 Z2115 109),Z6086,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2996 u124 124),(R Z6855 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z531,(R Z4340 u103 103),Z531,Z531⟩,⟨Z1414,(R Z5279 u79 79),Z1414,Z1414⟩,⟨Z2281,Z6260,Z2281,Z2281⟩,⟨Z3357,(R Z7018 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3679,Z7519,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4740,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1655 u80 80),Z5521,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),Z6516,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z177,Z3974,Z7695,Z177⟩,⟨(R u93 Z1077 93),(R Z4860 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1873 45),Z5968,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2771 120),Z6702,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4211 u79 79),(R Z7842 u64 64),(R u16 Z358 16)⟩,⟨Z1309,(R Z5210 u79 79),Z1309,Z1309⟩,⟨(R Z2162 u44 44),Z6128,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3051 u127 127),Z6892,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z562,Z4394,Z562,Z562⟩,⟨Z1453,(R Z5317 u20 20),Z1453,Z1453⟩,⟨(R u109 Z2314 109),Z6358,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3455,(R Z7108 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,Z7585,(R u1 Z45 1)⟩,⟨Z931,(R (R Z4776 u79 79) u103 103),Z931,Z931⟩,⟨Z1734,Z5593,Z1734,Z1734⟩,⟨(R u113 Z2549 113),Z6556,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z193,Z4004,(R Z7734 u44 44),Z193⟩,⟨Z1139,(R Z4925 u79 79),Z1139,Z1139⟩,⟨(R u104 Z1954 104),Z6008,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 Z2867 120),Z6739,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4256 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,(R Z5233 u79 79),Z1353,Z1353⟩,⟨Z2186,Z6172,Z2186,Z2186⟩,⟨(R (R Z3182 u61 61) u64 64),Z6949,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z595,Z4462,Z595,Z595⟩,⟨(R u93 Z1491 93),(R Z5350 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),(R Z6400 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3505,(R Z7155 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R Z7631 u64 64),(R u1 Z92 1)⟩,⟨Z972,Z4799,Z972,Z972⟩,⟨(R Z1812 u103 103),Z5658,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2587 49),Z6594,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z276,(R Z4056 u79 79),(R Z7765 u64 64),Z276⟩,⟨Z1167,Z4961,Z1167,Z1167⟩,⟨(R Z2001 u40 40),Z6050,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2942,(R Z6819 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z505,(R Z4294 u20 20),Z505,Z505⟩,⟨Z1383,(R Z5256 u79 79),Z1383,Z1383⟩,⟨Z2230,Z6214,Z2230,Z2230⟩,⟨(R u120 Z3310 120),(R Z6977 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4531,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u29 Z1507 29),(R Z5401 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z6440,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3570,(R Z7241 u44 44),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R Z7363 u44 44),(R u1 Z11 1)⟩,⟨(R u16 (R u14 Z790 14) 16),Z4656,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5468,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2490 49),(R Z6486 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z156,Z3875,(R Z7675 u88 88),Z156⟩,⟨(R Z1036 u88 88),Z4838,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1854,Z5809,Z1854,Z1854⟩,⟨(R u120 Z2673 120),(R Z6672 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z329,(R (R Z4190 u20 20) u79 79),(R (R Z7822 u44 44) u64 64),Z329⟩,⟨Z1254,(R (R Z5195 u20 20) u79 79),Z1254,Z1254⟩,⟨(R u109 Z2128 109),Z6094,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z6868 u44 44) u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z536,Z4350,Z536,Z536⟩,⟨(R u60 Z1423 60),(R (R Z5286 u79 79) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2291 u124 124),Z6272,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3375,(R Z7026 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R Z7546 u44 44),(R u65 Z32 65)⟩,⟨(R Z906 u20 20),Z4744,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5527,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6528,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z181,(R Z3983 u79 79),Z7703,Z181⟩,⟨Z1095,Z4871,Z1095,Z1095⟩,⟨(R u109 Z1917 109),Z5980,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2776 120),Z6713,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z365,(R (R Z4223 u79 79) u103 103),(R Z7848 u64 64),Z365⟩,⟨Z1322,(R (R Z5214 u79 79) u103 103),Z1322,Z1322⟩,⟨Z2171,Z6136,Z2171,Z2171⟩,⟨(R u60 Z3067 60),Z6897,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z566 16),Z4414,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1463 u124 124),(R Z5322 u20 20),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2318 109),Z6368,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3462,(R Z7113 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R Z7604 u64 64),(R u65 Z65 65)⟩,⟨Z936,(R Z4782 u79 79),Z936,Z936⟩,⟨Z1755,Z5612,Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R Z6566 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4010,(R Z7740 u64 64),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),(R (R Z4929 u79 79) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1963 104),Z6016,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6744,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4266 u20 20),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1357,(R Z5238 u79 79),Z1357,Z1357⟩,⟨Z2204,Z6184,Z2204,Z2204⟩,⟨Z3206,(R Z6958 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z605,Z4490,Z605,Z605⟩,⟨(R u93 Z1495 93),(R Z5357 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z6410,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3531,(R Z7169 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3818,(R Z7639 u88 88),(R u1 Z102 1)⟩,⟨Z982,Z4804,Z982,Z982⟩,⟨(R Z1817 u103 103),Z5675,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),(R Z6632 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z289,Z4064,(R Z7777 u44 44),Z289⟩,⟨Z1193,Z4986,Z1193,Z1193⟩,⟨(R u104 Z2069 104),Z6058,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u60 Z2959 60),(R Z6824 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z509,Z4313,Z509,Z509⟩,⟨Z1395,(R Z5261 u79 79),Z1395,Z1395⟩,⟨Z2236,Z6224,Z2236,Z2236⟩,⟨Z3319,(R Z6985 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4536,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1527 93),Z5420,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2393 45),(R Z6450 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3585,(R Z7250 u44 44),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R Z7387 u64 64),(R u65 Z20 65)⟩,⟨(R u16 Z795 16),Z4702,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5476,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u113 Z2507 113),Z6494,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3879,(R Z7683 u88 88),(R Z165 u20 20)⟩,⟨(R Z1040 u88 88),Z4849,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1858,Z5855,Z1858,Z1858⟩,⟨(R u113 Z2719 113),Z6680,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4198 u79 79),(R (R Z7829 u44 44) u64 64),(R Z349 u103 103)⟩,⟨(R u93 Z1281 93),(R (R Z5199 u20 20) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2146,Z6102,Z2146,Z2146⟩,⟨(R u63 Z3018 63),Z6876,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z546,Z4374,Z546,Z546⟩,⟨Z1440,(R Z5293 u79 79),Z1440,Z1440⟩,⟨(R u45 Z2297 45),Z6280,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3385,(R Z7033 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,Z7559,(R u1 Z37 1)⟩,⟨Z922,(R (R Z4768 u20 20) u79 79),Z922,Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5554,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6536,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z185,Z3990,(R Z7716 u44 44),Z185⟩,⟨Z1108,Z4887,Z1108,Z1108⟩,⟨Z1943,Z5988,Z1943,Z1943⟩,⟨(R u63 Z2801 63),Z6722,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4233 u79 79),(R Z7852 u64 64),(R u104 Z383 104)⟩,⟨Z1329,(R Z5222 u79 79),Z1329,Z1329⟩,⟨Z2177,Z6148,Z2177,Z2177⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6905 u88 88),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z571 16),Z4428,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5332 u20 20) u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2322 109),Z6380,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3491,(R Z7121 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7616 u44 44),(R u65 Z69 65)⟩,⟨(R Z959 u20 20),(R Z4787 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1762,(R Z5627 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z6578,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,(R Z4019 u103 103),(R Z7751 u44 44),Z247⟩,⟨Z1148,(R Z4935 u79 79),Z1148,Z1148⟩,⟨Z1975,(R Z6028 u64 64),Z1975,Z1975⟩,⟨(R u120 (R u104 Z2880 104) 120),Z6759,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4276 u20 20),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1368,(R Z5245 u79 79),Z1368,Z1368⟩,⟨Z2217,Z6194,Z2217,Z2217⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6964 u44 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4496,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5374 u20 20) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6422 u44 44),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3545,Z7183,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R Z7646 u88 88),(R u65 Z116 65)⟩,⟨Z986,(R Z4818 u103 103),Z986,Z986⟩,⟨Z1828,Z5700,Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R Z6640 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4079,(R (R Z7781 u44 44) u64 64),(R Z297 u78 78)⟩,⟨(R Z1198 u88 88),Z5003,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6066,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z2978,Z6830,Z2978,Z2978⟩⟩,⟨⟨Z513,Z4318,Z513,Z513⟩,⟨Z1406,(R Z5268 u79 79),Z1406,Z1406⟩,⟨Z2240,Z6242,Z2240,Z2240⟩,⟨Z3328,Z6996,Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4572,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u93 Z1533 93),Z5429,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2397 45),(R Z6458 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3594,(R Z7273 u44 44),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R (R Z7505 u44 44) u88 88),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4735 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1639,Z5501,Z1639,Z1639⟩,⟨(R u113 Z2511 113),(R Z6508 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z173,Z3883,(R (R Z7687 u64 64) u88 88),Z173⟩,⟨(R u29 Z1050 29),Z4853,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u104 Z1862 104),Z5960,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2754,Z6692,Z2754,Z2754⟩⟩,⟨⟨Z353,(R Z4206 u79 79),Z7835,Z353⟩,⟨(R u93 Z1293 93),(R (R Z5203 u20 20) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2158 u44 44),Z6118,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6887,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z558,Z4386,Z558,Z558⟩,⟨Z1445,(R Z5305 u79 79),Z1445,Z1445⟩,⟨(R u45 Z2303 45),(R Z6292 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3427,(R Z7083 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R Z7573 u88 88),(R u1 Z41 1)⟩,⟨Z926,(R Z4772 u79 79),Z926,Z926⟩,⟨Z1712,Z5567,Z1712,Z1712⟩,⟨(R u49 Z2529 49),Z6548,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z189,Z3995,Z7727,Z189⟩,⟨Z1119,(R (R Z4921 u20 20) u79 79),Z1119,Z1119⟩,⟨(R Z1948 u40 40),Z5996,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2810 u56 56),Z6729,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z406,(R Z4246 u79 79),Z406,Z406⟩,⟨Z1347,(R (R Z5227 u79 79) u103 103),Z1347,Z1347⟩,⟨Z2182,Z6164,Z2182,Z2182⟩,⟨Z3158,(R Z6920 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z579,Z4446,Z579,Z579⟩,⟨(R u93 Z1487 93),(R Z5341 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z6388,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3498,(R Z7144 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3793,(R Z7626 u64 64),Z88⟩,⟨Z968,(R (R Z4791 u20 20) u103 103),Z968,Z968⟩,⟨Z1788,Z5653,Z1788,Z1788⟩,⟨(R u49 Z2577 49),Z6586,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u14 Z262 14),Z4042,Z7755,(R u14 Z262 14)⟩,⟨Z1158,(R Z4947 u20 20),Z1158,Z1158⟩,⟨Z1995,Z6038,Z1995,Z1995⟩,⟨(R u49 Z2895 49),Z6801,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z489,(R (R Z4284 u20 20) u103 103),Z489,Z489⟩,⟨Z1375,(R (R Z5250 u79 79) u103 103),Z1375,Z1375⟩,⟨Z2223,(R Z6206 u44 44),Z2223,Z2223⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6972 u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z616 u80 80),Z4519,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5380 u20 20),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2360 109),Z6430,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3563,(R Z7220 u44 44),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R Z7654 u88 88),(R u65 Z126 65)⟩,⟨Z1019,Z4826,Z1019,Z1019⟩,⟨Z1846,Z5733,Z1846,Z1846⟩,⟨(R u113 Z2615 113),Z6654,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z308,Z4094,Z7789,Z308⟩,⟨Z1204,Z5024,Z1204,Z1204⟩,⟨(R u104 (R Z2078 u103 103) 104),Z6078,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨Z2991,Z6843,Z2991,Z2991⟩⟩,⟨⟨Z522,Z4332,Z522,Z522⟩,⟨Z1410,(R Z5272 u79 79),Z1410,Z1410⟩,⟨Z2273,Z6252,Z2273,Z2273⟩,⟨Z3339,Z7007,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z782 16),Z4602,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u29 Z1555 29),Z5438,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,(R Z6470 u88 88),Z2435,Z2435⟩,⟨Z3615,Z7285,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R Z7341 u88 88),(R u1 Z4 1)⟩,⟨(R u16 Z787 16),(R Z4631 u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5459,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u104 Z2475 104),(R Z6480 u88 88),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z139,Z3868,(R (R Z7670 u44 44) u88 88),Z139⟩,⟨Z1030,Z4832,Z1030,Z1030⟩,⟨(R u104 Z1851 104),Z5774,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6664,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z321,Z4104,(R Z7819 u44 44),Z321⟩,⟨(R (R Z1224 u20 20) u56 56),Z5049,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u109 Z2116 109),Z6088,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2998 u124 124),(R Z6863 u44 44),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z532,Z4342,Z532,Z532⟩,⟨Z1416,(R Z5280 u79 79),Z1416,Z1416⟩,⟨Z2283,(R Z6266 u44 44),Z2283,Z2283⟩,⟨Z3359,(R Z7019 u44 44),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,(R Z7524 u44 44),(R u65 Z29 65)⟩,⟨Z883,Z4741,Z883,Z883⟩,⟨(R (R Z1656 u80 80) u88 88),Z5522,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6518,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z178,Z3975,(R Z7696 u64 64),Z178⟩,⟨(R u93 Z1082 93),Z4861,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1886 45),Z5974,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 Z2773 120),Z6704,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z359,(R Z4212 u79 79),Z7844,Z359⟩,⟨Z1310,(R Z5211 u79 79),Z1310,Z1310⟩,⟨Z2164,Z6130,Z2164,Z2164⟩,⟨(R u60 Z3054 60),(R Z6894 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z563 u79 79),Z4399,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1456,(R Z5318 u20 20),Z1456,Z1456⟩,⟨(R u109 Z2315 109),Z6360,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3456,(R Z7109 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,(R Z7590 u44 44),(R u65 Z62 65)⟩,⟨Z932,(R Z4777 u79 79),Z932,Z932⟩,⟨Z1735,Z5601,Z1735,Z1735⟩,⟨(R u113 Z2550 113),Z6560,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z4006,Z7736,Z194⟩,⟨Z1140,(R Z4926 u79 79),Z1140,Z1140⟩,⟨Z1957,Z6010,Z1957,Z1957⟩,⟨(R u120 Z2868 120),(R Z6741 u44 44),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z455,(R Z4258 u20 20),Z455,Z455⟩,⟨Z1354,(R Z5235 u79 79),Z1354,Z1354⟩,⟨Z2187,Z6178,Z2187,Z2187⟩,⟨(R Z3183 u61 61),(R Z6952 u44 44),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z599,Z4476,Z599,Z599⟩,⟨(R u93 Z1492 93),(R Z5352 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),(R Z6402 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3506,(R Z7162 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3811,(R Z7633 u88 88),(R u1 Z99 1)⟩,⟨Z979,Z4800,Z979,Z979⟩,⟨(R Z1813 u103 103),Z5661,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),Z6596,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z283,(R Z4058 u20 20),(R Z7767 u64 64),Z283⟩,⟨Z1170,Z4968,Z1170,Z1170⟩,⟨(R Z2002 u40 40),Z6052,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2946,(R Z6820 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z506 u78 78),(R Z4296 u20 20),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1388,(R Z5258 u79 79),Z1388,Z1388⟩,⟨Z2231,Z6216,Z2231,Z2231⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6978 u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4532,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5403 u20 20),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2384 45),Z6442,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3572,Z7243,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,Z7368,(R u1 Z12 1)⟩,⟨(R u16 (R u14 Z791 14) 16),Z4666,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u93 Z1580 93),(R Z5473 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),(R Z6488 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z159,Z3876,(R (R Z7677 u64 64) u88 88),Z159⟩,⟨(R Z1037 u88 88),Z4839,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z1855 104),(R Z5823 u103 103),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2678 u124 124),Z6674,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z332,(R (R Z4192 u20 20) u79 79),(R Z7823 u44 44),Z332⟩,⟨(R u29 Z1255 29),(R (R Z5196 u20 20) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,Z6096,Z2133,Z2133⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6869,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z537,Z4352,Z537,Z537⟩,⟨(R u60 Z1426 60),(R (R Z5287 u79 79) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2292 u124 124),Z6274,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3378,Z7027,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R Z7547 u44 44),(R u65 Z34 65)⟩,⟨(R Z907 u20 20),Z4745,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5532,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6530 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z182,(R Z3984 u79 79),(R Z7704 u64 64),Z182⟩,⟨Z1096,(R Z4881 u103 103),Z1096,Z1096⟩,⟨(R Z1920 u103 103),(R Z5982 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2778,Z6715,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4224 u79 79) u103 103),Z7849,(R u16 Z367 16)⟩,⟨Z1323,(R Z5215 u79 79),Z1323,Z1323⟩,⟨Z2173,(R Z6142 u44 44),Z2173,Z2173⟩,⟨(R (R u60 Z3074 60) u64 64),Z6899,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z567,Z4416,Z567,Z567⟩,⟨(R u29 Z1473 29),(R Z5328 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z6374 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3465,(R Z7115 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R Z7612 u44 44),(R u65 Z66 65)⟩,⟨Z953,(R Z4784 u20 20),Z953,Z953⟩,⟨Z1759,Z5618,Z1759,Z1759⟩,⟨(R u113 Z2554 113),(R Z6568 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4012,(R Z7748 u44 44),(R u65 Z233 65)⟩,⟨(R Z1145 u88 88),(R Z4930 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1966 104),Z6020,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 (R u104 Z2874 104) 120),Z6745,(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4272 u20 20),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1358,(R Z5240 u79 79),Z1358,Z1358⟩,⟨Z2209,(R Z6186 u88 88),Z2209,Z2209⟩,⟨Z3207,(R Z6959 u88 88),Z3207,Z3207⟩⟩,⟨⟨Z606,Z4492,Z606,Z606⟩,⟨(R u93 Z1496 93),(R Z5358 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6412,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3536,(R Z7171 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,(R Z7640 u88 88),(R u1 Z103 1)⟩,⟨Z983,Z4814,Z983,Z983⟩,⟨Z1818,(R Z5682 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2602 113),(R Z6634 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4066,(R Z7778 u44 44),(R Z294 u78 78)⟩,⟨(R Z1195 u88 88),Z4991,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6060,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u60 Z2961 60),(R Z6826 u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4314,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1396,(R Z5262 u79 79),Z1396,Z1396⟩,⟨Z2237,Z6228,Z2237,Z2237⟩,⟨Z3320,Z6987,Z3320,Z3320⟩⟩,⟨⟨(R u16 Z729 16),Z4548,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1528 93),Z5422,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6452 u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3589,(R Z7258 u44 44),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,Z7390,(R u65 Z21 65)⟩,⟨(R u16 Z797 16),Z4703,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1606,Z5479,Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6496,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3880,(R (R Z7684 u64 64) u88 88),(R Z166 u20 20)⟩,⟨(R Z1041 u88 88),Z4850,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1859,Z5954,Z1859,Z1859⟩,⟨Z2731,Z6682,Z2731,Z2731⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4200 u79 79),(R Z7830 u44 44),(R (R Z350 u79 79) u103 103)⟩,⟨(R u93 Z1286 93),(R (R (R Z5200 u20 20) u79 79) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2154,Z6106,Z2154,Z2154⟩,⟨Z3041,(R Z6877 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z547,Z4382,Z547,Z547⟩,⟨Z1441,(R Z5296 u79 79),Z1441,Z1441⟩,⟨(R u45 Z2298 45),Z6284,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3417,(R Z7035 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R Z7565 u64 64),(R u1 Z38 1)⟩,⟨Z923,(R Z4769 u79 79),Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5560 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6542 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z186,Z3991,(R (R Z7717 u44 44) u64 64),Z186⟩,⟨Z1111,Z4889,Z1111,Z1111⟩,⟨(R Z1945 u40 40),Z5990,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2802 63),(R Z6724 u44 44),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4234 u79 79),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1330,(R Z5223 u79 79),Z1330,Z1330⟩,⟨Z2178,Z6150,Z2178,Z2178⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6908,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z573,Z4434,Z573,Z573⟩,⟨(R u93 Z1484 93),(R Z5334 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z6382,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3493,Z7125,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R (R Z7617 u44 44) u64 64),(R u65 Z70 65)⟩,⟨(R Z960 u20 20),(R Z4788 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1763,Z5633,Z1763,Z1763⟩,⟨(R u113 Z2558 113),Z6580,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z249 14),Z4028,(R Z7752 u44 44),(R u14 Z249 14)⟩,⟨Z1149,(R Z4937 u20 20),Z1149,Z1149⟩,⟨Z1989,Z6030,Z1989,Z1989⟩,⟨(R u120 (R u104 Z2883 104) 120),(R Z6772 u44 44),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4278 u20 20),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1369,(R Z5247 u79 79),Z1369,Z1369⟩,⟨Z2219,Z6196,Z2219,Z2219⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6966,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4506,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1500,(R Z5375 u20 20),Z1500,Z1500⟩,⟨(R u109 Z2356 109),(R Z6424 u44 44),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3546,Z7210,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R Z7647 u88 88),(R u65 Z117 65)⟩,⟨Z988,Z4819,Z988,Z988⟩,⟨Z1834,Z5712,Z1834,Z1834⟩,⟨(R u113 Z2612 113),(R Z6644 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4080,Z7782,(R Z298 u78 78)⟩,⟨(R Z1199 u88 88),(R Z5004 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 Z2074 104),Z6068,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2979,Z6833,Z2979,Z2979⟩⟩,⟨⟨Z515,Z4319,Z515,Z515⟩,⟨Z1407,(R (R Z5269 u79 79) u103 103),Z1407,Z1407⟩,⟨Z2241,Z6244,Z2241,Z2241⟩,⟨Z3333,Z6999,Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4591 u103 103),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u93 Z1535 93),Z5433,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6460 u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3596,(R Z7276 u44 44),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R Z7507 u88 88),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4736,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1645,Z5512,Z1645,Z1645⟩,⟨(R u113 Z2512 113),Z6510,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z174,Z3884,Z7688,Z174⟩,⟨(R u29 Z1051 29),Z4854,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u104 Z1863 104),Z5962,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2757 u56 56),Z6694,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z354,(R Z4207 u79 79),(R Z7836 u64 64),Z354⟩,⟨(R u93 Z1299 93),(R (R Z5206 u20 20) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2159 u44 44),Z6120,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6888,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z559 u79 79),Z4387,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1447,(R Z5313 u20 20),Z1447,Z1447⟩,⟨(R u45 Z2306 45),Z6350,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3451,(R Z7095 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R Z7576 u88 88),(R u1 Z42 1)⟩,⟨Z927,(R Z4773 u79 79),Z927,Z927⟩,⟨Z1723,Z5572,Z1723,Z1723⟩,⟨(R u49 Z2530 49),Z6550,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z190,Z3996,(R Z7729 u64 64),Z190⟩,⟨Z1120,(R Z4922 u79 79),Z1120,Z1120⟩,⟨Z1949,(R Z6002 u44 44),Z1949,Z1949⟩,⟨(R u120 Z2817 120),(R Z6730 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4247 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,(R Z5228 u79 79),Z1348,Z1348⟩,⟨Z2183,(R Z6166 u64 64),Z2183,Z2183⟩,⟨(R (R Z3179 u61 61) u64 64),Z6930,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),Z4450,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1488 93),(R Z5342 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z6392,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3500,(R Z7152 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,Z7628,(R u1 Z89 1)⟩,⟨Z969,(R Z4793 u20 20),Z969,Z969⟩,⟨Z1789,Z5654,Z1789,Z1789⟩,⟨(R u49 Z2578 49),Z6588,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z263,Z4043,(R Z7758 u64 64),Z263⟩,⟨Z1160,Z4952,Z1160,Z1160⟩,⟨Z1996,Z6040,Z1996,Z1996⟩,⟨(R u113 Z2921 113),(R Z6805 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z499,(R Z4286 u20 20),Z499,Z499⟩,⟨Z1380,(R Z5251 u79 79),Z1380,Z1380⟩,⟨Z2224,(R Z6208 u44 44),Z2224,Z2224⟩,⟨(R u120 Z3304 120),(R Z6973 u88 88),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z617 u80 80),Z4520,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1504 29),(R Z5385 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),Z6432,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3564,(R Z7233 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R (R Z7659 u64 64) u88 88),(R u65 Z127 65)⟩,⟨Z1023,Z4828,Z1023,Z1023⟩,⟨Z1847,Z5736,Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z6656,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z309,Z4095,(R Z7790 u64 64),Z309⟩,⟨Z1209,(R Z5030 u103 103),Z1209,Z1209⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨(R Z2993 u124 124),(R Z6847 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z524,Z4334,Z524,Z524⟩,⟨Z1411,(R Z5275 u79 79),Z1411,Z1411⟩,⟨Z2275,Z6254,Z2275,Z2275⟩,⟨Z3351,(R Z7008 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z783 16),Z4603,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1556 29),Z5445,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6472 u88 88),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3616,(R Z7286 u64 64),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,Z7343,(R u1 Z8 1)⟩,⟨(R u16 (R u14 Z788 14) 16),(R Z4632 u103 103),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u29 Z1567 29),Z5464,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u104 Z2478 104),(R Z6482 u88 88),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z141,Z3873,(R (R (R Z7672 u44 44) u64 64) u88 88),Z141⟩,⟨Z1031,Z4833,Z1031,Z1031⟩,⟨Z1852,Z5781,Z1852,Z1852⟩,⟨(R u120 Z2661 120),Z6666,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z323,Z4114,(R Z7820 u44 44),Z323⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z5193 u20 20) u79 79),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u109 Z2121 109),Z6090,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,(R Z6864 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z533,Z4346,Z533,Z533⟩,⟨(R u60 Z1417 60),(R Z5283 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2286,(R Z6268 u44 44),Z2286,Z2286⟩,⟨Z3372,(R Z7020 u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,(R Z7532 u44 44),(R u65 Z30 65)⟩,⟨(R Z904 u20 20),Z4742,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5524 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),Z6520,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z179,Z3976,(R Z7698 u44 44),Z179⟩,⟨(R u93 Z1083 93),Z4862,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),Z5976,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2774 120),(R Z6708 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4219 u79 79),Z7846,(R u16 Z361 16)⟩,⟨Z1315,(R Z5212 u79 79),Z1315,Z1315⟩,⟨Z2165,Z6132,Z2165,Z2165⟩,⟨(R u60 Z3056 60),Z6895,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z564 u79 79),Z4402,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R Z1461 u124 124),(R (R Z5319 u20 20) u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2316 109),Z6362,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3458,(R (R Z7111 u44 44) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,(R Z7596 u64 64),(R u65 Z63 65)⟩,⟨Z933,(R Z4778 u79 79),Z933,Z933⟩,⟨Z1736,Z5603,Z1736,Z1736⟩,⟨(R u113 Z2551 113),Z6562,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4007,Z7737,(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),(R Z4927 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1961 104),Z6012,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 (R u104 Z2869 104) 120),Z6742,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z459,(R Z4260 u20 20),Z459,Z459⟩,⟨Z1355,(R Z5236 u79 79),Z1355,Z1355⟩,⟨Z2188,Z6180,Z2188,Z2188⟩,⟨Z3195,Z6954,Z3195,Z3195⟩⟩,⟨⟨Z600,(R Z4482 u103 103),Z600,Z600⟩,⟨(R u93 Z1493 93),(R Z5353 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6404 u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3527,Z7165,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R (R Z7636 u44 44) u88 88),(R u1 Z100 1)⟩,⟨Z980,Z4802,Z980,Z980⟩,⟨(R Z1814 u103 103),Z5666,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),(R Z6600 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z285,(R Z4060 u20 20),(R Z7768 u64 64),Z285⟩,⟨Z1172,(R Z4971 u103 103),Z1172,Z1172⟩,⟨(R u104 Z2067 104),(R Z6054 u88 88),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u60 Z2950 60),(R (R Z6822 u44 44) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4306 u20 20),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1391,(R Z5259 u79 79),Z1391,Z1391⟩,⟨Z2232,Z6218,Z2232,Z2232⟩,⟨Z3317,(R Z6979 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4534,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u29 Z1509 29),(R Z5410 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6444,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3574,Z7245,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z7377 u44 44),(R u1 Z18 1)⟩,⟨(R u16 (R u14 Z792 14) 16),Z4675,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u93 Z1581 93),Z5474,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),(R (R Z6490 u64 64) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3877,(R Z7679 u88 88),(R Z162 u20 20)⟩,⟨(R Z1038 u88 88),Z4843,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1856 104),(R Z5830 u103 103),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2682 49),Z6676,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4194 u79 79),(R Z7825 u44 44),(R Z347 u79 79)⟩,⟨(R u29 Z1261 29),(R (R Z5197 u20 20) u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2136,(R Z6098 u64 64),Z2136,Z2136⟩,⟨(R u60 Z3009 60),(R Z6873 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z541,Z4362,Z541,Z541⟩,⟨(R u60 Z1429 60),(R (R Z5290 u79 79) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2293 u124 124),Z6276,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3382,Z7029,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R (R Z7551 u44 44) u64 64),Z35⟩,⟨Z920,Z4746,Z920,Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5537,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,(R Z6532 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z183,(R Z3986 u20 20),(R Z7712 u44 44),Z183⟩,⟨Z1099,Z4883,Z1099,Z1099⟩,⟨Z1924,(R Z5984 u88 88),Z1924,Z1924⟩,⟨Z2785,(R Z6719 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u16 Z370 16),(R Z4227 u79 79),(R Z7850 u64 64),(R u16 Z370 16)⟩,⟨Z1327,(R Z5217 u79 79),Z1327,Z1327⟩,⟨Z2174,(R Z6144 u44 44),Z2174,Z2174⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6900 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z568,Z4422,Z568,Z568⟩,⟨(R u29 Z1474 29),(R Z5329 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),(R Z6376 u44 44),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3488,(R Z7116 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R Z7613 u44 44),(R u65 Z67 65)⟩,⟨(R Z957 u20 20),(R Z4785 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1760,Z5619,Z1760,Z1760⟩,⟨(R u113 Z2555 113),(R Z6574 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4015,(R Z7749 u44 44),(R u65 Z239 65)⟩,⟨Z1146,(R Z4931 u79 79),Z1146,Z1146⟩,⟨Z1968,Z6024,Z1968,Z1968⟩,⟨(R u120 Z2877 120),(R Z6747 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u14 Z472 14),(R Z4273 u20 20),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1359,(R Z5241 u79 79),Z1359,Z1359⟩,⟨(R Z2210 u44 44),(R Z6188 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3208,Z6961,Z3208,Z3208⟩⟩,⟨⟨Z607,Z4494,Z607,Z607⟩,⟨(R u93 Z1497 93),(R (R Z5365 u20 20) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z6414,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3540,(R Z7172 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3821,(R Z7643 u88 88),(R u1 Z104 1)⟩,⟨Z984,Z4815,Z984,Z984⟩,⟨Z1821,(R Z5685 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R Z6636 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4070,(R Z7779 u44 44),(R Z295 u78 78)⟩,⟨(R Z1196 u88 88),Z4997,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 Z2071 104),Z6062,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u60 Z2962 60),(R (R Z6828 u64 64) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z511 u78 78),Z4315,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1401,(R Z5263 u79 79),Z1401,Z1401⟩,⟨Z2238,(R Z6232 u64 64),Z2238,Z2238⟩,⟨Z3325,Z6990,Z3325,Z3325⟩⟩,⟨⟨(R u16 Z732 16),Z4556,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1530 93),(R Z5423 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),(R Z6454 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3591,Z7260,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R Z7397 u64 64),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4704,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1623 16),(R Z5483 u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2509 113),Z6498,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3881,(R Z7685 u88 88),(R Z167 u20 20)⟩,⟨Z1042,(R Z4851 u103 103),Z1042,Z1042⟩,⟨Z1860,Z5956,Z1860,Z1860⟩,⟨Z2734,Z6684,Z2734,Z2734⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4202 u79 79),(R (R Z7831 u44 44) u64 64),(R (R Z351 u79 79) u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z5201 u20 20) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,Z6108,Z2156,Z2156⟩,⟨Z3045,(R Z6880 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z548,Z4384,Z548,Z548⟩,⟨Z1442,(R Z5298 u79 79),Z1442,Z1442⟩,⟨(R u45 Z2299 45),Z6286,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3422,(R Z7036 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R Z7566 u64 64),(R u1 Z39 1)⟩,⟨Z924,(R Z4770 u79 79),Z924,Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5561 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6544 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z187,Z3992,Z7724,Z187⟩,⟨Z1114,Z4892,Z1114,Z1114⟩,⟨(R Z1946 u40 40),Z5992,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2805 63),Z6725,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4235 u79 79),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1333,(R Z5224 u79 79),Z1333,Z1333⟩,⟨Z2179,Z6154,Z2179,Z2179⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6912,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4438 u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1485 93),(R Z5335 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6384,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3495,(R Z7130 u44 44),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R Z7622 u64 64),(R u65 Z71 65)⟩,⟨Z962,(R Z4789 u20 20),Z962,Z962⟩,⟨Z1765,Z5638,Z1765,Z1765⟩,⟨Z2575,Z6582,Z2575,Z2575⟩⟩,⟨⟨(R u14 Z256 14),Z4030,(R (R Z7753 u44 44) u64 64),(R u14 Z256 14)⟩,⟨Z1154,(R Z4938 u20 20),Z1154,Z1154⟩,⟨Z1990,Z6034,Z1990,Z1990⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6774,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z483,(R Z4280 u20 20),Z483,Z483⟩,⟨Z1370,(R Z5248 u79 79),Z1370,Z1370⟩,⟨Z2220,Z6198,Z2220,Z2220⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6970 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4508,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5376 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z6426,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3547,Z7212,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R (R Z7651 u64 64) u88 88),(R u65 Z118 65)⟩,⟨Z1017,Z4820,Z1017,Z1017⟩,⟨(R (R Z1840 u40 40) u44 44),Z5720,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2613 113),(R Z6648 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4083,Z7783,(R Z299 u78 78)⟩,⟨Z1200,Z5007,Z1200,Z1200⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6074 u44 44),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z2989,(R Z6838 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z518,Z4322,Z518,Z518⟩,⟨Z1408,(R Z5270 u79 79),Z1408,Z1408⟩,⟨Z2269,(R Z6246 u88 88),Z2269,Z2269⟩,⟨Z3335,(R Z7000 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4595,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1553,Z5434,Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R (R Z6466 u44 44) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3613,Z7278,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R Z7509 u88 88),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4737,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5513 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),Z6512,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z175,Z3885,(R Z7690 u44 44),Z175⟩,⟨(R u93 Z1070 93),Z4857,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1864,Z5964,Z1864,Z1864⟩,⟨(R u120 Z2762 120),Z6696,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4208 u79 79),(R Z7839 u64 64),(R u16 Z355 16)⟩,⟨Z1304,(R Z5208 u79 79),Z1304,Z1304⟩,⟨(R Z2160 u44 44),(R Z6122 u88 88),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z3049 u124 124),(R Z6889 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4388,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1450,(R Z5314 u20 20),Z1450,Z1450⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6354 u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3452,(R Z7100 u44 44),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R (R Z7577 u64 64) u88 88),(R u1 Z43 1)⟩,⟨Z928,(R Z4774 u79 79),Z928,Z928⟩,⟨Z1725,Z5579,Z1725,Z1725⟩,⟨(R u49 Z2531 49),Z6552,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z191,Z3998,Z7730,Z191⟩,⟨Z1128,(R Z4923 u79 79),Z1128,Z1128⟩,⟨(R Z1950 u40 40),(R Z6004 u44 44),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 Z2820 120),(R Z6736 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4248 u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1349,(R Z5229 u79 79),Z1349,Z1349⟩,⟨Z2184,(R Z6168 u64 64),Z2184,Z2184⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6947 u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z593,Z4451,Z593,Z593⟩,⟨(R u93 Z1489 93),(R Z5345 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6396,Z2329,Z2329⟩,⟨Z3501,(R Z7153 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3795,(R Z7629 u64 64),(R u1 Z90 1)⟩,⟨Z970,(R Z4794 u20 20),Z970,Z970⟩,⟨Z1791,Z5656,Z1791,Z1791⟩,⟨(R u49 Z2579 49),Z6590,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4054 u79 79),Z7761,(R u14 Z267 14)⟩,⟨Z1161,Z4953,Z1161,Z1161⟩,⟨(R Z1998 u40 40),Z6046,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2933 113),Z6813,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z500,(R Z4290 u20 20),Z500,Z500⟩,⟨Z1381,(R Z5252 u79 79),Z1381,Z1381⟩,⟨Z2225,Z6210,Z2225,Z2225⟩,⟨(R u120 Z3305 120),(R (R Z6975 u44 44) u88 88),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4524 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5392 u20 20) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z6434,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3566,(R Z7235 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R (R Z7667 u44 44) u88 88),(R u65 Z128 65)⟩,⟨Z1024,Z4829,Z1024,Z1024⟩,⟨Z1848,Z5738,Z1848,Z1848⟩,⟨(R u113 Z2617 113),Z6658,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z310,Z4098,(R Z7793 u64 64),Z310⟩,⟨Z1215,(R Z5031 u103 103),Z1215,Z1215⟩,⟨(R u45 Z2084 45),Z6082,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2994 u124 124),(R Z6849 u44 44),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z528,Z4336,Z528,Z528⟩,⟨Z1412,(R (R Z5277 u79 79) u103 103),Z1412,Z1412⟩,⟨Z2277,Z6256,Z2277,Z2277⟩,⟨Z3352,(R Z7016 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z784 16),Z4615,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5448,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u104 Z2466 104),(R Z6474 u88 88),(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3619,(R Z7291 u64 64),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R Z7355 u44 44),(R u1 Z9 1)⟩,⟨(R u16 (R u14 Z789 14) 16),Z4655,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5465 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2484 u80 80),(R Z6484 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z150,Z3874,(R Z7673 u88 88),Z150⟩,⟨Z1035,Z4836,Z1035,Z1035⟩,⟨Z1853,(R Z5791 u103 103),Z1853,Z1853⟩,⟨(R u120 Z2667 120),Z6668,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z325,Z4115,(R Z7821 u44 44),Z325⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z5194 u20 20) u79 79),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u109 Z2122 109),Z6092,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6867 u44 44),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z535,Z4347,Z535,Z535⟩,⟨(R u60 Z1420 60),(R (R Z5285 u79 79) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2289 u124 124),Z6270,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3373,(R (R Z7021 u44 44) u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R Z7538 u64 64),(R u65 Z31 65)⟩,⟨(R Z905 u20 20),(R Z4743 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5526,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z6524,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z180,(R Z3982 u79 79),Z7699,Z180⟩,⟨(R u93 Z1088 93),Z4866,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1906 109),Z5978,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2775 120),(R Z6712 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4220 u79 79),(R Z7847 u64 64),(R u16 Z364 16)⟩,⟨Z1321,(R Z5213 u79 79),Z1321,Z1321⟩,⟨Z2170,Z6134,Z2170,Z2170⟩,⟨(R u60 Z3061 60),Z6896,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z565,Z4404,Z565,Z565⟩,⟨(R Z1462 u124 124),(R Z5321 u20 20),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2317 109),Z6366,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3460,(R Z7112 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,(R Z7598 u44 44),(R u65 Z64 65)⟩,⟨Z934,(R Z4779 u79 79),Z934,Z934⟩,⟨Z1737,Z5606,Z1737,Z1737⟩,⟨(R u113 Z2552 113),Z6564,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4008,Z7739,(R u65 Z221 65)⟩,⟨(R Z1143 u88 88),(R Z4928 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1962 104),Z6014,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u120 Z2871 120),Z6743,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u14 Z460 14),(R Z4262 u20 20),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1356,(R Z5237 u79 79),Z1356,Z1356⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨Z3205,Z6956,Z3205,Z3205⟩⟩,⟨⟨Z601,Z4486,Z601,Z601⟩,⟨(R u93 Z1494 93),(R (R Z5355 u20 20) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6408,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3528,Z7168,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3816,(R Z7638 u88 88),(R u1 Z101 1)⟩,⟨Z981,Z4803,Z981,Z981⟩,⟨Z1815,Z5667,Z1815,Z1815⟩,⟨(R u49 Z2590 49),(R Z6630 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z286,Z4062,(R Z7776 u44 44),Z286⟩,⟨Z1174,Z4974,Z1174,Z1174⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z6056 u88 88),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u60 Z2958 60),(R Z6823 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4308 u20 20),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1394,(R (R Z5260 u79 79) u103 103),Z1394,Z1394⟩,⟨Z2235,Z6220,Z2235,Z2235⟩,⟨Z3318,(R (R Z6981 u64 64) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4535,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5418,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2386 45),(R Z6448 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3575,Z7246,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R Z7378 u44 44),(R u65 Z19 65)⟩,⟨(R u16 (R u14 Z793 14) 16),Z4676,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u93 Z1590 93),Z5475,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3878,(R Z7680 u88 88),(R Z164 u20 20)⟩,⟨Z1039,Z4844,Z1039,Z1039⟩,⟨(R u104 Z1857 104),Z5845,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2708 113),Z6678,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4196 u79 79),(R (R Z7826 u44 44) u64 64),(R (R Z348 u79 79) u103 103)⟩,⟨(R u29 Z1267 29),(R (R Z5198 u20 20) u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2145,(R Z6100 u64 64),Z2145,Z2145⟩,⟨(R u63 Z3011 63),Z6875,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z542,Z4370,Z542,Z542⟩,⟨(R Z1434 u20 20),(R Z5292 u79 79),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2294 u124 124),Z6278,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3384,(R Z7030 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,Z7558,(R u1 Z36 1)⟩,⟨Z921,Z4749,Z921,Z921⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5546,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),Z6534,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z184,(R Z3988 u20 20),(R Z7715 u44 44),Z184⟩,⟨Z1107,Z4884,Z1107,Z1107⟩,⟨Z1931,Z5986,Z1931,Z1931⟩,⟨Z2787,Z6721,Z2787,Z2787⟩⟩,⟨⟨Z380,(R Z4231 u79 79),(R Z7851 u64 64),Z380⟩,⟨Z1328,(R Z5220 u79 79),Z1328,Z1328⟩,⟨Z2176,Z6146,Z2176,Z2176⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6903,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),Z4424,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1477 29),(R Z5330 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z6378,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3489,(R (R Z7117 u64 64) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7614 u44 44),(R u65 Z68 65)⟩,⟨(R Z958 u20 20),(R Z4786 u20 20),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1761,Z5620,Z1761,Z1761⟩,⟨(R u113 Z2556 113),(R Z6576 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,Z4016,(R Z7750 u44 44),Z244⟩,⟨(R Z1147 u88 88),(R Z4932 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,(R Z6026 u64 64),Z1969,Z1969⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z6757 u44 44),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z475,(R Z4274 u20 20),Z475,Z475⟩,⟨Z1360,(R Z5242 u79 79),Z1360,Z1360⟩,⟨(R Z2212 u44 44),Z6192,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3209,Z6962,Z3209,Z3209⟩⟩,⟨⟨Z611,Z4495,Z611,Z611⟩,⟨(R u93 Z1498 93),(R Z5368 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6416,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3543,(R Z7181 u44 44),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R (R Z7645 u44 44) u88 88),(R u65 Z115 65)⟩,⟨Z985,Z4816,Z985,Z985⟩,⟨Z1822,Z5693,Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R Z6638 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z296,Z4074,(R Z7780 u44 44),Z296⟩,⟨(R Z1197 u88 88),Z5002,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6064,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z2965,Z6829,Z2965,Z2965⟩⟩,⟨⟨Z512,Z4316,Z512,Z512⟩,⟨Z1404,(R Z5266 u79 79),Z1404,Z1404⟩,⟨Z2239,Z6238,Z2239,Z2239⟩,⟨Z3327,(R Z6994 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R Z750 u13 13),Z4568,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1531 93),Z5426,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6456 u88 88),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3593,(R Z7272 u44 44),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R Z7501 u88 88),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4734 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1628 u64 64),Z5492,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2510 113),Z6500,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z172,Z3882,(R (R Z7686 u64 64) u88 88),Z172⟩,⟨(R u29 Z1044 29),Z4852,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1861 104),Z5958,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2753,(R Z6688 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4203 u79 79),(R (R Z7832 u44 44) u64 64),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1292 93),(R (R Z5202 u20 20) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2157 u44 44),Z6114,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6882 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z554,Z4385,Z554,Z554⟩,⟨Z1444,(R Z5301 u79 79),Z1444,Z1444⟩,⟨(R u45 Z2302 45),Z6288,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3424,(R Z7056 u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R (R Z7571 u44 44) u88 88),(R u1 Z40 1)⟩,⟨Z925,(R Z4771 u79 79),Z925,Z925⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5564 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),Z6546,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z188,Z3994,Z7725,Z188⟩,⟨Z1116,Z4896,Z1116,Z1116⟩,⟨(R Z1947 u40 40),Z5994,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u63 Z2807 63),Z6726,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4236 u79 79),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1335,(R Z5225 u79 79),Z1335,Z1335⟩,⟨Z2180,Z6156,Z2180,Z2180⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6914,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z577 16),Z4442,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1486 93),(R Z5340 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z6386,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3496,(R Z7138 u44 44),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z87,Z3774,Z7625,Z87⟩,⟨Z967,(R Z4790 u20 20),Z967,Z967⟩,⟨Z1770,Z5645,Z1770,Z1770⟩,⟨(R u49 Z2576 49),Z6584,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z261 14),Z4032,Z7754,(R u14 Z261 14)⟩,⟨Z1155,(R Z4942 u20 20),Z1155,Z1155⟩,⟨Z1994,Z6036,Z1994,Z1994⟩,⟨Z2893,(R Z6778 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z488,(R (R Z4282 u20 20) u103 103),Z488,Z488⟩,⟨Z1374,(R Z5249 u79 79),Z1374,Z1374⟩,⟨Z2222,Z6200,Z2222,Z2222⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6971 u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z615,Z4516,Z615,Z615⟩,⟨(R u29 Z1502 29),(R Z5377 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z6428,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3550,(R Z7214 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,(R (R Z7653 u44 44) u88 88),(R u65 Z125 65)⟩,⟨Z1018,Z4824,Z1018,Z1018⟩,⟨(R u104 Z1845 104),(R Z5727 u103 103),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2614 113),(R (R Z6652 u44 44) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z4087,(R Z7786 u64 64),Z300⟩,⟨Z1203,Z5016,Z1203,Z1203⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6076 u44 44),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z2990,(R Z6841 u44 44),Z2990,Z2990⟩⟩,⟨⟨Z519,Z4328,Z519,Z519⟩,⟨Z1409,(R Z5271 u79 79),Z1409,Z1409⟩,⟨Z2272,(R Z6248 u88 88),Z2272,Z2272⟩,⟨Z3337,(R Z7002 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4599,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u29 Z1554 29),Z5436,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R Z6468 u44 44) u88 88),(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨Z3614,Z7284,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,Z7517,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4739,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u88 88),Z5516,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2514 113),Z6514,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z176,Z3886,Z7691,Z176⟩,⟨(R u93 Z1076 93),Z4859,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1868,Z5966,Z1868,Z1868⟩,⟨(R u120 Z2764 120),(R Z6700 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z356,(R Z4210 u79 79),(R Z7841 u64 64),Z356⟩,⟨Z1307,(R Z5209 u79 79),Z1307,Z1307⟩,⟨Z2161,(R Z6124 u88 88),Z2161,Z2161⟩,⟨(R (R Z3050 u124 124) u127 127),Z6891,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4392 u103 103),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1451,(R Z5316 u20 20),Z1451,Z1451⟩,⟨(R u109 Z2313 109),(R Z6356 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3454,(R Z7106 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R Z7581 u44 44),(R u1 Z44 1)⟩,⟨Z930,(R Z4775 u79 79),Z930,Z930⟩,⟨Z1733,Z5589,Z1733,Z1733⟩,⟨(R u49 Z2532 49),Z6554,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z192,Z4002,(R Z7732 u64 64),Z192⟩,⟨Z1138,(R Z4924 u79 79),Z1138,Z1138⟩,⟨(R u104 Z1951 104),Z6006,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6738,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4254 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,(R Z5230 u79 79),Z1352,Z1352⟩,⟨Z2185,Z6170,Z2185,Z2185⟩,⟨(R (R Z3181 u61 61) u64 64),Z6948,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z594,Z4452,Z594,Z594⟩,⟨(R u93 Z1490 93),(R Z5347 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),(R Z6398 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3503,(R Z7154 u44 44),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,Z7630,(R u1 Z91 1)⟩,⟨Z971,(R Z4797 u20 20),Z971,Z971⟩,⟨Z1811,Z5657,Z1811,Z1811⟩,⟨(R u49 Z2586 49),Z6592,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z270,(R Z4055 u79 79),(R Z7762 u64 64),Z270⟩,⟨Z1165,Z4957,Z1165,Z1165⟩,⟨(R Z1999 u40 40),Z6048,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2934 113),(R Z6817 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z501,(R Z4293 u20 20),Z501,Z501⟩,⟨Z1382,(R Z5253 u79 79),Z1382,Z1382⟩,⟨Z2229,Z6212,Z2229,Z2229⟩,⟨Z3306,(R Z6976 u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4528,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5398 u20 20),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R Z2381 u78 78),Z6436,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3569,(R (R Z7237 u64 64) u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,(R (R Z7668 u44 44) u88 88),(R u65 Z129 65)⟩,⟨Z1025,(R Z4830 u103 103),Z1025,Z1025⟩,⟨(R u104 Z1849 104),Z5745,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2626,Z6660,Z2626,Z2626⟩⟩,⟨⟨Z314,Z4102,(R Z7795 u64 64),Z314⟩,⟨(R Z1222 u20 20),Z5037,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u109 Z2110 109),Z6084,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2995 u124 124),Z6851,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z529,(R Z4338 u103 103),Z529,Z529⟩,⟨Z1413,(R Z5278 u79 79),Z1413,Z1413⟩,⟨Z2279,Z6258,Z2279,Z2279⟩,⟨Z3353,(R Z7017 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z785 16),Z4616,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1564 29),Z5449,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u104 Z2469 104),(R Z6476 u88 88),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3620,(R Z7292 u64 64),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35532 ok35532)
