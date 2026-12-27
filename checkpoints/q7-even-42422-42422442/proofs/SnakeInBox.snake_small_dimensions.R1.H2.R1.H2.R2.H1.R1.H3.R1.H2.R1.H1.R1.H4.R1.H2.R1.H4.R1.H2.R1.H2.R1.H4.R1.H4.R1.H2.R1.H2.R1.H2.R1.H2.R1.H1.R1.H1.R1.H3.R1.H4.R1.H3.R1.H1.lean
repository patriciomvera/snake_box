import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s27972 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 10551960982613777399830) (lf 864774696976515096) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259986953) (lf 1044920335097200652) (lf 57729259986953) (lf 57729259986953)) (node (lf 1049465172316979368) (lf 134152767569976) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13745036271623) (lf 13087522846) (lf 13745036271623) (lf 13745036271623)) (node (lf 92919941079177) (lf 7379454321087469649950) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040648847) (lf 1107975678689460260) (lf 16040648847) (lf 16040648847)) (node (lf 7852679221) (lf 130856380121136) (lf 7852679221) (lf 7852679221))) (node (node (lf 25840603750407) (lf 963869282075574307) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702322458773) (lf 7896125290236420390952) (lf 134702322458773) (lf 134702322458773)) (node (lf 778323) (lf 90169080578056) (lf 778323) (lf 778323)) (lf 3277077)) (node (node (lf 17044108140563) (lf 7527055287578597376016) (lf 17044108140563) (lf 17044108140563)) (node (lf 1581245) (lf 8855401021365870575662) (lf 1581245) (lf 1581245)) (node (lf 1990887) (lf 127552879132686) (lf 1990887) (lf 1990887)) (lf 3293515))) (node (node (node (lf 1335435) (lf 810737552788455440) (lf 1335435) (lf 1335435)) (node (lf 55528894308389) (lf 6420178592157042720796) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270277) (lf 1044920335231418382) (lf 14564270277) (lf 14564270277)) (node (lf 16175177963) (lf 15973679214) (lf 16175177963) (lf 16175177963))) (node (node (lf 92919001325703) (lf 11275624488) (lf 92919001325703) (lf 92919001325703)) (node (lf 10994736874783047434250) (lf 7527055295275178770462) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1080987069563076752) (lf 130852286480432) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 7852597305) (lf 1044953873959944260) (lf 7852597305) (lf 7852597305))) (node (node (lf 1187857) (lf 918844280247222339) (lf 1187857) (lf 1187857)) (node (lf 855785096216887446) (lf 117659824472116) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510321749) (lf 8781388844198808289288) (lf 6510321749) (lf 6510321749)) (lf 3490079)) (node (node (lf 10671546515) (lf 5829873772398985314328) (lf 10671546515) (lf 10671546515)) (node (lf 12819226783) (lf 8855337980866691924032) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 101165002326036) (lf 7852564549) (lf 7852564549)) (lf 3359067))) (node (node (node (lf 10000343173) (lf 864780748853870616) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 112160655638556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1925323) (lf 1107970730417373204) (lf 1925323) (lf 1925323)) (node (lf 132507192090799) (lf 1044925280483147812) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1006739467) (lf 13087801408) (lf 1006739467) (lf 1006739467)) (node (lf 1071952929991475342) (lf 7527172388865490616350) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104422856248672278) (lf 1044943975603830854) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 210014103650366)) (node (node (lf 5570224147) (lf 83572547584016) (lf 5570224147) (lf 5570224147)) (node (lf 3825541145) (lf 131955086458956) (lf 3825541145) (lf 3825541145)) (node (lf 778327) (lf 972885280778911752) (lf 778327) (lf 778327)) (lf 3309867)) (node (node (lf 119307280507029) (lf 711652309645639704) (lf 119307280507029) (lf 119307280507029)) (node (lf 614467) (lf 1008918473160163404) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 140751985098774) (lf 7047274567) (lf 7047274567)) (lf 3342691))) (node (node (node (lf 4764852231) (lf 783712101566103580) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174537) (lf 8264952078723155656732) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832738501) (lf 1769627) (lf 14832738501) (lf 14832738501)) (node (lf 141303419363565) (lf 972886382303821862) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 112710479093899) (lf 16107462768) (lf 112710479093899) (lf 112710479093899)) (node (lf 11289920812058490978322) (lf 109962437656616) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9076770979996205891734) (lf 76974940848136) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3482023)) (node (node (lf 46732801187861) (lf 8855148803294062952464) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564861) (lf 864786791604420654) (lf 1564861) (lf 1564861)) (node (lf 15101321433) (lf 9395634188) (lf 15101321433) (lf 15101321433)) (lf 3506497)) (node (node (lf 1269907) (lf 123155503644696) (lf 1269907) (lf 1269907)) (node (lf 1026930679425286276) (lf 1044920334828765192) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 135251071254566) (lf 15503777959) (lf 15503777959)) (lf 3375473)))) (node (node (node (node (lf 548875) (lf 734170311808974864) (lf 548875) (lf 548875)) (node (lf 999903581552459926) (lf 900803493995544600) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1477237857281687560) (lf 1107970729880502284) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7449960523) (lf 14497120324) (lf 7449960523) (lf 7449960523))) (node (node (lf 40133852274697) (lf 878307491057238046) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402121) (lf 95668115193886) (lf 128104447402121) (lf 128104447402121)) (node (lf 1974477) (lf 882796796832153638) (lf 1974477) (lf 1974477)) (node (lf 16443547829) (lf 140753058463792) (lf 16443547829) (lf 16443547829))) (node (node (lf 96216999387271) (lf 900827140743299136) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002839869819446395028) (lf 98967723868206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 107761266884616) (lf 1827037) (lf 1827037)) (lf 3293463)) (node (node (lf 47830836371463) (lf 810727103401459728) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564735) (lf 8855301945472603127860) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 135249460641806) (lf 1925315) (lf 1925315)) (lf 3457357))) (node (node (node (lf 1089541) (lf 900827137522073616) (lf 1089541) (lf 1089541)) (node (lf 10773348927598900822020) (lf 711654508668895260) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 119310502109321) (lf 140747891392526) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676941) (lf 130857453863016) (lf 15906676941) (lf 15906676941))) (node (node (lf 110511187370117) (lf 900827139132686376) (lf 110511187370117) (lf 110511187370117)) (node (lf 1053937981793255562) (lf 8855220868584682405918) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14430134419) (lf 1044936279022436408) (lf 14430134419) (lf 14430134419)) (node (lf 206715971502136) (lf 1153052359644790852) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 26939175837705) (lf 1080973874818842696) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107989974287171734) (lf 112163071557696) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6241820701) (lf 7305658325498614562824) (lf 6241820701) (lf 6241820701)) (lf 3227941)) (node (node (lf 14429708439) (lf 6641530511643681980440) (lf 14429708439) (lf 14429708439)) (node (lf 1441187619047702576) (lf 8855355995265201438784) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443580645) (lf 17181081620) (lf 16443580645) (lf 16443580645)) (lf 3490139))) (node (node (node (lf 11074117765) (lf 918817891968114712) (lf 11074117765) (lf 11074117765)) (node (lf 127004935774343) (lf 131951865233436) (lf 127004935774343) (lf 127004935774343)) (node (lf 42336231399437) (lf 891797948437413910) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 972886382169604132) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 13691543628) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622121) (lf 918821191039942686) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610110881991) (lf 1107994370387132486) (lf 122610110881991) (lf 122610110881991)) (lf 141303419248833)) (node (node (lf 14161207443) (lf 684626313834856464) (lf 14161207443) (lf 14161207443)) (node (lf 12953526441) (lf 123159664394326) (lf 12953526441) (lf 12953526441)) (node (lf 1843423) (lf 8781541966586139164680) (lf 1843423) (lf 1843423)) (lf 3244337)) (node (node (lf 119309428007061) (lf 92369177608216) (lf 119309428007061) (lf 119309428007061)) (node (lf 1663171) (lf 1080987063388209236) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 14496858148) (lf 7449927719) (lf 7449927719)) (lf 3342697))) (node (node (node (lf 9597689991) (lf 900805692213452828) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128485) (lf 8855301932278463594524) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906480269) (lf 16375832692) (lf 15906480269) (lf 15906480269)) (node (lf 17248952559) (lf 140751985229862) (lf 17248952559) (lf 17248952559))) (node (node (lf 702640716170477700) (lf 864786790262095907) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466515) (lf 131952670539816) (lf 1466515) (lf 1466515)) (node (lf 123709622509721) (lf 6124958618387998687240) (lf 123709622509721) (lf 123709622509721)) (lf 3227913)) (node (node (lf 99516339626131) (lf 8855193839290336739344) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564851) (lf 7527172397661583638574) (lf 1564851) (lf 1564851)) (node (lf 17248821465) (lf 127552744914956) (lf 17248821465) (lf 17248821465)) (lf 3195205)) (node (node (lf 10478164980977407000588) (lf 7379481339386699038744) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12027736542807803314182) (lf 140747891343368) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584161865) (lf 13288128560) (lf 7584161865) (lf 7584161865)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 734173610343907344) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 918817892505059352) (lf 319523) (lf 319523)) (node (lf 128106595147973) (lf 10403037198) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 135253084520516) (lf 16040943787) (lf 16040943787))) (node (node (lf 79791760533807327459983364) (lf 89620801552414) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160329) (lf 112160789856286) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646737) (lf 1062940781927301158) (lf 1646737) (lf 1646737)) (node (lf 974951) (lf 1153029269094957112) (lf 974951) (lf 974951))) (node (node (lf 96217938911371) (lf 105558753960000) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819308711) (lf 11677630510) (lf 12819308711) (lf 12819308711)) (node (lf 1827027) (lf 129751499767816) (lf 1827027) (lf 1827027)) (lf 3375389)) (node (node (lf 10268893331) (lf 864770298930003984) (lf 10268893331) (lf 10268893331)) (node (lf 4228243487) (lf 7896125296833490157620) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 118756785651726) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473749))) (node (node (node (lf 4630585349) (lf 963877532305375248) (lf 4630585349) (lf 4630585349)) (node (lf 1026913085091496068) (lf 92369446043676) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638012041) (lf 85222083657748) (lf 15638012041) (lf 15638012041)) (node (lf 62129856929839) (lf 17181802604) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 110512261243017) (lf 11678277678) (lf 110512261243017) (lf 110512261243017)) (node (lf 61027123601455) (lf 7896017198347805163550) (lf 61027123601455) (lf 61027123601455)) (node (lf 12544200348022960848916) (lf 118760410406980) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140753864851676) (lf 9003074066341757288518) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 79724190736521) (lf 963882476215304259) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953542169) (lf 131954281152576) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101304989) (lf 118756382998536) (lf 15101304989) (lf 15101304989)) (lf 3162407)) (node (node (lf 13745439023113) (lf 702645110390882328) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115624304824) (lf 8855401031261475225664) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676933) (lf 90170020102166) (lf 15906676933) (lf 15906676933)) (lf 3440993))) (node (node (node (lf 13221798021) (lf 1008889885857701912) (lf 13221798021) (lf 13221798021)) (node (lf 1384489) (lf 7527055294175667142684) (lf 1384489) (lf 1384489)) (node (lf 12249052438445024641036) (lf 11141341222) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129856946281) (lf 1153030367264423972) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42333143932939) (lf 1597524) (lf 42333143932939) (lf 42333143932939)) (node (lf 62125695688721) (lf 963857187447930910) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116164807) (lf 1071984265065775208) (lf 135804116164807) (lf 135804116164807)) (lf 3195139)) (node (node (lf 46730922074131) (lf 6641530507245635469328) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115288703129) (lf 7379508373079091216430) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826975) (lf 140751984984072) (lf 1826975) (lf 1826975)) (lf 3391797)) (node (node (lf 972878684850667668) (lf 8264898033328603856920) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 55531042086981) (lf 10402988040) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040927463) (lf 17181212708) (lf 16040927463) (lf 16040927463)) (lf 3309933))) (node (node (node (lf 10134610055) (lf 85767544659996) (lf 10134610055) (lf 10134610055)) (node (lf 31339370061833) (lf 7896125283639350624284) (lf 31339370061833) (lf 31339370061833)) (node (lf 1958091) (lf 90170355744804) (lf 1958091) (lf 1958091)) (node (lf 17248952553) (lf 118760409694256) (lf 17248952553) (lf 17248952553))) (node (node (lf 918820095354028164) (lf 95663149309998) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325255864357) (lf 7379508369780556333096) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008925627905540248) (lf 8781289765007005958152) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3195149)) (node (node (lf 99516339626117) (lf 109960827043856) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466523) (lf 8855337970971087274030) (lf 1466523) (lf 1466523)) (node (lf 876647) (lf 118756651433996) (lf 876647) (lf 876647)) (lf 3162439)) (node (node (lf 103914386137229) (lf 8855220865286147522584) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023060679) (lf 10403020812) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 16375513136) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 9664225296) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 1008889885857841176) (lf 1368227) (lf 1368227)) (node (lf 13490512009) (lf 828747553117241358) (lf 13490512009) (lf 13490512009)) (node (lf 62129722712141) (lf 135253218738246) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 79791760605869320014209028) (lf 963857187447791646) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8560118005452542083208) (lf 131951999451166) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15101173961) (lf 108862053597232) (lf 15101173961) (lf 15101173961)) (node (lf 135805928259798) (lf 1153051259327840312) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10671480967) (lf 1008911880586788928) (lf 10671480967) (lf 10671480967)) (node (lf 16577405079) (lf 105565196386356) (lf 16577405079) (lf 16577405079)) (node (lf 1728667) (lf 6125057697579801018376) (lf 1728667) (lf 1728667)) (lf 3359007)) (node (node (lf 118208171548823) (lf 8855337954478412857360) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953575599) (lf 1008905279020630068) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 1153030365788028942) (lf 7047258181) (lf 7047258181)) (lf 3408215))) (node (node (node (lf 2483200005) (lf 10939990040) (lf 2483200005) (lf 2483200005)) (node (lf 10846892702916925472774) (lf 95667980976156) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12175328511995280900106) (lf 118757658886164) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449960495) (lf 17181884534) (lf 7449960495) (lf 7449960495))) (node (node (lf 7379454317793297612932) (lf 12080144436) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 96218744414351) (lf 864777995511398430) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1098986071620747332) (lf 1761367) (lf 1761367)) (node (lf 134156258083004) (lf 140753864687732) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 79724123619464) (lf 123151745450051) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825639449) (lf 131954818023496) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 7231952413996934955016) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 1261038683667218452) (lf 86871619387416) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 140750441922744) (lf 1008916274136907848) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369543845) (lf 14496743446) (lf 15369543845) (lf 15369543845)) (lf 3539297))) (node (node (node (lf 2617319431) (lf 10940022812) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241189) (lf 8855220867485170778140) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980293) (lf 13154607172) (lf 13758980293) (lf 13758980293)) (node (lf 1657386792662171696) (lf 1044926379994775590) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 42333143932933) (lf 15033720928) (lf 42333143932933) (lf 42333143932933)) (node (lf 62126769446929) (lf 8855446048566051340318) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804116066455) (lf 1071986464089030764) (lf 135804116066455) (lf 135804116066455)) (lf 3293443)) (node (node (lf 46731190542357) (lf 6641539514444890226704) (lf 46731190542357) (lf 46731190542357)) (node (lf 516157) (lf 8264952088618760306734) (lf 516157) (lf 516157)) (node (lf 193520556818524) (lf 78074720927756) (lf 193520556818524) (lf 193520556818524)) (lf 3375425)) (node (node (lf 237595) (lf 109961363914776) (lf 237595) (lf 237595)) (node (lf 97926681115943859833552900) (lf 828747552714588168) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 14496874534) (lf 16577847527) (lf 16577847527)) (lf 3244399))) (node (node (node (lf 13355901063) (lf 1080953531236483100) (lf 13355901063) (lf 13355901063)) (node (lf 89464347826477860678582308) (lf 1080949679992766492) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1630351) (lf 118758262923300) (lf 1630351) (lf 1630351)) (node (lf 16443662547) (lf 1062958370958917680) (lf 16443662547) (lf 16443662547))) (node (node (lf 25839664226315) (lf 1080959575597277230) (lf 25839664226315) (lf 25839664226315)) (node (lf 93091568025198314593222676) (lf 7527172394363048755240) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159866572952) (lf 7305577260705321746440) (lf 123159866572952) (lf 123159866572952)) (lf 3211535)) (node (node (lf 810731505810817156) (lf 123154966773776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362575901) (lf 8855355985369596788782) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 9529851918) (lf 1990885) (lf 1990885)) (lf 3342663)) (node (node (lf 990895282651873428) (lf 7896017195049270280216) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8486466154191170060422) (lf 828747552983023628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789159081) (lf 14497022008) (lf 132506789159081) (lf 132506789159081)) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (node (lf 10551960982613777399822) (lf 7896071238244798824472) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729259970569) (lf 1062934733606715404) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110232232) (lf 135252279214136) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13745036271621) (lf 810737553727979550) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104447402149) (lf 7527028273677414498334) (lf 128104447402149) (lf 128104447402149)) (node (lf 1071978770662473870) (lf 140748495478820) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7852564533) (lf 134154915053616) (lf 7852564533) (lf 7852564533))) (node (node (lf 9961448974183116652550) (lf 1008905279020490804) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 963862685006069800) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778315) (lf 91268592222216) (lf 778315) (lf 778315)) (lf 3162391)) (node (node (lf 17044108140551) (lf 783705505637187600) (lf 17044108140551) (lf 17044108140551)) (node (lf 12685058205) (lf 7527136372163099492404) (lf 12685058205) (lf 12685058205)) (node (lf 1892547) (lf 129751902421006) (lf 1892547) (lf 1892547)) (lf 3375437))) (node (node (node (lf 1597579) (lf 864780748316999696) (lf 1597579) (lf 1597579)) (node (lf 10773132748219717271556) (lf 6641539521041959993372) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15638012101) (lf 1062934733740933134) (lf 15638012101) (lf 15638012101)) (node (lf 15906726093) (lf 16376332404) (lf 15906726093) (lf 15906726093))) (node (node (lf 110511187370119) (lf 13087604776) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745452171) (lf 783713202218582046) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 17181138992) (lf 1728595) (lf 1728595)) (node (lf 206716105818216) (lf 140751985475652) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 9346855575561) (lf 109956800512067) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974287270054) (lf 123157382692916) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6510321741) (lf 9002749773083725561864) (lf 6510321741) (lf 6510321741)) (lf 3522847)) (node (node (lf 118208171532435) (lf 6198808653873847435288) (lf 118208171532435) (lf 118208171532435)) (node (lf 1581121) (lf 918839882737614912) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 14496727060) (lf 7852564517) (lf 7852564517)) (lf 3391835))) (node (node (node (lf 11074084997) (lf 864774695835664408) (lf 11074084997) (lf 11074084997)) (node (lf 11745435815) (lf 10469670940) (lf 11745435815) (lf 11745435815)) (node (lf 1663115) (lf 738675561106538518) (lf 1663115) (lf 1663115)) (node (lf 16175194343) (lf 140748494602276) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 13423108168) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260750) (lf 7896107270340352737310) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038389123694614) (lf 1062958374113345606) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17248952545)) (node (node (lf 10134659219) (lf 6420151563962208682000) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 14362001492) (lf 12953526453) (lf 12953526453)) (node (lf 6376054815) (lf 1153029265873731592) (lf 6376054815) (lf 6376054815)) (lf 3457327)) (node (node (lf 119307280507017) (lf 7895918115857467949080) (lf 119307280507017) (lf 119307280507017)) (node (lf 680003) (lf 1080976068271833164) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 91270471270436) (lf 7047274535) (lf 7047274535)) (lf 3178857))) (node (node (node (lf 2617434119) (lf 864780749122306076) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241161) (lf 7527136358968959959068) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906480325) (lf 15570526312) (lf 15906480325) (lf 15906480325)) (node (lf 16175194349) (lf 8707755006783841157158) (lf 16175194349) (lf 16175194349))) (node (node (lf 86321394720901) (lf 16107044931) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482931) (lf 112161460944936) (lf 1482931) (lf 1482931)) (node (lf 9076798002144061472918) (lf 1152998479547695112) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3547567)) (node (node (lf 83417800140907063963435012) (lf 92368640737296) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1548467) (lf 7896071250339426730030) (lf 1548467) (lf 1548467)) (node (lf 17248821471) (lf 101164465455116) (lf 17248821471) (lf 17248821471)) (lf 3522881)) (node (node (lf 1269899) (lf 131951596797976) (lf 1269899) (lf 1269899)) (node (lf 1026932878448541828) (lf 1062934733338279944) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 17181229094) (lf 1908841) (lf 1908841)) (lf 3408241)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878285499884830736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 7896107267041817853976) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1477237857281671176) (lf 140747891376140) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7449960491) (lf 127556503011396) (lf 7449960491) (lf 7449960491))) (node (node (lf 40134926016521) (lf 900827138461597726) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716168319113) (lf 98966650126366) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679505) (lf 891803996086911014) (lf 1679505) (lf 1679505)) (node (lf 134706416615604) (lf 1099009158747635760) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 96217938927759) (lf 918839888039215168) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857884217955877012) (lf 105564793733166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 108860778528776) (lf 1810643) (lf 1810643)) (lf 3375385)) (node (node (lf 10256777027746147745798) (lf 8264952072126085890064) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4362592303) (lf 900818887158333492) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 17181032462) (lf 1925283) (lf 1925283)) (lf 3375445))) (node (node (node (lf 872488965) (lf 89619862028304) (lf 872488965) (lf 872488965)) (node (lf 99517145063557) (lf 7895918118056491204636) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595131529) (lf 698140415546802196) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994218402152652) (lf 135255500439656) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 92919001391241) (lf 963862685005709347) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 7084360459103108497438) (lf 1433647) (lf 1433647)) (node (lf 1089988771729391762) (lf 1071957876786708536) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248985325) (lf 1044953874094161990) (lf 17248985325) (lf 17248985325))) (node (node (lf 1225005488064806924) (lf 112155823800387) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1107989973884518550) (lf 12885590080) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6241755165) (lf 972868788104249352) (lf 6241755165) (lf 6241755165)) (lf 3260709)) (node (node (lf 14429642887) (lf 7084252369413516525592) (lf 14429642887) (lf 14429642887)) (node (lf 1441187619047669808) (lf 963875879145603136) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241477) (lf 1098959680723877908) (lf 15638241477) (lf 15638241477)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 918841536568459288) (lf 13221601413) (lf 13221601413)) (node (lf 11745419399) (lf 6641611578635998052380) (lf 11745419399) (lf 11745419399)) (node (lf 59928551661581) (lf 1044920335768289302) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 8707755005684329529380) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 13690830915) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189333009) (lf 7896125284738862252062) (lf 26941189333009) (lf 26941189333009)) (node (lf 122610110881943) (lf 127557845606504) (lf 122610110881943) (lf 122610110881943)) (lf 141303352131776)) (node (node (lf 7748434236364146507923) (lf 8855121781696298680336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526425) (lf 131955757547606) (lf 12953526425) (lf 12953526425)) (node (lf 15101321375) (lf 9002902895471056437256) (lf 15101321375) (lf 15101321375)) (lf 3309873)) (node (node (lf 119309428007049) (lf 6641584554839210524696) (lf 119309428007049) (lf 119309428007049)) (node (lf 1728707) (lf 698134917183275016) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 127554355527716) (lf 7986798663) (lf 7986798663)) (lf 3178861))) (node (node (node (lf 10134560903) (lf 900827138327379996) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 900805693018800156) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886822541) (lf 16510050422) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419347177) (lf 8781713119864653971494) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7526974222789667537028) (lf 864786796906020910) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1990835) (lf 7379481348182792060968) (lf 1990835) (lf 1990835)) (node (lf 119311441666201) (lf 7305550239107557474312) (lf 119311441666201) (lf 119311441666201)) (lf 3293449)) (node (node (lf 86321931657349) (lf 95667175669776) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564843) (lf 900815588623450158) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942040) (lf 134149814779916) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227973)) (node (node (lf 10478164998020038606868) (lf 7527055291976643887128) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 98531217821732469624815622) (lf 698136016963354636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161833) (lf 1769520) (lf 7584161833) (lf 7584161833)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 711647910458277904) (lf 1335429) (lf 1335429)) (node (lf 352291) (lf 7896125281440327368728) (lf 352291) (lf 352291)) (node (lf 110514274869385) (lf 738675560569667598) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 17181474884) (lf 15772246187) (lf 15772246187))) (node (node (lf 79791760605864921497911300) (lf 86867056287774) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 828755251310133384) (lf 10603888670) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1974497) (lf 1071947981182058534) (lf 1974497) (lf 1974497)) (node (lf 974935) (lf 8560181064089500958776) (lf 974935) (lf 974935))) (node (node (lf 10671480971) (lf 963875884313002048) (lf 10671480971) (lf 10671480971)) (node (lf 16577454265) (lf 117659421818926) (lf 16577454265) (lf 16577454265)) (node (lf 1827019) (lf 130851011411976) (lf 1827019) (lf 1827019)) (lf 3391773)) (node (node (lf 118207768879251) (lf 8265006115321614434320) (lf 118207768879251) (lf 118207768879251)) (node (lf 516143) (lf 8265060178308352278580) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1153022669206519822) (lf 1876069) (lf 1876069)) (lf 3490133))) (node (node (node (lf 1409392645) (lf 1008895936393117712) (lf 1409392645) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 7084306414808068325404) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668906121) (lf 828747553519894548) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584211047) (lf 135255903092846) (lf 7584211047) (lf 7584211047))) (node (node (lf 6198790635083801870468) (lf 13087653934) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026184060943) (lf 8264952079822667284510) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308438262509879316) (lf 1044942876092203076) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140753864851644) (lf 1153052359779008582) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 9731956877) (lf 1008918473160097859) (lf 9731956877) (lf 9731956877)) (node (lf 4362543157) (lf 112163608428616) (lf 4362543157) (lf 4362543157)) (node (lf 1810637) (lf 1044909887320358920) (lf 1810637) (lf 1810637)) (lf 3211559)) (node (node (lf 31337759301653) (lf 7895909108658213191704) (lf 31337759301653) (lf 31337759301653)) (node (lf 1153027620231151800) (lf 918844280784126024) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 91269531746326) (lf 15906676901) (lf 15906676901)) (lf 3473761))) (node (node (node (lf 1105927) (lf 1008913529116033048) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 783712102706954268) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124496039062568972) (lf 1269808) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856946225) (lf 140751985213476) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 15944059559941) (lf 14362632278) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737416572945) (lf 1008893184392724510) (lf 35737416572945) (lf 35737416572945)) (node (lf 118211661586583) (lf 1099005862830047336) (lf 118211661586583) (lf 118211661586583)) (lf 3219847)) (node (node (lf 29139004465171) (lf 702640712344371216) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973658265) (lf 7527082325669036064814) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843297) (lf 1153049057083326472) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 7969822186296669536392) (lf 95667712540696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 46734412128261) (lf 738675560167014408) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577798375) (lf 11140464678) (lf 16577798375) (lf 16577798375)) (lf 3342701))) (node (node (node (lf 11208351879) (lf 107212853379100) (lf 11208351879) (lf 11208351879)) (node (lf 57728186064937) (lf 8855355975473992138780) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663119) (lf 828752501791981604) (lf 1663119) (lf 1663119)) (node (lf 1990771) (lf 1062957271447273520) (lf 1990771) (lf 1990771))) (node (node (lf 918820095555379332) (lf 963865983540641827) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64325255864341) (lf 8264952085320225423400) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159866687640) (lf 9002650693891923230728) (lf 123159866687640) (lf 123159866687640)) (lf 3244301)) (node (node (lf 6641530511650192507012) (lf 112159850332176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1400987) (lf 918829987132964910) (lf 1400987) (lf 1400987)) (node (lf 106994141370981130044981282) (lf 81373390077966) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211591)) (node (node (lf 121506572181645) (lf 7084360455804573614104) (lf 121506572181645) (lf 121506572181645)) (node (lf 118210990497927) (lf 738675560435449868) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404873) (lf 16509747248) (lf 132506789404873) (lf 132506789404873)) (lf 3539321)))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 1080947480969510936) (lf 1400995) (lf 1400995)) (node (lf 128107668906183) (lf 882790748645785614) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129722662989) (lf 17181491270) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 84122371432583) (lf 963877533244899358) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044936279962468488) (lf 6641611579735509680158) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13758963857) (lf 14496784432) (lf 13758963857) (lf 13758963857)) (node (lf 7986913385) (lf 1153052358839484472) (lf 7986913385) (lf 7986913385))) (node (node (lf 11745222791) (lf 1008911876090257472) (lf 11745222791) (lf 11745222791)) (node (lf 16577355943) (lf 109963242962996) (lf 16577355943) (lf 16577355943)) (node (lf 1663131) (lf 738665108900970504) (lf 1663131) (lf 1663131)) (lf 3408159)) (node (node (lf 10268893319) (lf 918813494458548240) (lf 10268893319) (lf 10268893319)) (node (lf 12953575583) (lf 8855401024664405458996) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 140751985033230) (lf 7047258149) (lf 7047258149)) (lf 3424599))) (node (node (node (lf 4630683653) (lf 13087473688) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794660253730) (lf 98966515908636) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1679563) (lf 1044920335634071572) (lf 1679563) (lf 1679563)) (node (lf 7449927727) (lf 747687701318516772) (lf 7449927727) (lf 7449927727))) (node (node (lf 7379454317793767399558) (lf 13087703092) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131403384938639) (lf 7896071241543333707806) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426780905495) (lf 1107993270875504708) (lf 65426780905495) (lf 65426780905495)) (node (lf 210014640652382) (lf 140753998905462) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1204243) (lf 1080981565829988419) (lf 1204243) (lf 1204243)) (node (lf 35737953443865) (lf 13690896460) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510338135) (lf 7305739390291907379208) (lf 6510338135) (lf 6510338135)) (lf 3375401)) (node (node (lf 1261038683667218440) (lf 6420178589958019465240) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 140750441906360) (lf 1080973869248577608) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892455) (lf 127553416003606) (lf 1892455) (lf 1892455)) (lf 3162467))) (node (node (node (lf 4764803079) (lf 10469531676) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061863) (lf 7084360458003596869660) (lf 31339370061863) (lf 31339370061863)) (node (lf 15906480331) (lf 13288128539) (lf 15906480331) (lf 15906480331)) (node (lf 1657386792662138928) (lf 1153022670817132582) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 9887580933094851559428) (lf 15033172035) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11215908654132681310224) (lf 95668786282536) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9076798002144061571270) (lf 1099008061853302892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326211)) (node (node (lf 46732801155093) (lf 7084261372214724771856) (lf 46732801155093) (lf 46732801155093)) (node (lf 516147) (lf 8855247898978539700270) (lf 516147) (lf 516147)) (node (lf 193520556818524) (lf 81373255860236) (lf 193520556818524) (lf 193520556818524)) (lf 3408193)) (node (node (lf 253979) (lf 112160387203096) (lf 253979) (lf 253979)) (node (lf 1026932878649893058) (lf 882790748243132424) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040911015) (lf 127554489745446) (lf 16040911015) (lf 16040911015)) (lf 3285391))) (node (node (node (lf 13356032135) (lf 878294296917508126) (lf 13356032135) (lf 13356032135)) (node (lf 89464347826477860678582280) (lf 8855401011470265925660) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1958111) (lf 1044925283906158628) (lf 1958111) (lf 1958111)) (node (lf 16577880275) (lf 140750776483888) (lf 16577880275) (lf 16577880275))) (node (node (lf 17043571204103) (lf 864790095440904244) (lf 17043571204103) (lf 17043571204103)) (node (lf 101716973625493) (lf 900812290088566824) (lf 101716973625493) (lf 101716973625493)) (node (lf 778333) (lf 8707529810309797806088) (lf 778333) (lf 778333)) (lf 3244303)) (node (node (lf 810733704834072708) (lf 131951059927056) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094074909) (lf 963865983540953134) (lf 4094074909) (lf 4094074909)) (node (lf 1876163) (lf 101164599672846) (lf 1876163) (lf 1876163)) (lf 3375433)) (node (node (lf 990895282651873420) (lf 8264952076524132401176) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1646665) (lf 882790748511567884) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 127555697705016) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359103))))) (node (node (node (node (node (lf 90119) (lf 3506559) (lf 90119) (lf 90119)) (node (lf 855771350710796430) (lf 8265006119719660945432) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1477237857281687620) (lf 1071941932861472780) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1080992018976014504) (lf 17181376568) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 40133852209157) (lf 864780749256523806) (lf 40133852209157) (lf 40133852209157)) (node (lf 101716168335497) (lf 7895963155152276619294) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679561) (lf 91269867372582) (lf 1679561) (lf 1679561)) (node (lf 7852433461) (lf 135254426697776) (lf 7852433461) (lf 7852433461))) (node (node (lf 87420906365067) (lf 900825489529700416) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759972) (lf 1008898681950863400) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 680011) (lf 9127198728) (lf 680011) (lf 680011)) (lf 3211543)) (node (node (lf 47830836387863) (lf 8264925050528321617936) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548469) (lf 864790090139303988) (lf 1548469) (lf 1548469)) (node (lf 1892515) (lf 130851414065166) (lf 1892515) (lf 1892515)) (lf 3391821))) (node (node (node (lf 1335443) (lf 864770297789153296) (lf 1335443) (lf 1335443)) (node (lf 10773348921001831055364) (lf 7084261378811794538524) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490495625) (lf 1071941932995690510) (lf 13490495625) (lf 13490495625)) (node (lf 16175177957) (lf 16510550134) (lf 16175177957) (lf 16175177957))) (node (node (lf 92918464454789) (lf 900812289282998307) (lf 92918464454789) (lf 92918464454789)) (node (lf 15772016811) (lf 7895990176750040891422) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 882806692436803640) (lf 5839167571) (lf 5839167571)) (node (lf 206716105818168) (lf 1153049061109858372) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 26939175854093) (lf 963880277192015939) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107989974287270038) (lf 131953475846196) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510321693) (lf 1153011673687425032) (lf 6510321693) (lf 6510321693)) (lf 3178789)) (node (node (lf 14429642899) (lf 85772107743256) (lf 14429642899) (lf 14429642899)) (node (lf 11806208975238779568176) (lf 7896125303430559924288) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 134150351650836) (lf 6778560549) (lf 6778560549)) (lf 3440987))) (node (node (node (lf 13221568645) (lf 878307490654584856) (lf 13221568645) (lf 13221568645)) (node (lf 11342766215) (lf 117658213859356) (lf 11342766215) (lf 11342766215)) (node (lf 15772246155) (lf 85222217875478) (lf 15772246155) (lf 15772246155)) (node (lf 132507192058031) (lf 1153022670682914852) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11476770955) (lf 13423370312) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 8265042151815214858270) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 1071965573368102982) (lf 119311441748167) (lf 119311441748167)) (lf 17248952513)) (node (node (lf 12013707411) (lf 6641512492847125954576) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 15033172052) (lf 12416622761) (lf 12416622761)) (node (lf 778271) (lf 972886380290555912) (lf 778271) (lf 778271)) (lf 3178801)) (node (node (lf 101715094446217) (lf 8264852997332330070040) (lf 101715094446217) (lf 101715094446217)) (node (lf 1614019) (lf 8855401037858544992332) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 11006246948) (lf 7986864231) (lf 7986864231)) (lf 3211625))) (node (node (node (lf 4764917767) (lf 864776894858919964) (lf 4764917767) (lf 4764917767)) (node (lf 31339370061861) (lf 864776895999770652) (lf 31339370061861) (lf 31339370061861)) (node (lf 13758931085) (lf 15838961772) (lf 13758931085) (lf 13758931085)) (node (lf 141303419363561) (lf 8781541983078813581350) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 112710479126669) (lf 16107724912) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170899) (lf 117659019165736) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 5460875831733246869512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178761)) (node (node (lf 86321931657363) (lf 6420223621556246741008) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548459) (lf 8265006131814288850990) (lf 1548459) (lf 1548459)) (node (lf 15101305049) (lf 107761535320076) (lf 15101305049) (lf 15101305049)) (lf 3547567)) (node (node (lf 1286173) (lf 6641611576436974796824) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1071941932593037320) (lf 1630279) (lf 1630279)) (node (lf 7584161895) (lf 12348489776) (lf 7584161895) (lf 7584161895)) (lf 3457393)))) (node (node (node (node (lf 1106053) (lf 734172510832263184) (lf 1106053) (lf 1106053)) (node (lf 8191210140077751713934) (lf 8265042148516679974936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13490512069) (lf 698139315632504846) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 129755526299716) (lf 16040960235) (lf 16040960235))) (node (node (lf 40134926082057) (lf 918821190502998046) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 105563719991326) (lf 128105521160357) (lf 128105521160357)) (node (lf 1843401) (lf 118758397141030) (lf 1843401) (lf 1843401)) (node (lf 2023543) (lf 7305793459875714990136) (lf 2023543) (lf 2023543))) (node (node (lf 10671497359) (lf 918839882200670272) (lf 10671497359) (lf 10671497359)) (node (lf 9002857885867424645268) (lf 109962840309806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810635) (lf 14496628744) (lf 1810635) (lf 1810635)) (lf 3424537)) (node (node (lf 10256777031044682629126) (lf 7379562399781945344016) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592287) (lf 7896107282434980642868) (lf 4362592287) (lf 4362592287)) (node (lf 1990851) (lf 7305649321597894688782) (lf 1990851) (lf 1990851)) (lf 3391829))) (node (node (node (lf 1409359877) (lf 79170474893328) (lf 1409359877) (lf 1409359877)) (node (lf 810740302977712260) (lf 8264852999531353325596) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15638143177) (lf 738675560972320788) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 17181769832) (lf 1957999) (lf 1957999))) (node (node (lf 110511187435657) (lf 1080956280485314600) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189316623) (lf 7379508364282998194206) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135043605) (lf 140749837656120) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985309) (lf 1071975471858434118) (lf 17248985309) (lf 17248985309))) (node (node (lf 1225005488064806920) (lf 112163272949836) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1515577) (lf 117660629778496) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 9002758780282980319240) (lf 15101305037) (lf 15101305037)) (lf 3309861)) (node (node (lf 7895918115861830975622) (lf 7379400274593406222360) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1441187618913452080) (lf 1008911876090396736) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638241445) (lf 8707754996888236507156) (lf 15638241445) (lf 15638241445)) (lf 3375457))) (node (node (node (lf 11074183301) (lf 83568521404440) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 7084333436405832597532) (lf 15503581351) (lf 15503581351)) (node (lf 59929625468941) (lf 1071941933532561430) (lf 59929625468941) (lf 59929625468941)) (node (lf 1080995317913796782) (lf 8781541981979301953572) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1155085) (lf 13691805772) (lf 1155085) (lf 1155085)) (node (lf 35737416622097) (lf 8265060166213724373022) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804250415303) (lf 130856380489838) (lf 135804250415303) (lf 135804250415303)) (lf 3162371)) (node (node (lf 1220629) (lf 85771570872336) (lf 1220629) (lf 1220629)) (node (lf 12416524441) (lf 131956428636256) (lf 12416524441) (lf 12416524441)) (node (lf 1827031) (lf 1044953869933412360) (lf 1827031) (lf 1827031)) (lf 3195187)) (node (node (lf 828746454143238280) (lf 7084306412609045069848) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1613893) (lf 698136016694919176) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 134151425392676) (lf 7986798631) (lf 7986798631)) (lf 3195245))) (node (node (node (lf 11208302727) (lf 918820090991370268) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 7896107269240841109532) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854107422429315212) (lf 2097307) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177961) (lf 118759604289584) (lf 16175177961) (lf 16175177961))) (node (node (lf 918813498284261508) (lf 900815587817930787) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1482805) (lf 8855220874082240544808) (lf 1482805) (lf 1482805)) (node (lf 123709622395033) (lf 972855593964519432) (lf 123709622395033) (lf 123709622395033)) (lf 3326217)) (node (node (lf 99516339658901) (lf 98965710602256) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564827) (lf 7896107279136445759534) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 135249326424076) (lf 843877) (lf 843877)) (lf 3293509)) (node (node (lf 10478164998020038606860) (lf 783709903683698712) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12027736550504384708614) (lf 698139315498287116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129453998121) (lf 15570108464) (lf 62129453998121) (lf 62129453998121)) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 878288798419763216) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 8855355973274968883224) (lf 417827) (lf 417827)) (node (lf 14564270279) (lf 747682759824424974) (lf 14564270279) (lf 14564270279)) (node (lf 1071986469458493610) (lf 14497136710) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 79791760605869319544422404) (lf 107212987596830) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044936279962468516) (lf 117658348077086) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1843345) (lf 101165472088112) (lf 1843345) (lf 1843345)) (node (lf 16577880279) (lf 1153030368606601272) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 963875879145463872) (lf 11745222795) (lf 11745222795)) (node (lf 12416508055) (lf 123156980039726) (lf 12416508055) (lf 12416508055)) (node (lf 1826971) (lf 135249057988616) (lf 1826971) (lf 1826971)) (lf 3473693)) (node (node (lf 87421443301511) (lf 8855301925681393827856) (lf 87421443301511) (lf 87421443301511)) (node (lf 516127) (lf 8855355988668131672116) (lf 516127) (lf 516127)) (node (lf 7315726437) (lf 1153029266276384782) (lf 7315726437) (lf 7315726437)) (lf 3539285))) (node (node (node (lf 2483134469) (lf 1080953530431176720) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682161262724) (lf 8264898035527627112476) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8560262138234951729288) (lf 882790749048438804) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856897071) (lf 17181818990) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7379382255801213173892) (lf 12080021539) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026049777679) (lf 7379562407478526738462) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308434414017740820) (lf 1062957274601717828) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140753864720572) (lf 140753059381352) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 9731956873) (lf 117653516222499) (lf 9731956873) (lf 9731956873)) (node (lf 31339638497305) (lf 13422461000) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832738461) (lf 1062924286098276360) (lf 14832738461) (lf 14832738461)) (lf 3227943)) (node (node (lf 31337759301641) (lf 8264843990133075312664) (lf 31337759301641) (lf 31337759301641)) (node (lf 1153027620231151800) (lf 7896125307828606435400) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 101165136543766) (lf 16443547845) (lf 16443547845)) (lf 3490145))) (node (node (node (lf 1006706695) (lf 711654507528044572) (lf 1006706695) (lf 1006706695)) (node (lf 31338833174565) (lf 7895990175650529263644) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124504285601153036) (lf 12349300792) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856913457) (lf 1153049058962374692) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42332338626565) (lf 14362894422) (lf 42332338626565) (lf 42332338626565)) (node (lf 62126769446953) (lf 1080950779504394270) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804116164759) (lf 1108013062084804712) (lf 135804116164759) (lf 135804116164759)) (lf 3227907)) (node (node (lf 46731190509587) (lf 86871082516496) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115288604825) (lf 810743596075876398) (lf 106115288604825) (lf 106115288604825)) (node (lf 193520556818524) (lf 9003074032256896827400) (lf 193520556818524) (lf 193520556818524)) (lf 3391803)) (node (node (lf 972878684850667656) (lf 98966247473176) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 97926681079912863791333380) (lf 747682759421771784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 101166210285606) (lf 15638257863) (lf 15638257863)) (lf 3162479))) (node (node (node (lf 13355835527) (lf 963856087936163868) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128457) (lf 963856087936303132) (lf 57727649128457) (lf 57727649128457)) (node (lf 1827015) (lf 882795697320525860) (lf 1827015) (lf 1827015)) (node (lf 7986913395) (lf 140750642249776) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 963877534318641198) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 7379562412976084877352) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311374549144) (lf 6051198663690790535176) (lf 119311374549144) (lf 119311374549144)) (lf 3293453)) (node (node (lf 702645114753925252) (lf 9664364560) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 855787295240175770) (lf 7896125293534955274286) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1892581) (lf 90169483231246) (lf 1892581) (lf 1892581)) (lf 3227975)) (node (node (lf 846763051944411276) (lf 7379508360984463310872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15503909063) (lf 747682759690207244) (lf 15503909063) (lf 15503909063)) (node (lf 132506789388457) (lf 2097200) (lf 132506789388457) (lf 132506789388457)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 783715955024183312) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 8855401009271242670104) (lf 1466531) (lf 1466531)) (node (lf 119310502125705) (lf 891797947900542990) (lf 119310502125705) (lf 119310502125705)) (node (lf 1639371844329750628) (lf 15571026024) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 92918464454791) (lf 1008893184392585246) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044936279962452104) (lf 7084333437505344225310) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16174915729) (lf 127553751547952) (lf 16174915729) (lf 16174915729)) (node (lf 7986913337) (lf 972886384317087812) (lf 7986913337) (lf 7986913337))) (node (node (lf 11745353871) (lf 1008913531800387648) (lf 11745353871) (lf 11745353871)) (node (lf 16577454247) (lf 112162266251316) (lf 16577454247) (lf 16577454247)) (node (lf 999920077649821850) (lf 7305649318299359805448) (lf 999920077649821850) (lf 999920077649821850)) (lf 3440927)) (node (node (lf 118207768879239) (lf 8265060158517142978576) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564847) (lf 7527172407557188288576) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 91269397528596) (lf 7315693637) (lf 7315693637)) (lf 3473751))) (node (node (node (lf 4630814725) (lf 783715955561054232) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 105563585773596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772262603) (lf 1062934734143586324) (lf 15772262603) (lf 15772262603)) (node (lf 13503521126143666995246) (lf 7305658340891777351716) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7379454317793767399556) (lf 12885426211) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 855780147877691534) (lf 8265006123018195828766) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248672326) (lf 140750642962500) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 210014640652350)) (node (node (lf 1543675923) (lf 5756068777307456864272) (lf 1543675923) (lf 1543675923)) (node (lf 4362543145) (lf 117661435084876) (lf 4362543145) (lf 4362543145)) (node (lf 794719) (lf 8560117987306438590472) (lf 794719) (lf 794719)) (lf 3457321)) (node (node (lf 1261038683667202056) (lf 7084261376612771282968) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 565315) (lf 8265105225299742343240) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 135249997512726) (lf 7449944167) (lf 7449944167)) (lf 3195235))) (node (node (node (lf 1543626759) (lf 13087506460) (lf 1543626759) (lf 1543626759)) (node (lf 26940786663433) (lf 7379508363183486566428) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980237) (lf 13288824902) (lf 13758980237) (lf 13758980237)) (node (lf 1657386792527921200) (lf 972885282792177702) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 9887797105876965343236) (lf 15033983072) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11216124826914795094032) (lf 98967321215016) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8191327264458147414166) (lf 1099009161364930670) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3350935)) (node (node (lf 29139004465157) (lf 7379409277394614468624) (lf 29139004465157) (lf 29139004465157)) (node (lf 516123) (lf 7379562416274619760686) (lf 516123) (lf 516123)) (node (lf 23623114846) (lf 90169349013516) (lf 23623114846) (lf 23623114846)) (lf 3440961)) (node (node (lf 1286299) (lf 10201235480) (lf 1286299) (lf 1286299)) (node (lf 918844288368394372) (lf 891797947497889800) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781959) (lf 130853024677926) (lf 16577781959) (lf 16577781959)) (lf 3309935))) (node (node (node (lf 7305658333200028598407) (lf 10940039198) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 89464347826477860678565896) (lf 92369580261406) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1958031) (lf 1062939682415673380) (lf 1958031) (lf 1958031)) (node (lf 1108019665060905138) (lf 127557845188656) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 25839664226311) (lf 864790088998453300) (lf 25839664226311) (lf 25839664226311)) (node (lf 134702591025317) (lf 8265042157312772997160) (lf 134702591025317) (lf 134702591025317)) (node (lf 761939) (lf 8781316786604770230280) (lf 761939) (lf 761939)) (lf 3375377)) (node (node (lf 810733705035423876) (lf 7084333429808762830864) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12953559221) (lf 1008901980485746734) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 107761669537806) (lf 1876131) (lf 1876131)) (lf 3408201)) (node (node (lf 8117414155484147122316) (lf 8855247886883911794712) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259987013) (lf 891797947766325260) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461608) (lf 129754720993336) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3383707))))) (node (node (node (node (node (lf 548871) (lf 3539327) (lf 548871) (lf 548871)) (node (lf 999886538786652302) (lf 8855301930079440338968) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1477220814650114056) (lf 1098963530625744908) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7449976939) (lf 108864805060676) (lf 7449976939) (lf 7449976939))) (node (node (lf 22541666230281) (lf 864777994370547742) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160359) (lf 8264898036627138740254) (lf 128105521160359) (lf 128105521160359)) (node (lf 1843405) (lf 828753601303609382) (lf 1843405) (lf 1843405)) (node (lf 16443662517) (lf 17181638704) (lf 16443662517) (lf 16443662517))) (node (node (lf 87420906365063) (lf 900825483422752832) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857885867424759956) (lf 8855401018067335692328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765570287955020955674) (lf 101164197019656) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3277079)) (node (node (lf 47830836371475) (lf 7379508356586416799760) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548445) (lf 8265006135112823734324) (lf 1548445) (lf 1548445)) (node (lf 1990891) (lf 134149948997646) (lf 1990891) (lf 1990891)) (lf 3440973))) (node (node (node (lf 7158066364012550996100) (lf 900799095143686160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 7526983236581629083676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107668906181) (lf 1098963530759962638) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175177933) (lf 2097368) (lf 16175177933) (lf 16175177933))) (node (node (lf 92919001325701) (lf 900812295390167080) (lf 92919001325701) (lf 92919001325701)) (node (lf 15771984011) (lf 8264925058224903012382) (lf 15771984011) (lf 15771984011)) (node (lf 16309215443) (lf 891813891691561016) (lf 16309215443) (lf 16309215443)) (node (lf 206716105719864) (lf 1153051260133146692) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 26939175854089) (lf 963880284506996808) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107986675349635222) (lf 109964048269376) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6241820749) (lf 747672308155727880) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 10671546503) (lf 6420169582758764707864) (lf 10671546503) (lf 10671546503)) (node (lf 1441187619047702584) (lf 8265060184905422045248) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 135249863294996) (lf 15906709733) (lf 15906709733)) (lf 3473755))) (node (node (node (lf 10000375941) (lf 900827138058944536) (lf 10000375941) (lf 10000375941)) (node (lf 15503532199) (lf 123155772080156) (lf 15503532199) (lf 15503532199)) (node (lf 1679437) (lf 882790749182656534) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 1153029267752779812) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 13690830883) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 8855337962174994251806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 1098987171132375110) (lf 119311441748119) (lf 119311441748119)) (lf 17248821441)) (node (node (lf 14161191059) (lf 7084234350616960499728) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 16107044948) (lf 12416622745) (lf 12416622745)) (node (lf 15101321431) (lf 8707754990291166740488) (lf 15101321431) (lf 15101321431)) (lf 3211569)) (node (node (lf 119307280490633) (lf 8855148807692109463576) (lf 119307280490633) (lf 119307280490633)) (node (lf 1630403) (lf 8855446073854818779212) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 101166076067876) (lf 7449927751) (lf 7449927751)) (lf 3309929))) (node (node (node (lf 4765048839) (lf 878307490923020316) (lf 4765048839) (lf 4765048839)) (node (lf 26940786647049) (lf 8265006121918684200988) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832738445) (lf 15973179502) (lf 14832738445) (lf 14832738445)) (node (lf 16175194345) (lf 1153030367398641702) (lf 16175194345) (lf 16175194345))) (node (node (lf 112710479093893) (lf 810743601377476654) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308936883) (lf 123156577386536) (lf 16308936883) (lf 16308936883)) (node (lf 123709622509769) (lf 6051171642093026263048) (lf 123709622509769) (lf 123709622509769)) (lf 3211529)) (node (node (lf 99516071190675) (lf 7379454313390888255504) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548443) (lf 8855301942174068244526) (lf 1548443) (lf 1548443)) (node (lf 17248821469) (lf 14496661516) (lf 17248821469) (lf 17248821469)) (lf 3178821)) (node (node (lf 10478020865789331144716) (lf 7084333434206809341976) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 47833655336967) (lf 1098963530357309448) (lf 47833655336967) (lf 47833655336967)) (node (lf 7584161893) (lf 13153894448) (lf 7584161893) (lf 7584161893)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 878287698908119056) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 8855337958876459368472) (lf 303139) (lf 303139)) (node (lf 119310502125765) (lf 698140415144149006) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726059) (lf 130855037943876) (lf 15906726059) (lf 15906726059))) (node (node (lf 79790579942186610048679940) (lf 918841536971112478) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 109961766567966) (lf 128104447385737) (lf 128104447385737)) (node (lf 1974473) (lf 1044926383417786406) (lf 1974473) (lf 1974473)) (node (lf 974963) (lf 8560172056890246201400) (lf 974963) (lf 974963))) (node (node (lf 11745239183) (lf 105564055699520) (lf 11745239183) (lf 11745239183)) (node (lf 12416606375) (lf 112161863598126) (lf 12416606375) (lf 12416606375)) (node (lf 1810587) (lf 127552476479496) (lf 1810587) (lf 1810587)) (lf 3490073)) (node (node (lf 87421443301523) (lf 7527136352371890192400) (lf 87421443301523) (lf 87421443301523)) (node (lf 532543) (lf 8265042163909842763828) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 7305658328797149446158) (lf 1990819) (lf 1990819)) (lf 3424597))) (node (node (node (lf 2483101701) (lf 107212048072720) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682362613922) (lf 8855148809891132719132) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 14564270217) (lf 747682760227078164) (lf 14564270217) (lf 14564270217)) (node (lf 7584211051) (lf 135255768875116) (lf 7584211051) (lf 7584211051))) (node (node (lf 110512261177481) (lf 11677319203) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026184060967) (lf 7527082316872943042590) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544308438262509879364) (lf 891820488761327684) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443613373) (lf 140751985492038) (lf 16443613373) (lf 16443613373))) (node (node (lf 1225005488064790536) (lf 963882476215304227) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 35737953542185) (lf 123158187999296) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843421) (lf 1153012773199069192) (lf 1843421) (lf 1843421)) (lf 3326245)) (node (node (lf 1253401) (lf 7526974227183351070744) (lf 1253401) (lf 1253401)) (node (lf 141300197728441) (lf 1080969471202066496) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443613413) (lf 140751985082388) (lf 16443613413) (lf 16443613413)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 963877532842246168) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 7379481341585722294300) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124504285601153092) (lf 11007123492) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1974385) (lf 9002902910864219226148) (lf 1974385) (lf 1974385))) (node (node (lf 15944059559947) (lf 688195) (lf 15944059559947) (lf 15944059559947)) (node (lf 62126769446959) (lf 8855355976573503766558) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441649815) (lf 1062977065811017832) (lf 119311441649815) (lf 119311441649815)) (lf 3187075)) (node (node (lf 15944596496403) (lf 6420169578360718196752) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115288703145) (lf 7084360467899201519662) (lf 106115288703145) (lf 106115288703145)) (node (lf 14967038111) (lf 1071975467697684488) (lf 14967038111) (lf 14967038111)) (lf 3309875)) (node (node (lf 972861642219094152) (lf 7379454317788934766616) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 46734412161093) (lf 698139315229851656) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 135250937036836) (lf 6912794663) (lf 6912794663)) (lf 3244397))) (node (node (node (lf 13355786375) (lf 918841536836894748) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 918820091528314908) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663175) (lf 747687708499165220) (lf 1663175) (lf 1663175)) (node (lf 17248952557) (lf 140749836845104) (lf 17248952557) (lf 17248952557))) (node (node (lf 918820095555379338) (lf 95668451049518) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339638464533) (lf 7084360464600666636328) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159866687688) (lf 8707502788712033533960) (lf 123159866687688) (lf 123159866687688)) (lf 3178765)) (node (node (lf 99516071190661) (lf 105562780467216) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466539) (lf 8265042160611307880494) (lf 1466539) (lf 1466539)) (node (lf 876645) (lf 17181016076) (lf 876645) (lf 876645)) (lf 3342661)) (node (node (lf 85837127663780156267462668) (lf 7895990173451506008088) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14430052551) (lf 698140415009931276) (lf 14430052551) (lf 14430052551)) (node (lf 7047028777) (lf 15972810800) (lf 7047028777) (lf 7047028777)) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 10939924496) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 963853888913047576) (lf 1351843) (lf 1351843)) (node (lf 15638012103) (lf 85221681004558) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 127556637229126) (lf 1941613) (lf 1941613))) (node (node (lf 79791760605869320014209030) (lf 963857187447529502) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044928033423917192) (lf 123155906297886) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1974417) (lf 107762541953072) (lf 1974417) (lf 1974417)) (node (lf 16577781975) (lf 140751985377336) (lf 16577781975) (lf 16577781975))) (node (node (lf 96217938911367) (lf 963877535526600768) (lf 96217938911367) (lf 96217938911367)) (node (lf 16577405095) (lf 131953073193006) (lf 16577405095) (lf 16577405095)) (node (lf 1728715) (lf 17180983304) (lf 1728715) (lf 1728715)) (lf 3522845)) (node (node (lf 10671562903) (lf 8265042144118633463824) (lf 10671562903) (lf 10671562903)) (node (lf 1581247) (lf 963869282075836468) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 972886380693209102) (lf 7852597349) (lf 7852597349)) (lf 3359063))) (node (node (node (lf 4630618117) (lf 10200834072) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 8855193845887406506012) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 891797948303196180) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 135256305746036) (lf 7584210991) (lf 7584210991))) (node (node (lf 7379454313395251101828) (lf 12080930868) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 91277957943850287122169870) (lf 7527136360068471586846) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308438262509764628) (lf 1071964473856475204) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140753327849660) (lf 140753462034542) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 9731940489) (lf 117653516222531) (lf 9731940489) (lf 9731940489)) (node (lf 3825639465) (lf 123158724870216) (lf 3825639465) (lf 3825639465)) (node (lf 1810589) (lf 140746615554056) (lf 1810589) (lf 1810589)) (lf 3309863)) (node (node (lf 31337759285257) (lf 8855139800492854706200) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441922748) (lf 8265060189303468556360) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547813) (lf 107762206408726) (lf 16443547813) (lf 16443547813)) (lf 3514795))) (node (node (node (lf 1543577607) (lf 878288799225069596) (lf 1543577607) (lf 1543577607)) (node (lf 22542605918217) (lf 8264925057125391384604) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285601103884) (lf 13153894427) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129722695729) (lf 118758396264486) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 42333143965709) (lf 15033172003) (lf 42333143965709) (lf 42333143965709)) (node (lf 62125695639569) (lf 8855401012569777553438) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804653068487) (lf 140753058881640) (lf 135804653068487) (lf 135804653068487)) (lf 3260675)) (node (node (lf 29139004497941) (lf 6420178585559972954128) (lf 29139004497941) (lf 29139004497941)) (node (lf 864792845361676440) (lf 7896017207143898185774) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 193520556818524) (lf 9003083039456151584776) (lf 193520556818524) (lf 193520556818524)) (lf 3350935)) (node (node (lf 972878684850651272) (lf 105563317338136) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 97926681115941660810297348) (lf 85221278351368) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 107763280150566) (lf 15638257831) (lf 15638257831)) (lf 3211631))) (node (node (node (lf 11208417415) (lf 1008892084880957468) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 1008892084881096732) (lf 57728185999369) (lf 57728185999369)) (node (lf 1958087) (lf 891802896575283236) (lf 1958087) (lf 1958087)) (node (lf 16577896691) (lf 118760543928368) (lf 16577896691) (lf 16577896691))) (node (node (lf 17043571204107) (lf 1080959575597105187) (lf 17043571204107) (lf 17043571204107)) (node (lf 93091568025198314593337364) (lf 8265006128515753967656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008925627905540248) (lf 6124985639985762959368) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3162383)) (node (node (lf 810733705035423890) (lf 117657408552976) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4362575925) (lf 8265060175009817395246) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 91268994875406) (lf 1925349) (lf 1925349)) (lf 3293511)) (node (node (lf 990878240020267148) (lf 7527082313574408159256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430036103) (lf 85221546786828) (lf 14430036103) (lf 14430036103)) (node (lf 128108474212521) (lf 108863999754296) (lf 128108474212521) (lf 128108474212521)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 783705504496336912) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 86871887822876) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 118757658837006) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429734148749317144652) (lf 15839461484) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 110510650499207) (lf 1080971123556745246) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400875) (lf 7379481342685233922078) (lf 1400875) (lf 1400875)) (node (lf 16174882961) (lf 129752774836272) (lf 16174882961) (lf 16174882961)) (node (lf 7986815033) (lf 1153030369411907652) (lf 7986815033) (lf 7986815033))) (node (node (lf 6420178585566483398790) (lf 1080969471201927232) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577257623) (lf 12080283700) (lf 16577257623) (lf 16577257623)) (node (lf 1810525) (lf 972867688592605192) (lf 1810525) (lf 1810525)) (lf 3473695)) (node (node (lf 14429659287) (lf 1008885487811330064) (lf 14429659287) (lf 14429659287)) (node (lf 1564831) (lf 8265042170506912530496) (lf 1564831) (lf 1564831)) (node (lf 7315693605) (lf 9932505108) (lf 7315693605) (lf 7315693605)) (lf 3490135))) (node (node (node (lf 9463472261) (lf 810737553325326360) (lf 9463472261) (lf 9463472261)) (node (lf 10847144904496058220550) (lf 109961632350236) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980235) (lf 1071941933398343700) (lf 13758980235) (lf 13758980235)) (node (lf 16175194347) (lf 118758262046756) (lf 16175194347) (lf 16175194347))) (node (node (lf 1138699) (lf 12886237248) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 8855301933377975222302) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12617996332616565440534) (lf 118760544624710) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 210014640521278)) (node (node (lf 3422740499) (lf 5829855753602429288464) (lf 3422740499) (lf 3422740499)) (node (lf 4362543129) (lf 123158993305676) (lf 4362543129) (lf 4362543129)) (node (lf 6510338079) (lf 1153022668803866632) (lf 6510338079) (lf 6510338079)) (lf 3244331)) (node (node (lf 84122774184073) (lf 7526983234382605828120) (lf 84122774184073) (lf 84122774184073)) (node (lf 581699) (lf 963882476215369804) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 17181098006) (lf 7986815079) (lf 7986815079)) (lf 3309923))) (node (node (node (lf 2617368583) (lf 783715955829489692) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128487) (lf 7527082315773431414812) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886871693) (lf 1769499) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192107241) (lf 1153029267886997542) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86321394720907) (lf 16107044899) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 105564391079976) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 140753461534830) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3449251)) (node (node (lf 46731190509573) (lf 711647911599128592) (lf 46731190509573) (lf 46731190509573)) (node (lf 11584834534455200006170) (lf 7527136368864564609070) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 23623114844) (lf 91268860657676) (lf 23623114844) (lf 23623114844)) (lf 3473729)) (node (node (lf 1302683) (lf 117657945423896) (lf 1302683) (lf 1302683)) (node (lf 8412634141899923931268) (lf 118757658787848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 134151559610406) (lf 16577781927) (lf 16577781927)) (lf 3342703))) (node (node (node (lf 1122313) (lf 10603749406) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 6420223629252828135454) (lf 101716168335525) (lf 101716168335525)) (node (lf 16040681615) (lf 1071946881670430756) (lf 16040681615) (lf 16040681615)) (node (lf 2007157) (lf 129756868476976) (lf 2007157) (lf 2007157))) (node (node (lf 25840603766799) (lf 900827139937992756) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025301) (lf 8855337967672552390696) (lf 134702591025301) (lf 134702591025301)) (node (lf 761931) (lf 1153002877594271752) (lf 761931) (lf 761931)) (lf 3457297)) (node (node (lf 1237015) (lf 7379481334988652527632) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 1080959575597416494) (lf 12953559197) (lf 12953559197)) (node (lf 1925351) (lf 14496677902) (lf 1925351) (lf 1925351)) (lf 3457353)) (node (node (lf 1302559) (lf 7527136356769936703512) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 118757658820620) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855486620552901755048) (lf 130854232637496) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p27972 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c1af4ff7835e13d27e5c5d51f953f06108825d1f813fd633b86989fe7169c306865f0c553fc61c283029fdf071c02080b49f7f019c7e28fbf0e713fb62d48feb8cca3d727f4c3c507c11dd608186fb0ee91da62e985fc8e8b17f42c882a50c820b0a04cc7690fee019c04c47318e8a1cc27b1c5cf00ce3d8a7f3c36505793f961cb832106c60ec27e8c5d7051210ac7e847038fea1c0a7f1c51709b53f6e1e2804b1fb53f86303861e9fbf04f40c54fa98baa0f1c20d8fa89fbb160c2c280269f7b0efc2e58fc51f7a1dda7edc46b07bd3f2e2d58fca9fb3134428e4f37878e174c20d8f369faf171c31e4fd58b8e0fa27e9c19f03a90c7602d83e886370c6c18e83748f7b1fdc3de85729fa316ac3004fcf85fe1a2a04cc7731ef9025e306862a8003025c00080989f9b0abc31e4fcb882217ea7e4c3bd00620f5a7e1c3c51f853f1e15283749ed73dac3b445cd8422173411f4fc3809e3f0a7e2c2110b9e08fa7e1c42707c13dd610881b51eea025a7e0c2ad04793efe3ab87791ef903ce02380f29ec73d8c39c4fbd8f561cda265c5870c99131e26584c70a393eee7ab87c29f730abc11e4f638eae1de41f444e3878e104c7b144e189c214442714fb78cee16d42c84fb589f20fbc2794fb38b6a3d9276ec3c51db9172e2e584bb07d51bae3d586ea9f63070c03580b88653177403783f8864f0c9c1b483289f5f16a43004f4b841e3d2a3edc2110fb53eb639a86fb8fd21bea7d5c58d0b023ea626783f89f4f00340d647db8b86018c11f47078fb61c1a186c291086602ea184c30d06c60c227d2c54d07de136a7d1c4230b5617ea7d0cdf9036e368a6e5cfa11f46372c1358dfa9f4709bc13b8dc69f43343c683826d1a013e7e10b804904593e761c6853f09fd3e6e1a0833d13e53e6600f80e11dc50c7e217856a86330c7c18c82949f2f18343264f95818603a27c9c113004d3e461ce83209f1f050c0d64f8d8aea15dc32647c98eae1f22367c6cf0f850896107803504493e2e0a181789f13153428e4f87818603b27c2c6770d153bc60ef8ef10a39082e1d0820a83f707740fd4f8383c607740754e6d9cda39f27b3c05b1ecd3e061cc83b08ee31b94367c6cf0ee20fa27bfc01b0b213df62e783e9877e0fa21edc3c507b53dee02c80671a953de617183749eef08642ed85909eeb08fc7b9ced90dc93dc60a484c709553dbe14285db00da093a7b6c0930e4f1c9c7b5c7f70dcd1d263f487489ed317c411e8ed90f851d163fa87449ecf0efc1f480930ee21fd437247fb8ff61ff43c5478f8fe21e3a7b2c3c508523d8e02283e09ec3109c2fd4f5f809e0f827aec5d10bf93d6e3d785588fdf0de41d346df8dbe1fba1eac3bd07a93d663928f578fea1dc26edcf571eb2376c1298dca9eb309a412f8dc29eaf37146f682591ba53d5610782249ea701ac05a4f518ba217ea7a7c6f30e513d3633c851c9e970bbc2cd8039044d03ce0a1817481df03bc00780f29dbf0e7c76f4f498d261aea27fc55b0752115e3da87b70ec108260ef820888a7114c27f84569e8f14842aa4f4589823c4c38e43bb8a661ada0bec6b50d6e19dc2d7859082ef05dc008817c8773085c02185b705fa0a2c11940bd87760d841dc40bb817a003405d46d3809e0f72368c00b0da61b4222ec0c708ba03b27a1c4d50a393d062ad86c11e7f3b243d64e858f621c363f8870c9cdb39b434f8e849e7b16ac1ed4f3b8b3608926f4c12900b601546f4472f878e1cba6c2c4771b093ce619282e302f53cde26683f88573032415c811e9e6b16a42fe4f3385d60dd2798c2e306453cbe1e2821700a2009a3eac7f50fa93cb6237847588ea134c28e4f2b984a1472794cf250f893c9e2dc805107bd1db63d5876c9e4b1fdc393472f899e10541fc4145828a0dd236ec6dd0e5d032e0f180ca9e43035c524472388f211dc16146e38e46156c37187b88e333c8438c4f238c5a0b0a790c7fd0f593c7e23c8c989bd335e423c8de8841715440ef811d04153c460ee8f109e3b0dfc1db476b8ed61bce3f486f29e370e041db4f0f83ba3c3a380c7db0e011f3e3f487ce9e33189c5a64f178fee1da23cbc7fd0f2d3c5638987ae8f3f1edc3cf4f138dbe1e6a783c1dd1e0d3c4629a8f0f86fe07ea786c76d0f561cb2785c53308d93c1e29b8f069e130b64167897e9e0f0e1c0fd4f059e021962781c5d30bf5181670e86a11bf1180e30185750c093c063fd87fd0fc11f9616b80871a091b8637087e49dff0d541d84efd86a23b1277dc32b06de0b1a77cc0e703f53bde10d821d06e91a7634e8df89deb1a6c70e4ef38eb61c4e3fc87129de3052410447518ff21d42777c3c907961472776c4a509653bae25284c09dd30b641d44af584862bd2773c4a30a393b961c1816d03f13b8e0fd81f7070605e2770c34d03a93b7e0ef819704113b762da83e09db71c9476cc7f50e613b5e76083aa8f7703fc6bc47638dc61d8a3a1c6cf0f7615ca15bc2b710061f9c3a14ed58286009a769c1df04153b460ed82d9071a0ea41018ecf8eb23b363fe87189d972014390c7b70e413b263fe87fa9d8f0d3c762c37d07613b0e1d48ec18ff61ff43ac43ad8b0e15dc1c3853703f21ae40b6868a83f307740fc43ab875a0d641d54ebf83b214941bc81ea8abf076c29f838d040115762af84fb0ab93af630a83730a39) (q (ReplayFast.packedGroup 6 0x23a86fc1b720fa1c9c00041f3808e05ec0ee81f30a393b560388ed4a1bb173c11e50158d160b8c80a50db844a04a47b650d9805e04a47b690c0a1af02546f48000a09f413c37350d58cce17fa3fcc4ad0ff1434e0908f66a1a316e421083e0857701cc15d50cf8b0e1a2a11fc5c300aa1b9476c823e8feb16ac3fa50cd809208c2865c2ef044543263338fa2a13f013484f50c78a9e3b4a862c04b07b9430e0938f66a183166c11250bf872e3bf285ec5c1080200bc2cd90aca17700ac7b350b98062025285bc147095542d62c385770d1542ce2cd85bd0caa41b411250138056015480950b188423fa2857c4cf081e1fda856c7c9012542ae2dc80511fd142a623784c98992131428e505d80964172853c40d07c142962d5842307c13b760278edca147111c79e50a188223fa23d2c5c90f49427e14685ad213b0bec119509b8b921eaa84bc2f1212d42662d485faa11b172401581232119425e2d18226a12b0bbc5785093884617fa848c2e30649050e0a18208a11f172411e508d856a024c7b9823ca11710b4301441b8baa106c30050898bae1802843c5e1049d42161fd8600a10701b405c508183863d4a7ddcfbb07d141fe25c84eea0fb00ec17782269f6310cc021828f1f6141ee031823ea0f316dc119507785c60e7419250758a12137a839c5ad083e175430050718326052a837c25f055a2baa763c3991d8d41b679287c50be1138e2d584e2a0d740f439250318ba240c2834c04507b9419e021822ca0cb3c9411350638aa20822830c16d0706417e29a81f8a0bb11941ee4ef98b86098c11e4ee38b9e019c1578ef885770aec771505b86960ec282cc60f2095415e1cb83b2a0ab15643a087ae8eeb01847ea82b30ee9414e1718302a0a3177c127504f9e2e0f52826c2a50b21412e06282a8a093096c7e2504787360eda3b5c59d018200dc06e876b07a941162e885a70cbe17f2821c52f0d6141063898ebea07f0e641da503d9eae3df23d4c60d0f511fe62d083d68adf1f0439a856f0ff140ee2cc87c0a0730ab411e503786c20caa816d02d020540d602285ab07bd3cee1568f3aa0670dfc0fc50318cca17ea817c28900da02da816c6fb0da940ae02285ab1fd1404621f80caa00f31dc28e4efb873a3bea7ffc551040d3f067d6859900761f1478b83d69f7b3b341004fb780be0ab42e1823c9f5b16642f84f6180c23d8277ccef91ef93dd62d883de9ed3037c0134f619efa173c1568ef89ebf152c7694f498a6207da79dc1031f5a08f277cc7790e7208f2771c5db049d1ff62a88ed28ff3400431e47f78bc20fe20a4ceef02911fd61e28f5e8fb3017c3ec47e984c23dd23f3c1dd1dc51f062e18f688f7f165480346058c0a388a3dbc05520211ed63298ffe8f5701647e047a9878a3eda3d3c0671f79172e1df85ca8f47083c79d47a18a823d223c9c5ab1ec107ae0ec81ea8407076c10147658a6a3be2114c20f0451088e1078222844f083c11341ed83b207b20f7c1d903dd079e0ec81e683d307640f443d9877a0f62100c1db0401090610882408473084411c43eb877e0faa11ec211047908ee108823a87db0efc1f647178eca1c5a3a6c7b70e991e263db87b48eaf1edc3c9470f8f6e1c3a36dc7570db51bb63ab86ec88731eac21c46d98f561b623bbc7ab0eed1c263d587088deb1eac37a47858fce1e223bfc7e70efd1cf63f3873c8dff1f9c37f47418ff21d021afc7f906bd1e063fc87848e9f1ff43a746d78fd21b5a39fc7f70e7d1bc63fb86f08d9b1fd436645738f8215ca3aac7bf0ae5141e3d385068e9f1e84283474d8f52141a3a0c7a30a0d10e63c0843886bf1d541af42e18e9e0b8239fc74d05c10a863a082a08daf1cfc150400b8dae002a36ac6d500151b36366800a8db31b6400546db8db6002a7eac0611fa93eae03c8faa861b072c1864fc580ce3f12194c3c706513dbe10c8f6ea053167c1124f7187963dc27bec0671ef93d2e1368f4a8da70f143694f3d878a3cf2397c0790e5d0ae603982b8829707840a542a984360aa2127c219049d07d60ee81f483ef07740fb41fd83ba07f211ac217046908ce10b8232845f085c1174231842e08c21eec3c507b90f8e1e283e287f30f1c1fc44ab879612aa116c2170459081e0ef8206841b077c106420583be08121efc3c507bd40162ee90049e4f0f14793502786de0dac1915025831e009a811c0c102053da612f8f68883b10741e384cd06513f6e2d88fda8e731d5c39c500784e6401a810c30f06e917662ec86989ed3084415786551ed13d0629e8f409f773eec2f8501f8e061f0a80ec51709c9406e2a684de9f3314d47cc50198f5e1e363fc878c82933d3428e81490955405e10882b504790f5e1de83d6847f084411f5015870a0dd2809c12301253ee62e083e88fe3045401347a584223ee23cdc4bd0a0e1e6c3f887a4a023170c7e0500f8b3216f432a85f0a01b04a4049500b8cee16d47e747c98dda1f242f850098f921bb2803c6570be13fe60e28ff89fb33dcc04744d789ae3f627d4c0791f5140161e3807909b20fe23ecc2ad0b9e084480287d90fd21cd412050058c0e194c31e47cd8fee1f32801c6ef02061bde3fa86f6a0031fa43ec4fff8b3a112c7f04ffd8e620b727fdc1c71ff3010405c47df8c7a1ce43ab87de9f8716ac7e143e1878a012c1f047538ffa) (ReplayFast.packedGroup 6 0x327c5fb91ad18e246ec23683c5004e0864642909304a211dc8148c990e4a173c0338ed9047a077c43e847d0916305c07f8816a127086464285850afa228412c8c9d0cce424a8ddcc7103c2078c464844b192e0f1401382190afa32141ef842508462f5c14b8257114146b65fb8c9f0a36078428781e3042e3cbc013846d192e112c4664c3d86da0dcc8d6847d057a30f428d81e10a1e078c8de91bb2352009c1e2846d1192112c64482ad183546f65fa8beb055a46a28ddc36d06e646b423e82bd187a46a48dd91bd0916122440b82d111c146f60ee88590afa232422580d7102e124424b83df11c2195c65951bba35216142be866711c20b4440b84910bf546e60f081e30462085c2bd8026a36b0e341d348c983c2078c46488cd004d330e661825304ce2f52661cc6f04ba2f4a65accb504d2097c6374cb598f6094c6474c3da35a07840f18c91187a009c10b8c7d04a646d465a84771986173c601821718fa22840ee8859006a15f48dc88c907be035c1fd88171ece02bc5f151b99806122c23e8817024a308a8dacc91042e31f41298c0321c61c9476c91b508ee330a8dac5cf00ce46d261ed1ad1922300c1e283c7196a330c01b85cf00ce30f463e85a504a63d543928ed9236b40e423e8c22987b32441e38cc30b9e0f1465a80370af608c411a8251187a333c1478be302520ffc7b34c3d84a232441e38cc300ce173c1e28cb507fa30f48da877707d146d603385cf03c6077c39b8fb7047a308c1558cdb826a047a61ec3c5196a0f1c66183fd0bc609446488067006e2f8c14d812905f60bf40498c3d19b61b9c78b87f8a35b146c0f0850f03c6086401383c5078e15ec23691ad180632d46618037236a31f4118825105020a0c5f18ccf0252100c8dbc5c11ecd46d61e28cb5006e15ec2ed81dd119a217406b91b1199e199c8d7825104ce17fc2188be2a35f0f1465a85a5006e0f1c66188a305122f8c1ff91aea363206c1e38cc3078a32d41fe82690f462314451872d015e1bac5f1805b012546b6287851b078a11b41e391ab0b3e23348d68bfb17fa00f48d88c010cae17041fe91b384d241b683687a2a363143c28d83c508da23348d685db06ce199c35c9099085a2ffa8d6c59f0af60f1c1e285db06ce143c01a844b195e46b46598667197a1ae47f5909904a20a241fd8bdb235f016c86d51ad878a195c4728669197946ae2bd83c7078a07748d588cd10ba112c06b8c75195e206c118828105062f6c65984010cae231424f88e4a35707840ee8bfb17fa2fcc2ce823104a209fc140828317f22f2c60080310806016c32b85c10be21f1c3758095035e06dc0ba8beca3434684602837317ee0db45fa82bf055e46a60f081e3116622c401351a183c2078c10c8027078a46845fd51a783c607847978bfb0052010c0268bcb17da100c7e085f1095a1f1c60386eb0b6e46940db8bf904fe08ba8d2c09521c2016c5f591a388f22ff28d0c3c717fa0ff424788c4845f0bf4117519f84860d3414d519d8a4a440a8cdcf07008e45928bcc53d03b214943a04301860245e28ccc2a30585188631286210b21465e34386890b21465679f8558a3270e7c2a781a9041146462c085750d15463e1cf81970409081e2a78199040d46362a781990411462e1cf81a704094626313846ca30f3c542ad47198e3215728c2c5b51dba3fa407381fc8a27145c28984dea3071b8c10151819d923b341ca9153040618b407a8482a03b153480e8482a2ff0e6c36540978cc6025a8bec243058145ee1c386b4a27314dc89c51658a6e45928bcc5b7046945de29b8ee4a2eb19fc25942c58a9a0fdc24142c1858a0dac160514d870645323fdc543072a129429386850ff545ce1218326a2e3090c8b7d027057d45b60ce81d4a1ff1afc87f91178666445a8b5c6931dd545a62988ee4a2cf03947835165870e07e28b1c3871e0e11a41dd51619d821afa8a4c52f2291457e254814a9dff0e6477f515d808202da8adc3810d8e43928acc3810d6d455e1be83510769455631b9153872a151436051518d0a17ac354514f872e0dd2065c443019545360b681f4a2970e6477e50cf8b5e433c31551498d8e1ada265c581099519ee33d84aaa28f0df41da51458d4a43fc35f4f2381ea3c8a8a1c5b3045d45061be90e4a27f090c15f513d8b6e16cc35c513b81ca3c4289cc3870d6d0d6e1ad82f6a26f05fc775513584963e42899c38f223b150488e51318d2644be1c786bea0b70e5c82d47e3821e0af222acf050cb2140c22a87e2a25b0d241d8512b894a1fee34984b30ff61afa894c5d70bf5449e31b86c0a24b0b8c18351238b623fa2890c68d02fe0c9a88fc52f0d69396632382be8f2b095c72c47178e2e1e523f9c7630fe5447634986bea23717ac16b865ca2331b8432d51178d0a1a9288ac54709d215aa889c073004d444631b8f04a21f15242b550f7851643da782cf050d8111563c08454a21b152c76f510b870243f2884c3950d7e441e7658202a20b3d34345510382ae07aa880cb7f079e2dc287fc6df100143f61cc83b6a1f714c481950f988a21e1438a50f7808602e23cfc79f100943d62db822e9d8b0e5c1a18ec4a1e7013411650f182fe43be3468324a1db090c15e50eb8b5a08ba874c5311e1d439e29881faa1cb0e5c1a583b48e3f1bfc38f50e38b4a0892870c055024e))) (q (q (ReplayFast.packedGroup 6 0x145428d85191d7a2324009801506e208a43ef83cd0f2609a41328be117b222e62eb85ab062e164433e84231f5d1f7e1148bcb0562319c329860705562f6c3da87cb0faa3f5c45c422986e60db415882c3021e2324022874b18ce08a43c9826904ca32cc652830d196108a61b9836d05622324021850f0a36011423680410ca6181c3a582bf055600a428a851904522fcc3da87cb0faa18f42e38723200d08a6329825106ce0dc413482650452112c6008bed0862175c7d787d3980e0c2c25682f5163d08a62ce860703ba290430f87cb0fa21f4c3ea876d0dba18f41ec82290b8a0584619831718811d2e15888c900521d2c3ef87930b3e3d5439287d519b62f940228cb699b70aac1b9836d0c0e194c31e85c7117201143918cae91730dcc1b6872317b91f7e1b982ab06da0b0c28d850f079a11b43ef88b90c0e194c66c8bcb0f6a1f2c39187d51fae2f7266cc043189d22e65f2804318fd1f7e2ce802903ba3d5439287290e5a1f543e7876d117230145f2844b0082290457187df07b122e630386530c7a1ed42e391a28e8f3c943a347938f2601440228bd28f272f6c0218c748e970dcc1b682b1057e0b0c15588c900521d2c45c859f1eaa1c9439487d50e92336416e864f0cae194c6688c050bae11e4662805b21b60ffc6668793196d33661b9836d055604a460287230c0e194c31e85c717f91d2e1b9836d05620afc16182ab1192146c0f0850f03c63cbc236874b0252301479b87230c0e194c5fe85c700b618f41f48ccf8eee1f723a5c04d03c6078479782ab0052333c66c865319b63cdc16e87470e961f3437587b5011e30d40d881b71fbf311c18a8ca49e6f2fec1ff91a299b7194c04986e90e920b7266ccc05196e112c1218ae2999f078c0f08f2f00b6468c66784791989333e32982dd0e8e1f343da8c2d88f232ba45cc0290a361454287851917e631fc094865305ba1d1c3a587cd0dd61ed463a804f185a1cc445c808e8e6306dc0d88c73062a310a158c7310562313a63ec1290052146c28a850f0a3231f4049805b00ae401c6218fa918f131f609480290a36145428785190f7e43840478c131173016c23c90068f7f06dc0da8c2d18f2310c0278fa918ea0ffc63b444da012024a158c7bf0e620ac41288cc304ce09a412785d717c10ac63df8bd11172319c30386530b3e40a439487cf0c3e11343a48c3d02520b74158812903c6077c6678c7d1821333e4bd81df153212545a68c918a7e460a45cc7bf11921cc463386530a1e145428d85191d7a00a45f98bcb0b3e099c7aa87251db2324445c8bf500b21e9245cc6070ca62fcc2cf802904ce3d5479287c50e4a1c0c1078013002a0d9c1b88ccf1802175c1438bf911722fec1de8cd90e8619cc2c885a90bea301c18282f1164933662e285c718122ff479b8bfe91732fe45f9820f002600541b38371009e16ac5f683030b220bbc33988b9161218ec3a14ccf8b7a17c41fd840308022fec5fe8bff009e42bc3fb8bed17de12e402b8c9f83623f7a648c1e303be2b6c57482b317d631f624b811e8f7f1efc5f84be383c6077c66d47bf8a1e146c464804508da1cc4633865303c6077c3df8be320521ca43e787490f6a30f466d8c1a987b0acc09282dc97c701140f181df18ea112c5878ae30566029408f8c128f7f011432987bf18ea112c5f147bf84a201141348253187a112c65987bf191130f63298be3961e2f8c5a04c0388962b8a3efc0a7187e05644ed47318e62319a3dfc5d7049d1cc6287851b03c60784797846d1192010c30386530e621efc5fd8bcb0b3a1f7c5fa824f0b76175c6008275234d1f7e12e87de8f7f194c3df844b161e2d045718be38596125c4b947bf8ca62f6c09487bf1912093c2f085d7195e32cc200827515c22ba424f89628f7f0abc12e8ada8e63194c026804303c60784797802904a208ac5f18c0317b630d409487bf19120abc2e4805905ba1cc411e47bf84a2078c0f08f2f04fe0a0c6528cb3036e16f461187bf2012435a611c36d06e20fec2008caf19621fdc2f0872f099a0c92601c1dd089616743da8b0f14822c743e882af0eda0f541ec8161185e2f3c141840318752f8e12886530c0e010c0f181e11e5e2fec5e5859d0fbe2fd41418c010b7a469a3efc2af0b9201643ef823c919331941b9850f0a36078c0f088c91e5e11b410b8027235a087c61e836d23560afc8e191c0919330f41b981e106da078c64f91bf1192308c16182bf0432009c5f18c03180a194c47291a1180219c46054c03878a112c62c4be383ba21746018c7d01ae036440d91b1199e04d48d7826717c5308e0f081e303be46a48e091c319b231f415782b3006a32446118219023e009c09085832362093c6678251235d470e8d488c90896470c28d81e10a2a078c8dd8219004e47161e38482a38707840f181df023e125c24891c5004e15f447083df238547161e288e52387194c65b51c1a35207840f181df1806301432982af05662fd45f58219023e009c24b88e4a37f327c61e83730a3607841b6850f03c611b41e2802704320afc84991bda35246ee8dd82b3055a324a8ddc51b0a2a143c28c8c15055e3caa849c1e303be424a64fcc3d06e6146c0f0836d0a1e078c0ef8c9f17ee32848dd846d078a009c10c82bf190a46a415a8c172127122c08f4c3d8a36078428781e3187a) (ReplayFast.packedGroup 6 0x1f1c37590d7012606bc02c80571832322c6248c37036e1d1218ecbd118a6328c158802b03c6078479780050b66113413a860d063a30cc2cc847d08ee307480986e71e2e0f54223862a863b2f446298ca3056204a466d42b183c607847978c5317fe2fec18e82b118090c760f181e11e5e2fec018859918a609d432a85bd201e32043e18bfd1eae0c72158c0310561328e6298bd11946195475e8bf3180a00bc158c47717fa3e141584c2f8b6230ba7c2c47d18f93af66298ca30caa2f4413a802b02523f5c23b8c66994711346298bd104ea0014651802b02523fac7c28fed1d7a31e27f6c41516713fae2e0805b1956024c63c86eb0f8e17c47d6859318ea3eee2108be09947314c13a8bff17e6166c0178c8117fa170402d8fba9903314c13a8477180a32042de81210be240246514fdd835a311a7ebd1b71f0b09d42f1851b0a2a143c28c900721b242cc02c805500ae33146458c1d18920aec18a829c9e6f32bc6558c749d7b09d486c90b300aa33342408c1e9947469404981af00ae06b45f7444d97a2314c651844d197704a45f8444d800a198c3278c5304ea146c28a850f0a32113465d8cdb200e42cc6624cdb80560ac265dcbf317fa32ae02d90bc889b00143318c5304ea07840f18f2f19562fec6028bfd0062403c02d844c9957078c0f08f2f0c9e09d465d8cb7198a17046554cbb8056078c0f08f2f0c9e09d42de8cab1ece32ba655c02b1f5a1f1c375809300b63172651cbd118c2125c640c479082a314c4b88c7d824e04a45f54c4380ce1f023bac0c1024a1dd2620c269218130ce23b8cae985f118c04b4c2d80b60faa60cc1e103ba01340ba4c0383c207740ba4be188c60f6a0d6c1e103be133c0d64b3380b2015c642831518892326128827704de325484e8c70917316c421087df88c60f7a3e9c3fb1fd11f460f081e31fb91e4e3c985fc8f9719b484547c98cda180a3dfc5a70cda10b42fd47938cd6328a3b5c5ab084e42223a5c727011d00160028c528ce725c451f80d716650ac613a91b6800b0014632422980ae06c40474005800a31820a7c0c1024a0372002c8c9045200145e8814f008a3164287851b008a11b4020844b0562112c287851b08da10bc23b8b33186e0ff461d85d10cce426433942b1885e11dc59982b10e8731741fe8c628563010c02087430ba20ac47d7474383ba29041b3837106161d2c58e42b183ba2904020804306ce0dc4053829113b60c0c0ab8b1c829f00a45e58045008601045fd8bf3029e300415885d10862199c84c42b197da2fcc5fd836706e21f4a0a7c59d0cae09a43d18f250f8a11dc5fe83fd0b8217c2002cbf1045223240148129000a0ac40a782db08fa308216dc05b0cae165413a84010b8242b20a7c05b077e04a401480c105b61d0c6598051009e31ec61d820f04ce40a439287290e5a1b3437986eb01b6053c047474382520ffc3a142db8cae165413a84010b821f2480942b1805211dc0948cc10cae09d415886e70e660b6c0278c3708fa30747db90e1191606c40db8c490e8b0c5465342db8a36143c2368caf0896100c4b98b41093e2cca158c5950a36078428a850f0a32078c78b8f252052401c7978caf0896100c1ea4005856208a4464867304ce167c11287290de6174409480290b520b6c06e800521b60fec33385fa85b700a416d8423214517362e890c885b7112c2d4859f0ba2199c2fd826707f6105c86d805b195d0ac61148129119200a428d81e10a1e078c15882db04a21d14797804d0b5a08ac146846d0ce61dac2258ca5191230d40db8059011e1b9476c85cd1f0a32ea3b5c2510ba20d9c2878b1d0d6e199484c83fb0ed630bc61a8c3300b2167419c904f011d1dae0ee8a410e97058459d474580520d9c2878c6f00b21ae412881290b521d142e886671f4617ec63a83fb0b3a0f547b580928e8b174422590c918e90b6e158822905b619cc2d48feb190519ce1b3850f0d710b6e11483670a36078428781e31e5e16b423682db0ce608bc35c4673990e329412e8c0285b709c43a242b18452232428d81e10a1e078c15882710ce60b6c79785ad08da1d165718feb089632f216dc5d1049e0aac138832d02520d9c1b88c7d19061ba47f68749060a0b6c1998adc8ce70ac411485d102522324014828308fa304c06086670ce61b9c37880dd08963e8c63a467380aa09c401480930f7e4382158c2b105060a1c63942b18452174409488c9002600541b682bb049e19cc2d682b10b0e1d123a1c44b0ed519ce333908b18f10ac615d85d1002a07840f18f2f0b5a3ddc1588c19194a112c842876a85630dc428c8317117108a64648013002a0dcc28d851506da143c1b885191d7a0ac415f874b04a208a4133827504e21e4c3398c7f19a21d0c655479386e214645f98c0117f21d0e2d685d7062e2f82339c50f0a36232428a85191d7a0dcc1b682b1057e1d2c128822904ce09d4138879308da0b0c0148013002a04a43398743089630b23a1c10f12e519ce3398cb30b3a1ed422583ff0fa21db41ea46738b8e0efc30385d70fbe31cc65285ad0b3a1ed422585910f96231c33987428fbf175c1b88519062a0c5c3ef85ad17c3164445cc22f0cf91f7e28a83e50a32139463a8c431902112c25d8b3c8f27004c00a83710a32014463d88b918e508a63a5825106e60db415882bf0a1e)) (q (ReplayFast.packedGroup 6 0x1bc05d81cb193d25962018965192e22e464d496584ea25941598cde99030dcc1b682c318a630445f88c6718c641bc3ba8c5118463172619c4031961308e03d908697c7314c631825f18a12b865708c8504ea323a570c25d04c63272330c66118d922a662087478e8e0b72138c271190d1d0e1578ffd0f4908be33685fc814b00146298bf1024a04a4608806917a100161178ca5000a08bc3ef88a903c2078c052821700860a3c01383c719522312052c005045e1f7c62c8c53045e00143ef88a904a202945f88ae1088e0dcc1b68037189e438c39486f3029e1d0a570c447189e316401e85a51902438a3a1cc1117c611f423c82bf05121d0a052c00506e608bc5708043014a025c3ef88a904a2314c1b68bf118ce308c16182bf08f20a246548ca298472f8c60881250566308a052c005045e1f7c4548ae10086094462985a7014a198c6198ca398c62fc462790b318cd30ce00280a50cc608bc2d383730fbe22a41288c5306da32a423c872317e2319c6088125056630ca052c0050b5e0d9c1178ae10fbe22a4052850f09421ad42b48c60993f32c466583fd197d2b860f081e315c215ec2be802695c3078c0f08ae1004e1624002862b0cde31b2570c005045e314c1b9836d0432025c15f8be323791f7e2d88045084a1f7a454cc9f18a622a410b8219196a2282454ccbb045e22a46518c9f18a633645f88c5918821ca43a48c61085e2b843a1847708f2319c6088655187932ee11788a90086328c6298269189d22a66518c5303c6078401388a90af608bc652826904e602e46278c55068e08ca454c3c7193e08bc65288a919531d0c62c4ca5885e3182651cc63193f08bc002851b06e614541b685a70cda10c42ff85d10bae175415f8be30905320678683d498fb010c8dc4c798cd617f2639cc4f04ca3152619cc23235130be6298c51055e319a613cc21055a323a611c96b014a2b6a605c37306da078c0ef811f09020afa5fdc74b21952fce2d3865f1ea12f9e2a2910897cb024c7b987a497bf01647ec87a497bb04e44b24bdb83c2077402682fb039205ca13fc271195108be13f822f18c52f6621083da97972fd46498c8b0eea30523e8c7d10bf523e6015803117f508be47c8005045e121433685a706e60db45e59129057d2f5662c83ff18b92f2e47c8005045e121433685a721262bb42ea85fa95db146c28a8482885b25ac4b782b1859e25ea117c0050cda169c47c851b06e614541b6862b0afe08bc2fe85fb050e105c15f8bdb090508be5768005179608bc62982b104a22f745f242b1800a19b457681e303c2169c31585890b16009c014857f179608bc47c8c5306e60db45ea82b1009a0afc2fd83fb085a105c5ed8c7d18161b9c3728f171eae2f7c5ec8cb097bf331c66e8fd5184d2f663fc8c3897ab00143368aed03c607842d3862b0b12162c0138029179608bc6298bd507f610b463c8cbb085a105c5f38c0b0dce3c9484b8cb921c6301a576c1e303c2001433685a70c5616242c58027005215fc5e5822f11f2314c1b9836d0d562f541fd842d082e2f645ed82bf05622f7c5f28bf319762bb46054bf397e631fc63b81290b8e3d9a605c09300b632fa576cc0b0dce3c945768cbc97cf2f945fc8ca7194a31cc02d85a521b52f96133827118e52f7e14385fc97b7078c0ef8491023d2f665ea84170a2a23e428d848297ab00145e7c66d0b4e18ac2bf85fa979719b42d384630c5615fc7d1422f91f22f2c002822f18a516ee7a780dc85e73b6c3d2422f97b62f9433685a706e60db42dd82b117aa0afc15782f3051a08bc84f8be7179e12b458842f38b4e19b41588bd5055e2fa43558bd917b62f9c5ee91a9009a08ac5e784ad05e62d525eec36706e243ac8dc804d060d0ac62eb82b08b772f942dd87bf17bd2f4e76c823a8b772f4c2dd85d70baa2f546618bdd055e019c8718bcd9db608f247cc0050cc62f3447c4c19997e0ffc6584be1805e00ac5f94bcd8b4e025c2e884850bf52bb613390e291f309fc6314301809a0c02368c37306da11f415e864c85630a0c2fe427f800a0ac413f8c2f089b11dc2268403080230ca226cbdd07fa2f6a13fc2b107f6314c002827f089a100c20086d1063a2fea368c6d111f20c7465b48f988f209d418e865518ea306c8608747187923de4a7849714b11b4618e8cae889b09fc15883fb18a600145e58be517a6195413490c10e521d2461e8bcd08f22f741fe8bdb063b16c45f0427f8562314c1b981e106da078c797827f17962f945ed865507fa2f7423c8bcd058604941598b17092e25aa13fc1e303c23cbc10b8c5306e60db413a840308022fec65b8caf025219542de83c7004e11e41618c1b063a030402a82b3092e3cec4b28c8904fe308a18ec04d186a04a40158cb706e607741b682c31836030402a82b311f22bb452c88f704562d6c0a981570da21b9c04742b198a62f4413a8ca3056200ac094831d089a46dc60c444d863a2f446298ca30562078c0f08f2f042e11341e38027009a04a413a837306da11e43918c810dca1bac76c87030f8e333420a8c9f184a01543db8c930bc21fdc39784b91899327e32a900f16e20acc60d4c4d987e327c6264ccd999a403c6584c0f80aa015c60f872f181d320601590d72026024c0d78c1f00ae06b46074c19825200ac0f181e11e5e09d46628caf201e) (ReplayFast.packedGroup 6 0x16402b8caf186e31dc6458c490b32437c3a24249812231947928249186a3cdc63a864f0b36089c31582f50b5e32e2124cf251e2e0244632859907ae15bc61b8c770ff2089c66382ed02b616bc000868b0c561bac33b864f0f8e33242df8fac81e7027c63280f30242092464c805b17c600a42e0809100920c5c638424982420244632824900b6170413f8be30052012463f83178f463d641f4427f8b820244632865504fe11a47c180290096012463a859b20d909fe2e0805b01221b3c8074249812231946628be3197a00a40248caf18ee403c79487a281e7027c04881dd049209fc265856f198a0c5c80787c70dd6024c0008057035e312418a8ca7036e03cc61b431798ca32bc02583168adf02448db44cb98ca07740f1802904650c5e0ee81e30ade32ba13fc09f012231940ee81e3062e00a437b4249813e024463281dd03c609242e1827f1932132c7b386f78062325c2b7c46b01e109fe13f8248899700a47b3427f98ce170c02c8091055e19542b787a48493027c0488c6503ba078c6428c8b192619546558c6f009208ce23480f0813f02446328005014a0034029809f046601cc13f8c81049232145fa802b01261bac3e3866111723232124c091000a08cc039827f18ca027c64084cb00e2014c05285c30dee23e4015802d17ee2ff45f78249180a2fb462187e90b2e2fe48058c068def170c0028053014a024404986e51db23be437b82af1ece326237bc0910b8602947b38cc48997001402980a5193a30046478cd100562f9213fc47d046509266008bef17ea302420087a68467027c0028053014a024463282490466330464c8c1d17fa030413f90130dca3b6437b8fb71916040c15582b3198a31942d98005003a18347bb8663099509fe1fd8403045e32ba119c00500a60294048827f0802170485d85c1080202445f5877104651dd62cc83d484ff0014029800d014a02446328c9d18023084015879301261b9476c827f189601dc64785cb8b9e1eaa13fcc65193a30846008005001a1e4c3ba8cd1014a027c03f817f00fa176c13f82ab0cc63e5a13fcc65001a1e4c02980910056024c37286f72045092604f800500a602940488c6517c2320404986e71e4a092466087a318ed092613f80a501222f84632809f190246dc002807f052e092403b80a500a602445f08c65013e320404986e51eae1b9c792801b193a31ec6008c211896438c86d87750b9632cc2d18cd119aa1ea4669479388020ffc66588b919651da66098fd518fd0c5e6148c99193a32842de8f6684ff0244052807f0272258a04fc07f000a01ec04f829706da01d41b982bd00a600340488c6508ee103413f8c8f18de32145fa831719111036206912284ff0014029827f1942334463f8c05196e0c5e20190d884ff2f840028053014a0c5c39b86eb012609fc15a8ada8ddb32742018c96862f17243d2823d04e30ad460b409f800a01d403d807900a6029403f809118ca027c14d8477062e09c46508c97190a305c64e8bf708064232138c09104e21bb46128c21182a40ec60d46ed84661b943758ed90f8e19843db909b19a119866478c93201e322218bc40d045d09c60488c6507f608bc47c827f04e2100c6198c89188e2f6c3db8c350e6e1bac114427191f2312c6478c2704e109fe6108403183509c66178ccb0dca2f6c1148c3a8467404c5f8409f813e32745fb800500ea305c03d8c8500a602446328233211a11dc650423387f6100c64b822f88c63c9a04fc00500ea01ec048809f08ee46ea04fc36d000a01d41b9807b057a029403f8bdc81233194128809f19b62b846278c73000a01ec128809f19b6313c639800515c201cc66d851b0a2a120c306809f04a20dc428c8ae1045e0c54048827504ce31ec2d98c73000a00740068f7704660bf418b867c8123027c11782511852311464c8c9d166609bc2e08c7107d216cc6398779000a02945fb86ed001a00ac04888c9036230c2117c22f04ee09d464a422f84fe327204fc251208a09443c98c73000a027c5e8822f04e201cc03d8aec845f08bc12885a70f2631cc3308768845f08bc128879318e6411400280790a361454038848297972f2c642422f845e0dc41b685d7065509c664182711909320e12e8261192908be12885a7045d31ce0248c728f27027c1288cc30bae1e4c63c8be88f27027c66182510f26175c6418c798b4e31e23c9c5d70b4e094413387929987330c6428c7104ae2f5a601c04f1805336e04f8bd0989f313c1378c6299b316c41ed4c7d833e0742639c5b30461027e66c8c5100da027c1288c5318fa31ca66cc09f18aa096c629409f813e072c6304be388d23e0a04fc09f0f93003401f8004813f336409b8005013e01b412887c917c5336612880bb016610bc218806d191a332c12f8c9a99af0a3420d4cbf84ba0ab40da90e11ee608e25ecc5b517b132f602584651f0532ee0ee80ee996b0ffc1f44cb183ba078c074848b01e1329609b803f016d328e0f081e3043201ec0134c9f8b4a00f47b68f54985f3b6411c49658a8a080a330c9650cc230ba643cecf074d30be1b9836d000a01cc15f806917a201d43368ae11902123c6178aea990300140068c630806100465788b9197d30a664e840119312596330837306da19b433782c3091e32046148497000a00340528c8717a2259466b4c878fbe)))) (q (q (q (ReplayFast.packedGroup 6 0x1904322859097bb099c86d4bdb84ba2f7a5ebc059197d2f5613490d89797003c7cc45dd8b6a1772599c393224d02762d1809c85630b341584aed80b632d2114c02d04512bae299918895c30dec88148f98072432a47bc269216523261378caa8ff3017c81c42e1842a0b8239fc2150e7d0a8610982a08daf084c36b4439878210e2397c5450e5d1fde03390dc8fd300ec3fc407980f242ba3e8c25f1f6d1f261cd8f5e8b8f194c2e382b30c0e18f23b2c1dd0ec908362a8820c84ff16d413f47b7878e328a3d5c38122911ea629b917a885710ac81a47a780f61fda3c9c1dd070e1ae431486230a3a129c2c844df872a3b3476484de8ee30e6c8c644df8a8a1cbc100868d02fe137a3b4c5250e8b0dec2ac8f1523391cc60fd919b01d91cbe1ca86be8e3f090c7c847038a820e3c34991610da117761ed853523090fa629583e8841b0e8408e820c89a3177426883f88def14f42ac46ed8a7614942ac46d1867e0eaa367c1a91ffd19867a282008b7f080c38f812c8adb150c0c282008a3703d410145198d8a3c6a265c55108d7043476944618ab23cfc35f444d873a43b2219c38f0c6e0b3c7824417832e0e7c19042c3857e0b0c0619112881b14d40fd43e981ae07b21b9c5230ab50c5e21d84610a390bd602c8ef884ff013c1f141ad807a16941eb409f8b56428203ac1e103c601d204ec2f5044d02462d88fba8003318413f800100de1f24002831718c900a605a80b703960a52000c00117a21f240d68091005231941b9836d0fbe0c5c04f800500da01a415e83e9013a314a1f4c069182102760368ca918a241bc156809d12fd06b60148c62812310bc13f4029800200a42198bd0805331942d38029225231945f9802900020dcc1b682bf012206b413f806923760fa4206809d0c051036052896a87d331940d6800d04fe0c5e09b8be284ff00045e8423d807a16947aa41ad98ca0c5c63280290b4e1f42048c51b0a2a2f5c13f851b0a2a01a424140298cda3192000cc65005202440d68001047a2f5204fc12117c60292048cc650002169c33680910baa027a048cc5d00020244015802d07d223e45f68fc317fd0fa6632802907d202460148cb1012109c600e8f7e812331940008417012212147f9409180b6024405280930dca3d5c76c8c5318ca00042d38271081a175c7b3856d0b8e301486d8769050617f43358cde882f31940008bf300b6024405280930dca3b6462985a70cda09c4894840d87ca2f2c8dd90dc84e3016c05280930dca3b64002807318ce1e94628423d8846448a014cc5318c2319400080290bae1efa014c23d035a31940008091082e0034002804b1912322c1ff8029192609c42e390c3182908f60d6800d000a012c000809118ca08dc02c840d1832105c13891bb089a1b9476c87a5047a173c662444d8052024c0938c1e882f19b430685d10da1103611b81ad18ca000418bc00d0a3614543df85d104ff120c138c37306da0afc00281e303be04cc08f41ad800217540d68c648493169483e423f847e25140ac8950847f05840ad893c846717540d6c5a70cda027e20b85fa800301fc0488c6506e607741b6809f00020fec7ed86ed18c610042018c3308d232bc18b800d0052011c024844d186a31d465b84790586166c32a8c1b00aa049c15988f7035a023c5ef86e70dca322479287030bc21fdc113872f0972054c0c58c46835b06bc0d88fdc81e700bc76d87a280eb085c02480268003000463140538b62012c13f4001813e01fc63280f3078e00040148031005e00b465181ad049100060798477013e03cc00083c70122014c651804b008e012464b8cb70caa11ac09384791835014e04f80f30002014c0488c65035a32242658059192e306c0938075012506b62d890a680eb325c8dd851880a731942348091001a014c03d80751f0604842068093191208fc60d4001813e31940ee81e300020034119400181e611dc0008599079a03cc1e3809f00fe02441b9836d057e06b46428ca100b216fc02482971936105423c827115d516fe632809103c2078c5f180270242085c64f8c70835b132c8dd81ad00aa14642b7c1270125146637286eb1db21f1c77c8660835b30540d680590f81132e0998c0a800303cc1e3809f1946011c0008c53024e132c23c8c0c899711dc1e38ca3009217842cc8091024e06b428c85bd0caa1f143e38fc11e4a1bac265809508f2303a000c09f01e60f1c6518049008e166404880010ade30c48078477187d15be04880f3078e328c04f804700921664000856f0dce1b9478b8f250e060f5c23b83c7194601242cc84cb008e01fc1b981dd06da16fc1618c23053a0d3418a86cf18e2326c113841502c226b2367c5e1181e01ec1e6900f199a313420a84b90fed16fe1f280f5035a403c78f456f878e328c02380490b3200042f0809300aa303c2408519835a403c62941ad8a361454287851908f23caa000c00d0f8a1f1c78b8f250dd60f5c049800100ae06bc2658c2b035a30e2265c2fb0e6111ae63a8c350b3632dc2de85f10f8a1f1c79286eb1e9608a47ef42fb82b6089a124cc75186a16cc639823505f60a6a079c09f18ca03cc124802907d300c418b846b18b10c5e0ee81e301e109261248c6503ba078c119427f88d60f8a124cc650c1a11a40248047009602440ee80ef02420924373809300b6) (ReplayFast.packedGroup 6 0xb8c0ee837505461cc48b28fc71dee0eec38f82431d8a0c8c344830119561b2a180c39d05c6090c191871f06021b2c33883188d1345940b4919b22ee14dc1c287a906021a2448e88531c091a260be80270ba601ac14c43bb804645dc7628ccb0d11008e01183bb068627465fa8c4887770c4c1dd8243073a32043cac20b152d0eee1dd8023145a3b14344c9d11bc90eee76283ba80470c4c6938cbf068a332c66083131a4e32fc1a28ccb1b86008c8c9851b89e637aa011ccbf070a04840778cab0d121a1c1a28dc3193e008c1898d2719960cb41ce82e30f2a314c68283ab1dee300454387590c8209341c685451d9a146c1604cbf89120c4c6e18d27073a32fc4e8824313c2082c19f8cd29b870c4c69383bb87762cba263c4c71bd535e63658d33992a3812653cca70eb1349e1cc85189a37120c1f784a0950f27140438a8699bf0d6435f45b3870a16cc35c4cdd860e01341824c35802e0034076402380460054074422b845630d266dc545072a08024b2c39512c932e61c18cb899ab0fbc80e4cd399022af265cc16d1972453265fc12101de32fc6b14cd186fa3e02666c2a301c240425facbf5165d332e21f8b2e999318b407a82c0998f2fb43604cc58436086415f4c7f823631fa64bd153072a151488341a7834e068401340cb81de032a63fc2c12332092c0134a2d95ce0b5c5a64313945a325c171834318a60e1463f853722ca3c1c64a82ff0d7237c482c837506261b2c6f9866b0d3637b263fca2d068631fa221c4430e6131fe63f8a46998335842448cbf948e035c59f4c95992a1ea264fc0b3007e005c0744c97992e0d3c5ff4a2d945a327c29b838303ba4594783919b02d20b8c1cf91931dee0dd482c80c50d720aa434385890afe009c34c81a7064931363cf84bc987712a428e4171870605c461d4c4b8aa23bbc6254a2d962a0e4c6268bff165e28b41dd8ecd13c232f63ac86d098e315346384c058e3a1c340dc4bcb8706077429a90610eca2f2c60246a38d1a1a8a602cc0517c132e665b90cd0605307e2a283951d9a3b2460f4cb7860616dc1834cb58d1a1392657c48f09f12f8e1718be297ff2ffc6578b6491bb05348b246618a8619822d9c3050b662372659c3cf095e1414227443d887a0dd2658c0ff17cd327e64f8a46995714cc6554caf859a2cba655c6270d7132a640287210ad9329e764872e99470e3c1d44ca18682021c0de4c9f989a31fe58a8b2f168a0eec1bc8bff071627841d48ef319110ade31b8393056e2cca626c37d189a31fa64ec5511dbd31fe54b8b15193a0df463f4c9d98722d3264dc39b1df932661c98ecd17f1325e58a82cb15cd214e19f8852992b0bfc8b24c9385b237d2647cef3074d115616883930c6e1152646c6cb0d6d32262948c888f2b28143ca8a66990714dc8b282ff0d711e5617f8d9f02b22eb20cac1951ffd098e1318e410f2a34ca131cc8304c609bc71d4c8b8a520de4644c15903d532160cd913493a3274457b83411409320e68d82591a4d32062a2839505c60c8c63a8c258d1a05fc6124c7f8d8a415a63dc1191ffd1b5e3498be68dab1b5c36a4661894a198263bcd5304d2349263ac2e3064131ce6e98d79056a37ba059c03f01651436284850d090531c621d848298df00fc05a4c5d80d202dc007811e98a3314413582611b85314668182551a01313e1c9911c8bbf065c20b83250bbe093c039820498730e4461c4c4d87360ec261cc63717f23b2c8a94c2f8a822cca610c17f04113056346817f06550eee8bb83ba945b2a5c5fc8b1487770eec5fa8bff087e0d4c5238c3109122cfc1f487110f2e0b8c1ce871f048605fc0cf8323168a2d2434685411dd50eee1a3838f077630c461743bb989a313c618838f07521d647668ec907760b8c1ce8c15184228b21ddcc31071e31341d4875b0e261d647648c4f070a30e417183070d0e1a2436583bb0c46236488e824d1692067c7c84c4f98620e3c1d487591d9a3b245a682e3162a2fe431b8a970d7a065c1cf90ee989b1224618838f185f0ea43ad8c2f148d312e08c8ed298931b2c6fa4c4783320742622c54d0f4d30fe1a38c7c88830a9422047d78fae18763e6861c946b0cf451a4c17982e0fa261dc22b060530be3898c2e987305340f58529168930de2f58dec986b05bc1814c33874a30c61bc8a46985f0de41f48b3e9857189c1dd4c2986f20fa25e6c06317992fb65f68806984f06741f984e0984b1cbc76582009843151460fc72f21e20802236c50b0a2e11b2604c21d181130768a98f2312c92fe62a28bf8983706548124c0b80d202da08cc1191f251fc61c882028237046c3f84117822e302a60cc16902e2009a60bcef3075130560cb820c98273b3c1d44c11871a0cfc643856c97df17e45f74c0f9d9e080a4e8c33d067e2742606c51f1ddd302e08880268cfb0f248e242e785ce19f246ec305060e013411848d991b223742c8470f8e1e1d82220c4410c2930261728026980f44643af4c0582d2009a21fc2d315cd10f621e843f0551300677b904d06e92ffe1668b1497fb07ec0fc80471f0d2fe607f820297ef033409740c981920aa25fac2d916992fce19f8e0497df090c058829a97db1d8c1d34beb871a080a5f2c71307d12f8e1cf83748c871d8c368433b86760eaa31fc63f0c8616425f0c38303f12f7e1f784e08c83)) (q (ReplayFast.packedGroup 6 0xda884c59f04c90f5e01e83d6a1b314bc86c426584ca3d52213c4272155441e02c825d08950f560e580b8806f00dc1ea510380b600b40db8094813302643f4509d809a427286ac5d121a9084610886750ae6090639c82408e8716642018fc88897194c3a143d588960f5285cc403217143fe2e782530ff243d676d823ca1b30e0486c50f380da0a1405b50f180da010c14080b6a1df159426450ed8a421bda875c6371e810bfe2a5839b0411058e0d9813d0076058a17ec2fd05fd0dc68758eae86db0dc41b683209d6f11f475b46f38ff2053c3798734a1d735441ff8ea2a1c701a405a500d80560974806409380b209740494ccf999e171a86fc53f0ab63cfc3974fb79f6e457286ec06d049d436e8c381e8a1b31b1c35a50d787020ede36383b68d131a241d550cb87021b1461550c99e7e1572860c395223924761bb891ca17b14ec2ac50bb86f607aa859c39308c142be3b183aa97df0d345f74191869a064204ec039013919261bd919c8883192422047938a6e1e4a161ccc50585429e2a29180a147150489550a1871e43fa849c3792125426e1b08324a127323c0f6411f82ce047a846c53f0ab21eb47649152a11303fc7ee4f8f871a15b203bc0771f1d1fbe1c687ee8fe303fc3f84fd7881e13da26ec54d09b93a4e2888fd69a7714fc8c34615986a07ea153c2a70c2934e669c83fd1a753a3e74783ff1d25421e74e8d40a10b14f41c7903986f213fa6a0cd412072353283ec57507f141e61c286b8a0e314f48974fe39fc6120a837c53d071e13fa836c55d08ae0eaa00fc01f002203b2828c14702e9413e29b86b8a0270e3c7a0407380e6404a5f1c1df17c53aae60c81f89d430de40f64e9d9d3a3a841ff8eaaa09b1c4c3ad9047871e0e9a81dce9d1a8240e61fe8d449d3b10042018e9ca06b148c2908ba296e7148c2908b72a04b0e3c444411f8952047a811c2cd161d404e82890909337148c290899a98eb067c63a43099e4e0f6c36985b506112ff629b8bfc99070e1464147578eae1d82537c5250a46148453750118a461484496500b870a465c35c44618a7a1182804c5250a42254a604c38318120c1c18282171831401e1c886e29fe7085c7f94ffd81ae287a172c817059a22c208fc2e520e1003e007800d023d3fce10c829299c3049c0928ce08dc714fc3718200981f0e346074fed9fbe2a327e0c3f90b0212aa038c07100e631d27ddc0d714792b6e56d8fba9bbb0acc1568ddc9f772c2c7dd8ade95b72b6c7e04feb8bde1aa2206c0e508193f7e54482cd12a93f761c88c909fb314fc1c691829faf145c2414fc19f8225aa56dc2cd05a62b6a203c089080d3f0616489629f770b2c4b74fb7803200340bd4fa3821a463a7cfc58d0af61a2a265c39f09953e661bf8f97872e0eda235c551073611aa7c9c2430fc5066e0cd824b064d3e167cf90f303e90c3e1ba830f05793dfe00f8019023d36ae17882ef1b553db68b281651eda463a429c53502d63dfa0c8c19110a530862a88c209d7b0d3c8a34bf797ee3c1a5fcc39b20c516fe07f85be94ef0e4c5fc4a2d82ae29da341c683145a37d2359d0f522861aca341c2510d050bde1bb82f68d071a0c1d18ebc9eff039c0fb4f7386ee2c8a7b6d19b022d3d9e0d4820c832b3c1c8cd87311f0e466208cc119032a009a7a7c15b1dd91a0e5978f4f0d0532a61ca8ca92239346e2a68d1a9eb3003c00f81789ea345948cd81789c7703d471d4c25873a090c1ca85450e3e30941914f4f86fe0eca778c37f208d1d962a881dd1dee14d43b2843b1de2312a7a2c243069a105a31ac0210036047a2f2c6350bc93cee0238172998f0e3c6634419883202d279bc01f002203aa797c3cf08090c4e7668ec906253cae0bf820c9e4718b435d412b85a204aa78fc3771c812f1e61c8bc69e370e5c8964f19859a305e1bc8c1694ef056c53b4f0d82b636a2782c331191e2b82767c21704320a525fac03f01d51a0e5238ae70d063b3c1058a9700462c8c1bd8b2f00462c8c1218bf50c8e45f472080f50d131a243ac4e41871e24725facb2f169a2fd47204efd8eb23be6764911c9d9f2b9c54386829d971cbc4b2915304021a3407a862d02fe32fa6e1cecd1d9225948a980f51b853af65fa8df49c830e3c2a28ed1075203d43ac8ecd1d92080439791531c7705fc346862d1df5370e31682c699831ffc88e4c81809208d2619c38107612a1e1cc838122591a0e5438a47152e2c541c8802316460dec5fc871b1d9a1c4c3ac83e9167e14cc61c8b4d1e321a0c5ff86c522b11a0e61986c50d0530ce8ac868387522cba1d9c397076517962f2865a8d031a043418572950f33040118b23150e33045ff8b15165e0e2c0118b23148e30cc3ad8713190135e634284b29983330457343b386920eca669c39b0a31332e0bb8d9e99830e041cd912c997f090c77d4c9f873a090c1a48c9f0e42201439791530d1a18b48b74c9f86920e542a28965040203d40bf8c1d983a1132640c319168930761b7871e87770e741dd4a8786662cba48ec333074d214e174871e8db7054c0ae86da8d133b344b243bb9d9a3b2460f836f06250c661bd852902c207aa189c39518390c0638981ea85ff012483c402382420c4c1c282e3073a008c0ee853722ca0dd4151873106020cb41a182ff195635e2180c121070a008c29b8313073a) (ReplayFast.packedGroup 6 0xb648364241848215741c781dd0f5a3b2488e83871ca6202c2a6884e901714f43d68ec9225e1a341c7911d0f721d8c19f86d110160b34169884705c60e74451837504860d14813480b871e1ee43b183a706ee22ea120c3c510e6203c72982410a9a20c2120c38f0d260904230458d8f5a3b342a685511089115e19f83c98a4a1bdc22b886e878b1494439889506f214f41c786f709fe1ebc38983c50b1a202a1e2c37903da03340f583c9078a0b641f4884b15d6239244ac0151181223e82087ae91130ddc4474845802a2114444887b122d223e19883a691173f647ce888185663d02439c5ed0aa634f424888c490df0de482348578d96389a179c0f505e5211e2a688f490770e5438c856c905f1eb42ae482985a20e4c888481b8a4a16222bdc3970af51d161a18f308d9f14f45994589872643aa15acde11c660ad46c442f39bba31ca00ac2f310ba408446c82f30b12205400a90cb10de1d1441d86cf105223423a2c53d11b1005600a82f310b91636644882e802b408446c8815107614942c687ad1d9a00542a6855111aa21ec4404015a0422364292858d0f5a206c00a83c70792215c08e84828b1b408437b88d88b1311ac81088d905e621cc40a8d3d111e1eb47668ec90a7a0e5c44083950e5e0804346817f0af612443a2457b86864242278c54d09c90bce2c4857b06fe163429b82f30c561ae47628f9e85e7394c29c9021102a236424285510a9a13c4179855d108e222c49387ad072a06147de488f8ab643b429f889490f70e542b6481b8a7a156c3d68ec911ca2ccc459410f821e0b0240ac38120b51de61bf905a8d9f233440d4663873e082200ac0150bdb408446c451582161b3a1c4c37d1d19005631685150bda005433486630ef23d041c485188bdb145400a86690cc61de431685ed0a7a3d042ad83950f5a222476487a12326245a2f6c62d002a145433486630bd91de689c886e8bdb44e443790128b0738c432445158912005223dc0f5192d09961c583a884831484417401d84821de200ac51508f6223c00e8565090e0054777401d84ca160c2c4864d11b2223c23d862d003a394c40a401d890a082c46c855d0f5a1ecc76486ff0dc2007444d820b078e0f24853889f0bda2a1c43d489b878e0f24853888a84cb236423d862d11361214365826518da303244dc5830b121934105855d0f5a11ec31690db1211223e2c4858308f61934316849511b2122c105888f12590996132889a925b436c2ae87ad12130f1c1e48f41214e409244dd0131211223e28a8491092a0e0482d84f890af0f1c1e490a71101145631685890b06193442b820b0a2a2364242853d111e20143c483730a2a236429e8f471259223e28a88d9079614f435d91530d1a3e943d0889a90af0bcc46248158b12160c326820b0c5a21bc29e8f410ab60d641ca87af102a215c5f2888ea1cb0dfc1d84ee9871a0de477450db8a3e21bc0ee8eeea18f14941bc8f9c84cb0f141328e1290e714942908872a0af1e143d94d3d87f634f2826c457074d23fe27782f290d713cc7134745908e21ac3a288fea077189c89c486f8a4a148c43745bf872216fa2c6c6c50f5215ec2c691651f9e02f27c1c39f032e424275bc40d1d6d3bb63428eec9dfb14dc1c38c2b0e613a3e82681ea8e2f0c6438b84b29a7b13e41794d399a723a3c69e4def8c6e37ba46cc5890b0615ec2c688d88fe71fcc3544eb78c5644e2720c38f1c813a361a190569a7334e420084031d193a7670384bb1c2139061bb8efd1c8139a636290e49ca7077429b8eee9c7f0b8c1a18397064109961e38e1b04ca0ff47164e319e2a15726e4c5eb0d4d212e49681591095366e1c78460925337e41788dc89053056486d401da2a6205200ac01d002a3e0c002451585e635042468909071e124c494849510520b641e383c91c62077c28a81dd111621ac1bc83a9214e1d626a0c6c7228d167e1cd90c686e3167c7aa42f385e635041b8903b051e394c74e8e6900ce38fc1798d4104a20f14751823d21fe1c946cd8ed90f4a3ada734c2f306e2350481d82891cd138fe6a0837120760a2474e82511cae38fc392916f9db23f1271fc3c51a820dc481d8e71051e38fc8b0c25104790bce179903ba07638728a4c50903f140ee74e83fd078a382274ec3c71c2935061e38e1507f6160c2bd8601078a38741fe8e0886e30f141e38d411d3a0fec2c1857b0bf60f141e38d411d3a19c41b84d41a07645243388d40a2930f141e383709a830f1c1e28d40a07715ec2c183fb078a0f1c81d85fb1a99233642e80d71199451e297910e9a9f11f46a751438a921472810ce3120423182718ce3107920f2c2b1912d8ace1472718d0211c4d09961fd85830af60f1c132912d1c3509968a183fb07fe0bcc7138d170af6160c6fa86010bf61efc1288291051e0a243338e311c0a37446f18e350b3a0992179c3fb0b0615ec8964265807a019c1798264a2870fec2c1857b078a384c896c6710bf531d60ac8da28cfb0d1c63a45ed8bda0b5c045865b025a18b407a867c86bf084c10a835ea1f3035c87c50218ad231b42b085651ddd0c461889020a25715d42bf862a9ff301b47fc500d8246023a02bc057201944a62cd85f0a01b00bc0da826b01293dae02c900d1ed600da893cdc91bd6099c686511986fe43f2889cdeb1a1a049c6bf40378b3a))) (q (q (ReplayFast.packedGroup 6 0xe0420f83750a1e000400280e90c2e03c435c90cb0c6a1ab435783b109360d3c1a880b88d5f086410b8cc3052e2282356c5850afa17f484c834f015e3fca31ac21b043a0e041ba850f0002185c35c857d0b1e1a2a20bc5850afa17f21e2c10b057903a6009801b00420774074800486070e6c1c08ef685cb0b6447042579e5a3f8a11dc0ab1fe507c62a18185181503b61bd8f048167087410b825703e219fc0598385060902ce45b82e503e2095c059823b0242004c012821700420bb418180b1078a03a420f836102f203b21e2cd5d05e2358a181c12104ae0b9400981f10606420410b892886070b940908013003602d410b825703e2086410e841702423e4431a83030d0a23bc07f8890860735ec1788d7485cb02cc12b8ff283e3095c059823b03e21ab41cb839f073a0b92076c013004203a482f80ec85cb048431a8361060615f410c80130036163c010868b078a3fcc05a816d01d2357c6ac82e51ac10f1610c8217052610c47674303824218d4009821d042e0084181916501d235746b18d591ab60bbc1e246ad83e208ec090857d0026086c2c78021083e03a45f89014883f077410d821d070e0dd20f8c25704760484009821b0036087410b80211ad631a47008dcd01d20b2c4938df1083e0dd40f88da505de22da20fc2191bbe0e7c1ce863505ca361a1e2c88301fe239a172c2e5055a23aa12bc1210026008411d80b3068a0d3412b80e9004a3d4212bcf07002600940b98d5b04ab22dc41c815710b102ce11d8121114202cc19682568167228412a8fa70026008407480ed1142086400d821718a20f1405988bf20c20cbc45b43c5872e439212ac219042e35746af82551ac50b2e0ee82ca861b303c1d5423b8d5a0c34450823b068a0d2445b88bf06ee107c357820b10fa0f1410c821b1b851abe356830d114208ec1a488bf068a22dc1bb812111620b941c583a50eb23b3435791931c82234a357c8b114ee21f220fc121073e0e7443e88b105ca03fc344423b8d5a048411d88b1083e0e7c43e863501fe35ea20fc23b116208643568dd5042e371c62a830d1142087419183211dee107c3928f251db21f147e28df7200a1abc47082d11bc91abe1fd864f0bf223046fd441f806a107a11dc2170d5a371c01a82191baa315418688a10b0a15f42c7821d05560e7438f88d1064608ec3998f25083f40a47aa8dfd0b461abc700423b9f8a08ec11c8df70b8637a48028dfb083e341a356c32d0242086410e86ad082e21f472c8323072e0e7445f88b10c6a0b943dd4e59865a1ab42c2858f0d321a3410c821d082e21f40cf8f91196222c2356c30d114220e419680cd0026009410e82171cb20e5c19c88b706fa3af418183050d5a07ec0ba4e5990720cfc45f4dd386c20c82186cf9f04ad0b2e1cb837f1ded095e0908fa7059608646e982171b8a08646ed82571a0a0c346f542cb8432086c16982cb05ae22fc45888e1073239627d3c219042e371c6ea82531bc93e7e12881210432004c00d821718a202dc2188dda858f0e741634f3184863cc27bbc023132d005e00b800d01d53db61cd90d6990f321c1004f6985c644d2794c2e3068e0c1a777c52b01ae424a282c4510a0a12c2609c38d059a304c3f84ed58566454a760c1850dc53aae0868ffe9d1f148c7ce4cb38a4e32ca746c6852145394e1c78ef89bbb13e471347c986fe14c487387c903f134f629d8f469a770e3c19f911d1d8221ba3e4c2ff150e1f2264bc53f0fe1323e1cd876498ff0e3c4444c7b8a86148c2ad8c1b8f5a3b248604c1986f23a3a387c1bd0e1e0e9a606c52f0ad5302e1c68c05980a0802604c3850d6930061bc833f17cb323c64447178a52058438b4661830a19825e5c0a90146009a575c25d0f492a1e061804700291cfe769836103f50f5e297854b070e07e4873919b1ebe0824061801485f700e478b8f2505f60f5a2b7c0550add00ae02a802b201904fe09f873f0e0a062a4e6c6710c0504ce0998f869397012c02983e30b6a1ae200ac0151da924b600a8eaa924f00546044917802a402a484c0151831069e00a81a68233005408c48ff802a306a47ac01518f5239600a8f6c91b3005463f48d5802a2f2a31fc0150c7d046e00a811a822f005408b48d1802a3002161c01505851e4e00a87928c8300543204621802a1882466c015232d231600a8f7682fb00540be4591802a1642013c015004d23062e19128917704d460548b39e523d2a454c28507a9228e2e091288b3b195c2ce803d2365227e2e98698913704dc6374857824a215a035c04100d606fc05a48958aea1a62439c3790a4a34ec0f6486782b207a227fc2d909fd21761fa901c90af09a4454484b802a038c7b444f189e2273419989ca89e30ce419f8aee80eb005403a8004879700447d343c7871a1b8a00ac015109509060bf901c802b1a3400a8241078e0f2c0cf84f0909f0d1c83b4015802a212e81088d9112a14f4864912e802b1a4c810801511fe249a00ac48f0029211e19e884585a60eaa00ac015090a408480888d8802b4084422801510ad211681088d90a7a156c3d68ec9048213ac46a889520422364418c53d2261203e25d8e148f1f0e7c0cb834721211e1e34990a08bdb042c8c7458d8f1e1e1a120c2410bd90f163ac91b4848315741e280150482219c2c68e5284830f14120885c9017) (ReplayFast.packedGroup 6 0xb1c39684470dd60f7c0068045049e345414e8229062a36f2048c0911a2a015409380931c5e3f6c6b6885717aa19542008e3308ee3862049c2690cae1d1c1b84091808a024c0488d6c812709a42cd81250182215c1638657088e3dd47174091808a00a46f082691fb638bc32b83710e521d2416e812107c243cc2da80908097369c2dc804b006600b46b68d15084a0f82025c5b900a2012c68a8093050208c2049c04b1a2a16e40158e2b1bc21f4439986f1084a3c9c1f08447029e35b2025c5b900a200ac7158da7024e012c0db81b11c0636f418a8de10fa21cdc37587d30125012e855804b1c32103c712404ba1560fec13a90e10dca3d5c02a8fb88057369c2138d891be608bc70c802b1bc200a42088dce8057138c68a8127005a015404f84110096373c6b68267018200ac08182ab18460a1c70182f511f21c9c870402b818200b437c86fb0de23c9437480db0446055c015422f9be6109c6c48da7214a108c6b68033045e37842318f270b9a373a231c22f1bc242946b680c1024a108c2d5844708c638bc06e86ef0dea1f5439685c71c66435412882832052373a117d0a51ada030409284230b56173c0148dcf045e3c9c717844701ba1bcc37782510faa43542e38e32884f18746e784271c490f561ea8e0288231044855461d9b4e094c6f08df3214a11e46b68e190b9b389401c8fd11a2a099c094805b0ed60a1c70182f517f5112e0298e2e85eb06dc7128fc31b4d094e0148df28123024470142279c4a3ecc048c6a11c6d00a60488d15005238641298e1109c638ac2cd84770fbe38cc71786550c0e089c6c487d10c3a1cca129c253044e3622129c05f0052386412984771c6643d43d24091805e00a470c809101e508ce3e08034844f00a410fc4791c3103ce23c8d8881230ab40148e1904a602441b88e2f01e6087c71540f384a603cc17a421f805208cc70c409180b21c9476c87a5006b11dc719402984a6019c0148035043e34541ff8e111c4a42946b681290b9a38cc22580911c5d087e2e7806704a6087c70890f50f4a1fe4719847d1b11087e01a83fb205600a20d6c47d1c6500d61f2881c805338ac01481ad20d63102014ce2b0b9e094c10f823707f610041fe8d151c22389401a81ad008a00a462080690e4a362476c87f8835b38ac6b681ad07f60ff482e8e10835b094c0d68d15207a00bc2cd87251ea906b62cd85cf04a640f439287670f8617c432b8e2f1c721f7c708803d035a089c342842b8d5638da09ac7d11b1100d62e78253026e04d46b68d89006a1fe437990ff0e66111c7088f2508561e8c715481d9c32094c7df481788f20b02408c387209d203609e81b30315202602190828fb717bc0458d4c8e8b192478a86ec8d5f0ccc164447b873a11ea2ddc52910cd162e02c8aea87af107c1eb4585872e1d1228cc2851ff10c3e1ce830e8937077c625447b998a2362219c38312590ec601a8bdc84570d4c1154303872e1462165cc1b0ab90b2682685588437000445f82cb1142249c164881711620f1410d42bd8d5e46d210dc87d0432086c1ce82bf057a18b423d42cb859615f410c821b060638147678dd507620fec8188dff055e22c41ce82be8607086c059881706060e747c94303868a22dc00088bf09360b2c458838b074e1d647668ec91c82234c8c9887d05cb3b544b242cb865a0b2c41c823b816608ec40b42cb867e000445f42c7806a16ec7aa40af815e000416384950d95018e03187a50fb638a2057c2e506c20b1c16584331bea0c0c057839d0432378c2c58585002600943268e35068a217c157817311ce20f40ab8da888670b9416380b3035e16142be8219042e378c6e88df5060602ac14b8d170bf60164017808f07f62f6c3728e35207a11dc70d43038b0a15f445685fd1c5a17a424888a685cb085c10c8251082e376a057c5850afa3b3c7f980af0bf50b2e163858b0afa3ada163c0b305962034181882306f20b9441a838f08660ea43ac8ecd1d9220241cf881112ca455407a82c7103910ce05988350606208c1c782cb101a0de417283a90eb23b2440484331bde2072219c2190436370c21948098b161614316864d22a610ce1058810860702cc165883506062044219883320120e541cb88090c5a3d02404c3810166086410d88590c6e0afc40e44338d8e0e0410d821d18da453a165c2cb0166107c63480b3106a208c21980b3104620d46238811083e3154404916911de2084415868518ce31a61ce881c98cf02cc41188350b16161415582cf0c6e19347454c55867e0e7440e8c51859e3b5c8aa4c47873e107a219c8330866185c607c6cb227110ce29e8432981714948424bf18a5630a429e918697cb14f44144bdf86f60fa2494c21d042e3fc2493c8a105a622fa273c4e717bd23be2be858f22d21a2a470c3850d15230e1c28be291833dc428e483f867e0ccc41f489189d2311a163c21904360b1a172c00105c90c0e0ef830290f303fc186485f90be18dc43c488386f214ac0f548598436087463383748fc7022420447bb868a3cc2074c219043603a43f182e48d5f1d647668ec90c691ab61bc8be48c6b259466491528a1f35446e081b11b5d0f1610c821b07420f1224dc377116d0ec67f98ecf0862230a1a7c53703ed0b9645f82e5102d03a645888bf059e2382000c3970026086c00d821d0042)) (q (ReplayFast.packedGroup 6 0x14478b86a10fd238947018e391b4e15a40e484f880d311e46f9856f1b1100d60148e2b0b7a00d2030c0291c56016c70c84771c6619546f9405b9be600a471585c1005638440258d150062014478b8775088e09d4712805b1f5a193c71c856921a6128202dc5c100b61f0c3e38f570dd630b485c84b91fed01466f987c50ee61b9c0158e110096345401880291c5609d4807856f1c6636242408e1900b6170471283eb217212e40d784f70ad238e2025c02b1c2200a471580511bc201a470c85c1009637cc7128093012a1dcc3e2900f1c660aec71c8d890ad2018483f83ea812b00ac7088e2500a2378403680931ff6369c02580291c56166478b8f250fd238dc04a8e0303960ee44e782fb1b9d02560148e2b1e96373c02185b70461024e0288de100d238646f980291c5617040158e110502373c2ce8e2f050a024a025c0291c56012c6e782691be5012e0288de100da00a471580431be6012c712406980a2378403680291c5637cc712806900f309a402580431b9d01a60288de10f4e38942678079184601a46e780431012213c11640699c4a01446f0806d00f23fec6d38c230f4e133c6f980691ada00fc4548e0320ee425203ccdf300a237841408dcf00d235b41428e031c4a01b40148e2b0056384423b81371c663fbc80788b31b4d01a60148e2b11ee00d202bc2e922bd01460148e2b00a2097c6f940519be6014470c80571ec2362202bc0291c5600ac70885991be6014470c8c43035901466f9805700a2362202bc02b1c2200a4715859900be08ca028cdf3005238ac2e1802b1c221204719900f055e2f4c3e1402980ae378406d80790ba238cc0148d1500a241cc70c804300d210c445d86031b1237cc3368fd5199e38ba03cc0291a2a01448398e1900d2015c6f0802b1c2201e484f83b9012a369a03cc0791c05025604c8e3680f300a468a805120e638642d6806900ae37842fe8e390cca38cc6f9825b1dc501a60348e2480a300a468a805700a23782034c06900f2373c02b80291a2a3ec4193406980ae378406d80291a2a0fec14881cb00ae37842d680430836180405c8e190ba201a46f98e331b121f643e58e2e8053015c6f0802b1c22027c701809507fe38647128df30052373c2d68cd6812b015c6f080db020636f404f8e0300ae378402c802b1c2200c484f828d1b4e06c46f9825d012a1b9c3728f171db21fa42c58e371c660bf48228d6d1ed638ba081c09f1c06015c6f0810300f2373c2d6828d1be6162c71986671eb9040e7128fa91c32015c7b18de0813f015c6f08059005638440188261036e027c39b86eb0eee025471281b51b7a3ea408141b78056384401880571bc20ffc70c8e251f5211e46de8df317ae362204fc0571bc20164130821f036e386423b809e843f06dc70c80571bc21204719858b1be506de02b8de104c23f12081cf7d1c31027e6f08e33056a423a03cc09f00af00ac708810304a20a2414182871a2a373c6f98e030062015c1ff8e191c4a3ea423c8dbd1b1206d411190e080af06dc6d3802b1c22040c1418dcf0b4a0a2468a82871c0637cc1288219043e386402d83b11ada015c3738f25044d015e0158e11006215bc02b8078844f00ac7088103050645846e7421f8056384408182891a2a00c41438e031be60a0c6e78251043e1b9c7929109212e0244717421f8056384408182891a2a00c46f982510ade03ca0dbc02b1c22040c1448d1500620a1c7018df30506373c12881b7044e1cb437590e11b12087c1ff9102844f09ac12442238dce3c940158e111be6099c11e4103820619c471c4103a1163892028c28f01b500ae01580511c563f0c712405180a2108471240db84a6373a03ccdbd150e3622028c02b1dba38dc35080511c0601e40158edd1c6e165c02780db0206094c6f082851be6345401786d32246111c71783710cae1ca479287cf0f8a187c2b885f08207036c04f802b18d60a141118d1481b700ac63580db1a2a094c6f08103044710047128e19188a1e9c26283170da5040e1298de1043201e40158edd1c6e013c0818e250da63fa48918afb0aea15dc27c852d0d0a245c57841038392389206dc02b0a32027e1298de080f300ac12880791c06027c6e7826f04b2345428c8de0813f16e484e407984da01468558dce805700ac6f9404b84a209cc1ea402b80f2373c2dc802b1eca3892015c04b1b12087c68a802b1c56369c01680791b9e014471782db025235b48688e248127380c3508091885638e2028c0511172389203cc04b1b1200ac7158da7007201e40498e2f01221f147928c4100a635b2048cd151c5609a423c8e19012219540d640939a2a38ac13480390cae0dc479287c5043e024620088a280f300a46f08e2b04d2166c02280790e523c943e787c50fbe38bc32b80911c32170411391291c060fec14288ba812338bc0228481082638cc7f0844707b901e613487a28097024402584251a29012e04883fb0096373c0158e2b00aa049c5ea8079089635b2048c04b1b9e00a46f0802b1c56369c01c809105560acc71980931c5e027c68a812700f1027e0158e2b1ede089c7014079805638ac0258dcf04d2369c01c83710e5a1bac32b80291bc208a44648dbd1c3201e471240938096373c0148de1005638ac6d3803901220acc71985db055609a42cd85b11fb635b409280c11882) (ReplayFast.packedGroup 6 0x15aa16dc4931275000e001848711950b1e3ab822c84c31a14116421d8d8640ea001c0030926238a006c3bd077e101a003c3dd07b6003483e4003800e111c001821d0a4e098215dce091c3a3f2c70a4261891a0ef48cd83dd092a20b416c8de6843b0ef41e083c3000e15140ed874f0f061144066821d0ffe454c1308759071a0ea41bc8f0710b50ad6227858d095d001e43f8007091a0ad4434820b10c20b3c31b85e90cb61f847648c2f232621d215ac87f052f0e7c1eb428d82ca0392135c15b0e1d03762f48404800f09ac00384951025001e1bc826b091a1254413838f0bd2082c40f82cf0c6e301c1d44003800615140ed848d077a0f0c1df83c1000e21a443885270e9a1d3c402877b0f06454c22786510809002616c8c16800f14ac1bc838d03b60f0c1e0874d0e9e20143b08783075209848a94003871a076c004800700060f0c1e0886d06f20a342a2874d0e9e1d0440287610e221c6c5998ee903da080c80180dc851b14a44954283867e3bba13ec38f04e509de342871684e70f0c1df8693223a1504626426d8e823302135c3bd078230a429590f884d30f0c1df86930985096e2a2839504b615b2130c3bd0782194c227425f867e21ba12ec2370bd6021c13d425b8e3a3c4c119425384a6085a12cc54307860efc349825309790956486882522ce2192129cf131002430211dc5270473121c498423387860efc0c284be8463021c19a81bc845f0df47bc422d896a13f425b422985c6449418583452199089e16a83aa844b0e7412182bf057a0dbc1968c2484473b3476482e4843f05cc78a8bde843b0f041e187408437084c36a4219873a45c210bc4fd09f61a4c25e4195870e14dc0ca42118cb63c048a941bb8a5e1ae20dbc165021903a62a580e9041106b61ce834922e104b62f5808706820b5c88d865b037604b413e827b0d521a9c303863300ba168c10841a7872e1c7c8b9824306de1a3479182be82fb0dfc64741738a461bda0b1c38717f904d67bb8b8e803b019c00e8f7c826304c409a89ad02c2282209ac15702b629aa098ca5d13ea05645c5411b855a017c11c400180022a1a08cc0011795045e00087c8821b0004425401580020052081c001086503ce000891681e3000448440e98002069a072c0010231036e00088fe8173000447a40b380022392057c00111a9027e000863e8133000424d40938002046a048c001022d01e6000879280c30004320402780021882012c00111990086000817c803700042c84013804e0006048800104a2004c33884168027000410c82171bb50016291837720dd00060028001015e107a000c8a1000a008410c8025042e3d440008293052e320c3358c94800300940108f5122ca3c1c1c380010432004c00d821d042e0d1414a83050bf23b7405a849d0262018489c865f058201e45f9883880f30864487890b120a23ac1e782f31af9018610c8217052a199416088b10432086c6394021870e14dc2be82190b1e085c01091770d1620443d48cab0cd61cc40558296800b000400288a1012601e4030883e80f3086c00980250132086c1a28de4800b228403c809310c6001448c85251082086429e84610ed2156434988fb0f5a244c1a29193006e2212002c013004a008400280f1016602bc0748c53013e3bda059c52f0afa163c36186271856025647086b0800b025400d8005002600940578ef701d2027e1c2809982e609546cf40958d860242049c8a1069a08ea048c21b1be901e600080b3071e208c1ca8393110a0f14475406987061032031c0e50a6a1544086873e80c3004c012834502ea24a201bcec91d9a151401b820080a31a4c014404382fe32d201bd1210e5d00d629986b880570174060902c805337cc01a80291c5600ac7088037080634541fe8e1900de38941fd8078806b00a4715802b1c2200dc2018d1507fa386423b8e3307f600d403780611c0601446e78df30caa010c39987350f9a40043508e391c6e1aac71786070f6a35b465282811f9a3782021c0291c5600ac7088037080634541fe8e1900a2373c6f9804308ee01bc71283fb00d2133c6de80631bc20a0461180b9109e419a034c0291c5600ac708803707fa38641fd87a71bc211e409a405180c2380c01b83fb005638440148e2b07fa386401a8e25080634541de8c6b041e00f403481c3038e36f46d3813d1e960bbc392872b1db21c0483d81631bc207943d3847908de37cc6c484c900a201746b686cd007e04dc23380bf01d501a601b83fb005638440148e2b07fa38642018d1500de226c6b68df300a300a4715802b1c2200dc1fe8e1908ee38cc2cc865500a101860148e2b0056384401b84031a2a0ff470c84771c6601bc71283fb0b32072c44d8df31ada195487b8dcf00a308943948749187a03ca01bc0371be5012e00f8f50806f00ac708804b1a2a00c402880291c5600dc3e187c71eae1bac2b78d8908fa11e47198e190b7a2bb202dd149041100de02880291c5600ac708900f1c6611f40148e2b1c4a00dc20a8e190b8200ac708804b1a2a00c402890c31b1101460148e2b1be609d468a804b806e10bc712403780b6386401a802b1c2200a4715859900c2012c68a80931c6e014478b80911c5e00dc6b680950be21f1c375803100d102560148e2b04a209dc1378e0305fa373a048c091012700a4715802b1c22))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe743dd8b208ae70eac19f89de800b2cf40028b208adb0cfc27bc2cd10f112fe25f8b4b0ada25dc59682d909ed15c60bf884e8adb1b2c8b186cb0f5244e42d7856d03ba18ac2c3860f073a40522b7c5210a462efa2b6c97708c631222b5cacb18722dd228fc7891e8d14667ec80ff1625141e0c5800b8e0e002a27bcc0b1489138e3659162899f1b2c43544c5865a41da261c5250a4629c225fc9d112ed12f62798e8685ef1a140ad82f6896f179c30d865c896b18c430c865889372b9416b8b4a89032c4c1668b2c80b7063c0b2805a88cf2cb416c8b4a88c7118c5b182d91701118e16682d1176107b61bd81ec88a7325c76687ad089f14fc1b9444b808a075a219c0ef082e35ba217c5f504b2467a215c0e11e21109e33d851c884b10e4207442387c6103a20fc39b21c9106e2f583370d51105e59e80d714890a0e56582831455097612e8b00825b10443924003800604b210dc003043500ae001802a882b000c340441380061b6a005c0030015104600186cc881f000c3aa440d80061ef21f5c0030ae50f8e00186d884bf1c4c3ad825e87c31a6c32d43db811204ba1eac29101750f1670983c38ad238221e0c383008d0efe0488ccc877b2e6c3248a7a87732c4c0fcc589169503a643990c7024a3f62061c3bb0f5901de2bd80770b09011e29890e703f2011c1cf80e901863d7a000d16500023c1a1d8c397069243921aec38f059e3b0c5994317867e41b218ac39b0aa205f40b18ed286170cfc16443058d8a3bc217fc55b0f721d8c78f42fd85c60d1461242fb9d9a3b2417ac2430c690bbe364911885b70e54371827f08c10b1e1a18cd0856b1c6c3ff872f19b609fe346817f0af509f63628388801b16d41ed4003800614f4006852507860f048bc8f5a84e7129c173426987163c62130c14d069d02ce1cd854f0166167a12cc0a703220284009422d8ba609542fe40e788ca08ea029c387045a1774029834e81c30384073801284ab16a42d38810845b013c76e912310210036001800d22ca14f40a688cf077a0f0c11640038006236a029c053102108ce1bb8685058e0e9a06ec54f0b3e0e6c783916501670004104400d800621dc06e800310ee14f41e183c104c2003443a919310a90036059800d10aa3274119400d816609540ff800c84ab02cc001887701bb148443840b381660954001893304fa14dc00190331e1e24e40a680cd01b9095611980b304b2459429d83bd07860efc0a6816b02ca095449584b10f161e5c25f817f07860f0405c888d03b61d3a12cc53b077a0f042918f07019a09a212ac00304aa24e4293893284ab1484291892a822f0e840488204816708cc29a8ee522ca05340598116845b148411684b08167095413982590a420e4c059411780060ef41df893912061a1408b825484fb09f448d40b3912602cc47842338466000c42882550a422132083c107231509860ed905484730e7c610423384720614119826104fa05fc443839f20c509a6134855484c306141304269a0ae1142130c17f17f2224a11cc239077e0f0c29d84bf1e261ec42ae425b8cfe094e3498304847308cc00189388467000c12d823310ee227411c838704760e7c3b2423b870e14dc4e5834f009e09fc1f185b1102108e625c8003077a13cc7044233847212e411942398a420bd2119c003077a0efc62f8c5b1fae315a116c78d1eb5085e0ad826081bb0ef41e183c105dd000e00180dd04a614a40ec82f48007121c10b80dd0006436433f87ab0c2e150412983bd07860efc1e084af0f161e443cb82330f0a12fc0ed844f02fe0bfc446421781ba000c12983bd077e147c293848710da40cc86c814d0cfe045e116878b0f2e085a06ec00304a60ad406e887505f608ec15a8003022e22640ed90e9019a0ef41e183c10a0e1e14228823881bb094c29482b5091a249400183bd0786436433f84af0f221dfc06e82da84ab0bd41ae8272801b21540ed82f48007000c006884304aa4434443425580060e5417e400d80060ad448a800d10ca0764129852902b20ef41e184b10f1608ce1e183c10a821d3a006c2530006123448383bd0786079413482330f321e743c6877f0962149c006825484670ad400189150a820f0c1df8233097e221c0bf854b0cc509a62988253000605340ad8be111f9094e15a893704a60964449425384a60c2c17d82b505fe045c0bf887504d23c4c400820b189e2182185c00312210c1619c86a485fb0ad4139891485f70ad42a0854510ea045c44c4253800624447b682fb05fa07641df82f5090e094c44642fd83b20ad429582f5126d0bee15a893685eb0f0c1df83c10a821a4c3cd42b5856a125440c42ef8a4e0aee228858d096103761de83bf01b90ad617782bb09d20ef424382fb056a24ac424800d0efa1e3417a852f21b221b4819867f029a08b215ac2fb05de0aec27483bd056a2134006877d0f020bf443890e9019a114c30b87aa85fb0ef41e080d70a56114217dc487091a248449182b58a4e0bbc1de83c307821eac86c86170cfe0ad217ac52905de0ef41e184af05e719fc86c42ef800624442468907077a0f0c1df83c12326221c0ed8493123e15142f484050ef61d3c293848712190ba618e8bd90d610aee17280030576124c48f42bb8c9e0b94001848d120e17a415d42e58a8e0b7215dc3bd077e0aea16ec52f0d8e) (ReplayFast.packedGroup 6 0x16ec64480d906b2324410081810055165629185211421164636591390f5216bc31585870c1e40522bec5250af9163e2c48ba88b1b1624534457d8b122cc22b5c1591709111658582d116610ac62ad87b90c862502153c445054d08d616c82b1162d04a6078834e809b04a46834049846a0134024834e80970e1c29b804b03f5155e2a6910489b7175426d454f844637aa26ec4c5072a137228cc26f1c851396291858889bb3244262c9610b12255a13ac2550bf5099e13a82671ca912fe27c84dc896b31042de82af17990fc61f885fc87db173c1f6447f81f603dc1f140938a9a11fc04943e1849a0f82052ccbb01490fc61f885d309c1126e7c5916487c31a5c193407d87e601f202bc1a500ad0a6e14d83e1052512060938d7c83c33e84686414583c20512233c01718dd003e7bf800f02f103f60ad80fd0aad118e292918719110fae1f58e2c81270ee404944518baa1382220c2cd14b1106653c8b3314a5104e29980f284cb0b3413242ff8a7a0bfa208c4110ddd03a629280e8880f14942908a6487d70ff470d43e18b5a17ea1edce3106310ee60f08c3a876b011402781ce86d3154c250423f847e254c4a48157131107d636990c503e90cae85a8810835706ac0d28012861b142c83a42f785c60caa138c6970d2a09c216fc19f109d0b762538fa4833b1ee43b1891c8233067408c428d9f6a1392141c06f083109e61e784068347193c33786711c3e387430385950fae18f2048c54f07423b4c10481a30121081e29085231591064e2758c268233064c009411389d6004c08c916c81cb46341b482070332044c072828d22bd088600286c71692001409182790d8a29145a5838106960e5c292853d0b12156c58987ad0f623bfc36f8c9d152a307c171822084f325dc09180050d8a29142928b4b13be0ee42c4855d0b061ecc3d88b210dfe1cf4370870d0dbe000c7638ae484bb459405e854903920b72119d163219d048e0028779024508865908b4315ca0cdc8a841e785d6227a091c53703ba00141c08f0f22ca048c3628efd22b21ea40628625072e3ccc7e783b4824700141c08f97000a25dc36381230936146a0a8c55d02873cfc36741238762001207ece85046102661cd9033233600b62a881430131001600284930059035634286a881171104079402d805a121c002402d965a25dc0458bc5071e00b453d8467182d00b64bb846701160014016812b15ae2cb407e83ab0eb23b248a9862d073a0652045c005005a2cb44bb808b01aa29c409181511425048e1bc82d9071e0ea43af873d0eb61c4c3ac8ec91d9a24bc1058acb12ca336c397915301ea03ec07b817f0d1a1a3c348862d0c5e213c65f8efb17222c0411b83330bd609ec13c81230442079c20983ea82a329c41bc82d9071e0ea43af873d0eb23b24766833f04160a0c2a28c8712ca1cbc8a9817f01ea054206ac977000a2cb4016808b071e0024522408b81aa022c5099177091a2e445df8bb506663c7c34285e90fe5022e246812b0466022c5058ac3171a15141bb833322ca466c66381650c5a11ea045c25d0bd204ac1c782d915a22e5c2a2821106ee0ccc78f862d1e0e3b4464387590ebe033407a817f1d921bfc397812f0d1a022c65f8b0284bb0f3c11d83c4846745a4505823b0902285a06ac12b05b203545658545067e1b4418687590ebe03d47668ec90e7a336c8a9872f02fe0546316868d1df632fc12e40d582560e3c0a8812b071e0b641558233067e0eac3ad875f0eba1d4437f873d0dc21c3436f800305be035410a82f712010b7e19f8ab1150a056c17b911704860e740dc82df182908ce1c782d905561b443af875d0dfe1cf4370870d0dbe000c54a80d505fa22aa0a8c2d915a224d406a412b87420f5a016cb2d000a25dc231802d178a2e041c5812b182e29ea095c0fd07560a5c3ac8c9915ad03f6199833f173645a450e402d92ee118c5968005005a03f4538837916ea0e2c1d4856b0eb61c4c8868a1319162efa07ec02d12ee001414b856a805b25dc2318b2d000a00b41c7800914aa30e451580fd221a26ca07ec38f0012295431b86d10ebe1b8432d85e9091a29b2016c005165a25dc2318977071e00b461c88f301aa27bc8bb848d22ca2d5c5bd823316d903562a2833f0da21a243ac875f01f603dc7668ec90dfe1b8466d86c10e5e12dc0c086330c5e1a3c20783e301060354097402d852e0e3c01689c322ee12348b28ab115a208cc561402d852e2a9431b8897071e1b443ac875b0ebe3b243c086ff0dc22ccc35e85e5096a12dc32d850309f61a3c207876d1e0e03341ed812b025e114401680fd01f21d0c0a883e287b71a4434786370da21d643ad875f1d921e043c686ff0dc22ccc09783db096a12dc28184fb0a02103c1f084510eda12cc7e44233829a0ccc1e7823289030f3c1e244178e261d6c78f4005800a2d220b5c33102b608ca002c4bf09122cb425f8977090200142618417167a05cc3d787131d422912002c97702d614642b78647000a0b4c54a8ae51fb203d48be40058a7a156c3d687b9000a2a547668ec90ec6157c83883ab02fe1a342624519967a148c28c8a9482d714dc0ee91650aa205ac1468f0702c63ffc06381490f5219bc4084481965a14f44bb848102e63d1c5df4481871e1eb43dc8ec90ec641c4346857309020b4c4ef8ae51112)) (q (ReplayFast.packedGroup 6 0x1ee43b1804b021e14dc1c3828d9e0e1cc4062808b05ce2a32025c10900960092045c39d1ef1012e3d68ecd1d921cbc34691530c5a336c0bf853702c602142a9804b06d2217404542739f6a010a130c41912a900960b98085004a349c19a4025810a043c3d68ec922a618b4397868d1d9a336c0bf896501ea3bec126839d0aa6030c1898307054a00941398027051a41e2087cd27010904260b981090c9e0bd40878260821304243dc87630f621c3415882f5010a2a6407982e798fe2a2a084c2f5021e04243278261810a154c11441098562043c24b8abe81e70e1c29b839d03ba0b8c0948fc7021203cc01384a70d2a0b9a084c2e3073a191434b82c105ee0c8c084832d04c10ac62278085021e0bd43d6855300ad08a61ce81dd0b2107f629b913922560ac2094c1dd070e0e74171837505463f1c29b824d049603cc012812901e2189411440579d921cbc34691530c5a3b3466d817f12ca03d431a839d0776092c121831323320d5c1b280f100ae04340fe828d8a161424146830c85eb043c19a8085021e154c24b81210d96113c3d68ecd1d920bd43dc87630aa61b2c15580c31bea0cb41a28341147a292416a8a30868321bc45e859716550bd617a81a4866b0cd419f8a8c866b2a341e48a1e860f1eb47648ecd05ea0d5a0d2c3571c0a13c419a8f9a821f043c7628f51233645947c585370aa605d6254854d0772124423784be821f021424b84dd143e14f41cc8523070215643d687af0f623b2438986df153213141a181750486163c34686bb0c5a043a0bac2e314fa0d042f586a70d521a3433f9091060e33740d2817489bb137424b8085089e1eb43d886df1d921cbc3468ecd19b605fc64f83bb0af60cb45248a31147617ac35486851485137604285230556113c3d687af1d9a3b243898cdb0e5e2b840bf868d0af6048445a8597163d13165708a8a828b45941bf81dd072e08bc0a28f5087eb3d1c4d8409f8a9a155c7a6851d0562027c1fa8e92842f14f48ca86ba836b025c68d40fd929a28c452180fd147502160da8085161d0376292815114e5021604284c514de037410b84c51336081c269c71914ed13160da821709890da66578368898b14f44b985590f5a3b343f89193152106a60d4857a842f085c5b981b5010a11ac10b8aa113d615341ca84610aba1314371868d0f5e05fc389857b16a6192452885371ea211bc1dc421789a6125c0a8821689a70e4c042846b092e06d426990eb159d134e24b81b509a6162450a44d3892e06d4042839321d60e4c29e8f4108c23f74803862d05661a3407a817f0af640745ca876914e6077429b90a91bd5123e5578769144d10667fe8d6e880b0fbc0214241943e2a2c2c189b8836b02140da86c50482154c6ee43698a9a010c26f83f5094e009a0dac24106d2021423582410a46154c27c81b50476466c7838e09026637ac6bf840522020e4c44044058a4616242028a9f079e2a8a202d08d098a19541fa82751c3906d6120808508d613740da848f13e106d62a984f90a4614f42ac87af0f1a1c4c3d68ec91d9a11ac2a68121080a167c86f84c519b6259426f868d09a6060428b854f083206d42bd8a4a8a9f167445780d90055145e5b58a4f11da165a202c5230a7a15643d9877f13d226ec4f683cf0bd213141f2840489bb148c2c482410aa613e429e85590f5a0214235854f1531123e2ae87ad1d923b3452c8aa90b06336c397827f16b50906247859b07de090426e40439d923b342a690a719b6010c39744dd8a462a24262c53d0ab61eb4766854d214e437c66d80438a2e010a120c52309220fbc1c9858921663d04346862d0482422454c42418a7a156c3d68ecd09ba131407a824119b5166e291853d0ab61ebc3898491010a03742d189d30b3616722d1c491010a0374291853d0ab61ebc389858912f63c8452489e30b762d1a2cfc5231532162454442e7804a0b9a2ceca390b762c422cdc96b01ae28e2222c1b3111d08d6222812104690c562358314803b173c00e422f872e08ba113c33d044d163e1ce87ba814b048405242578a9a095a2c6c38d190d15f619f853f0ab21eb43dc8223215d0cee292837905910ac61c280250d69085e29185211785068e16a833a810b0ac45b982b1010a085c6cd90130b8a154c65781a31c4d085e10b8085071a14fc2ad87ad1d9a08047ec817f1b361a34809862d01ea154c3658553203a108e7da8e2684f314942918a50842f0ac48c98a88836b0f3c10b40858562464c5af8a9d072a148c23089e70a7a156c3d787130f661dfc3d886df0f5a3b34100808502fe1a347a0862d192203d45b0901d092e0f941f7897d04f22d72042c18102fe0e5429184610d1a3d043168c9101ea40741f283ef16ba2d9c47485530d9617a43f18409036206d404286a9005619fc0f487a914990ac62cd919308460ac41038317044620ba158c4230b3614f42ad87ad232615f42c690890446125c158458da326125c7ef83168afb14f42ad87b90ec61eb42c48a9904461b42211d0350b3a42242be83d3892e25ba1e8c3d307a2108a2bec59d0a7a156c84487af0f1a1e042a986cb0b1e16244ca8491174215f42c691390f52185c33f8cb3175d16768c98a8c84c305fc0d281b9021a09822cdc595232626e42cd9089092e25022cdc58913c5165e29f85230ab61ebc38987ad1d9a) (ReplayFast.packedGroup 6 0x29c4261853d0ed215645c887ad1d921b3c1638b7481fb026408e81f7000207e407e800101e642f43d687b11d921b7c3678aa107020ec47c08a83065a0c8a0fccca9159d07de08e80990002007c5658bc50ade007c29e80010ab242343d686371d9a3b241268b74823b0264000811d03ee07e407990bd0f5a1ebc76487130d9e0b9c1638aa083ef2b3c539852501e50476000853d003e130c56581f714e1026600f811d013209042b78305206a4324418425b8f121572120c099003e15bc07ecca9040d026608e809901fa00040fec01f1679026629e83870002007c04c8241217a1eb4764879703fa0c143498c4f17463bac7958b5e83fb42f43d68ec901e62adc3628343189e40fc55040998002007c12d81fd217a1ebc3c68001003e07f41828b8301322e8a12dc3870a6e09fc07990bd156e2abc3d886c50dbe096c35a427f870e2e943628f9684c320047898eea84833b145d2411d94de0474000801f048203f4538424188ae0476000811d165107f66698ba483f314946548a2683ef0e543b484610dc609fc5c841a18c8e11ea0cac62d0431043e11a842c82130d641f440998d0a3d3a00ac2a30115000600a83a30a46007c08480150a4603f400f89770132005400f810f0002026400a801f05c60e0c09c8b13073a07747e383a30aa61b2c0fe4001821e06541c785231b363d04346862d162604a41ce82c100020bda0cac523099615f454a41398a4607e2087c4571489042609080fd0009026600a8523003e03f404c8b2081fb1a4c6cd40998a460ddc0844015803e043c00a800502e61eb4764809901fa04e41d081950f4104e60b987ad1d92313c58540fd870e14dc0b987b90ec61eb476481dd0a46007c00280f3051a0c2a04cc523003e043c00a80050a7a15643d687af1d921c4c4b7911d06b20fa451e4085873e00b629b919b005a459200ac10f01fa14dc04c811d0272007c091852301e605cc3d68ec9189e021429e83970f4218b40d081a704860f2c15f82c105463e1c00a834e834305cc3d886df0e1a1ecc370873d0dfe0bd454c411d803e154c08e4139862a007c291812301e6255208ec6c510d503f6087813903ee09040d0824101fa148c29e85590f621b7c38687b30dc21cf437f87ad1d9229242c48a39023a28e400187a1056228c207ec52307021b141d9853d071203f2120c5230a7a15643d7894d12ea1e343898523094a05642dd9179089212c20d0c53d0a4615543d68ec90f5e1c4c0d04139803e04e20fbc53d0a46007c09c80f30ab21ecc3d886ff0e7a1b8438686df01de255413086c50482167a0d0c3e9028b0d6488e413992ee0884219410f821e007c2658523165a03cc546410f821e125c23581a081e33c1c8b2814501be0aa482c80f10655042e085813883430dfc29e801f03420dcc3d687b11d9a3b2436f83b103ee3e04196824d152a29f4191c6931b9109361bf90fd0762154c8a98635049a146c27986530caa387c63c8e1c83ef148c2c481f701e62a220fbc5230b122c4a0d0c55306fe14f4291801f03423e041d88ec5065a3e142ac91650f62053438681bd00fe07dc0798a9883ef0ec458384f3224d0686291801f169603cc0258aa8821f132c00f853d092e148c08780f3151a148c2ac87af0e2603cc76284c5143d043e596853d152a148c2ac87af0e261eb47648ecd0702336c397817f0d1a15ec1de858903423e040878a4483432d5c3b48a5482730e7c76982050a12041c0d0810d0fce04e402081f68627466c24d430b81e6313c54e410f8a462b841a18b2081e70e547604085989e2a22025c6932165007e08780850096007c185405786ee2c72025c0850a2a0c2c02580850aa608a4042830b0626012c01285531522015c385875901e631fc58e430b804a29040128313010a0c2c1058a908627012c0128b2886170de4292853f071a156416484450dc505d61bc8a40821f00944ed404b804a276c042820b004a2a4408781750aa6012c2ae41758aba154c0428399061645940a6802521ca0cb43d687b10e1a06f42488175158202341d88a8282eb3c1c06f817486170214012853d06163b14247430b8aba1eb41dd8343163a160c520430787321b1478e42e7944e2b8455742a589461d3a0f6c37712d906563168194804b02141058024834f0d240d341098a7a0e3c1854025821200944dc41ad8f5e3d1a084c109089e1eb40d685530d96154c2118042835b154c0128109035a148c29f855b0097012c3d641b587723d420d6c44f0f5a02143d7871307320c4c1518ec91d9a259466d81210aa606b40bad19b0a6e3b3466d817f00860fdc0ba8012835b148c155872f0d1a05fc41b89a50af627540f690bb02ba054c0154109804a043c24b80850212007e1c385370e620a8c783801f03ba022c7a841099282269407489d6804b05cc0d682a5004a04242a983350d963c1c8cd81630f5244e422e85af03690a661218298835b0c1c04280250f661bfc39e86e10f621c3436f82a505ce09040ee853d0f5a3b2415582f50692069c29b81ac860f00941528a9884830aac54c82f51d8e090217ac00314f90b9e152810912a906b62a6834905ce11cc23e851d09aa06b2173c243089a0b9c81342a5804a042415242e7848615341608c1d08e23d0a158c62d22f90a963d6855300971014250402582e600940ee8109010a))) (q (q (ReplayFast.packedGroup 6 0xa94191852114ea432462743238b1242cc3498a7a854b0a94290815114f10a96859868d035109ee0fd817d013107ee2a981fb1356251c29b827b0912281c191861717c909ee29e801f13fe001412dc523232a313a0fdc553013207ec279855309121b2c0878e8683f70264244810f081101c61cd834300e2462a059c535206602cc0fd4217842e00b4126c24d0a7a11ac12d8489003e280c3498c4f10023c4c755817f1dd6280212dc53d140e1b3c402851f140109362458098842f085c04c825a842f12242a881df087614cc28e84a3088e14940ec853d0726085c7a090b30ab2415431c863b0c6e1ebc4bd89e311be1c4c3c681590b7612cc25880cf0cea168421242178b122d1a083c525009500b60168fa3042e041c4f2824d0131085e0168fa3054a041c016827b077a007c04c89f713f227f42918693042d0ef68b38a3a854b125c016427b820e1494126801f0132012c4fc424d891600b2083c02d020e02ac245801f013227bc4f6853b0d2609ec4184107805a0934055c39f05c6463c1a381970bbe041c05542178c6e085a126c5530746125c365848b0132096c12689a484f7200478991371d55096e00f8525054a42ca046c08d04f500b60168b09005a096c4b543758a42260a12dc02d04b50a8e04c82a313d6148c6cd425b8746096c8bb89d301320dd4244810e86eb096c8bb83a301321024381800484b728e429e838f077a2c5c2448bf1161d00b612d802d12d9096e016808514760de4132825b0ec100b6206802d22ee40241c583a306ea2b6c1a98d9b0d1a3e0a1bad1770a7a05a61cc894c805b103401683748173026429d8949081e3d1a016c0b90746154c0878169005a45fc25e4169821e0f2205cc3a30912007c04c80050a7620c44008f1322ca466c4a48169017205fc8b54375881a0dd41d185530aa2077c0878df522fe082428d801f0a6610ec263437587460e2c244801f0132001449e83750a760e6220bc38b08251036206841722ee29bc1c584610d1a1e3a20bc489059a0e8c2a98c48881b0e2c20680990b2a007c1d18005082742f4207cef90f59103616683a30aa6122420486cb0979102624483c98aa61b2c00f8553090a13e474343bd8a4a0de427f43998a4a40e21bac2cd12810dce1b1903682970d8c0a541ef86d60dbc1a68320815b07bc0a681d1039a02b427743698d8a45021afc3950d2619821a7c691081d0d061b18dd2866b329c437432b882e0c62173c3951d9a3b2476540d9892e2d3406c82e708d62cba173c32b102a06bc24582e686572a5c19580d91d8a2cba195c9e1066a0cac06c8b2f193e2b9c2f589e119522d245918341148e14ac57087110e2a3b34764877f12ca336c8a9872f01ea05fc316868d0922407459b83e5011a10221a0c0d9165e327c57385eb13c232a45a4854d0a6e27845918339168a3d4434283b90d521fac2378042866b2c8c58a833922aa200436f8491166e17a406a8b44865f0e0478d40d981b20cae2458b3e86470e1464642c7827a057c0154215866608520f8c33f03e108a6314841281b30e8c36580d9088e0b9c54b833f071e08a4126c537020e09341634229948e1ab45a240d9969a0e8c22382e702420c8c15588d7067e03641148a4686470e8c22382e7162a041619f8c5080930e1c29b913d009102ae08280ab02ce073209fc1db1d921d4c397868f027d05be1a3816e85cf2cfc59780dd05ce0c8c3ca83230556048419a832b146a0aac0908a4703b60cba19ad1770d960b1a173c0dd066a0b9c2f68a9685cf04840ed82ab0d960b9c523832f06660bf4591433581ba0cd43658df506823e8c56c4341859e3e8c55343238d960c8c1738b1518622d341ae85391dbd0cd60ff80dd06471b2c1738322865f0de41c7886f0eb60d7c06c432b95ce235c19e80d98a8a0de4295838f10de424c2c68c190eb2036409e8ecd0056080a191cb15169a30c41ae8545152d0c2e8c88f3485eb0cb4353416f85c632e20b3c16702de004a173c5371dca0b1e89c90cf0f510ac677987ee84ef129413b4215867a2bca109c213042a1d4a108c63705a20842120c52704810aa62938e8c854b1a4c4ef42a38d2627ba146c9a3065e26a213fc54503b60a9426f4101989e0402136c36505461cc2126c38317c205a408681fa8483129413640dd93c2124c06e420d97da44ba06ec9e101ba0e5c86b41f78d8e442a06ec9e301ba275a0a0c82909f6115206ec0dd13a60504167838b134a0de41d487591d9244748aa89df232626e20a0c0dd070e274c24a89411872011c4dc40dd93ae03744ed849503ee125409589b9071e083441b87590eb61d7c7668ec90f1a1b8466d8965223a454c39784b702fe0174002862f0c661a34347840d09ce1c144ee89d90316149c1e78141027a12c2106cf1f044e275417e89c881bb276c24a80ef03ee125406e8d6083f314ac75041f785b22502080ccdb12ca04f40808506823b192c2f0881681fb26ac500816113e503764a080d71349026600f80dd013203c62a984ce81bb03c407e839b013200b4000853d023a13f429280dd14a21a4c2ae87ad0f2e3cac260411d8002047429e90bd0f5a3b243cb86cf161e1a4c106817f1dd62cea08eca730a4a1bb43d7871315c22e5453986ed0f5a3b241638c4f16f103c600f809900022f1407e811d0246041c08580f0823b) (ReplayFast.packedGroup 6 0x4a20fcc4610dc61a342b841e3848619f20b3c6ff025d053e23f82a0827f0b4c51841298d8a40fa078c2e3190a059c00ac1e3002902ae07881f901320bb403b80ab003e08140a7813f0b2a0e3c0568129040f3d042308c911c761b8a056c01f015a081c209420585da01dc0788307027f07e4055813e829f02ac4de8a03072a053a0fcc48901e106a61ce824b05ed05b617e8a3081e305b400f8ec501e104fe04c813f0a7a156404c87ad1d9226e48608189803e277a0c3c5750aee08a20b6c5531d8a1b2c713848509f104fe2928523135d042618087ae81c7038c1338c7681c73a2428c8d3681570bb4105807781c602ac0128073005a09f425c8397068605b403b818702121eb469e86ed136101de1a182e303ba0ec429b822f1e0e45942d9904b027e01da0c3c9c7030e139489d89be82db0b8c0b68c1f0f5a34f450d8c391291061e4e3881b134105b64e390c9185d038e01280ab00e600b465480e2827f15fc7fa40e38132432c08f813e815701cc01280e3015605b40168187082e148c2908a11093a1a4c6588948830f0e2c2098521138105b603980ab005a26f40128391029f04e4500414593fe148c20941398a42104a055c0ab01c5047e290804a821b17ac35140e3804a01a625c80f0804b01a413e8073004a04e407141058e260ad2071c07300d2009459e80b31696206c52240b3a276048a012c0690166111c85f8024816701a4059836900d202cc0828073028a0d440718391091629bc371817f21661a342bd40e3823e05b48a680df01c6043408c809b0399051608280b300e645dc0a285250a42402461c8a78828b1624844897a816704140a2806900e606a400f85330722154c0a7852119221b8c0bf848509f23184059414f89a625d2082c06900e600b40828a912196053c567858922ee1494513414fa0c2053a0b4c589153104160348073005a06a40a28105029f2a6440d8a1e820b04fc2908104827f054456a4105803e14d40ee8553072611847a0868d0c5a1214117857b0b0a13e415c825680d30414034849700090416082818700e604fc0348189029e148c8448497072214fc2ac816904461eb20c4c105030e01cc09f8069029e125c29f8175182625ca0c3c13f00e60414034903521120f4a082c02d00e601a409f8187029e125c1c58fed0209061e0168a8c829f45dc00f413f891201a2082c53d0732287a057c5250a4228a2056c099138501a6056802d00e602bc0348105027e0e442458a6f14920de444541438a4a148453c413f80e6122c5378588820b2cc4039802d015e01a408240ad805a01cc0578069027e0e2c056814f028628ba0a7c48b040e16220a1c53d073104fe0168073015e01a455f8105880e1622034c13f00d2050c5a591770a7e0b3c0a78105142d053e7a387b90ec615ca0a1c53f17622eac0a18f46827f01a456b8abb059e45dc18b89c280d345dc034801e815b2a341678a9880e700045844033983642f2000c001005a00cc544917700e20b6a019c02d006601cc000802d015a00045859177092e04fa038c52500e104fe51c80e912d502b608f8a9d070a2a8c1c785210a7a43b42308f410f5e1a3431682e3068e067c389832722ee288419d8ebf067a053453f8f29196e08ac12282470d0e004c01382a7003501ce016807300672a2400080d1027e14fc8bb80ad04f215643d78713078e3f640908b13006628e44578187110608140fc40ad888e00ce29f9177071a2c4c2a98347147214941bc86ed07323f641e387af02fe06240c38713115e02b475f8033029e0304208413f800245dc5b18a4d18361bb2068c2cb000901ce0168a89000201cc8bb84b90a7e2dcc2ac87af0e261eb47668001035e2c2c1c68fd90abe28e402e83791d7e3a845878b11027e04f40af80d1211a182c10d40738aa6122c039400180022c2210bc43b036b15340da4205806600aa0d4d0cb003d00067628000828b122c00f4109872e0b8c1a18c1e816703d41be839705c608bc2bd8e3f087a1a5426b8c711f1a184446240018166122c00f82a3000102ce05784890132274a057c55300e7043c624402d993a00b2038c52114a500b6016807300e211ac585407180e62c24057807300e2007c04c89eb13de250c291853b0aaa1eb43d783431d921c4c20f911d0212269a038c9d3016601c42ae87ad0f5e3b2438981a916222c4c0a28c8883531ebc3c687ad0f2e0e6c0ef8a5314aa14f4290916b02fe08bc10282a50c460322059c0b30a7a14942ac8b110f5a06a42318ec90d1a337a059c37d016628e2057c0af042d00064f3800116bd085e2a986cb232621aa057c073042e09f408389e480e301c4057421780e600b405589e683f7035c58e4073993a01ca083d0cb013101ce039810702a22c92083c073005a041c0fd89f31352432c1c98525003e104c4fc41fb8132432c58c410780e600b418289f30157122404c407383f602ac0fd802d042e01cc1cd91570ee2041c11040738726085c0398005049b14942094073842e0e4c292807306a63e0c346846080e706641cf918f068e01cc33e4217993645dc51e41fb805a093410b802d04f607ec29e83150646007c4d7825b13650c8e29e90cb136e1b3c402878907e90a9621d81df0a66154428e84a3070a00d433f8687029212bc2558205079a00447ca8f0a84f707ec13d80992196)) (q (ReplayFast.packedGroup 6 0xc54000806300f201dc09180ad8912095a03cc3930002132c03b8037091202e203bc53d000200b401b8947029e252a039c78d1af100ce04c8535035e154c36587a922720424314819c8003064c0198a89006600dc0008393015900ce019800189120002019c099006600dc03b80c300f2026403989eb043e269a061c949128a030c49e4079813204cc844403384ae048c1ca8033021a2dcc2094033872a266c2094001800200cc56a852102d22aa2019c00102a22a22012c37704c9000603c8001004a0e440198c970e42201488e407984f214cc165803704f601e42908071042e2dea03cc03700e614fc2ad87af0e2601e40bb827d0c92274a13ec0730aa6294c4d3848502b613e46d14079806e09f4091407583ba14cc21d854d090a2174162851d0772014c03c80e100ea11b213ec533042d09ee269803384f209ec1ba8033006e250c4bb89830a9a10ec1ca80730a7e056c7a380c31e82118464886e30f5e253c299862d0d1a03d40bf878d03ba217428e8079094645d2019c375006509ee4bd853f21922cca13cc27904f6095c13e82cb16e909f60398257043e31ec0918a5484f7095c07f845318722f9c3498bc484f3095c165897684df0b6454c42678a4226c212dc0371371095e01b801e84973bd40144247a27604fa122c9a107b62702055c0ab128908ee2eb8326845f3eec594422d86c6426a115c0fd044a15aa114c1611b4508960ab815b14c9086e8b38098841326dc1ae89a6840b14ec7a385210d0a40647a741b7a2ce04fa0d6ce4119522ae20c9c48b027d018e031813e82e726dc1ed8a1a827f00dc00f809913be0b2c09f414f86ee0d7209fc0370132132c4dc40d586720352083c1af020d04e62a0916a8267165406e411980e62d6208bc1af015501de1768076804b0bb4012400185da000204cc1af013104262a984bc81e3108417440df9d9a076c1ca8965029e1d4a061c37b018503461bf8e68818714840b0853f0212156203ec395027100de40a8037193a2a3429f80d11652148c0258b1916561a14061807d12de42247a38b0b0f5a1ec436f8395040e090c0218adf07de0cdc7f58b2680fb00dc5958c9d151a14fc03e878d0359030e01b8c9d151a03445948523040901f601b80d11652148c0258b1901864594783814d019a3bb410d8b2d00fa2c9a02bc40304de42b201bc05701be14fc291813f0a4603c406f838d0a7e012c4b690890ab601cc3d687b90ec6211c56e834d048600da02bc0df01a2015a078c0df01a2015c291820901a2037c061805722ca3c1c066814d0a7e012c0b981190f5a01f476481171641015e0258057163a2cec29080f08233012c58f821b1635037e64e80d11522148c02582ff1515026e0cf8ee080fb459478381b70136466c06f811902ca08ec2758193093e044c1f98435026608b4143807c8437148c1e7818f0f5e155428185010575063e3c0878d0a0903c61c6853f0d5d0346244804b0186154c078818f091632740688a8c81e30e1c21d853503ba03c2101c6090c7a10e43ee41f9869a0a620c7c18f0ab9067621d8556831f063c64e87ad0f721d8c0ce8ec90916030c29a81dd070e12240258553087603c4002811706ee0e341d482d305b208d40748ae8833b1ee43b1804b1e3e2a2a0c7c48b193a25544ba853f071a3d1c025819d12d904b601d820f025a0922094c53d071e0b22061c0c30252012c58c83db1655030e0948c9d144a030c07a8395080e3242094c0c3025214fc07a838d04063b343ac891d1d9a1eb429f817380963d1c58f412982e6030c07a804b043614fc1c682031d9a1d6448e8a3a81d3454c3168224818703a429280c3193a012c5468b190a7e156c3d7871306322caa074ca3d0187030c09480e902e732740258229151504a60618525031e04a4025820912d904fe0fc855a8253030c0c7822a8187063c64e8129045e03bc50f838d009628ec52083770a46422474781732026324451c813f19c218b41608285018504a6244821b045e012c5248a3b05b20ddc0948f9c845f063c4a6422b993a012c4ac83db12bd07e61c6819c831f063c2458a6f193a012c546853f0ab21ebc38981f916560c6458c41f9947a063e24b848b14de07e429f838d1fb2156437187b90ec6247453785590f5e1c4c090804b031e0e6475f8ea1163e22d459282cf058d07e664e81f9043608a62ae87af0e260c64549421b993a287a104c38d0a7e0ddc35741f980962a2a0c7c04b1475052e51283191571045e4188b1881b70e4c746405b90a6016c0c783bf01b5016e1d081170412059402d85110295078e2448b4682e30d348b9411fa3260012078c6cb0d6a1adc03ac5af0aad012e1768075004a00b4078804b000202ac8bb811f145103c602580ab22ee03c4094c5211485043607f86d6809714941768075004a012c00040f185da01d401280010722104a057c35307060b8c0c88015190a05c40094075815645dc0fc820b015603c40948a8d071e02bc2098075152903c610581f9153214f410581f915260e140558f470f5a1ec476486df068e03c4794867f021a2a54418914b151904361ce81e305be043453e420580662cb20fcc1f914861484055839508c2104c34682df148901d60558385068e03c4794868705c632dc8298c85073a067c1f0807511a107e61ca852503f202aa094c38506a2) (ReplayFast.packedGroup 6 0x16c60e829501320c6c73640ab8132090c14a409980c6025e0008bfe80fb000454b407780023dca02dc001042a2e1c19b8af6805b016c01680af02dd016e01680770132025c016805b00fa2a2c05680b3009201dc783807d2182201c3b180ab108e2b72059c07d12d902b603e802d012e016c555807710a612e48b28f07043a01240b28b890d26038439788010dbe02ac57785eb05ea02b204bc0b300ee14c425c81dd070e459478381630e62059461a80c70a9214747e084ab1d2615e433c8097037502ce246807680fb01f4016807701330bbc36387ab0466436203ece4100ee44345468b2b0d0a3c1c8b28165233600b425c809901c202b42a1807c815b0e74642819b06de0bac2ec82c2813301dc8b28165070e026401640ab805a12e40c8834d015603840508c850336079c0fc40ab805a06441c38099873a14c425c81dd04da1cc479980c70956450a03ec32d00f101de0008b230ef201da03cc693072a451203bce41000200b44c989d122ca466c0b281a080eb0e3c106402d80ea456c03c802d00ea45a403b8f0722ca05945a78a9b03b62d541c7854109721a4c014867b0a92121c0f98b53086e090203bc07700f3443403a407780ee01d48b4802d021a2a2a03bc07522d200b44b64075800200b403a81190046261203acc9d005a45dc000898b021a2aca011c001004501ce0008bac80e300045cc4069800245dc5c3402d993a00b201bc00113a100b6720802d01a200dc2438001162a000454b810d00c700044bc4037805a00dc363825c806f00b40009165029a00dc0318b77154e1fec5be4063800245940a6839300c62b341548ad280c700045e3839322ca05341548001179208442f583b1160900de000899f130a00dc4ce402d805a121c025c001165d00b60168493000245940a68abd174e1fec5d6402da2ca05340168ab715722a7401bc52701b500b60168395006e30e45af82a916c100de5d482a9175d00b64c8895b0ff6263a012c26d061d007e12987eb0fda3b243a8835b0d7d00060258001003e0094545401f80c6007c01b8177005a149429e85590f5a00040798b1f164231d42a9827280c700dc00089d4805b007c51d8001832614f4016801f006e018c00080710a4240244d883311016078a031c0370a4a15643d787130c920c644ee4001806e007c0318521080e40244d8855d0f5a1ec4764870d0001018e034853d0ab21eb43d88ec90e1a01cc03a80630003007c521815b046214f400f8001067206e40bf81a71461018e01b806280eb14f42ac87b10e1a1ebc3898037003e000400289ab232608940a58231072a081c1218a3280e7007c4a64071871e0ddc00f80011b3604a47a0868d065a0cc40ca828c80d300dc034874504ee2772034c037003e05dc25c801f0aa613cc521806302b6368a031c01f134900b60168099006e0622016c037003e29bc29e85590f5a3b240128099003e4304122401f803e086c012802c806710ec7c4402d803e026421d8535022e06bc0da81230aba007c08b802d0f5a3b3443d8a8a805b06dc00f8033005a3904091402d8002082c0318069005a091c091801f040a2a4a034c02d003e026441d80b3105e153400f8099087614d402183f7077210aa016c02d00ee007a031c01f0067026429a8117035e085a016c02d003e048401981231e0e007c04c8535022e07742a986cb0f5244e4314845f0aad00ce0d78068805b00b400f8001006606bc0858f6712ed00ce00f80990aa61b2c24581af022e00044ad8991072a14840d28243040d00b600f802d00c608144c8402d803e06b4102801f803e1224016401f805a00cc00f8037076204842a989c9090a276427c80bb0c061f6a019c02d0aa6138a016c0010416007c090825702460b2c12d40258416000200fc1b7003e00dc055401f83260bb4000820b004a00dc4bb8949127e007c290908d072a3244371862d08c203d40bf868d00e9009601b894900fa24fa000c0790132122400085510a7a01e404c843b006602640128001005a077c038855b0f5e1c4c32480730a663b9a039c02500e200040168a5302b63d1c03987ae806700040ef802d05da01e404c817d015a08d401940ad800201e404c817d00c614f4012802d12fa31fc3b087891e8e260a03cc001004a32744e9402580f20094083855d0002009404c807902fa10ec2a8802d03be1eb43d78ec90e261e343678649028629e40ad85330a3a128c6bc40798aba009404c84890f5a3b24000802d004a1ee43b18c7f0d9e2cc203bc4890131009605c8079004a01dc1c98001005a030c056821f049a432c0fe40ad9362148420980ad1365030e05c8077000200b40b985890a4a099a05ccc9d000101e60128077000200b42358037127a0dec80482ed047e25240f582770e2225dc76482570d9e432c4a54025817200dc0618079000200b4012875b0e2614f41bb835d00ee04cc18c8108826712241044079800200b405c803700f1030e03b80b9006e000401689ab0a4a087c2c489ff0912281a05cc0370172030c245853d000200b41bb835d0912252a061c48b128d02e61c9813f04ae02e44bb407780020c540618001006e01dc29e802d02660ddc1ae82650ec21e242448f47143504ce01b8a01091214842c48a068213122450d40c3800200dc03b802d00f3048412b8005072639040a240778002)))) (q (q (q (ReplayFast.packedGroup 6 0x45c0108f6d147903260468a1f041628ec08b808d143e152c1c2839f23262f8c0a480c91da505b62a08261225d02360d1811703ce078c4a681ed1492068c61c8a3905b20e5404689a5022e05b434483ab01ea1d643af8ec90776121c3bf91530e5e44741a68a410c5a07045228a31147e17ac0ed416d83c625340f68a49187228e4199833d02d907b60d186c3022d079e3638a3c83c7125408b41a3811a269408b81a303bf151c2748c0c82db05b451d41db80860f947978a428347045c52281a3092a25320d1c1db1492068c51e838d03be28ec88e8c39100e28e43b182fd044e28c20efc1a31c8228f20d1c08d134a456c08b41398f3e04e2046c08d091a045a046c1a303b6292451f85e9011a28f40ed81170d8e1eac243912b0f7e38b20d1c08d147a045c65482e51489023619f81df147632a452281db1492314451c839d05fa28c42f581a305aa1d643af8ecd1d921cf466d872f02fe1a3417b8405046e023451f41df8a8a0cc41bb838d022e22242c68cc70eb21d740bf862d1d9a3b2436f89650e5e03d43468a4303be1b0c524835d0d0a28e420d8cbf1461077e0d781df147605dc78641df83be1a3408b833f0a5e0e1435a867f03b629246288a390b1e28c42f587f30345077e08b838d067e14bc2a290a1228a19fc6048a3a83b7124c08b41c18d1a1a4c110819f19a906de3d5806283430b44099419780f6016a088c27700e501a616885be80b7016c030833302c50186011806280b70684030802300b501860d08037036e05a419681db00d20e7412181971e8a30740f782eb022244fc217806080d301a408981a10046052c0b7854505ce1c440e041db836e05a40d080690046052c0ed81b7193a05a20edc0e5022606840b78a770e361c4c0e0c31900e501a600d82ed00d106de19f8339029601ec01181a082930e145f1839f0a96077c29782e30b0e15fc30786130d3241e428e814909560c9417b8019068a093a03fc14d00fd00060008a2c81bb000406e4135800204d20dac0010d0506b600089c4834f00044f041a580022c520d0c001132506760008bb8833700045e04195800228620c9c00116f906260008bbc82fb0004562417380022aca0b7c001157905a60008a0482cf00045d3416580022e7a0b1c001164505460008b92829f00044fd414b80022e1a0a2c0011369050e0008a0c827f000459f413380022d32097c001168904a60008ae6822f000452341138002299a086c00114c1042e0008b048213000457e40f380022dda073c00114ad03960008b6481c300045db40d98002265a068c001171d03160008b6e81870ed41ee40b38496388a057cd17036236a200bc017194902b62988ee5003502ae14d8602809b37940268d62813f01bc1fc40938cd2407203fc53117c101ee00080d88093203c01440258002125406c40218f0e291200dc02d0246466c072801b090e00b4091801b0a8e13a42499165004a06fc0e281631e0e30d48cd80210a62123405b807b00fe077422e80cd1cda1a3426b84830c5a012404f838f01261af204fc0930e5e2a32049c1671005012600d849322ca00940df81c502c63c1c61a919b0042123405b807b08ba012203dcc1d021d0126016812309d201241c781ed0a62151c0ee8e6d0d1a135c241862d1d861af2024c98d132a17a470e4025805a048c0ee801b0a8e14c4783919b08ba14742538493070e009412a868b037611a4895848d04e90096012801b1e0e0e1c0168123015606ec23484e90159009604f801b09260e1c05581bb1e0e01ec8cd916502ca0124298802d024611a489584e9069a009430680928157006c055802d024613a424380ad82c6444a055c09f003642d48c8916500f60e1c783919b02ca012424980258a6200b409184e9069a0094243809383ba1cc4062847b06222b6c131896712d217a473e40258a62077432684870126009204fc48d003501ee00d802d024613a47e94021805a048c8b281c7037e03cc12a80210cd602cc408402184aa02bc061401b80f600b409181dd0a6e3c1c12a801b00421ea48c890b5013e09d2010c07b0042204433586ca804301ec00d91910ce209d200dc07b04aa0e1c29b802d024613ac00d87a9232242d4010401b805a048c275807b04aa1b2c33585f3075a204400d84a70cee3e9203dd16500f607140e4832d01ce014c78380cd069a034204fd03b1dfa058c063809e80f73c1c066807b00fe02ac025838f021902ae8b2807b037e071c0b2919b00923c1c1c381dd014203840098163018a02b402480ab1bc901ee0738053009214dc016812303ba01ec0ea829d02163cb4843407b805a048c8b2816501ce014c8cd80491e0e14dc0ee81c10212016c0858d39099a1324063801300f60c9a085c0011b962bf2084c0490539008601082dd0d15039e016812309d64594783810b005a048c07380b100b60424025410d80b601dc1d3875f00c61bfc083812e81cf3c1c8cd916502ca044c06384eb0a6e07740ea847501cd042e0e283ef01cf039c21a410980c6041c6f240f384aa1ea41c38537005a048c0ee9191216a0084289855681a3034403b838f074e1d7c37f80db00c603cc083c001087d03ce73e812f080639c206dc001166d03460008993173e1f6c57b40c384ea3c0c22840b980022e1c3428bac81671a2c2538677203502be05883f0815b) (ReplayFast.packedGroup 6 0xddc13541658a6200b488a8122811b007c001808d0ef9006e00b801b0396350209bc1811c39005e0c48121039605f40b286030036121c8348137002e38740c084791afe359c0928dea8313006c0b281cb02fa180c24a897b027238720c0ce15028a38220bec49300350596246801a826f006c05681c5026e3d2203ac0750295006e0948347069601ec00d81cb038a05940a58113045201ca0b2c07b00c60b4c0e58dea82bf044c088814a80eb1504349807482bb0fec2f840038816000a0acc40300050556200800282a70ffc001414587fa000a0a1c3e7000505062f78002827317a400140fd8c2e06da02ec05d01f904d68118972821b0e3c09c40c58862031202fc05f03cd042609080ac820b048400d40c9819241e207bc5311e9201043f34095812a1ada071c1b500c501260248db881c3110453440898112000a046c527031d020e041808c81bf1fcc78f40db83ae078406e4071839e01c206ccf7503460f7a068c07b00c103260f6852f00c1031614889cc8183000c1f58e12812301ec031408785ae04a203cc02302c501760d781e280a704347208112803f0f3c001400b8a8601e2004c3390d26150400f40038016021c0048003147e2cd418c8b1a80130024029805d1eda2ab4043c0c9001101761c0800921b21b1c02987111d923b3440a805d03e604144fa896519b61cbc8a9887b01ea05fc346862d171a32fc42e8af10d6602ec7d780e280bb014c3888ecd00ba04144c38a7716a1017624a800880a7002436382ed102a000c0bb800901ee36a2004c0530712014c00488150286000c51f80d102ae0e0403d90cb0766036407081090176035c0438ce319fe3cdc79d40538d8a00260ae81330702048440a81431e36042405d87e48007000c00480db0d8e458a004c0090006121c0b2400381b6124c59c80030c9e007603d84a0802b00547ac400380061b1c005c009164d000e78380cd2272185c24a8531221e466c0ee80091f322e744c680ad0282037427a8b5d2152024470d8ab50086007437e870b0e761f843f58de300062bd2004c00b06f228fc1d180c5026a02b41bb8009167203143618b1b13b20cfc699400b801204d41c7805300ba05144cc8ac70a8a304c5dd8b710016283c19f8c01074e163403a8cc7147e1d643ae817f0d1a18b4766870d17d603d465f8aff11ba3282005c0c5026a0e8c056800a80a7031414b8135018a0174077867300a61b0c6b740539672002600482d504a2193c3018c36801304d41c780c50012259c16c805d15f2305c0298a3f052e2a02004c00900bb121c0624009818a037c02e839d001228fc1eb8a8e8013037c09a838f018225740048ac0818304d406283a3221a037469d8f670009017606f813507463c240a980dd0e06001402e919312b9017606281351e12037c0a980dd0da21d6c389805d147e0e1c0238a8e80bb0e3c0f28c1700ba03020a9c135071e03141d180ad221a28fc4ae8c171581037e09a80df02a630e44b8415392fe014c5b440df8a8a0e3c1ce82fd0486037c3ac8ecd1d92370c100872f06de30520a2c493018904d624a80c48203121c06e40c580f604d40628e410201031603d81350746036401181450036050c1c788890eb23b24766815902fa29dc66d896522a61cbc062817f01ea18b43468cbf021202ec04383571a0d051651f807b026a3c7c3ad871306320672080d193031103ee75c8eb50d363aea06fcf1f1635030609081e5028901760cd8a3e80573b24766837912ca336c39791531872017409e868f0c5e054c1f180de801728fc2a2837903b206bc1c783a30a520cac005886f21260cd460c858d198e1d64349868f02be05547668ec9042600144b2854709d209fc02e80c10c120f8c080802b01bf0b8406f400b947e14a41bc838f065a002c1d480fb0e2205163398ea082630b6406b8b4081f7088c1dd897f040a2da2005c52906f207641c787590eb63b3476482130e26259466d911d1d4207ac060805d027a057c005880c81ef053487d8130811b25440ed8a5e810707ec4b6407183620372000c001028a053c0b0819480030004038810c80a70b64327838d074604840048a3f006e02b406e833f07561d647668cdb01060e343278009147e0b641d18121006e02b406e833f07561d647668cdb0a8a3b2489780530d2206044b280f701f61a3c8a9862f1872324c04688ed16d60f441e1408385b20cfc1d5875f0dc212dc37f87591d923b341c68009147e06045fb8087010622942a28965225e454c317868f08fe0d3a102c2691619057603d80d882a705740a981570a0d03b629480ec83fb07f40a58379021907f61bb837b0225041e083804a83f301f418a802083ef15e444a41f383ee01ea0f6c52f00f5079e2e4901683c708ac1128a5a82932c940ab814882b3050c068833102c9046608c82cd029501c60ac807083b7035c010419b8a522eca0a8c48902a214a40cd415186f230a40f5815102c2066a0e9c6d307ba01140e941c189923f020d8cda31a1a06c46dc41a38b6a06ea0c1c25f191505e619e8074827304e488e4149964a056c53c4117895205e202bc15b0d0a0cc41c683770a8a3c7c8508c050eb61d740b5870f0d22060c3a886df00620be406a85a500ad03263638388811b0bf41218b1b06ee0cc415e4021811a287c8c98a43148a1504064808d143e)) (q (ReplayFast.packedGroup 6 0x194c09985691ccd009e03385f70076054c04385ad04a203ac01385691d66162c3998f2501f9009e01d805900ce00c42fb808704a20274373803d035e0d54013808e813b17d40998067007617dc0a980870b5a169c2d482511e4a04947588e4b007a02740e48dac824b08f43298e4c81d7019c01d80310bee054c04385ad04a211f407587330e6e3c9437581250ad208f46c6803d035e4382092c03b0bee054c2d6825101fb08f472840eb88fa17dc01d8153010e0944075811b1b3103ae03385f500ff15a403f40678bee00ec0a98087050e16b41288e611c9208f43928ed90b163ab423e811b1b2d00ee0438287052216b42d38251007634746948d47025608f201ec5f709f100ee01d8287052217dc033803d1a56072427c8291050e15a4697406780760a442d685f70e4a458468f81c901fa13e201ec25122dd00ee0438287052216b42d385a90bee094401e803b01d604946a58d2d1aaa0dc487f8f7b0e4a33cc76c87a508fa355a01eccf919ee33d467d8067007a0dc487f872519ca3b643d2847d19f903ae097834d01d504be0438287052216b42d382511a3a34a46a3809d02571c9476c87d5020e352423e811b19d5041e3298607055e172431e40eb895a00ec0438287052216b42c9825101d60f643b3876f1db21b7404e8d1900ce173c3fc87a519ce11f469040eb8bee17d42238025094203ac14885ad1a3e03f62b48d2481d7111c2fa85f7004a12840438287052216b4128809d0e4a3b647ab80eb1a56019c3d28d4f025d03ae14382910bee15a427a84b91a5e019c1f64087852216ac2fa85f7010e11e407580fd020e1b2c1aa84f881fb17dc2d58291010e11e40758569020d03ae0758e76810f16b46e28287052216ac2d385a90bee164c128808706aa04d4095848701ba12542b280fd1ce634d40a98c65025a39e207ec0fd0112341209ac0870b4e16a42fa85f7027a0ebc01ac07b006a1282043c5f5026a021a09ec1b5012104d609a85691be904d62d68dc5050e0a442d585a70b5217dc2c9825102573a0c72b8e7f1a6239c401881531cee364409584771d0104be6768d2b1a3e43fc6a2412da15213d2092ce4f02a6348a091c02b165104662b48136822b09c40d44113868e0732067c329019d026e274809a8223345c70981531c35042e1bc802081eb055c03c408780f6042a03bc0f5056d00e603180d12272069404386c500b6041401c804b00ee0e3c1d387591d9203a403e403986ae00e46f2410b806e018a043cc0f034a204409980d103ca018c0fc8c9f010e04a42f5830b1bd9041e73a8e7b02a634da080c101034d03e6080813281d734c40a98e7081cf39f473881451ced02fe1b08fe6815700ac0b3402980521a747114099805237e434f8e1c812f026404b8c9d026606040438c9f00f902661818097812e048464e8061013202ac0b7807302960c6438882fb020d02ae04c812100c2058c195812e8133048403081050041014e09080ab09da13ac04c80bf000a018402980ab09da04842758099017e001403081fd00b601d405584ed024213ac04c80bf000a039c06382d905a604cc13b8bef0215039e09080610232031c16680e704ee064a063c111022502fe09080ab09d602642768303024206d4110812f0042018413b81628157009c05580bf01d604cc0438355018e067c7f240eb8606009a063c1330302090c04340bf89de02ae8ad8026813300b4091404d826a0262013c04d092600e40138235069a090c8cf80ab0ba6174410c40999a12343c0a28d0a809b00e401380a502660484030809900b60132052c2d9009501361a68243233e013414985f5190101960a08d0e8073019408340278072009c032c49302e900e60838027814a02fc090805b097209440e581c3038e06bc6da8da1027a031c34b84cd0d2a37dc01b8065004e062c6fe87050e123c9439b8fc51baa0a046e3803906e1031e0908171013102fe27780a5814e02840e581c3038e04842748109000a04542b285690ac2063c24380a5017e031c0928d8a818f35bc0758f37018e386c7e0851c817f02940908145032a049405f8d691b7603ac79b84bb018e109c01440bf84a20484817828f017e36cc87f8db0817f050c05f8dd521fe371a05fc1251ba202fc87f8d9c817f04f4090812d049202fc07c872517ea3b643fb8d5e832b05141288d731af63604817828f1aee35d48248edb0491063e05081150ac2159409084e9000a042405381c3090e048405290691afa36dc0928d6501d63cdc063851d038219ec74e4115831e045412c418f892608d20c4ca6905a229320c0c1a1034905d60ba82d305ae2cc20bacae905b22b7a09fc137009e112a09ac1351c16054c70b413582aa0564703412b841e172402f86070e661ce420a906481a7122c03140cf8f4e0c9a03fc3490d9500ae03f80dd005600944b983a3027e04240ba838f1e3e0ea44238b1d026a2b8c886818880572cec1d1802512e604fc03f80dd021200842948175118e1d643ad8ec90e2644cc18c8ea103d62cf458e80d3019e05342a384e900562a440cc8891039e0d4c00b402b9d9244cc2a28c130e5e454c015827f0d22080a03fcb3b071e04fc19f8c01004206040be8b1d02561d74386807f037904ae0128973067e04fc3688845026a2b8c095818985fa2a420c0c02512e60224246813e82fb) (ReplayFast.packedGroup 6 0xcc221851c801f003c8ad801300a6003c04d80a7069a067c249803b00ae00f42b380551c59015e007819f09d2121c029834d03a604da01ec46f09ae1edc1b64013801e00f405680530136029c274834d18fa0284243854d033e1384289830d08f20ee40098f3906d6032a02ac00f00aa067c274848700a60d340e98e0880ab067c029834d00ae0d040f7836d001e026c05384e918fa121c01e805920b602b402a8191011605ea02cc493001d015e029800f090e00f4121915b015a124c02ac13912f62d0400f8a79175e09a45bf4053801e13a4243803d033e014c1a38c3f06120754249915d00760fdc0368f691c7e2b6c0734053801e13a4243803d033e014c0ea8c7d1f6e457429880ad06fe1852029c00f007a0d2c2748deb0926012e0ba800a807b1254007c81500f6003a01dc603069a007401cc015047617ea010c34d00350056301801d1e05003e0318001006d002e031800b12ee003c4b7803b002a25040568021021625d4031919312aa1514195896d007225ac1ae86c312f500e68c989550a8a0bf416f89630d1a05e200ac03b007a2554007896f067e018c361897b18a225ac1c7800b12ee25d43568021070e25d4031852f035e459400a87310932012c4b686850071012e8cd81ab070e07741ce82e30206061c7e38114807b003c4b7838f067e018c4ba86ad052e008201dc00f12de002c4bb803b004225d401e8183128100f60ef80628077003c4b78063015a250401d8063091a0cfc8b183870f5217744ba8973003e3254748403b8f5244e42d7806303ba14bc00589770a8e1a2c85a8f4d08b6124c3154039867e037c09c8056801f0e5c1c083b700c5002e007896f001625b41c486c700c500d600e8602801f00d44b683a300c60b8c3499133100a1c8401c89551f1e250405683470042042c4ba8335021a0cf4007817f12c61c7c249810e8073018c88683c1128234ec0104035806a00e44a0403586ee018c01a8387008e30444aa40398016018c05680348017002c4a0915b00c5002e19c803900c63db4005895480730bcc0314035804209dc4ba40318606124c24b8000805b1b1c056400f8a820e3c761912e800712b40014001800201e40314001805a00040078085000100b60008e41023d003e063811e8003018400781fd0042018c02d8001012e012c1c783a50eb61c4c61481508003008400081771b420d5c016838f00622a4c0d680ed02e500c61588c29091202aa016c14b00e605bc18c85450e223b3417d87f101c9003e016800500c60414018816f072a15148b283130172016c7ac8efd006a00e48a282ab01fe1a3400780931f6a35fa018c063020a00b48b28f5100b605347ac813b006a00e40188173029e15142b64031871e0ddc1d387591d9a29dc0184035870e14dc313873080630e3c1bb83a70eba1b7c386864f152606b4342816b1942035438781b90d4a166404480810d22057480f818c805b00c4016803522ca0534720817303e2053a01ac07302de0d7c0b4403182be07f402d8e4100e900be07a8020803b00bc00e80bd005e00c40cb85a70b52410a018c5f70bea00bc00e85ad0b56169c7488e991cde32b47228251047a1c943ea8031051234fc0a98e951d2e11dc23787a71d3643bc32981328063396c0838e9b08ee11f4018402f8b4e16a42fa85f7005e15a401a402f8b4e16a42fa803b00a6125424380c904aa06ec36380ef00aa020c017803d00b100be02a85ab0bea17dc24a8487010603bc0178059821e35c2017c36506c200ba01ec289007901562fa85a90b5a1254243836506c216ac2fb805500b2043c017c723005d01666e282f11d0501562fa85a90b5a007402a836106c617dc144806b064100f61b28361007901561b2836101b60a2402a810f007b00f415f40559b563712029c5a70b5217d42fb80358d960e0401a403d88fa02fa01dc01d1bf100c674a8e5b1c8a43fc6c9402f9a1a0f140a98e14804f054c757401d8b4e0a44043803b003a009c0938d10804f007401d8027010e0a1c2d38477005e0acc1568e6a805f009c23c828708ee0b0401885f7005e009400f8982805f00bc2438495130100be031848b01e5007601d8031010e0a1c14885ad04a200746808d03047a3b6c08d401d80a600ec04385ad0bea17dc093802f1ba215a4069801c805f00ec043812700aa00c40298251047a00bc39281af1db200ec043828704a2046c6f185690079014e01d8027010e0a1c02981271bb2441c23b8e2080a7009c01d8031050e0a442d682511a02340c11e87251db2017c23b8d128077009c02c8053007611e404382871aee441c6c2405988f2169c6c140538062009c23c8087050e0a442d685a704a233a46738cef047a1c943ea8477020e33c201dc02708f2021c148911300a600f42b48d8a8063009c23c80870b5600c42408031004e021c14385ab0b4e38346eb910708ee383a017c02f0e960dc2018c2910b563422013c0310b56009c1e180870b4e16a42fa85f7026600d403d8381014a018a018c027052216ac6a18e9f0b4e16ac0138ea7004e16b42d58e470bea16ac04380270062094401783710e4a3b642c585cb1b2a11f47544031850e397c143807f1cb9009e04382870b5a169c2fa85f704a200ec0a9803100ce009c71e8e63047a1cb437580591cca399c2b4803d08fa06bc8708d8e80b3))) (q (q (ReplayFast.packedGroup 6 0x1514026806902722c3c64f80a6802f028c6b7400f83ca01ac0078017004e35ba00bc00f071a005c043802a802f0794035809f1add003e00b80930096003c1bc803900fd003e0f2800e802f0794050800f804e028c00380190a56003c3ff88050e261c840f48cdb029a005a007d0c1001e0012050c0a10245005e0bf8016814f026c03d8d0e81470374044805b1ace0094686408380b6368a03fc7110eb201fc041804c806300c40514015802a02f2050c38f010d00c602780a08017002c018826e8007000c005406d806201b2047c031011d004e009800a804b0094233404b804a00c402540a5806203e2051c0310312002a050c03101c2002a04fc0310262002a04cc02521c50226044800a812f00c40a4406980d2002a04ac4f70015024e01882350015022e423800a800b00940024087982e002a041cee9001501fe614800a80e70fa4005406380c601ca03ec025016901ee01280ba80eb03fc005407181ae002a035c02501dd019e0188a7880c300c455f405980622c9202bc03114d1014e0188a5880a300c4517404f85b2002a026c0311681012601b804583ea007a019c00b004a00cc0088f528053009401480048083345c02d8d0c8047008c02d8e1e8053002c012808903fe061468680291b7100ee012803a80170094005403b803a001201ccec901d1007e00f807a806b022c0604017802e073a010c031146d006640a8018802b008400a4033902a01f2000c0250002021a016c33102f9009e012822f12dd007601b800e803300944b9807d000e03bc1178d66802b00941ea4003867e0eac3af875d0efe1c3436f8089027206f400186a8801b007400c8025002a00346df81af017600b40138285035e02ec12880c108ee01bc44d8e2d1bc637d46e88e35096a35ba016c1af0032009400a800d005a010414180c0805b00b46df4019804a00346df8019003a06bc05d8291005900760068017020100660068025003202ec148801d006200e2016ce05036636a2013c021051602ea00ac00d008a024a006c00d000e00540188027015238b2013c00d00b2001c2f1802700662fa4096402782b201ea00ac04f020202bc6df400d802a015c75a800d1aa205540388eae801b003407d401580760f9401380150fea143a00ac03b006200940168049006a005475d402d806200b2024c005007f2054080403b8062025c757403589763702008c011007e020a017c15b02c2268200cc1bf002d001e02d803d0032001c02a8061006a03c402680490141006602a80610062180c017801d012e160402d8095063a00d40308110800f01840038031012e00f479e803500b60442003c061007600d4003801900932f44631815918b1006602c805b00ce018401d80190d6e1ad42d7846f00d600d47a680a3216e044c34540198f4e01641b383730032028a003c06100ce001a01dc05b006a018401d8d16806b070c01a401989a2006433d403b9c5a055470d4017806e005a00dc3791945005e00b801b0f4e0ca40108326802f00c400b8015004a00d440a84e10092001200bc017006a00f4061808a806b016c00bc037007a02ac00b8e270132030200bc01b002e047404f4017804a01440298815006200ec00d800500b2005c23b8049006a00dc0524017807632740288059102a005c0e8803722ba3174037850c80a3014403a40358862174c01a85fe80a300c401d801b00c2180c028841d03ee3d9403080c080a300ec03081c7102a005c116832721ba43c42c0857520a61a2c03f403b803602c41a680cf006202c401d8051069a074409b8edd0c09014640a80050162029c1948050814f02c405580a7018102ae018803a815300bc2ea8110814f00f404c40a5a0d204da027cc0300b201ac369804f08ca1164858851d0af202940a380670955029602781470fce4142006c03d001901c601e90050da601c2051c06308de1472003c03d000d028602c806b1f5611bc4604099885241a204bc5d5005d023e2e8802e80af354475a81591d4500ce70d8033028a05546a140339aa6054c75240279d46009c6a8402380b600c40118cd90066015c70e81591a19015e04b846f00ae318404786ab00de1344059409799b204da011c02f0baa0c74011402987963d4a011c05b00520314011402980b61aac2d38f030051024e01e83dc811b04e4046401b803602c4007401b8036028c007401b80ce006c049804103a202a404b84d9013202762ea8031005d025e0548097013700c43014097803602a4033813e8127009401b80b68123042c651406d80da00bc00a84da805b00bc00a8450800300b4000408fa25a0002045c1190001021e0b28000810703dc000408181b2000203fd11f000101f6084800080f70f140004047808e000203cc7ab000101d6887800080e70c7c000406d8a8e0002035c5610001019e274800080c71524000406189da000202fc6c70001016e2b4800080b3159400040578ac6000202ac52f0001014e2968000807b121c0004037891a0002019c3c3000100be301801d0bf5008e6868e1502a63822000c09100460c0c01181210001008e01b802306960e5c61980368047069c0d78033005e00cc0118ccb0242038c365838102660b5c78d81288067048407186cb00270dfc7cb81210d8a1b1c8cd85372066038c18a838701a207743bc81a700fa32a411081170a9a) (ReplayFast.packedGroup 4 0x20c6d44013801a004c0048a93002e0164001c04f006e000a00bc00d00260024549838f005a00dc0444013801a00245498aab02b600f455b80611e0e033401b808901190026042801300120052009c013002b464c002401384720cfc00987030372013c04b4009802206bc5328a5b00ba150434983390d0a00241ac91448027394c3854011806e022402081af007a079401281e5002e0794038802b004d003e01e804c801b00dc00780010202003c009800c801f004400c800f006e007401e8ca9000a2f3c03c400f806e0064008800f0112007c00e805f002a345a00ec1390039007e09c801f003b0074716401f807a027479e8023003e00840278a6280472994021804f19790086001801f14c5007609c805b1c39006600880370202001e09c8007007a3874713808f004638843298dea8023003c00880a5102a000400e80050032014c03a86d68033205400e80050002015c8608e41100e01643b182fd01160082008c00f035e0044014803701120cbc00c402980ae0cfc1c681af006e0224033802d00b2151404a805305fa006601480208023004c01b800d811206bc0208011006601f404c800d00de00f41c38081006a178c0478e9300b60062014c07b0136019200cc02900da3872007c037007a0794035800f102a0374044801700e2)) (q (ReplayFast.packedGroup 3 0xc002800d00c2001c4de4001800604040008009009e024400287591d9244cc01d4009801a01441bc80090eb61c4c039800e80130034005801a800b00fc001c0370006022402040038006001402a805f00c500160d7807b065e000e0048385000a011c01b800d000600f4004800515262adc1c2804480070034549803d000a00241c2800300920132002c00d001200440098a2500ae00540028541073e230c14f820b0ffa00c403b8a4c802b004c006801123262892009c0130022005c033804f0e06005200bc01323260014349823902d9004e00680111526000c0284009801a00440d780091526004c0bb8a23005e) (ReplayFast.packedGroup 0 0x63274000400380060402000c001006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27972 : (runProg 6 (evenMask 217) (s27972,get4 s27972 0) p27972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h22 h44 h60 h63 h64 h80 h86 h88 h91 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s27972 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z747 u16 16),(R Z5005 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1828,Z6078,Z1828,Z1828⟩,⟨(R Z2678 u124 124),(R (R Z7441 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z146,(R (R Z4196 u22 22) u86 86),Z146,Z146⟩,⟨Z1018,Z5198,Z1018,Z1018⟩,⟨(R u103 Z2022 103),Z6394,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z2950 60),(R (R Z7669 u44 44) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z317,Z4445,Z317,Z317⟩,⟨Z1353,Z5384,Z1353,Z1353⟩,⟨(R u45 Z2302 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3417⟩,⟨⟨Z513,Z4817,Z513,Z513⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5573,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2512 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3998,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z898,Z5059,Z898,Z898⟩,⟨(R u104 Z1855 104),Z6146,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u126 Z2762 126),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z175,(R (R Z4254 u22 22) u86 86),Z175,Z175⟩,⟨(R Z1065 u22 22),Z5226,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u104 Z2082 104),(R Z6478 u88 88),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u60 Z3067 60),(R Z7748 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z353,Z4555,Z353,Z353⟩,⟨(R u91 Z1407 91),(R (R Z5437 u22 22) u86 86),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u45 Z2330 45),Z6802,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3465⟩,⟨⟨(R u91 Z550 91),Z4904,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1593 93),Z5713,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4078,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z962 u27 27),(R (R Z5093 u22 22) u86 86),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6226,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2817,(R Z7506 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4328 u22 22) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),Z5268,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2212 u44 44),Z6578,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z421 1),(R (R Z4736 u22 22) u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u60 Z1433 60),(R (R Z5477 u22 22) u86 86),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6841 u44 44),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3524⟩,⟨⟨Z595,(R Z4930 u106 106),Z595,Z595⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5797 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z7382 u44 44) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4135,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z997,Z5122,Z997,Z997⟩,⟨(R u104 Z1961 104),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2868,(R Z7598 u44 44),Z2868,Z2868⟩⟩,⟨⟨Z282,(R (R Z4354 u22 22) u86 86),Z282,Z282⟩,⟨(R Z1278 u27 27),(R (R Z5317 u22 22) u86 86),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2239,(R (R Z6716 u16 16) u80 80),Z2239,Z2239⟩,Z3335⟩,⟨⟨Z478,Z4780,Z478,Z478⟩,⟨(R u93 Z1484 93),(R Z5535 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u104 Z2466 104),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3618⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4961 u22 22) u86 86),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1762 u106 106),Z6006,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2617 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3974,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z773 u80 80),(R Z5014 u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6094,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2693 49),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z159,Z4212,Z159,Z159⟩,⟨Z1025,(R (R Z5208 u22 22) u86 86),Z1025,Z1025⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6410,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u126 Z2990 126),(R (R Z7677 u64 64) u88 88),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z332,Z4516,Z332,Z332⟩,⟨Z1357,(R (R Z5418 u22 22) u86 86),Z1357,Z1357⟩,⟨(R u109 Z2313 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3428⟩,⟨⟨Z530,(R Z4831 u106 106),Z530,Z530⟩,⟨Z1553,Z5604,Z1553,Z1553⟩,⟨(R u113 Z2516 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3675⟩⟩,⟨⟨⟨Z35,Z4012,Z35,Z35⟩,⟨(R Z908 u22 22),(R Z5066 u106 106),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1859,(R Z6166 u64 64),Z1859,Z1859⟩,⟨(R u126 Z2777 126),(R (R Z7475 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z182,Z4276,Z182,Z182⟩,⟨(R Z1091 u86 86),Z5231,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u109 Z2122 109),Z6510,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7765 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z365,Z4576,Z365,Z365⟩,⟨(R u91 Z1411 91),(R (R Z5455 u22 22) u86 86),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u45 Z2336 45),Z6809,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3491⟩,⟨⟨(R u91 Z557 91),Z4908,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5721,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4087,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z972,(R (R Z5098 u22 22) u86 86),Z972,Z972⟩,⟨Z1931,Z6258,Z1931,Z1931⟩,⟨(R u103 Z2829 103),(R Z7532 u44 44),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4334 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1206,(R Z5278 u106 106),Z1206,Z1206⟩,⟨Z2220,Z6594,Z2220,Z2220⟩,Z3310⟩,⟨⟨(R u65 Z447 65),(R Z4744 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1444 91),(R (R Z5494 u22 22) u86 86),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6852,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3547⟩,⟨⟨Z607,(R (R Z4937 u22 22) u86 86),Z607,Z607⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5843 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4151,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1002,Z5144,Z1002,Z1002⟩,⟨(R u104 Z1966 104),(R (R Z6338 u16 16) u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2874 104),(R (R Z7617 u44 44) u64 64),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R Z294 u86 86),Z4377,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R Z5323 u22 22) u86 86),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2275,Z6735,Z2275,Z2275⟩,Z3353⟩,⟨⟨Z491,Z4795,Z491,Z491⟩,⟨(R u93 Z1489 93),Z5542,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u104 Z2478 104),(R (R Z6940 u16 16) u80 80),(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3633⟩,⟨⟨(R Z693 u16 16),Z4969,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1788 u39 39),(R Z6026 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u60 Z2645 60),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5022 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1847,(R (R Z6110 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u113 Z2720 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z163,(R Z4226 u106 106),Z163,Z163⟩,⟨Z1035,(R (R Z5213 u22 22) u86 86),Z1035,Z1035⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6430,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7696 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z340,(R Z4527 u106 106),Z340,Z340⟩,⟨(R u91 Z1391 91),(R (R (R Z5424 u22 22) u86 86) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2318 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3451⟩,⟨⟨(R u91 Z541 91),(R Z4852 u106 106),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u29 Z1567 29),Z5619,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R (R Z7111 u44 44) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4028,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z932 u86 86),(R (R Z5073 u22 22) u86 86),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u104 Z1863 104),(R Z6186 u88 88),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2791,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z187,(R (R Z4314 u22 22) u86 86),Z187,Z187⟩,⟨Z1157,Z5241,Z1157,Z1157⟩,⟨(R Z2158 u44 44),(R Z6542 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u126 (R Z3205 u125 125) 126),Z7788,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨Z380,Z4599,Z380,Z380⟩,⟨Z1425,(R (R Z5460 u22 22) u86 86),Z1425,Z1425⟩,⟨(R u109 Z2359 109),(R (R Z6822 u44 44) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3498⟩,⟨⟨Z567,(R Z4914 u106 106),Z567,Z567⟩,⟨(R (R Z1653 u80 80) u88 88),Z5739,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4103,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,Z5106,Z989,Z989⟩,⟨(R Z1946 u40 40),(R (R Z6298 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2841,(R Z7538 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z256,(R (R (R Z4344 u22 22) u86 86) u106 106),Z256,Z256⟩,⟨Z1211,(R Z5292 u106 106),Z1211,Z1211⟩,⟨Z2229,Z6658,Z2229,Z2229⟩,Z3319⟩,⟨⟨Z463,Z4755,Z463,Z463⟩,⟨Z1451,Z5511,Z1451,Z1451⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6868 u44 44) u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3564⟩,⟨⟨(R Z614 u80 80),Z4947,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1729,(R (R Z5970 u16 16) u80 80),Z1729,Z1729⟩,⟨(R u113 Z2602 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4163 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1006,Z5159,Z1006,Z1006⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z6354 u88 88),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u104 Z2883 104),(R (R Z7645 u44 44) u88 88),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4395 u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1322,Z5342,Z1322,Z1322⟩,⟨(R Z2290 u106 106),Z6744,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3373⟩,⟨⟨Z502,(R (R Z4803 u22 22) u86 86),Z502,Z502⟩,⟨(R u93 Z1494 93),Z5547,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2495 49),(R (R Z6975 u44 44) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3642⟩,⟨⟨Z714,Z4975,Z714,Z714⟩,⟨Z1799,(R (R Z6042 u16 16) u80 80),Z1799,Z1799⟩,⟨Z2651,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2651,Z2651⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3991 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5037 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u104 Z1851 104),Z6126,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2737,(R (R Z7459 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z167,Z4231,Z167,Z167⟩,⟨Z1039,(R (R Z5218 u22 22) u86 86),Z1039,Z1039⟩,⟨(R u104 Z2067 104),(R Z6458 u88 88),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7726 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u103 Z344 103),Z4534,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u91 Z1396 91),(R (R Z5432 u22 22) u86 86),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u109 Z2324 109),Z6793,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3460⟩,⟨⟨Z545,Z4864,Z545,Z545⟩,⟨(R u93 Z1581 93),(R Z5633 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),(R Z7144 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4062 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z957 u27 27),(R (R Z5088 u22 22) u86 86),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R Z1894 u39 39),(R Z6206 u44 44),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u63 Z2802 63),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z191,(R (R Z4319 u22 22) u86 86),Z191,Z191⟩,⟨Z1186,(R Z5261 u106 106),Z1186,Z1186⟩,⟨Z2189,Z6558,Z2189,Z2189⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7831 u44 44) u64 64),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4655 u106 106),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u60 Z1429 60),(R (R Z5469 u22 22) u86 86),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2382,Z6829,Z2382,Z2382⟩,Z3506⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4922 u22 22) u86 86),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5769 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4130 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z993,Z5111,Z993,Z993⟩,⟨(R u104 Z1951 104),(R (R Z6310 u16 16) u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7572 u88 88),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z265,(R (R Z4350 u22 22) u86 86),Z265,Z265⟩,⟨Z1221,Z5303,Z1221,Z1221⟩,⟨Z2235,Z6674,Z2235,Z2235⟩,Z3325⟩,⟨⟨Z472,Z4771,Z472,Z472⟩,⟨(R u29 Z1468 29),Z5516,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6886 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3614⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4956 u22 22) u86 86),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1737,Z5986,Z1737,Z1737⟩,⟨(R u113 Z2612 113),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4174,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1011,(R Z5174 u106 106),Z1011,Z1011⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z6374 u44 44),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u113 Z2927 113),(R Z7655 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z303,Z4407,Z303,Z303⟩,⟨Z1333,Z5373,Z1333,Z1333⟩,⟨(R (R Z2294 u106 106) u124 124),Z6755,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3384⟩,⟨⟨(R Z509 u106 106),(R (R Z4808 u22 22) u86 86),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1503 29),Z5555,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2508 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3651⟩,⟨⟨(R Z720 u80 80),Z4985,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1815,Z6058,Z1815,Z1815⟩,⟨Z2673,(R (R (R Z7437 u16 16) u44 44) u80 80),Z2673,Z2673⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z748 u16 16),Z5006,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1834,Z6082,Z1834,Z1834⟩,⟨(R Z2679 u124 124),(R (R Z7442 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z152,Z4202,Z152,Z152⟩,⟨Z1019,Z5199,Z1019,Z1019⟩,⟨(R u103 Z2029 103),(R Z6398 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u60 Z2961 60),(R (R Z7670 u44 44) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z323 u39 39),Z4451,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1354,(R Z5397 u106 106),Z1354,Z1354⟩,⟨(R u45 Z2303 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3422⟩,⟨⟨Z517,(R Z4819 u106 106),Z517,Z517⟩,⟨(R u93 Z1532 93),Z5599,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2513 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4006,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z904 u22 22),Z5060,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u104 Z1856 104),Z6150,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u126 Z2768 126),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z176,(R (R Z4256 u22 22) u86 86),Z176,Z176⟩,⟨(R u93 Z1082 93),(R Z5228 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2083,(R (R Z6490 u64 64) u88 88),Z2083,Z2083⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7753 u44 44) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z354,(R Z4563 u106 106),Z354,Z354⟩,⟨(R u91 Z1408 91),(R (R Z5438 u22 22) u86 86),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u45 Z2331 45),Z6803,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3467⟩,⟨⟨Z551,Z4905,Z551,Z551⟩,⟨Z1606,(R Z5718 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4079,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z967 91),(R (R (R Z5095 u22 22) u86 86) u106 106),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6238,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2819 103),(R (R Z7511 u64 64) u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4330 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),Z5271,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2215,Z6582,Z2215,Z2215⟩,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z434 65),Z4737,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1440 91),(R (R (R Z5488 u22 22) u86 86) u106 106),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2395 45),(R Z6847 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3540⟩,⟨⟨Z600,Z4931,Z600,Z600⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5798 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4146,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z999,Z5139,Z999,Z999⟩,⟨(R u104 Z1962 104),(R (R Z6326 u16 16) u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u104 Z2869 104),Z7600,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z284,(R (R Z4355 u22 22) u86 86),Z284,Z284⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z5318 u22 22) u86 86),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2240,(R Z6730 u64 64),Z2240,Z2240⟩,Z3339⟩,⟨⟨Z480,(R (R Z4784 u22 22) u86 86),Z480,Z480⟩,⟨(R u93 Z1485 93),Z5536,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u104 Z2469 104),(R (R Z6935 u16 16) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3619⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4962 u22 22) u86 86),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1763 u106 106),Z6010,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2628,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2628,Z2628⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3976,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z774 u80 80),Z5015,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6098 u64 64),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2694 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z160,Z4216,Z160,Z160⟩,⟨Z1029,(R (R Z5209 u22 22) u86 86),Z1029,Z1029⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6414,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7682 u88 88),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z334,Z4518,Z334,Z334⟩,⟨Z1358,(R (R Z5420 u22 22) u86 86),Z1358,Z1358⟩,⟨(R u109 Z2314 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3432⟩,⟨⟨(R Z536 u27 27),Z4833,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1555 29),(R Z5610 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4022 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z923,Z5067,Z923,Z923⟩,⟨Z1860,Z6170,Z1860,Z1860⟩,⟨(R Z2783 u86 86),(R (R Z7477 u16 16) u80 80),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z184,Z4289,Z184,Z184⟩,⟨Z1148,Z5236,Z1148,Z1148⟩,⟨(R Z2133 u106 106),Z6518,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u126 Z3195 126),(R Z7776 u44 44),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4595 u106 106),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u91 Z1412 91),(R (R (R Z5457 u22 22) u86 86) u106 106),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 Z2338 45),(R Z6811 u44 44),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3493⟩,⟨⟨(R u91 Z558 91),Z4910,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5732 u106 106),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R Z7235 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z979 91),Z5102,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1943,Z6270,Z1943,Z1943⟩,⟨(R u103 Z2832 103),Z7534,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z244,(R (R Z4335 u22 22) u86 86),Z244,Z244⟩,⟨Z1207,Z5279,Z1207,Z1207⟩,⟨Z2222,(R Z6630 u44 44),Z2222,Z2222⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z455,Z4747,Z455,Z455⟩,⟨(R u91 Z1445 91),(R (R Z5495 u22 22) u86 86),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2412 109),Z6853,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3550⟩,⟨⟨Z611,Z4939,Z611,Z611⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5954,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4152,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1003,(R Z5150 u106 106),Z1003,Z1003⟩,⟨Z1969,(R (R Z6342 u16 16) u80 80),Z1969,Z1969⟩,⟨Z2877,Z7623,Z2877,Z2877⟩⟩,⟨⟨Z295,Z4378,Z295,Z295⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5330,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2277,Z6739,Z2277,Z2277⟩,Z3357⟩,⟨⟨Z496,(R (R Z4799 u22 22) u86 86),Z496,Z496⟩,⟨(R u93 Z1490 93),(R Z5544 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2484 u80 80),(R (R Z6943 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3635⟩,⟨⟨(R Z694 u16 16),Z4970,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1789,Z6030,Z1789,Z1789⟩,⟨(R u60 Z2646 60),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3983,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5023,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1848,Z6114,Z1848,Z1848⟩,⟨(R u113 Z2726 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z164,(R Z4227 u106 106),Z164,Z164⟩,⟨(R Z1036 u88 88),(R (R (R Z5215 u22 22) u86 86) u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6434,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7699,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u103 Z341 103),Z4530,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u91 Z1393 91),(R (R Z5425 u22 22) u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u109 Z2319 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3452⟩,⟨⟨Z542,Z4854,Z542,Z542⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5620,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2522,(R Z7127 u64 64),Z2522,Z2522⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4030,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z933,Z5077,Z933,Z933⟩,⟨Z1864,Z6190,Z1864,Z1864⟩,⟨(R u63 Z2792 63),(R (R Z7484 u16 16) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z188,(R (R Z4316 u22 22) u86 86),Z188,Z188⟩,⟨Z1158,Z5242,Z1158,Z1158⟩,⟨(R Z2159 u44 44),Z6546,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7793 u64 64),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R u104 Z383 104),Z4603,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u60 Z1426 60),(R (R Z5464 u22 22) u86 86),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6823 u88 88),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3500⟩,⟨⟨Z568,Z4915,Z568,Z568⟩,⟨(R Z1654 u88 88),(R Z5754 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2555 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3761⟩⟩,⟨⟨⟨Z88,Z4104,Z88,Z88⟩,⟨Z990,(R Z5108 u106 106),Z990,Z990⟩,⟨(R Z1947 u40 40),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2844,(R (R Z7551 u44 44) u64 64),Z2844,Z2844⟩⟩,⟨⟨Z258,(R (R Z4346 u22 22) u86 86),Z258,Z258⟩,⟨Z1218,(R Z5293 u106 106),Z1218,Z1218⟩,⟨Z2230,Z6662,Z2230,Z2230⟩,Z3320⟩,⟨⟨Z465,(R Z4761 u106 106),Z465,Z465⟩,⟨Z1453,Z5512,Z1453,Z1453⟩,⟨Z2435,(R Z6873 u64 64),Z2435,Z2435⟩,Z3589⟩,⟨⟨Z615,(R (R Z4952 u22 22) u86 86),Z615,Z615⟩,⟨Z1730,Z5974,Z1730,Z1730⟩,⟨(R u113 Z2603 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4164 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1007,Z5161,Z1007,Z1007⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6358,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2893,(R Z7647 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z299 u86 86),Z4397,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1323,Z5347,Z1323,Z1323⟩,⟨(R (R Z2291 u106 106) u124 124),Z6745,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3375⟩,⟨⟨Z506,(R (R Z4804 u22 22) u86 86),Z506,Z506⟩,⟨(R u93 Z1496 93),(R Z5552 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2505 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3644⟩,⟨⟨Z715,Z4980,Z715,Z715⟩,⟨Z1800,Z6046,Z1800,Z1800⟩,⟨Z2660,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2660,Z2660⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3992 u22 22) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5038 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1852,Z6130,Z1852,Z1852⟩,⟨Z2746,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z172,Z4232,Z172,Z172⟩,⟨(R Z1040 u88 88),Z5222,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z2069 104),(R (R Z6466 u44 44) u88 88),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u60 Z3054 60),(R Z7729 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u103 Z345 103),Z4535,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u91 Z1401 91),(R (R Z5433 u22 22) u86 86),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u109 Z2326 109),(R Z6794 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3462⟩,⟨⟨(R u91 Z546 91),(R Z4869 u106 106),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1582 93),Z5639,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),(R (R Z7157 u44 44) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4064 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z958 u27 27),(R (R Z5089 u22 22) u86 86),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6210,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u63 Z2805 63),(R Z7489 u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z192,(R (R Z4320 u22 22) u86 86),Z192,Z192⟩,⟨Z1193,Z5262,Z1193,Z1193⟩,⟨Z2209,Z6562,Z2209,Z2209⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7832 u44 44) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z406,Z4679,Z406,Z406⟩,⟨Z1430,(R (R (R Z5474 u22 22) u86 86) u106 106),Z1430,Z1430⟩,⟨(R u45 Z2383 45),Z6830,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3508⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4923,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5770 u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2575,(R (R Z7301 u16 16) u80 80),Z2575,Z2575⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4131 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z994,Z5116,Z994,Z994⟩,⟨(R u104 Z1953 104),(R (R Z6313 u16 16) u80 80),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7587 u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4351 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1222 u22 22),(R (R Z5313 u22 22) u86 86),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2236,Z6678,Z2236,Z2236⟩,Z3327⟩,⟨⟨Z475,Z4773,Z475,Z475⟩,⟨(R u29 Z1473 29),Z5517,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6902 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3615⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4957 u22 22) u86 86),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1759 u106 106),Z5990,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2614 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4192,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1014,Z5179,Z1014,Z1014⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6378,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u113 Z2933 113),(R (R Z7659 u64 64) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z305,Z4426,Z305,Z305⟩,⟨Z1347,(R Z5375 u106 106),Z1347,Z1347⟩,⟨(R u45 Z2297 45),Z6759,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3385⟩,⟨⟨(R Z510 u106 106),(R (R Z4809 u22 22) u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1506 29),(R Z5566 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2509 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3652⟩,⟨⟨(R Z721 u80 80),Z4986,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1818,Z6062,Z1818,Z1818⟩,⟨(R Z2675 u124 124),(R (R Z7438 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z771 u80 80),Z5007,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1839 u40 40) u44 44),Z6086,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2680 u124 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z156,Z4210,Z156,Z156⟩,⟨Z1023,Z5202,Z1023,Z1023⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z6402 u88 88),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u60 Z2962 60),(R (R Z7671 u44 44) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z328,Z4514,Z328,Z328⟩,⟨Z1355,(R Z5398 u106 106),Z1355,Z1355⟩,⟨(R u45 Z2306 45),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3424⟩,⟨⟨Z519,Z4821,Z519,Z519⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5601 u106 106),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2514 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z906 u22 22),Z5062,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u104 Z1857 104),Z6154,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 Z2771 126),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z179,Z4273,Z179,Z179⟩,⟨(R u93 Z1083 93),Z5229,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2084 45),Z6494,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7758 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z356,Z4567,Z356,Z356⟩,⟨(R u91 Z1409 91),(R (R Z5439 u22 22) u86 86),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u45 Z2333 45),(R Z6805 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3488⟩,⟨⟨(R u91 Z554 91),(R (R Z4906 u22 22) u86 86),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1627 u16 16),Z5719,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2532 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4080,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z970 91),(R (R Z5096 u22 22) u86 86),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u109 Z1917 109),(R Z6246 u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2820,(R Z7521 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4332 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),Z5272,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2217,Z6586,Z2217,Z2217⟩,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z440 65),Z4738,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1441 91),(R (R (R Z5489 u22 22) u86 86) u106 106),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6849 u44 44),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3545⟩,⟨⟨Z605,Z4932,Z605,Z605⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5803,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4147,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1000,(R Z5141 u106 106),Z1000,Z1000⟩,⟨(R u104 Z1963 104),(R (R Z6330 u16 16) u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2871,Z7601,Z2871,Z2871⟩⟩,⟨⟨Z288,(R (R Z4356 u22 22) u86 86),Z288,Z288⟩,⟨(R u93 Z1286 93),(R (R Z5321 u22 22) u86 86),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2241,Z6731,Z2241,Z2241⟩,Z3351⟩,⟨⟨Z486,Z4785,Z486,Z486⟩,⟨(R u93 Z1486 93),Z5537,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u104 Z2472 104),(R (R Z6936 u16 16) u80 80),(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3620⟩,⟨⟨Z671,Z4966,Z671,Z671⟩,⟨Z1765,Z6014,Z1765,Z1765⟩,⟨(R u60 Z2633 60),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3978,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z776,Z5016,Z776,Z776⟩,⟨(R u104 Z1845 104),Z6102,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2708 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z161,Z4219,Z161,Z161⟩,⟨Z1030,(R (R Z5211 u22 22) u86 86),Z1030,Z1030⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z6422 u44 44),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2999,Z7688,Z2999,Z2999⟩⟩,⟨⟨(R u103 Z335 103),Z4519,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1359,(R (R Z5421 u22 22) u86 86),Z1359,Z1359⟩,⟨(R u109 Z2315 109),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3434⟩,⟨⟨(R Z538 u27 27),Z4849,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u29 Z1556 29),Z5611,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2518 113),Z7086,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4023 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z930 u86 86),Z5068,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u104 Z1861 104),Z6178,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2787,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z185,Z4298,Z185,Z185⟩,⟨Z1154,Z5237,Z1154,Z1154⟩,⟨Z2156,(R Z6530 u64 64),Z2156,Z2156⟩,⟨(R u126 Z3196 126),(R Z7778 u44 44),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4596 u106 106),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1413,(R (R Z5458 u22 22) u86 86),Z1413,Z1413⟩,⟨(R u109 Z2357 109),Z6815,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3495⟩,⟨⟨Z560,Z4911,Z560,Z560⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5733 u106 106),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z7260,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4095 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z980 91),Z5104,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1944,Z6278,Z1944,Z1944⟩,⟨(R Z2835 u127 127),Z7535,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z247,(R (R Z4336 u22 22) u86 86),Z247,Z247⟩,⟨Z1209,Z5280,Z1209,Z1209⟩,⟨Z2223,(R Z6638 u44 44),Z2223,Z2223⟩,Z3317⟩,⟨⟨Z459,(R (R Z4753 u22 22) u86 86),Z459,Z459⟩,⟨(R u91 Z1447 91),(R (R Z5499 u22 22) u86 86),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6863 u44 44),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3555⟩,⟨⟨(R Z612 u80 80),Z4941,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1712,Z5958,Z1712,Z1712⟩,⟨(R u49 Z2590 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4155,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1004,Z5151,Z1004,Z1004⟩,⟨Z1975,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1975,Z1975⟩,⟨(R u104 Z2878 104),(R (R Z7636 u44 44) u88 88),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R Z296 u86 86),Z4381,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1307,Z5336,Z1307,Z1307⟩,⟨Z2286,(R Z6741 u44 44),Z2286,Z2286⟩,Z3359⟩,⟨⟨Z497,(R (R Z4800 u22 22) u86 86),Z497,Z497⟩,⟨(R u93 Z1491 93),Z5545,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3639⟩,⟨⟨(R Z695 u16 16),(R Z4972 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1791 u39 39),Z6034,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2647,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2647,Z2647⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3984,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5025,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u104 Z1849 104),Z6118,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2731 u125 125),(R (R (R Z7454 u16 16) u44 44) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z165,(R Z4228 u106 106),Z165,Z165⟩,⟨(R Z1037 u88 88),(R (R Z5216 u22 22) u86 86),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z6450 u88 88),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u91 Z3041 91),(R Z7704 u64 64),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u103 Z342 103),Z4531,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u91 Z1394 91),(R (R Z5426 u22 22) u86 86),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2321 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3455⟩,⟨⟨Z543,Z4855,Z543,Z543⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5621,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2523 49),(R Z7136 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4034,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z934 u86 86),Z5083,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1868,Z6194,Z1868,Z1868⟩,⟨Z2794,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z189,(R (R Z4317 u22 22) u86 86),Z189,Z189⟩,⟨Z1167,Z5258,Z1167,Z1167⟩,⟨(R Z2160 u44 44),Z6550,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R Z7822 u44 44) u64 64),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4649 u106 106),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1427,(R (R (R Z5466 u22 22) u86 86) u106 106),Z1427,Z1427⟩,⟨(R u109 Z2364 109),(R Z6824 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3501⟩,⟨⟨Z573,Z4916,Z573,Z573⟩,⟨(R Z1655 u80 80),Z5755,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2556 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4123,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z991,Z5109,Z991,Z991⟩,⟨(R Z1948 u40 40),(R (R Z6306 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2847,(R Z7556 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z260,(R (R Z4348 u22 22) u86 86),Z260,Z260⟩,⟨Z1219,(R Z5294 u106 106),Z1219,Z1219⟩,⟨Z2231,Z6666,Z2231,Z2231⟩,Z3321⟩,⟨⟨Z466,(R (R Z4769 u22 22) u86 86),Z466,Z466⟩,⟨Z1456,(R Z5514 u106 106),Z1456,Z1456⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6875,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3591⟩,⟨⟨(R Z616 u80 80),(R (R Z4953 u22 22) u86 86),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1735,Z5978,Z1735,Z1735⟩,⟨(R u113 Z2604 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4167,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1008,(R Z5172 u106 106),Z1008,Z1008⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6362,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u49 Z2895 49),(R (R Z7651 u64 64) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z300,Z4400,Z300,Z300⟩,⟨Z1327,Z5363,Z1327,Z1327⟩,⟨(R (R Z2292 u106 106) u124 124),Z6750,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3378⟩,⟨⟨(R Z507 u106 106),(R (R (R Z4806 u22 22) u86 86) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5553,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2506 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3645⟩,⟨⟨(R Z718 u80 80),Z4981,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u103 Z1808 103),Z6050,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2667,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z2667,Z2667⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3994,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5043,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1853,Z6134,Z1853,Z1853⟩,⟨(R (R Z2756 u22 22) u62 62),(R (R (R Z7468 u16 16) u44 44) u80 80),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨Z173,Z4235,Z173,Z173⟩,⟨(R Z1041 u88 88),Z5224,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z2072 104),(R Z6470 u88 88),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u60 Z3056 60),(R Z7734 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u103 Z346 103),Z4536,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u91 Z1404 91),(R (R Z5434 u22 22) u86 86),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6797,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3463⟩,⟨⟨Z547,Z4871,Z547,Z547⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5708,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2528 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4066,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z959,(R (R Z5091 u22 22) u86 86),Z959,Z959⟩,⟨(R u109 Z1905 109),Z6214,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2810 u39 39),Z7492,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z193,(R (R Z4325 u22 22) u86 86),Z193,Z193⟩,⟨(R Z1195 u88 88),Z5263,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2210 u44 44),(R Z6566 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4733,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1431 60),(R (R Z5475 u22 22) u86 86),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6833,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3512⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4926,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5774,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4132 u22 22) u86 86),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z995,Z5117,Z995,Z995⟩,⟨(R u104 Z1954 104),(R (R Z6314 u16 16) u80 80),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7590 u44 44),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4352 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1224 u22 22),(R (R Z5314 u22 22) u86 86),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨Z2237,Z6690,Z2237,Z2237⟩,Z3328⟩,⟨⟨Z476,Z4774,Z476,Z476⟩,⟨(R u29 Z1475 29),Z5532,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R Z6932 u16 16) u80 80),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,Z3616⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4959 u22 22) u86 86) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1760 u106 106),Z5994,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2615 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3824⟩⟩,⟨⟨⟨Z139,(R (R Z4194 u22 22) u86 86),Z139,Z139⟩,⟨Z1015,(R (R Z5193 u22 22) u86 86),Z1015,Z1015⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6382,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R Z2942 u125 125),(R (R Z7667 u44 44) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z306,Z4427,Z306,Z306⟩,⟨Z1348,Z5377,Z1348,Z1348⟩,⟨(R u45 Z2298 45),Z6760,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3392⟩,⟨⟨(R Z511 u106 106),Z4815,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1527 93),(R Z5567 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3653⟩,⟨⟨Z722,Z4987,Z722,Z722⟩,⟨Z1821,Z6066,Z1821,Z1821⟩,⟨(R Z2676 u124 124),(R (R Z7439 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3886,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z772 u80 80),Z5008,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6090,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2682 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z158,Z4211,Z158,Z158⟩,⟨Z1024,Z5203,Z1024,Z1024⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6406,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u126 Z2979 126),(R (R (R Z7672 u44 44) u64 64) u88 88),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z331,Z4515,Z331,Z331⟩,⟨Z1356,Z5404,Z1356,Z1356⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6782 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3427⟩,⟨⟨Z525,Z4828,Z525,Z525⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5603,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2515 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4011,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,Z5064,Z907,Z907⟩,⟨Z1858,Z6158,Z1858,Z1858⟩,⟨(R u126 Z2774 126),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z181,Z4274,Z181,Z181⟩,⟨(R u93 Z1088 93),Z5230,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2121 109),Z6498,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7762 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z359,Z4568,Z359,Z359⟩,⟨(R u91 Z1410 91),(R (R Z5454 u22 22) u86 86),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2334 45),(R Z6806 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3489⟩,⟨⟨(R u91 Z555 91),Z4907,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5720,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4084,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z971 91),(R (R Z5097 u22 22) u86 86),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1924,Z6254,Z1924,Z1924⟩,⟨(R u103 Z2823 103),(R Z7530 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4333 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,Z5273,Z1200,Z1200⟩,⟨Z2219,Z6590,Z2219,Z2219⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z441 65),Z4740,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1442 91),(R (R (R Z5490 u22 22) u86 86) u106 106),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2409 109),Z6851,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3546⟩,⟨⟨Z606,Z4933,Z606,Z606⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5807,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1001,Z5143,Z1001,Z1001⟩,⟨(R u104 Z1965 104),(R (R Z6334 u16 16) u80 80),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u104 Z2872 104),(R Z7604 u64 64),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z291,Z4370,Z291,Z291⟩,⟨(R u93 Z1287 93),(R (R Z5322 u22 22) u86 86),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2273,Z6734,Z2273,Z2273⟩,Z3352⟩,⟨⟨Z488,Z4789,Z488,Z488⟩,⟨(R u93 Z1487 93),Z5538,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u104 Z2475 104),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3632⟩,⟨⟨(R Z692 u16 16),Z4968,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1774,Z6018,Z1774,Z1774⟩,⟨(R u60 Z2639 60),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3980,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5017,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1846,Z6106,Z1846,Z1846⟩,⟨(R u113 Z2714 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z162,Z4220,Z162,Z162⟩,⟨Z1031,(R (R Z5212 u22 22) u86 86),Z1031,Z1031⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6426,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7691,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4526 u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u91 Z1388 91),(R (R Z5422 u22 22) u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2317 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3437⟩,⟨⟨Z539,Z4850,Z539,Z539⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5612,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2519 113),Z7098,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4024 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z931 u86 86),Z5069,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u104 Z1862 104),Z6182,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u63 Z2789 63),(R (R Z7481 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z186,(R (R Z4313 u22 22) u86 86),Z186,Z186⟩,⟨Z1155,Z5238,Z1155,Z1155⟩,⟨(R Z2157 u44 44),Z6534,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3202 126),(R (R Z7781 u44 44) u64 64),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4597,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1424,(R (R Z5459 u22 22) u86 86),Z1424,Z1424⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6817 u64 64),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3496⟩,⟨⟨Z565,Z4912,Z565,Z565⟩,⟨Z1645,(R Z5734 u106 106),Z1645,Z1645⟩,⟨(R u113 Z2553 113),(R (R Z7277 u44 44) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4100,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z985,Z5105,Z985,Z985⟩,⟨(R Z1945 u40 40),(R (R Z6294 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2840,Z7536,Z2840,Z2840⟩⟩,⟨⟨Z249,(R (R (R Z4343 u22 22) u86 86) u106 106),Z249,Z249⟩,⟨Z1210,Z5281,Z1210,Z1210⟩,⟨Z2224,Z6654,Z2224,Z2224⟩,Z3318⟩,⟨⟨Z460,Z4754,Z460,Z460⟩,⟨Z1450,Z5510,Z1450,Z1450⟩,⟨(R u109 Z2421 109),(R Z6865 u44 44),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3560⟩,⟨⟨(R Z613 u80 80),Z4942,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1723,Z5962,Z1723,Z1723⟩,⟨(R u49 Z2591 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4156,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1005,(R Z5158 u106 106),Z1005,Z1005⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6350,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u104 Z2880 104),(R (R Z7642 u64 64) u88 88),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4394 u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1321,Z5341,Z1321,Z1321⟩,⟨(R (R Z2289 u106 106) u124 124),Z6743,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3372⟩,⟨⟨Z499,(R (R Z4802 u22 22) u86 86),Z499,Z499⟩,⟨(R u93 Z1493 93),Z5546,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2491 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3641⟩,⟨⟨Z696,Z4973,Z696,Z696⟩,⟨(R u103 Z1796 103),Z6038,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u60 Z2648 60),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3990 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5036 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u104 Z1850 104),(R Z6122 u88 88),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2734,(R (R Z7455 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z166,Z4229,Z166,Z166⟩,⟨(R Z1038 u88 88),(R (R Z5217 u22 22) u86 86),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R Z6454 u88 88),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u91 Z3045 91),(R (R Z7717 u44 44) u64 64),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z343,Z4532,Z343,Z343⟩,⟨(R u91 Z1395 91),(R (R Z5427 u22 22) u86 86),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2322 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3458⟩,⟨⟨(R u91 Z544 91),Z4863,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5632 u106 106),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2524 49),(R Z7138 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4061 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,Z5084,Z936,Z936⟩,⟨Z1871,Z6198,Z1871,Z1871⟩,⟨(R u63 Z2796 63),(R (R Z7486 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z190,(R (R Z4318 u22 22) u86 86),Z190,Z190⟩,⟨Z1172,Z5259,Z1172,Z1172⟩,⟨(R Z2162 u44 44),Z6554,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7829 u44 44) u64 64),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4651 u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u60 Z1428 60),(R (R Z5468 u22 22) u86 86),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z6828 u64 64) u88 88),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3505⟩,⟨⟨Z579,Z4917,Z579,Z579⟩,⟨(R (R Z1656 u80 80) u88 88),Z5756,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4124,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z992,Z5110,Z992,Z992⟩,⟨(R Z1950 u40 40),(R (R Z6309 u16 16) u80 80),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2853,(R (R Z7571 u44 44) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z262,(R (R Z4349 u22 22) u86 86),Z262,Z262⟩,⟨Z1220,Z5299,Z1220,Z1220⟩,⟨Z2232,(R Z6670 u64 64),Z2232,Z2232⟩,Z3323⟩,⟨⟨Z471,Z4770,Z471,Z471⟩,⟨(R Z1465 u124 124),Z5515,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z6878,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,Z3613⟩,⟨⟨(R Z617 u80 80),(R (R Z4955 u22 22) u86 86),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1736,(R Z5982 u88 88),Z1736,Z1736⟩,⟨(R u113 Z2605 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4171,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1009,(R Z5173 u106 106),Z1009,Z1009⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6366,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u113 Z2921 113),(R (R Z7653 u44 44) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z302,Z4405,Z302,Z302⟩,⟨Z1330,Z5368,Z1330,Z1330⟩,⟨(R Z2293 u124 124),Z6751,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3382⟩,⟨⟨(R Z508 u106 106),(R (R Z4807 u22 22) u86 86),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1501 29),Z5554,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3649⟩,⟨⟨(R Z719 u80 80),Z4982,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u103 Z1809 103),(R Z6054 u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2670,(R (R Z7435 u16 16) u80 80),Z2670,Z2670⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3995,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,(R (R Z5058 u22 22) u86 86),Z883,Z883⟩,⟨Z1854,(R Z6142 u44 44),Z1854,Z1854⟩,⟨(R Z2757 u22 22),(R (R (R Z7469 u16 16) u44 44) u80 80),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z174,Z4240,Z174,Z174⟩,⟨Z1042,Z5225,Z1042,Z1042⟩,⟨(R u104 Z2075 104),(R Z6474 u88 88),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u60 Z3061 60),(R Z7740 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z347,Z4539,Z347,Z347⟩,⟨(R u91 Z1406 91),(R (R (R Z5436 u22 22) u86 86) u106 106),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2329,(R Z6799 u44 44),Z2329,Z2329⟩,Z3464⟩,⟨⟨(R u91 Z548 91),(R Z4884 u106 106),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5712,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4070,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z960 u27 27),(R (R Z5092 u22 22) u86 86),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1906 109),Z6218,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2816 103),(R (R Z7505 u44 44) u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z194,(R (R Z4326 u22 22) u86 86),Z194,Z194⟩,⟨(R Z1196 u88 88),Z5264,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2211 u44 44),(R Z6574 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4734,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1432 60),(R (R Z5476 u22 22) u86 86),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2386 45),(R Z6838 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3521⟩,⟨⟨Z593,Z4928,Z593,Z593⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5796 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4134,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z996,Z5118,Z996,Z996⟩,⟨Z1960,(R (R (R Z6321 u16 16) u44 44) u80 80),Z1960,Z1960⟩,⟨Z2867,(R Z7596 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z275,(R (R Z4353 u22 22) u86 86),Z275,Z275⟩,⟨Z1254,(R (R Z5316 u22 22) u86 86),Z1254,Z1254⟩,⟨Z2238,(R Z6698 u64 64),Z2238,Z2238⟩,Z3333⟩,⟨⟨Z477,(R Z4777 u106 106),Z477,Z477⟩,⟨(R (R u29 Z1483 29) u61 61),Z5533,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R Z6933 u16 16) u80 80),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,Z3617⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4960 u22 22) u86 86),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1761,(R Z6002 u44 44),Z1761,Z1761⟩,⟨(R u113 Z2616 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3825⟩⟩,⟨⟨⟨Z141,(R (R Z4195 u22 22) u86 86),Z141,Z141⟩,⟨Z1017,Z5194,Z1017,Z1017⟩,⟨(R u103 Z2019 103),Z6386,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2946,(R (R Z7668 u44 44) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z308,Z4432,Z308,Z308⟩,⟨Z1349,Z5378,Z1349,Z1349⟩,⟨(R u45 Z2299 45),(R Z6763 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3395⟩,⟨⟨Z512,Z4816,Z512,Z512⟩,⟨(R u93 Z1529 93),(R Z5568 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3656⟩,⟨⟨Z724,Z5003,Z724,Z724⟩,⟨Z1822,(R Z6074 u44 44),Z1822,Z1822⟩,⟨Z2677,(R (R Z7440 u16 16) u80 80),Z2677,Z2677⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27972 ok27972)
