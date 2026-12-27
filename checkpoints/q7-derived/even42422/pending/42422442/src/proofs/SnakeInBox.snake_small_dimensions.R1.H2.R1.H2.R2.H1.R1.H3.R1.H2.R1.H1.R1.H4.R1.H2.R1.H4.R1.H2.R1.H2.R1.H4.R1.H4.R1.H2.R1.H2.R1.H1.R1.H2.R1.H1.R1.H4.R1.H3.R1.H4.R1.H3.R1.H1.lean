import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s30323 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 57349) (lf 57349)) (node (lf 59926403964965) (lf 112162266251316) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512009) (lf 1130512369127571492) (lf 13490512009) (lf 13490512009)) (node (lf 9076870068535266164902) (lf 9003056024455457079316) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2751537159) (lf 10469531676) (lf 2751537159) (lf 2751537159)) (node (lf 93091568025198314593222676) (lf 819741997224230942) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223437) (lf 140750777180230) (lf 6510223437) (lf 6510223437)) (node (lf 132507192090799) (lf 1153056755678101542) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1225023080049508360) (lf 864777994370547742) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12886417588) (lf 7896026214343152943150) (lf 12886417588) (lf 12886417588)) (node (lf 16577650899) (lf 7305649318299359805448) (lf 16577650899) (lf 16577650899)) (node (lf 1135041811574325428) (lf 1153055658985029712) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 999886538786652302) (lf 1135039055815114819) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047702584) (lf 1130538755527983112) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321425) (lf 1153022669072302092) (lf 15101321425) (lf 15101321425)) (lf 3482023))) (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 15906349229) (lf 116561118134336) (lf 15906349229) (lf 15906349229)) (node (lf 15772262603) (lf 1130511269750145062) (lf 15772262603) (lf 15772262603)) (node (lf 131957033566408) (lf 8707908120375079010326) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 11476787339) (lf 13423370312) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759956) (lf 9298113863140357341214) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556937) (lf 1130537662458789992) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107241) (lf 8707908139066776682552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108525670533) (lf 109964249595944) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564843) (lf 9298059833138968330294) (lf 1564843) (lf 1564843)) (node (lf 14363033800) (lf 9002839845076273135624) (lf 14363033800) (lf 14363033800)) (lf 7986913385)) (node (node (lf 1466531) (lf 10603528222) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 1062934733606715404) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 1153056753933271052) (lf 1892515) (lf 1892515)) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 11745419407) (lf 117661971955796) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082829) (lf 1130517868027969592) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930605) (lf 9002839860469435924516) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774704907278172292) (lf 16912769148) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669491) (lf 1008906378532012072) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 140753864188020) (lf 1744981) (lf 1744981)) (node (lf 141303419314385) (lf 9076734940747651481668) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 84023517546408279781031942) (lf 1008901984982138926) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8389107765) (lf 8855446079352376918102) (lf 8389107765) (lf 8389107765)) (node (lf 1728715) (lf 8707800026287440527368) (lf 1728715) (lf 1728715)) (lf 141304224719085)) (node (node (lf 88859811120685952352403462) (lf 12885426216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 1062934733740933134) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 1153011674090078222) (lf 7852564517) (lf 7852564517)) (lf 3457325))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 16107700396) (lf 864776894657396764) (lf 16107700396) (lf 16107700396)) (node (lf 8707854109071898132620) (lf 1130533261996294212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 1153055656032239652) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 783713206178758790) (lf 954848888547205148) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076626847213796245654) (lf 1008923970718318632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443482325) (lf 8559928836122088685576) (lf 16443482325) (lf 16443482325)) (node (lf 8389566579) (lf 1153049061244076102) (lf 8389566579) (lf 8389566579))) (node (node (lf 1286299) (lf 1135012667535679552) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 828747552714588168) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 1153056753664835592) (lf 15101305045) (lf 15101305045)) (lf 141304224555201)) (node (node (lf 57728185999397) (lf 123156845821996) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 1130537656821645332) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 1153035863346249742) (lf 7047274535) (lf 7047274535)) (lf 3227973)))) (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 11068532857727317475340) (lf 131953475846196) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455598217) (lf 1044925283906158628) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584161865) (lf 7674584207470803320854) (lf 7584161865) (lf 7584161865))) (node (node (lf 9195012228) (lf 13087522846) (lf 9195012228) (lf 9195012228)) (node (lf 134702322573477) (lf 7084324430306089467934) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965257) (lf 1062963871671484496) (lf 7583965257) (lf 7583965257)) (node (lf 1080995317913796782) (lf 1153029269094957112) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013707411) (lf 963857187447791646) (lf 12013707411) (lf 12013707411)) (node (lf 499739) (lf 9298167915131978907694) (lf 499739) (lf 499739)) (node (lf 14967038103) (lf 1153011673687425032) (lf 14967038103) (lf 14967038103)) (node (lf 7986896951) (lf 1153051262549065832) (lf 7986896951) (lf 7986896951))) (node (node (lf 253981) (lf 94568469331996) (lf 253981) (lf 253981)) (node (lf 17248559293) (lf 1130481581190922252) (lf 17248559293) (lf 17248559293)) (node (lf 17248821457) (lf 8560226075896518934540) (lf 17248821457) (lf 17248821457)) (lf 3211529))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 138551351017536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1130531060959739942) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 1153052356557783062) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167489035) (lf 14227767363) (lf 5167489035) (lf 5167489035)) (node (lf 1499191) (lf 1008900880973791272) (lf 1499191) (lf 1499191)) (node (lf 131955422757064) (lf 1071986464089030764) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419363561) (lf 1153051259327840312) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 954862087519248530) (lf 123156241842216) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466523) (lf 8265060184905422045248) (lf 1466523) (lf 1466523)) (node (lf 761931) (lf 7674728314962298044424) (lf 761931) (lf 761931)) (lf 206716105818216)) (node (node (lf 88255274414891845003001860) (lf 100066161770526) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 1130537656284774412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 7674521152677973508110) (lf 1990851) (lf 1990851)) (lf 3260709))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 16040452239) (lf 123159664394326) (lf 16040452239) (lf 16040452239)) (node (lf 121510062301381) (lf 1071957876786708536) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016382146554406048989228) (lf 8560181053094384680996) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7527046286980775231620) (lf 711654507528044572) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107859607) (lf 954873077803057192) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327672045589) (lf 6051162634893771505672) (lf 64327672045589) (lf 64327672045589)) (node (lf 9445818464107210014928) (lf 1153049061109858372) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 100615985488007) (lf 954862087988478004) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559221) (lf 138005084799003) (lf 12953559221) (lf 12953559221)) (node (lf 1663131) (lf 1153035862943596552) (lf 1663131) (lf 1663131)) (lf 9445872513900345131196)) (node (node (lf 819750800901554310) (lf 14362001448) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023060679) (lf 1130537656418992142) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 7674674275065304383502) (lf 15638241477) (lf 15638241477)) (lf 3391797))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (node (lf 16308936883) (lf 8264916049926136627228) (lf 16308936883) (lf 16308936883)) (node (lf 7449747527) (lf 140750642249755) (lf 7449747527) (lf 7449747527)) (node (lf 8855504637150434525356) (lf 8707691956389057855526) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95668115988614) (lf 1080949679992627228) (lf 95668115988614) (lf 95668115988614)) (node (lf 31339772813353) (lf 8264952087519248678956) (lf 31339772813353) (lf 31339772813353)) (node (lf 134705007206597) (lf 7305577260705321746440) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852433461) (lf 1153056757825585222) (lf 7852433461) (lf 7852433461))) (node (node (lf 1946329101) (lf 1080973874818842696) (lf 1946329101) (lf 1946329101)) (node (lf 4228309023) (lf 891797947497889800) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 8781289767206029213708) (lf 14832804045) (lf 14832804045)) (lf 141304157438144)) (node (node (lf 1400875) (lf 100067235512366) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1130494776001740822) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 1153051256509267982) (lf 7986798631) (lf 7986798631)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 11611234445) (lf 112162400469046) (lf 11611234445) (lf 11611234445)) (node (lf 15638077641) (lf 1071946881670430756) (lf 15638077641) (lf 15638077641)) (node (lf 108807456308923179341512744) (lf 1153029266813255702) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13422895238) (lf 11678277678) (lf 13422895238) (lf 13422895238)) (node (lf 134702859493557) (lf 7084333437505344225310) (lf 134702859493557) (lf 134702859493557)) (node (lf 925777) (lf 1130538760359821392) (lf 925777) (lf 925777)) (node (lf 1974385) (lf 9076689898154307928120) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 1080971123556745246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417835) (lf 9298023803242437673012) (lf 417835) (lf 417835)) (node (lf 118211661586583) (lf 8560036922513145774088) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896951) (lf 9076870070726705397868) (lf 7986896951) (lf 7986896951))) (node (node (lf 532509) (lf 105563585773596) (lf 532509) (lf 532509)) (node (lf 565315) (lf 1130504670935449612) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1153035863212032012) (lf 1892581) (lf 1892581)) (lf 3440913))) (node (node (node (lf 2483101701) (lf 3162467) (lf 2483101701) (lf 2483101701)) (node (lf 11142112669538808283150) (lf 123158724870216) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551661581) (lf 1130534359494672422) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 7305658340891777351716) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217805837) (lf 14362894422) (lf 42334217805837) (lf 42334217805837)) (node (lf 65425170161703) (lf 900818886352863272) (lf 65425170161703) (lf 65425170161703)) (node (lf 5839167571) (lf 1108015258624950299) (lf 5839167571) (lf 5839167571)) (node (lf 17248952559) (lf 7674737355146901635140) (lf 17248952559) (lf 17248952559))) (node (node (lf 47830836371475) (lf 864785697394393132) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056347) (lf 9298077857433082495048) (lf 2056347) (lf 2056347)) (node (lf 1827037) (lf 1153029265873731592) (lf 1827037) (lf 1827037)) (lf 2072827)) (node (node (lf 1026915284114751620) (lf 116558836432926) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 1130494775464869902) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 6789140487533087719438) (lf 1876069) (lf 1876069)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 12953444525) (lf 138553498501216) (lf 12953444525) (lf 12953444525)) (node (lf 130306155323533) (lf 140754334187576) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 9002947946860493013028) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3154370575) (lf 878296495806578716) (lf 3154370575) (lf 3154370575)) (node (lf 135801968418983) (lf 1135017065582231592) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544308438262509879316) (lf 8559919828922833928200) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13651122103080490516530) (lf 8707800060372300988486) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 819742003734659206) (lf 1135006073083625524) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685058221) (lf 1130481580922486792) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 9076842994153359736840) (lf 8389402717) (lf 8389402717)) (lf 7986864191)) (node (node (lf 8486322024707295297670) (lf 95669054717996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963880284776317062) (lf 1130494775867523092) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 1153022669206519822) (lf 15906676901) (lf 15906676901)) (lf 3391803))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 8929043885775664726162) (lf 8265006121918684200988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449665551) (lf 1130517868967493702) (lf 7449665551) (lf 7449665551)) (node (lf 1957999) (lf 8560226090190170095654) (lf 1957999) (lf 1957999))) (node (node (lf 5435940877) (lf 89620801191966) (lf 5435940877) (lf 5435940877)) (node (lf 35737953542185) (lf 7822338316140471222316) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426781003799) (lf 7305586267904576503816) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461525) (lf 9076843033735778336848) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 990895282651873428) (lf 963882476215304259) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516127) (lf 1044920334828765192) (lf 516127) (lf 516127)) (node (lf 14832738461) (lf 6789140486433576091660) (lf 14832738461) (lf 14832738461)) (lf 3162371)) (node (node (lf 11745468587) (lf 116559910174766) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 1130534358420930582) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 1153056754067488782) (lf 15638257863) (lf 15638257863)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 12684992677) (lf 131953610063926) (lf 12684992677) (lf 12684992677)) (node (lf 8560226109437932765320) (lf 140748495478820) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131957033582820) (lf 8560226081394077073430) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 80396297311661228071944203) (lf 12886237248) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 134702859460773) (lf 9297969747952281223198) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965261) (lf 1130533264412213352) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695761) (lf 8781587028970692018232) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10182981059645083369476) (lf 107213926793256) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548459) (lf 9298167918430513791028) (lf 1548459) (lf 1548459)) (node (lf 14430150857) (lf 7305739390291907379208) (lf 14430150857) (lf 14430150857)) (node (lf 135805928128694) (lf 1153056760375722092) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 319523) (lf 117658213859356) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 936833944040112140) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 9076861010750892507148) (lf 1876131) (lf 1876131)) (lf 3277079))) (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (node (lf 11745452199) (lf 117661435084876) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114947084) (lf 140754334040102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930667) (lf 1153012775078117412) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95118293049477) (lf 15033983072) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104703966975552176150) (lf 1135006070465789992) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16309215443) (lf 1130537662861443182) (lf 16309215443) (lf 16309215443)) (node (lf 16175177961) (lf 1153030369411907652) (lf 16175177961) (lf 16175177961))) (node (node (lf 10256777031044682629126) (lf 1080971124496269356) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575917) (lf 8855446073854818779212) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 9002902895471056437256) (lf 1810587) (lf 1810587)) (lf 1711436585663037532)) (node (node (lf 30239724216359) (lf 138549069316126) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172896167502018) (lf 1130512367651176462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 8560027918612425900046) (lf 7047258149) (lf 7047258149)) (lf 3424553))) (node (node (node (lf 1543577607) (lf 3375481) (lf 1543577607) (lf 1543577607)) (node (lf 12886327468) (lf 7084261378811794538524) (lf 12886327468) (lf 12886327468)) (node (lf 130306960629901) (lf 1130517868833275972) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091597) (lf 1153049058962374692) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3154239499) (lf 900805692213452828) (lf 3154239499) (lf 3154239499)) (node (lf 135801968320663) (lf 1080976068271767592) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443416787) (lf 1152998479547695112) (lf 16443416787) (lf 16443416787)) (node (lf 16577880275) (lf 1153035867104346182) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870386419851398) (lf 954868685058244672) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980091053) (lf 738675560167014408) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 9076861008551869251592) (lf 6241820701) (lf 6241820701)) (lf 25636487230)) (node (node (lf 31338833174537) (lf 109962706092076) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 1130517865612050452) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1153030365788028942) (lf 1892455) (lf 1892455)) (lf 3522881))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864341) (lf 8855446047466539712540) (lf 64325255864341) (lf 64325255864341)) (node (lf 1504262754050588686) (lf 1130533262130511942) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 909419) (lf 1153049059096592422) (lf 909419) (lf 909419))) (node (node (lf 106505) (lf 783713201077731358) (lf 106505) (lf 106505)) (node (lf 106115288719541) (lf 8855446056262632734764) (lf 106115288719541) (lf 106115288719541)) (node (lf 1540295949585891350) (lf 9076473698983914684424) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1135041812513980596) (lf 1153051260938453072) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 2080563215) (lf 1135019269370642508) (lf 2080563215) (lf 2080563215)) (node (lf 12819292335) (lf 1071941932593037320) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 7674593209172499939340) (lf 14967038111) (lf 14967038111)) (lf 3293443)) (node (node (lf 15772016811) (lf 138550143057966) (lf 15772016811) (lf 15772016811)) (node (lf 14027399367) (lf 1130494776941264932) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 8560226080294565445652) (lf 16040911015) (lf 16040911015)) (lf 3440973))))) (node (node (node (node (node (lf 155653) (lf 3490127) (lf 155653) (lf 155653)) (node (lf 59926403915789) (lf 116560312827956) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 936838887815544859) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 9076861015148939018260) (lf 1908841) (lf 1908841))) (node (node (lf 40134925950981) (lf 13087506460) (lf 40134925950981) (lf 40134925950981)) (node (lf 101716973740197) (lf 864777994169024542) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965261) (lf 140754334302278) (lf 7583965261) (lf 7583965261)) (node (lf 132507192058031) (lf 7305793459875714990136) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1204243) (lf 918821190502998046) (lf 1204243) (lf 1204243)) (node (lf 516157) (lf 8264961095818015064110) (lf 516157) (lf 516157)) (node (lf 14430134423) (lf 7674584199774221926408) (lf 14430134423) (lf 14430134423)) (node (lf 2023543) (lf 1153056758496673872) (lf 2023543) (lf 2023543))) (node (node (lf 999903581552459926) (lf 1135039060579942512) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575609) (lf 140747891343368) (lf 12953575609) (lf 12953575609)) (node (lf 17248821471) (lf 9076680866765797359628) (lf 17248821471) (lf 17248821471)) (lf 3547567))) (node (node (node (lf 1597579) (lf 3539291) (lf 1597579) (lf 1597579)) (node (lf 15906218125) (lf 117660629778496) (lf 15906218125) (lf 15906218125)) (node (lf 13758980235) (lf 1130512369261789222) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 1153049058022850582) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 13691543628) (lf 13624270987) (lf 13624270987)) (node (lf 9002839869819446395028) (lf 8855446048566051340318) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178579145) (lf 1130538761970434152) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363565) (lf 9003056044246666379320) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117110136348821) (lf 112155286634531) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564827) (lf 8265096208204882935862) (lf 1564827) (lf 1564827)) (node (lf 15034138824) (lf 9076626821371245559816) (lf 15034138824) (lf 15034138824)) (lf 7986913337)) (node (node (lf 1351717) (lf 94568603549726) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1130533258238197772) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 6051198666989325418510) (lf 1990891) (lf 1990891)) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 123159530176596) (lf 16040452263) (lf 16040452263)) (node (lf 130305886871749) (lf 1044936279022436408) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 1153022670682914852) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918820095354028164) (lf 16912449603) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105015777091751) (lf 1080963973643681832) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734814781461) (lf 140754334679156) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248952553) (lf 1153035866970128452) (lf 17248952553) (lf 17248952553))) (node (node (lf 100615985488019) (lf 1080971124630487086) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094009373) (lf 9298167937122211463254) (lf 4094009373) (lf 4094009373)) (node (lf 2056403) (lf 8781587002582412951560) (lf 2056403) (lf 2056403)) (lf 141304224719069)) (node (node (lf 100617059360903) (lf 13422362664) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 1130533258372415502) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 8560036925811680657422) (lf 6778560549) (lf 6778560549)) (lf 3457327))) (node (node (node (lf 2617434119) (lf 3375485) (lf 2617434119) (lf 2617434119)) (node (lf 3691421747) (lf 918820090991149084) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 1130534361507938372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 1153056755543883812) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86871016292486) (lf 963856087936163868) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653869361651826838) (lf 1080987063388209192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443416773) (lf 8707502788712033533960) (lf 16443416773) (lf 16443416773)) (node (lf 7852679253) (lf 9076861042636729712710) (lf 7852679253) (lf 7852679253))) (node (node (lf 1302683) (lf 918844280247222307) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 1130504670667014152) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 6051171644292049518604) (lf 15101305037) (lf 15101305037)) (lf 141303419248833)) (node (node (lf 57727112224777) (lf 131952938975276) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 1130538756333289492) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 8707908115977032499214) (lf 7449927751) (lf 7449927751)) (lf 3260741)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865973856059404) (lf 138550545711156) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15638012101) (lf 1130531060825522212) (lf 15638012101) (lf 15638012101)) (node (lf 7584161833) (lf 1153011674626949142) (lf 7584161833) (lf 7584161833))) (node (node (lf 109960357789828) (lf 1597480) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702322573461) (lf 8264916051025648255006) (lf 134702322573461) (lf 134702322573461)) (node (lf 663625) (lf 1130533262801600592) (lf 663625) (lf 663625)) (node (lf 131957436268718) (lf 7674737348549831868472) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 14161191059) (lf 1008895937332641822) (lf 14161191059) (lf 14161191059)) (node (lf 516147) (lf 7822239241346715402292) (lf 516147) (lf 516147)) (node (lf 16577650887) (lf 6789149491433807593480) (lf 16577650887) (lf 16577650887)) (node (lf 974935) (lf 1153052362060709992) (lf 974935) (lf 974935))) (node (node (lf 6509813789) (lf 95667980976156) (lf 6509813789) (lf 6509813789)) (node (lf 17248559289) (lf 1130484879725854732) (lf 17248559289) (lf 17248559289)) (node (lf 1153045214564942032) (lf 8707800028486463782924) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293449))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 112163608428616) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 1062940781927301158) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1153055655092715542) (lf 15906726091) (lf 15906726091))) (node (node (lf 3020136461) (lf 14228676692) (lf 3020136461) (lf 3020136461)) (node (lf 31339772698647) (lf 900815587817930792) (lf 31339772698647) (lf 31339772698647)) (node (lf 131956429430988) (lf 1130534364192292972) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192074449) (lf 9076870042139403075640) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954862087049461892) (lf 131952334995496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056371) (lf 9298113881832055013440) (lf 2056371) (lf 2056371)) (node (lf 761883) (lf 8560172030501967134728) (lf 761883) (lf 761883)) (lf 1693418338862825528)) (node (node (lf 88255274414894044026257412) (lf 105563719991326) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 140754333827084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 9076473702282449567758) (lf 1990819) (lf 1990819)) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 96218744414351) (lf 131955757547606) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 1130534360702631992) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824868412175078228012) (lf 8560226089090658467876) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 918828892453707908) (lf 89620666974236) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802102669479) (lf 963880277192015912) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 6124949611188743929864) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 9076861041537218084932) (lf 1990771) (lf 1990771))) (node (node (lf 118208171532423) (lf 954870335466537012) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 698134917183275016) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956932425629850) (lf 8707908112678497615880) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445872513900345000124)) (node (node (lf 1035927981531652258) (lf 15033172008) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127007083520135) (lf 1130538755930636302) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241445) (lf 8781478919489890746382) (lf 15638241445) (lf 15638241445)) (lf 3424565))) (node (node (node (lf 10134560903) (lf 3473789) (lf 10134560903) (lf 10134560903)) (node (lf 12282388627) (lf 7822230220953321111580) (lf 12282388627) (lf 12282388627)) (node (lf 5436399631) (lf 140750642962500) (lf 5436399631) (lf 5436399631)) (node (lf 9298240007368015970476) (lf 1153022670817132582) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 783713206178758790) (lf 1080971123422527516) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825655861) (lf 8264961094718503436332) (lf 3825655861) (lf 3825655861)) (node (lf 134704470204565) (lf 7674512142180183867400) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 8707908152260916215888) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 103914386137229) (lf 1135017065582231619) (lf 103914386137229) (lf 103914386137229)) (node (lf 516151) (lf 1130512367248523272) (lf 516151) (lf 516151)) (node (lf 16980353237) (lf 6789068428839538032652) (lf 16980353237) (lf 16980353237)) (lf 1157563658807279808)) (node (node (lf 3154485291) (lf 105564793733166) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 1130504671606538262) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 9076870019049658892302) (lf 6912794663) (lf 6912794663)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 15906218155) (lf 116560447045686) (lf 15906218155) (lf 15906218155)) (node (lf 14027399305) (lf 1130534359360454692) (lf 14027399305) (lf 14027399305)) (node (lf 132506789404873) (lf 7674737329858134196246) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13422895236) (lf 12080930868) (lf 13422895236) (lf 13422895236)) (node (lf 101716973625493) (lf 7379481342685233922078) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 140751448268880) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946281) (lf 1153030368606601272) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 1134993975838007326) (lf 1220629) (lf 1220629)) (node (lf 11584834534455200006170) (lf 8265060178308352278580) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 135804116066455) (lf 8707610875103090622472) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 1153052362329145452) (lf 7986667575) (lf 7986667575))) (node (node (lf 794653) (lf 109961632350236) (lf 794653) (lf 794653)) (node (lf 581699) (lf 882790748511567884) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 8707908114877520871436) (lf 1925349) (lf 1925349)) (lf 3195157))) (node (node (node (lf 4630585349) (lf 3195235) (lf 4630585349) (lf 4630585349)) (node (lf 11142328842320922066958) (lf 131954818023496) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827939109294114947140) (lf 1130537658029604902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 7674593222366639472676) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293049483) (lf 15033172003) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424633159703) (lf 918833285130780712) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430150867) (lf 1108015261108060268) (lf 14430150867) (lf 14430150867)) (node (lf 16175194321) (lf 8560181070686570725444) (lf 16175194321) (lf 16175194321))) (node (node (lf 47832446984211) (lf 900827139401121836) (lf 47832446984211) (lf 47832446984211)) (node (lf 9224227824150015983770) (lf 8265096220299510841420) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810643) (lf 7674737322161552801800) (lf 1810643) (lf 1810643)) (lf 2056435)) (node (node (lf 1026919682161262724) (lf 117658348077086) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377247941) (lf 828747553117241358) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 7231862345302922264590) (lf 7315726437) (lf 7315726437)) (lf 3260711))) (node (node (node (lf 7231862348606289805445) (lf 3506545) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16174669997) (lf 138554572243056) (lf 16174669997) (lf 16174669997)) (node (lf 130306960629957) (lf 891820488761327684) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 9076734923155465437220) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 253967) (lf 783715955829489692) (lf 253967) (lf 253967)) (node (lf 135801968418967) (lf 954875276826345512) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544308434414017740820) (lf 8707493781512778776584) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577896691) (lf 8781587036667273412678) (lf 16577896691) (lf 16577896691))) (node (node (lf 963857191810515078) (lf 963877534855512118) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685058205) (lf 698139315229851656) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 1153049057083326472) (lf 6510321693) (lf 6510321693)) (lf 25636552814)) (node (node (lf 31338833174565) (lf 98967589650476) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035937878814244998) (lf 1130504671472320532) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 8707745986390446866446) (lf 16443547845) (lf 16443547845)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 8265060165114212745244) (lf 1482805) (lf 1482805)) (node (lf 1504262754050588742) (lf 1044943975603830854) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 925807) (lf 8707800042780114944038) (lf 925807) (lf 925807))) (node (node (lf 122889) (lf 774708756708950046) (lf 122889) (lf 122889)) (node (lf 4362543157) (lf 8265060173910305767468) (lf 4362543157) (lf 4362543157)) (node (lf 65426780905495) (lf 7674521149379438624776) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 1153049061915164752) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 990895282651873420) (lf 1080976068271767619) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575607) (lf 1130531058946473992) (lf 12953575607) (lf 12953575607)) (node (lf 16980353181) (lf 7674584201973245181964) (lf 16980353181) (lf 16980353181)) (lf 3187075)) (node (node (lf 11611234443) (lf 117659421818926) (lf 11611234443) (lf 11611234443)) (node (lf 13490512069) (lf 140747891458070) (lf 13490512069) (lf 13490512069)) (node (lf 15638257831) (lf 7674584206371291693076) (lf 15638257831) (lf 15638257831)) (lf 3457353)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 11611185293) (lf 138550679928886) (lf 11611185293) (lf 11611185293)) (node (lf 1663051) (lf 140754334023716) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 8707800033984021921814) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9597722763) (lf 12885450816) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 7527136360068471586846) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 1071984265065775208) (lf 6510223433) (lf 6510223433)) (node (lf 1657386792662171728) (lf 9002947957855609290808) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 99516339626131) (lf 95668450738216) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548443) (lf 7379562420672666271798) (lf 1548443) (lf 1548443)) (node (lf 15101255881) (lf 7674674271766769500168) (lf 15101255881) (lf 15101255881)) (node (lf 1112522164304265398) (lf 1153056760509939822) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1351843) (lf 123155772080156) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 1130517865075179532) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 1153051256375050252) (lf 1925351) (lf 1925351)) (lf 3359007))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 11745452175) (lf 123158993305676) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114897932) (lf 1130511270958104632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722712141) (lf 7674674287159932289060) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 112710479093893) (lf 16107462768) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407757334) (lf 900819985864507432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134419) (lf 1130538762373087342) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347153) (lf 8560226106682844512324) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10256777044239291965458) (lf 1135014320024813612) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8389140541) (lf 9298167931624653324364) (lf 8389140541) (lf 8389140541)) (node (lf 1827019) (lf 9076689871766028861448) (lf 1827019) (lf 1827019)) (lf 1711436585663037500)) (node (node (lf 88859811120685952419553314) (lf 11543085096) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7822338331541218279556) (lf 1130517865209397262) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 8781388847497343172622) (lf 7315693637) (lf 7315693637)) (lf 3375405))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 16107552940) (lf 8264852999531353325596) (lf 16107552940) (lf 16107552940)) (node (lf 8707854109071898132676) (lf 1044942876092203076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091565) (lf 9076861023945032040484) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3154370575) (lf 900827138327379996) (lf 3154370575) (lf 3154370575)) (node (lf 7010591510958326464662) (lf 1135019264605519912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319301) (lf 6051171642093026263048) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 8707908146763358076998) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026205551422750854) (lf 954868679756505152) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091037) (lf 1130493675550572552) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 1153051256106614792) (lf 8389369933) (lf 8389369933)) (lf 210014640652350)) (node (node (lf 57728185999399) (lf 112161729380396) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453701) (lf 1130531059751780372) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 8560226076996030562318) (lf 7449944167) (lf 7449944167)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 64324987297813) (lf 9298167905236374257692) (lf 64324987297813) (lf 64324987297813)) (node (lf 1504262754050555918) (lf 1130534361642156102) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7449960495) (lf 9076861025044543668262) (lf 7449960495) (lf 7449960495))) (node (node (lf 5435924489) (lf 878297595452440606) (lf 5435924489) (lf 5435924489)) (node (lf 105565532897460) (lf 9298167914032467279916) (lf 105565532897460) (lf 105565532897460)) (node (lf 1540295949585793046) (lf 1153003977105915912) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 1135041812513849524) (lf 9003083079038570184784) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10551816850382935736334) (lf 963886881576763476) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292319) (lf 1130534357481406472) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 1153012773467504652) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 15771984011) (lf 100067638165556) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035271) (lf 828752501791981604) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 8707800032884510294036) (lf 16577781959) (lf 16577781959)) (lf 3457357))))) (node (node (node (node (node (lf 155655) (lf 3539279) (lf 155655) (lf 155655)) (node (lf 11068316684945203691532) (lf 117659824472116) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027399365) (lf 936838892849070116) (lf 14027399365) (lf 14027399365)) (node (lf 7584161895) (lf 1153052356423565332) (lf 7584161895) (lf 7584161895))) (node (node (lf 4899282953) (lf 10940039198) (lf 4899282953) (lf 4899282953)) (node (lf 101716973740181) (lf 1080950779504033822) (lf 101716973740181) (lf 101716973740181)) (node (lf 663629) (lf 1044949473161969744) (lf 663629) (lf 663629)) (node (lf 131957436268774) (lf 7674728341350577111096) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1543675923) (lf 918841536971112478) (lf 1543675923) (lf 1543675923)) (node (lf 499763) (lf 8265060175009817395246) (lf 499763) (lf 499763)) (node (lf 14967038151) (lf 8560027915313891016712) (lf 14967038151) (lf 14967038151)) (node (lf 974963) (lf 8781713156148537688168) (lf 974963) (lf 974963))) (node (node (lf 999903581552459918) (lf 86871887822876) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17248559295) (lf 140754333794312) (lf 17248559295) (lf 17248559295)) (node (lf 15101305041) (lf 1153029266142167052) (lf 15101305041) (lf 15101305041)) (lf 3383707))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 123158187999296) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772246155) (lf 1130517866820010022) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 9076861016248450646038) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 13690830915) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857884217955877012) (lf 9298167906335885885470) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132506252353741) (lf 140753058881640) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107217) (lf 1153049060304551992) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 810733704834072708) (lf 112163272884264) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056383) (lf 8265105215404137693238) (lf 2056383) (lf 2056383)) (node (lf 15034122440) (lf 1153022668803866632) (lf 15034122440) (lf 15034122440)) (lf 7986815033)) (node (node (lf 29140078370853) (lf 95668115193886) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943860034904130) (lf 1071941932861472780) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925315) (lf 6051207674188580175886) (lf 1925315) (lf 1925315)) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 12819226767) (lf 131955623329876) (lf 12819226767) (lf 12819226767)) (node (lf 112713566560397) (lf 1130531062167699512) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 7674728330355460833316) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891447050372) (lf 16913031292) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091735) (lf 1135007169977434152) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135158293) (lf 140754334695542) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175145169) (lf 8707908145663846449220) (lf 16175145169) (lf 16175145169))) (node (node (lf 118208171532435) (lf 864790095440904244) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107757) (lf 9298240000213807661152) (lf 8389107757) (lf 8389107757)) (node (lf 1728667) (lf 9002947931467330224136) (lf 1728667) (lf 1728667)) (lf 139104664527037)) (node (node (lf 127005875364007) (lf 13690830888) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839069255) (lf 1071941932995690510) (lf 5839069255) (lf 5839069255)) (node (lf 15906709733) (lf 1153012773601722382) (lf 15906709733) (lf 15906709733)) (lf 3522863))) (node (node (node (lf 4764917767) (lf 3391869) (lf 4764917767) (lf 4764917767)) (node (lf 12282405043) (lf 1008892084880736284) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 1130537660042870852) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167116) (lf 7674674288259443916838) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95667109314694) (lf 1008895937198424092) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653868811560468630) (lf 1135030259721961512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295802005) (lf 8781289765007005958152) (lf 14295802005) (lf 14295802005)) (node (lf 8389566549) (lf 1153051260267364422) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269907) (lf 918844280247222339) (lf 1269907) (lf 1269907)) (node (lf 532543) (lf 882790748243132424) (lf 532543) (lf 532543)) (node (lf 16980386013) (lf 6789041407241773760524) (lf 16980386013) (lf 16980386013)) (lf 141304157569248)) (node (node (lf 57728185999369) (lf 138550008840236) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 140747891441684) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 1153049057485979662) (lf 7449927719) (lf 7449927719)) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856010252) (lf 105565330604086) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13490495625) (lf 1062939682415673380) (lf 13490495625) (lf 13490495625)) (node (lf 62129453998121) (lf 1153012774138593302) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 109960357789828) (lf 11544059948) (lf 109960357789828) (lf 109960357789828)) (node (lf 103916265447589) (lf 9297933719155262193694) (lf 103916265447589) (lf 103916265447589)) (node (lf 7584096337) (lf 1130534362313244752) (lf 7584096337) (lf 7584096337)) (node (lf 131957436235950) (lf 8560181064089500958776) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12013723795) (lf 1080953531370700830) (lf 12013723795) (lf 12013723795)) (node (lf 516139) (lf 8264961099116549947444) (lf 516139) (lf 516139)) (node (lf 14430036119) (lf 7305658325498614562824) (lf 14430036119) (lf 14430036119)) (node (lf 974903) (lf 1153055660595642472) (lf 974903) (lf 974903))) (node (node (lf 532511) (lf 98966515908636) (lf 532511) (lf 532511)) (node (lf 1153027620231151800) (lf 1130494775330652172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 8781587004781436207116) (lf 843877) (lf 843877)) (lf 3326217))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 61026049810471) (lf 116561655005256) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 1130533259983028262) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1153056754604359702) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167620109) (lf 14362632278) (lf 5167620109) (lf 5167620109)) (node (lf 65424767508519) (lf 1008901980485435432) (lf 65424767508519) (lf 65424767508519)) (node (lf 131956429430984) (lf 1099008061853302892) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175194345) (lf 1153055657374416952) (lf 16175194345) (lf 16175194345))) (node (node (lf 954862087519248516) (lf 131954482479144) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1400987) (lf 8855446067257749012544) (lf 1400987) (lf 1400987)) (node (lf 680011) (lf 8707745983091911983112) (lf 680011) (lf 680011)) (lf 206716105818168)) (node (node (lf 810742502000967812) (lf 109961766567966) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747322053) (lf 738675560569667598) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 1153003977508569102) (lf 1597603) (lf 1597603)) (lf 3326245))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 138552827412566) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 1130537659237564472) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091627) (lf 8707800041680603316260) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 774708756574732316) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 1008916274136809512) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308438262509879364) (lf 6789032397843495747592) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986913395) (lf 1153051260133146692) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782210711) (lf 963877534721294388) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559197) (lf 1130480481410842632) (lf 12953559197) (lf 12953559197)) (node (lf 6510321749) (lf 8781695088973470040072) (lf 6510321749) (lf 6510321749)) (lf 9445872513899808129212)) (node (node (lf 1035923583015338118) (lf 16107044904) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044231) (lf 140747891392526) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443613413) (lf 9002839848374808018958) (lf 16443613413) (lf 16443613413)) (lf 3424567))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 16308953267) (lf 9297969746852769595420) (lf 16308953267) (lf 16308953267)) (node (lf 7449747471) (lf 140754334285892) (lf 7449747471) (lf 7449747471)) (node (lf 9298226494919463764140) (lf 7674737338654227218470) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1006739465) (lf 1134992876326379548) (lf 1006739465) (lf 1006739465)) (node (lf 4362543159) (lf 8265006130714777223212) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 8559955857719852957704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 8781695128555888640080) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 846763051944411276) (lf 1135017070347386952) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228243487) (lf 936833943771676680) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 8559955859918876213260) (lf 14832803997) (lf 14832803997)) (lf 141303352131776)) (node (node (lf 3154468875) (lf 109962840309806) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874249) (lf 1130517865746268182) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 1153052356020912142) (lf 16040927463) (lf 16040927463)) (lf 3260743)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 117659958689846) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 1130537657895387172) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 8560181045397803286550) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1138699) (lf 12080144436) (lf 1138699) (lf 1138699)) (node (lf 134702591025317) (lf 9297942726354516951070) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192781) (lf 140754334384208) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 8560226100085774745656) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46732801187861) (lf 1135014319085289502) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564861) (lf 8265096207105371308084) (lf 1564861) (lf 1564861)) (node (lf 9076798001593970114710) (lf 1153012773199069192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928259798) (lf 9076897092324469669996) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 794689) (lf 112160655638556) (lf 794689) (lf 794689)) (node (lf 614467) (lf 1130511268005314572) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 9003056020057410568204) (lf 1990885) (lf 1990885)) (lf 3277077))) (node (node (node (lf 2483134469) (lf 3228003) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594852366) (lf 138551887888456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344237589254090412032012) (lf 1130538757541249062) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 8560036937906308562980) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093899) (lf 15033720928) (lf 112710479093899) (lf 112710479093899)) (node (lf 93696104730989123407855654) (lf 954862082686615592) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309199059) (lf 1130538762238869612) (lf 16309199059) (lf 16309199059)) (node (lf 141303419347177) (lf 8707755023276515573828) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 47832447049751) (lf 918841537910636588) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 9298113888429124780108) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 8560181037701221892104) (lf 1810635) (lf 1810635)) (lf 2056427)) (node (node (lf 8412526040113556504708) (lf 123155906297886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 1130504671069667342) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 7305649321597894688782) (lf 7852597349) (lf 7852597349)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (node (lf 16174817455) (lf 711654505716105244) (lf 16174817455) (lf 16174817455)) (node (lf 121509793800333) (lf 1130512371275055172) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091621) (lf 1153035864822644772) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 385039) (lf 864780749122306076) (lf 385039) (lf 385039)) (node (lf 105015642742935) (lf 963882476215304232) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308438262509764628) (lf 8781280757807751200776) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16443662547) (lf 9002947965552190685254) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870386419851410) (lf 918839888039215168) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091061) (lf 1130484879457419272) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 8781713103371979554824) (lf 6241820749) (lf 6241820749)) (lf 210014640652350)) (node (node (lf 22542605918217) (lf 100067101294636) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 1130511268542185492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 1153029266276384782) (lf 16443547813) (lf 16443547813)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 31339638464533) (lf 9298113862040845713436) (lf 31339638464533) (lf 31339638464533)) (node (lf 1504246260973486094) (lf 1130531063107223622) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7584210991) (lf 1153035864956862502) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435940873) (lf 774706001822973982) (lf 5435940873) (lf 5435940873)) (node (lf 3825639465) (lf 8265096202707324796972) (lf 3825639465) (lf 3825639465)) (node (lf 1540295949585891398) (lf 8559964864919107715080) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 139104664330421) (lf 9003074071839315427408) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8117414155484147122316) (lf 1080976073842098252) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 1062934733338279944) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 8781388846397831544844) (lf 15101321431) (lf 15101321431)) (lf 3195139)) (node (node (lf 15772000427) (lf 123156980039726) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 140754333909014) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 7674737328758622568468) (lf 16577847527) (lf 16577847527)) (lf 3375437)))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 15906218149) (lf 109964048269376) (lf 15906218149) (lf 15906218149)) (node (lf 630859) (lf 828753601303609382) (lf 630859) (lf 630859)) (node (lf 128108541542600) (lf 9076734915458884042774) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476770955) (lf 13087801408) (lf 11476770955) (lf 11476770955)) (node (lf 6936804533563976614036) (lf 8265006123018195828766) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7583965257) (lf 1130534363923857512) (lf 7583965257) (lf 7583965257)) (node (lf 1657386792662138960) (lf 9076734934150581715000) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 117108525670547) (lf 100066497314856) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056381) (lf 7896071254737473241142) (lf 2056381) (lf 2056381)) (node (lf 15101239497) (lf 8560117987306438590472) (lf 15101239497) (lf 15101239497)) (node (lf 135805122822326) (lf 1153056760912593012) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1368227) (lf 131951865233436) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 1044920335097200652) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 9076870017950147264524) (lf 1990887) (lf 1990887)) (lf 3440927))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 131955086458956) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082885) (lf 1130512370469748792) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478765) (lf 8560118002699601379364) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112711552835717) (lf 16107044931) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957927) (lf 918834384642424872) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309182611) (lf 140754334629998) (lf 16309182611) (lf 16309182611)) (node (lf 17248952557) (lf 8707800059272789360708) (lf 17248952557) (lf 17248952557))) (node (node (lf 10256777044238822162438) (lf 819750800632234030) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074925) (lf 8855446078252865290324) (lf 4094074925) (lf 4094074925)) (node (lf 2056415) (lf 1153030365385375752) (lf 2056415) (lf 2056415)) (lf 1711436585662906428)) (node (node (lf 88859811084653856798556166) (lf 12080021544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 1044920335231418382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 9002749776382260445198) (lf 7315693605) (lf 7315693605)) (lf 3391789))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 131954281660588) (lf 8855148809891132719132) (lf 131954281660588) (lf 131954281660588)) (node (lf 8117504253868195217548) (lf 1130531062973005892) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057627309) (lf 1153051257985663012) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96217938911371) (lf 918820090991370268) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925158) (lf 1080980466318344232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112149942421) (lf 6124958618387998687240) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 9003056051943247773766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 237595) (lf 963875879145463872) (lf 237595) (lf 237595)) (node (lf 9298023808193998979228) (lf 747682759421771784) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6241755165) (lf 9076870015751124008968) (lf 6241755165) (lf 6241755165)) (lf 141304224686305)) (node (node (lf 57727112241161) (lf 116559775957036) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 1130533258775068692) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 8781587005880947834894) (lf 7986815079) (lf 7986815079)) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93091568025198314593337380) (lf 774706000279437342) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 1130537660177088582) (lf 1712209) (lf 1712209)) (node (lf 7449960495) (lf 1153051258119880742) (lf 7449960495) (lf 7449960495))) (node (node (lf 663565) (lf 810734798842003486) (lf 663565) (lf 663565)) (node (lf 12416630964) (lf 8264952088618760306734) (lf 12416630964) (lf 12416630964)) (node (lf 12618104419007622332438) (lf 6125057697579801018376) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1103514964915290292) (lf 9076870055333542608976) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 105014031999119) (lf 1135023665269669972) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 1098963530357309448) (lf 12819226783) (lf 12819226783)) (node (lf 6510321745) (lf 7674674273965792755724) (lf 6510321745) (lf 6510321745)) (lf 3416479)) (node (node (lf 8633859947400709554314) (lf 105565196386356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 1130504672546062372) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 1153035863748902932) (lf 16577781927) (lf 16577781927)) (lf 3359055))))) (node (node (node (node (node (lf 548871) (lf 3375445) (lf 548871) (lf 548871)) (node (lf 11068532865973856059428) (lf 123157382692916) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035269) (lf 1130517866685792292) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584161893) (lf 1153055654958497812) (lf 7584161893) (lf 7584161893))) (node (node (lf 9740205152082650513412) (lf 10603749406) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702591025331) (lf 6420241643651337650206) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510223433) (lf 1130531063778312272) (lf 6510223433) (lf 6510223433)) (node (lf 1080995317913796782) (lf 8560172056890246201400) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10134659219) (lf 954849988058832926) (lf 10134659219) (lf 10134659219)) (node (lf 499755) (lf 8855446057362144362542) (lf 499755) (lf 499755)) (node (lf 16577716439) (lf 8707601867903835865096) (lf 16577716439) (lf 16577716439)) (node (lf 7986896983) (lf 9076861061328427384936) (lf 7986896983) (lf 7986896983))) (node (node (lf 8191210140077751713934) (lf 10469310492) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559225) (lf 698136016963354636) (lf 12953559225) (lf 12953559225)) (node (lf 17248821469) (lf 1153030365653811212) (lf 17248821469) (lf 17248821469)) (lf 3178761))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 131954281152576) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 1044926383417786406) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960491) (lf 1153051257046138902) (lf 7449960491) (lf 7449960491))) (node (node (lf 1155085) (lf 14228414548) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424645268) (lf 900814488306286632) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132506252353737) (lf 140754334580840) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194349) (lf 9076861034940148318264) (lf 16175194349) (lf 16175194349))) (node (node (lf 954848892909928580) (lf 116561319460904) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466539) (lf 9298167919530025418806) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 7305793433487435923464) (lf 761939) (lf 761939)) (lf 7852597305)) (node (node (lf 88255274378863047984037892) (lf 98966650126366) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 1130534357749841932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925283) (lf 6789077437138304417806) (lf 1925283) (lf 1925283)) (lf 3227941))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (node (lf 16040583343) (lf 138552693194836) (lf 16040583343) (lf 16040583343)) (node (lf 130305886871693) (lf 1130533261190987832) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630630988) (lf 7674737337554715590692) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918828892453707914) (lf 734173611149213724) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135802505339063) (lf 918844280247222312) (lf 135802505339063) (lf 135802505339063)) (node (lf 51132995510293) (lf 5460866824533992112136) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248952529) (lf 9003056050843736145988) (lf 17248952529) (lf 17248952529))) (node (node (lf 118209782145171) (lf 900827139937992756) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107741) (lf 137997836312584) (lf 8389107741) (lf 8389107741)) (node (lf 2056395) (lf 9076734907762302648328) (lf 2056395) (lf 2056395)) (lf 9445872513900345131228)) (node (node (lf 127005875298439) (lf 14227767336) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217821732469624815622) (lf 1130534357884059662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 7305739393590442262542) (lf 16443580645) (lf 16443580645)) (lf 3375413))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (node (lf 12148170899) (lf 1080949679992406044) (lf 12148170899) (lf 12148170899)) (node (lf 5436432455) (lf 1130538759554515012) (lf 5436432455) (lf 5436432455)) (node (lf 9298240007368016167084) (lf 8560118003799113007142) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95668115988618) (lf 1080953531236483100) (lf 95668115988618) (lf 95668115988618)) (node (lf 1515577) (lf 7527082324569524437036) (lf 1515577) (lf 1515577)) (node (lf 16443416725) (lf 9076437670186895654920) (lf 16443416725) (lf 16443416725)) (node (lf 8389566517) (lf 1153052359779008582) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269899) (lf 918844288233209928) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 1130511267736879112) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 8707502790911056789516) (lf 15101304989) (lf 15101304989)) (lf 141304157569216)) (node (node (lf 10920940896786378424328) (lf 98967723868206) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729796874309) (lf 140754333892628) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 9076861011850404134926) (lf 7986798663) (lf 7986798663)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 11611234469) (lf 109963377180726) (lf 11611234469) (lf 11611234469)) (node (lf 128106595131529) (lf 1130533259848810532) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047028777) (lf 7674674279463350894614) (lf 7047028777) (lf 7047028777))) (node (node (lf 109960357789828) (lf 13087637548) (lf 109960357789828) (lf 109960357789828)) (node (lf 103916265447573) (lf 6715398556030482104350) (lf 103916265447573) (lf 103916265447573)) (node (lf 794705) (lf 1130537660848177232) (lf 794705) (lf 794705)) (node (lf 131407344877742) (lf 8781541992974418231352) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161207443) (lf 1080950779504255006) (lf 14161207443) (lf 14161207443)) (node (lf 516123) (lf 7822284277342989189172) (lf 516123) (lf 516123)) (node (lf 16577650839) (lf 7674593206973476683784) (lf 16577650839) (lf 16577650839)) (node (lf 7986667575) (lf 1153056760107286632) (lf 7986667575) (lf 7986667575))) (node (node (lf 794655) (lf 100066027552796) (lf 794655) (lf 794655)) (node (lf 1597507) (lf 828747552983023628) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 9002947933666353479692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391755))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 61026049777679) (lf 117661166649416) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 1071947981182058534) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 6789149506826970382372) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167751181) (lf 14362001475) (lf 5167751181) (lf 5167751181)) (node (lf 65424767508503) (lf 819754091852234792) (lf 65424767508503) (lf 65424767508503)) (node (lf 1080987069898653896) (lf 1130537662727225452) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363537) (lf 1153056756886061112) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1237015) (lf 138551552344104) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 8855355999663247949896) (lf 2056363) (lf 2056363)) (node (lf 1558296054108602394) (lf 9076680864566774104072) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 206716105719864)) (node (node (lf 1026919682631049378) (lf 112160789856286) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840344261) (lf 1130493675953225742) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 6125057700878335901710) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 131956428636256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301325) (lf 1130538758749208632) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057873101) (lf 8781587017975575740452) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2080497675) (lf 774704902311346204) (lf 2080497675) (lf 2080497675)) (node (lf 100617327796375) (lf 1080973869248479272) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544200348022960848916) (lf 7305541231908302716936) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986896947) (lf 8560226107782356140102) (lf 7986896947) (lf 7986896947))) (node (node (lf 118209782145159) (lf 1008905283517022260) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980123837) (lf 698136016694919176) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 9003056017858387312648) (lf 6510321741) (lf 6510321741)) (lf 9335178535360133824700)) (node (node (lf 1035927981061849222) (lf 16912449576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575462789314) (lf 140754333843470) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676933) (lf 9076626824669780443150) (lf 15906676933) (lf 15906676933)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (node (lf 16308920467) (lf 7896026204447548293148) (lf 16308920467) (lf 16308920467)) (node (lf 7449698375) (lf 936857584546742342) (lf 7449698375) (lf 7449698375)) (node (lf 9298240007367613317292) (lf 8560181054193896308774) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 122893) (lf 1135014318951071772) (lf 122893) (lf 122893)) (node (lf 3825655849) (lf 7527172396562072010796) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 9002677715489687502856) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 9003056057440805912656) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 990878240020267148) (lf 954875276826345507) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516143) (lf 1130517864806744072) (lf 516143) (lf 516143)) (node (lf 16980353229) (lf 1153003977374351372) (lf 16980353229) (lf 16980353229)) (lf 1157563658807279808)) (node (node (lf 7181033515) (lf 112161863598126) (lf 7181033515) (lf 7181033515)) (node (lf 12101532530700077023300) (lf 1130531059885998102) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577798375) (lf 1153055654555844622) (lf 16577798375) (lf 16577798375)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 130303739125901) (lf 123157516910646) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012041) (lf 1130538757407031332) (lf 15638012041) (lf 15638012041)) (node (lf 1080992019110461640) (lf 1153030366324899862) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1006739467) (lf 12215148598) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 7822230222052832739358) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 1062977065811017832) (lf 6510223437) (lf 6510223437)) (node (lf 62129856913489) (lf 8707800052675719594040) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182836931262867980292) (lf 94568939094056) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1548467) (lf 8265105214304626065460) (lf 1548467) (lf 1548467)) (node (lf 15101255893) (lf 7231952413996934955016) (lf 15101255893) (lf 15101255893)) (node (lf 135805928259766) (lf 1153055660864077932) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 303139) (lf 116558702215196) (lf 303139) (lf 303139)) (node (lf 680003) (lf 1130512367516958732) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 1153049057351761932) (lf 1876163) (lf 1876163)) (lf 3162391))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 116561923440716) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827885064449117683724) (lf 140748629696550) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 8707610890496253411364) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 15033172035) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855638) (lf 1008905279020367912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916691) (lf 140754334613612) (lf 14295916691) (lf 14295916691)) (node (lf 132507057856721) (lf 9076689904751377694788) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10256632915856606773254) (lf 1008900885470511148) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362575925) (lf 8265105227498765598796) (lf 4362575925) (lf 4362575925)) (node (lf 2056413) (lf 8707754990291166740488) (lf 2056413) (lf 2056413)) (lf 2072701)) (node (node (lf 1368103) (lf 131951999451166) (lf 1368103) (lf 1368103)) (node (lf 125907840311429) (lf 1130511268139532302) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258181) (lf 7674584203072756809742) (lf 7047258181) (lf 7047258181)) (lf 3326247))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (node (lf 16174817453) (lf 6420178592157042720796) (lf 16174817453) (lf 16174817453)) (node (lf 130305886822541) (lf 936856485035114564) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 8707908128071660404772) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2080497675) (lf 864776894858919964) (lf 2080497675) (lf 2080497675)) (node (lf 135802505322663) (lf 1008918473160097832) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916741) (lf 9002641686692668473352) (lf 14295916741) (lf 14295916741)) (node (lf 16443662515) (lf 9076734941847163109446) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870385950048390) (lf 918839882200670272) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12684992669) (lf 1130485978969063432) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 9003074032256896827400) (lf 8389369941) (lf 8389369941)) (lf 25636552766)) (node (node (lf 57727112241189) (lf 105564659515436) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 1130512368053829652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 7674737325460087685134) (lf 15369543845) (lf 15369543845)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864357) (lf 8265105201110486532124) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920481182422974478) (lf 1062958374113345606) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 7584210991) (lf 8707908129171172032550) (lf 7584210991) (lf 7584210991))) (node (node (lf 663567) (lf 783715955963707422) (lf 663567) (lf 663567)) (node (lf 4362543145) (lf 8265105209906579554348) (lf 4362543145) (lf 4362543145)) (node (lf 1540278906820018198) (lf 8707538817509052563464) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1135041812513980628) (lf 9076861048134287851600) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1302559) (lf 1135019264605519939) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 1130533257969762312) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 1153011673955860492) (lf 15101321375) (lf 15101321375)) (lf 3219847)) (node (node (lf 11745452171) (lf 131953073193006) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 747687708499165220) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 8560181044298291658772) (lf 16040911047) (lf 16040911047)) (lf 3391821)))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 12684992653) (lf 112163071557696) (lf 12684992653) (lf 12684992653)) (node (lf 614411) (lf 1130504672680280102) (lf 614411) (lf 614411)) (node (lf 131957033582792) (lf 1153035863883120662) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13624254603) (lf 13422362691) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759972) (lf 8265060166213724373022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7584096337) (lf 1099005862830047336) (lf 7584096337) (lf 7584096337)) (node (lf 1657386792527921232) (lf 1153035866164822072) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 99516339626117) (lf 109962102112296) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564851) (lf 8265006136212335362102) (lf 1564851) (lf 1564851)) (node (lf 15034138836) (lf 8707691939896383438856) (lf 15034138836) (lf 15034138836)) (lf 1112522164304265398)) (node (node (lf 1400995) (lf 138548935098396) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 1130531059214909452) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 1153052355886694412) (lf 1892547) (lf 1892547)) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 138552156323916) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323595) (lf 936849887965347896) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930637) (lf 8781478931584518651940) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552966797) (lf 16107724912) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957911) (lf 963870381587218472) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929188018558074372242) (lf 1130538762775740532) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175177937) (lf 8781587035567761784900) (lf 16175177937) (lf 16175177937))) (node (node (lf 10256777044239291965446) (lf 819750794189783086) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094074909) (lf 9298167936022699835476) (lf 4094074909) (lf 4094074909)) (node (lf 1826971) (lf 8560226073697495678984) (lf 1826971) (lf 1826971)) (lf 1711436585126035516)) (node (node (lf 88859811120682653817520134) (lf 12214255656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 1130531059349127182) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 9076536752677232869390) (lf 7852564549) (lf 7852564549)) (lf 3440941))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 16107700398) (lf 810733698323644444) (lf 16107700398) (lf 16107700398)) (node (lf 8707800064226900869260) (lf 1062957274601717828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 1153052357497307172) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938911367) (lf 918841536836894748) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651925142) (lf 1135023662652096552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319253) (lf 6789041405042750504968) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 9076843028238220197958) (lf 2007157) (lf 2007157))) (node (node (lf 253979) (lf 1080969471201927232) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 1130494775062216712) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1153055654153191432) (lf 8389369885) (lf 8389369885)) (lf 141304224686273)) (node (node (lf 31338833158153) (lf 117659287601196) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 1130534358286712852) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 9076734911060837531662) (lf 7047274567) (lf 7047274567)) (lf 3195205))) (node (node (node (lf 1122313) (lf 10940022812) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 783713199668396062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448841) (lf 1130538759688732742) (lf 5436448841) (lf 5436448841)) (node (lf 909359) (lf 9076870032243798425638) (lf 909359) (lf 909359))) (node (node (lf 663561) (lf 864780749256523806) (lf 663561) (lf 663561)) (node (lf 12886417590) (lf 7527091332868290822190) (lf 12886417590) (lf 12886417590)) (node (lf 14430134471) (lf 6789140484234552836104) (lf 14430134471) (lf 14430134471)) (node (lf 9298262528114529304756) (lf 1153052360450097232) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 855771350710796430) (lf 1135024762163740739) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 1130537656016338952) (lf 1581121) (lf 1581121)) (node (lf 193520556802128) (lf 8560117989505461846028) (lf 193520556802128) (lf 193520556802128)) (lf 3449251)) (node (node (lf 1417261) (lf 109963242962996) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 891802896575283236) (lf 15638012103) (lf 15638012103)) (node (lf 15503777959) (lf 8707908119275567382548) (lf 15503777959) (lf 15503777959)) (lf 3408207))))))
set_option maxRecDepth 524288 in
private def p30323 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x431624f85511e713e0e2488f82a187026c06050c18da61be285fc5d30df1061618d83150aee061285ec2c705820cca85dc0af1b1507461bd837d03a142e6513818d136d3ce63208f38a16f226485ac18d110942ce3398f38a1630de416d50af9d2a3a643498e96a15b20ec42f90ab8f5e03540de50a98fee219c3ff50a7831e2692843c7d310811ef684387bc9cdb177c2f08e6c834f065c01a8203034d4296083812aa147026c07250a18136038284fc09b01891c7639887688e331c642ce871ca10f219c43a4f6582c63d942a5508182c614c4840411d823a421a84eca4f2137063c4db50998bfa074284bc99d031226da84ac6750932405a849c0e503e6026c1145091916a065444c5089a02a4222847c2b7211b21dc3e6c85d0f99422e1cc85d3078215b42758170a113266c0c489b4a10f15b40b85083a10642160ca818f1355420e4da818d14494206072818482e705840b9507f86ea1a1a809d01320fb06540c98990a0f741ec0c68191130941ee4c88189135541e60c8899ea0ef026c061507582ce058406150738136038a838c19f03e600a2837c5ed0d0941b615681bea0d7006c2d75069848617e4344506786f6055a832c5f70d09418e1c98067078d418612480e8a0bf0994199505d81fe03e46c4505b81ee338282cc04f024d415e0ce85f90b5d41563458786a0a7043c28184bea0a31a2c41d487190e221cc403504f8032007c071504d991e1c84648504b87da0f845b550498dca2f82823c4cd208b21a4405c85d1015410e1cc840d008a0efa820c5af0e661b642a5503f872606643d787e9037e1c3c1e3503d8816185a551ca7903122a8a81dc5ed0c3140e624689caa06f0d8c1c0485b90d21cb43bfc77f10b540d61c883a8a0671e8c818c85f0fd140be29c854908b940b61568abaa057065c0d350298322289a813c06b011540967a98a1ca03f1ccc80f5023872216dc1f383a8a043084c199501f8daa152a80ec2750b7200e40d4501b8dea1d2a065c107024d031e063800f01951bc637886ed0b5d4066385875288770d14322873e8307058c0c14437886e14a421d50178ab618fc79c50158326063c4c2501393360644512474d8ade1d32808c48d0ce63bfa096c7310e961d3436985cd0b5d04a609480110259403e0cd80430baa0a540d9409381260034048500d80d60242805c04f07751dde00587770ee9402604f84410189401e7978826a00b067416481cea00716e40d34fd987363f62800c4e70a3d13a628583d489b7136c274854a9fff06742f981cc9ffb0b647f0426d84da0cca7fdc56908c13fe613282dc9fef013c0954ff5803e054a7f9c10702ad3f761cd8fdc9fe30e640cd805100513fbe259854a9fdb0a2414c83329fd721843c94fe9978e2f142a54fe78bae01441de4fe5904a1f927f1c6c504bd1e9643087a49fc31b4c38d4fdf84e60bea7eec50d07f20f421fdc3fb1fb717c47e84fd98a1a0fe41ea4fd782120cca3d6c50b0e351dee3bd87ac814b059c052423f847e08e41994fd58146038a7e9c39b07a13f461cd83d29e930e6c7e848019e9220027e8c5ff07a53f3e2fe81ce9f9b06740e84f218ace3c827e5c121023a00a27e4c5a30df10f5e1cd83d69f8f0e6c2ff83d69f5705847d54fc5833a17fc0e84fc38ac6128422e47958f2a04627d4c1611f511ff643987fc9f831f8c42bc8490f29211642b88449f7f158c22e4fbd8aca0d547ddc7310e993ee643087de9f6f17fc0e74fb5908a215c3f0480f90e6203a3c0c78110013ece43387bc9f633cd44144faf901e21cc4314817905e205a7d6c77f10253e9e0b08fa69f5715c47d4c34d02e53c8e2b88f229e4f3c9c3ee4fa78ae63e827d2c7df10c220f27d1c16302ce038a7d0c35b02e53e7e37383410e793e7631486669f371c347c84f999f0a1a6a7cbc7cb10ba21a27cac5f50d093e4e2f786168c43164438b461f8c3e16443104f918c163e227c7c59d0b461a127c6c5910b261a127c5c5f50e2d3e263398f7d1f0f1a747c2c87110e6212a7c1c6731eb51e163c288710eb13d6e1a1864110d61a6c427c781109d0d0e1a18f5a9f031d5c7bfcf2f10c53df633987529ed30cfc7b44f7b85ca3de6193824e9eef02ec0b94f75833e06841994f738f5e217c3ee4f718846152a7b7c73106b2198c3a74f6d8c161a727b5c07101c53da62af86e70e79219643283809ecf037c0c24f65821e060a3e4c8670f913d8e1ce839f0a953d8625884d09ebf12c427c4f379e6e1a7a7aec64104153d6e2af86410e7d3d661328f2b83e20d4419948659e6a1f5a3bec3450c821a6c425884d0f0a1df43fe88651e553d5e17989fe9eab1e1440784f89ea706444c94f5182e605bc1a9812a9e9f157c39e4f4d8b8e185a3ecc5d3077d1a363d1868b90be1eba074c68b0b361a32073c0e7002e03a23c1c7830fb11f163c187c49e971e1443888308eab19d43868754906319cc38687528ee71dcc418858e9e93214443c4f478eb23d1611a8f4390f21f0e42887c29e8319cc3ac4f3f8cee1d6279ec10700513cee0b181849e731a6c39f8f37909a3cd643388649e6701a4071479b90e61e6a798c87b0f3f20bc3cf4f2f90e621c2796c87110f21e143c0886310023cae39f8f298a5211e2793c85f10613c9643888730fa93c8e0b080bf1e430d5c0b9417182c205c278fc42108b5) (ReplayFast.packedGroup 6 0x70419987b10f6e0e1c43087d304c220cc3f886b9078e456c726518b8bd60e4c0cc82b309e643ec3f787ed104a21243da8799038204fc11581772141451e8a38e46a30f09540725147a2d239342f781d91c76301c6029147230e0e1c1c190a304760ccc36d8716a28f026c6038c0505520b041638f73228e0e1c199823b01c9451e2f785eb072606648a35189820a04f28c3c1d91c760bfc154830104ca17ac1c98199180e30142f79169058e39347b9914784b208ac0e087b10f6e21843e988330fe244a48a383c6a30309cc14782911be639442658105023145c68b881cca25744ac02d8057230238ca8bdc0f91ae545361ff915ca25745ec723914d2256394c8b98e33230e460c70451878bd2066415990e9037d46163c38086a30717c41cd9182a29b17c41cd80332299460e1ff90eea30336dc8bfc2411ffd45f62cf85a1005145ee02e912b1ca645cc71991751c12444c8958e5300ba45cc71985e722ef03cc07c8db71ae6026c8bb8086a2f30afc199517783321e2c41287b5037a08ac072517587260acc87d9139223b44743f751739ffe45c6120916f81e636da895c5ef2256454e2e29166a28b115c1de512ba25645ba22ac455088a152a895d1451c66016c726912f010e1e2c89588250552454a8a2d14522df391c274c39b0bde0ffc2745145833a17bc8a2516d8476084c05081fc85af16fc72842d185a20b5c199516b87ea186a810c8611066163a3a2c6650cd21d1481051698b8a17bc8b3c6b90c3145960ce81cea2c717c41fa85c90c3945768ae861ea2c313ac14b86fca2bf18648aec6c31ca9447e88f82fea253165436586190b1e1ab4894515b9ca61ab472786250e0e163a8acc19900b641b62f4906ca2af0b2c0e75155872200cc1d551538f6a44e2896c3992259454636987410ded453e0fc8332a29b39141fa83d2a29706642f482b3037d45267c68618a28f13bc38a5145839a39b6736914384824506727913f88e236da89ece5122771b4c38a512d809e44b289cc1990bd606fa89bc5f3200944d626084e507563912899c137001605dc04a80d701d636da898c50f0e3144be0158033005e37cc72284e507321724896c40b077d44ae2f785eb03320e4c3c4878d0f1644ac43087d3104a1ab441987f10f6a393c89686250d96163a896c393033217ac0df83c7055213bc38d512b8bd606641c987890f1a1e2c43087d3104a20cc3f887b5078e06f4277822b0e36168c36586890b1e44a63128e4e9cdb090c7ff414182820f6473680931a0539b607983e51b6e01d47234141828239b46819127881a024a736ce4d00aa03cc6db807300ea01c47198e6d1c8e0774873885f10761844348869320c2393a873c393033238243d787e921ce44141e382a91ca644962778718a15706648555123801a0074890c5d309c60efa88ac4e5024d050672680551c8a0504681803307d603cc6db807300ea01c47198e6d1c8e38240ee90f91f153dce10f821106651f967dc87ea82830504722803b1be60154036806f1cda01ac7048e33000601a46db81790fca38ec8708e51006e35cc72387211ca639541c58f72a1c3003400c90ad89ce0a5c0954f738036005c6038c0506020bfc1478285058e0ccc108911503f209623f2c1990556076c09b90e1037d0506722806f1c8e0f740348db700da38cc0358e091cda0e447268055215a076c71d87e51ae605e47b98e5305661c8487d84f31ca239543f6838b10920c043cc8297028204146f94f7380de391c0368e6d00d60f740348e33180e30147b9911f871639527b9c19907220154006801706020bfc1548265058e05fc83d8353066608440628259085208ac1d48f730381447641287b4a23714ec22d47e583320e4404b843107521f943ee882510be1ed43b887e900160f1c09980d5038142b60cc90ad1f1706641ee83910c221a443498e4f1f161ec43db88610fa620cc3ef87f107520f1c87d863b09de394c2c785f50d961c527c5c199037e44140de82a91ca608ac2fa8f8b0b461a1a88cc223018a10a422b8e4500660ea288bc00d002e16cc72685b70446391422b80c48a131424281854aa22b07f411e84711c9d444e0178df3020e00cc7228399220200ac6038c0501e636dc04d80290342067c0b5833302fa0914850416b843e05ac8615111833217842c7510f8e82199c2d186f6a21b41cc6db4f4980f63d22885c39100ca0f7427990fda1f643f409e51098ba6138c82147d987321f62883c059027a000c0435105856643c2881c5b71c894406018802d1ae543fe1c983c7027243f686f87eca1f7179c27983c6a1f320fc87bc08721eb20943c542e38bf601bc1ea42e185c20c7c17150f38b8e187280ec197203943c60cc90e6a1df14341ea4151802200340a850ed801a054a875c19903b206f4874d055010d439e2f08063037d43961cd83cea1c704f4870c7b321bf21243cc50dd882e024a153c07507a50a8e153831705453ede03d8fb6a1b7142c1e74159807e022400b80c482ab056400c8154a1b3066c02481ac8e030bdc4fe46fb8e02165437d466f803e02d47a8466b8cde164c33550d78826162a86ac565094e1d742c550d38942158c23250d18ab602bc21d86450416433e43587c190a21f02595c6e70dd22caa866c16f020e3d42865c491090a28f2864c5d70369431e33984910ef9)) (q (ReplayFast.packedGroup 6 0x10a431186910c7639342e691289fc301e47f98df3010217ec2898fe107e6394472285b5226b132c88bc3910755440689a8e531a0640fc88b80810e4239440439101005e16742c8915b1be544d688b9119800617ec880511781021e2c41287b5221e38cc882916121e1443e3c687d310821e2443087df207e000c1cd8d030102301c602819d00f617fc1ea8fb7039a0fcc16582bd048608fc7228e531c9e0e442db80330756177430884c10d221a4c3908e4d1caa39442e68221221d40fe81f8e3aa203000c1cd8d030102021c019802f220239146f983f309ca402c1ea8457222e0502889c199037d40fe81f8002a20706642f0915ea07f02043928e530bf644f2001cd031c8e017404085df072640fc27783c70fd2217c3c387eb10c21f7c8818d031c8e017400180810bbe0e4c81f84ef078e1fa442f87870fda21243cc8e091caa0e2c17f82a9220d4436316916ca1cf0b2c2fe81cf039601cc8a0505586aa0cca81fce470006439c70490551ca6340c02e80810bbe39541c5910d1c6640fc42f87870fba440a886c2c905fd439e82a8e531c8e13cc4e450559c8e000c82a82cd0e3142ae11590a2a0ab391c001919b1c66382482a80031a06017404085df0726301c043802b006600bc8808e451be613948ae851f1ca216d472a838b0b0e03cc6db90e702d6026c42f87dd10764464308874f0d221d9a82ac0810f1620943da915721e1000e0408e3b234638cc0018e0920aa143c8a45055a34638cc71d8d0300ba42ac3c59055104a394c3da906ca15738ec8d18e3300063824681805d0102177c889910300e21f746db885f2155440e681805d0726444c043800d234e440282ac1990102177c3c6878b0fa6209442087b5037e06f415480810e4e469472885f51c9e19dc89a861109c6440a001cd0300ba0e4c82a82ab232a00ac00191010f621ecc43088490fbe1e648d3813702ee034c88651a39c7602048a480810bbe0e4c681805d234613bc1e387ed10921e643f4885f0f0e1fac43087df033a143c2fe8e09220e021c154802b2202469c0e751a39c7602048a491a31c75444e02e9112a3570b648d2509980ee067416c9098a35309048a0c2432281469e6818081002e445c88c8140a34b0204393871b0da639428d1c5fd227b0204393913ca2a317348a85113a226021a8d0c07907a146762728520a3331c9c728518380b6460c0ce8e329027204c42e881ca307016c02c8e331c120b247db51678e42394a8b0d1571ca5457636985d322c1455e15487188f1f17f48ab409988f202643ff88670f1d45263928e52a26b020430887270b6216cc72891671ca944be2fe8714a25b37cc895c02f010d44a63a08664a10f1e348438610a1c701e48c14513873601e428983d487a70e6c03783d2a087017408282b309e6438c89c4e4b89c614823e7c5c90f9d0206725808107b245723e7c4e522590a1643987cf06250206040828500de340c03a916e850b392c86e828485af0b5c8218e44850b392c14280809e4f166c30c4285850a01c46db8e4708e2393c2f686ad22910a168ce807d1c12391c71985eb03320e4c02a82851ca613cc87d82b30fde1fb441288490f6a1e640e091a1027d0a1668180f91ae644bc8ce807d1c12391c71985eb23320e4c02a800d0032301c6028f2709de141c1e387eb0fde218441287df0f6a1e4c6f9816b226a04ac142912905fe0e0c19981830476039a894c199055244ac17c81c1045609623c9c393078e1fb442487990fd621843c9810521fe04f40c482a9022e09cc17e4f278bde340c8978e47233a38cc2f5819923320e4c0068c07180a3c9c0b591290036005c17e82ff0e360a141c185a31ee60ccc11d81fca253006c00b82c7058244ac199823b03fa168c38a4f27980e30146f98f272256430c84f857102e20e1c1a983009e4f17bc7f0871b1ca2165430e861908161ae47228e4d099616fc8948f2707554686115919f82ee039a8ced1971a05466e1658718a333466420b915ca333391c6818e3b00aa466403b80711c6636dc89785eb03b20e4c8758087045608bc3c6878b1c9e1f4c41286ad0bda1fc43da83c720da44e42778e5305521a242d1871aa33344bc71d80551c1241548cb8e32a26b0b5c89a50fd89e60abc87e505583b2021c82a9194a32f01cc8b75195855644e2048c0410115020672580811a06105c0485193833a3eda8c8c0410111463e0bc8db6a31b37cc71d8e51054609e44ff518b859a1c2c729517b87320efa8b9c56d02dd45a62f78618a2cf45447264e6d8c3a165438a458d90be1e5a040ce4b010216342f885b122ce458c736515f855606fa8a2c3990096451216bc4e509ce0b5c722515b852e139c37e458d810216348b98e3301e603e46db8d7303b238ec723805d180e30148ad8e53231638248af9169223d45de11d8332a2d3428c1bc82bf04763dcc1998387060209841a986132049457e2d8915e9cdb39b4726515b8b6217bc8b4861d1c9a102c736c5bb1c891636723912f0b190a3e147828506651636040858d22b638cc7368ffea2b701748bb506d833241b28a6cdb701da35ca040c08122f5451e3128648810345340404fc19f820eaa895c2c1058e3dca040d12b22e638cc0ec8e3b010203cc6db9147223e391c729918b1c1217ac1c98199180e301415482bf058a3dcc851822b0476) (ReplayFast.packedGroup 6 0x1edc3e987f110820f1c30884ef0d261d1472741bf81b2000c04085df00d6041c28781bf0e8a217c727883b1fc1073e00180950082391c040806d039e38241608e3b02820244729840d0e42391472884e7052e0bf409582a90206442a160c00300da020439283cf1ca5073e04081cf1c761c9472985fd0a1e46aa0dfc19907261ebc3f481bf078e0aa42778156826f108c23040d9800602042d885b705ad0256001809501af0f640494095877e1e3c7198df30102391c1c983ab1c12025472887211ca6395472880031be60e2c17f830105820a9406b91271c89035e04085b50076132c7e09180812b000c04085df2212391401d80950566188c729409580064424722803b020a066404085df0726442c72986cb05820b1c06c81c10f621ecc43088490eea1e640058137012a05dc06b8f331b6d0366001819904560364727822f1b6e0a4603490da81b3020400191091c8a04148858e5300760e4c6038c050bea0a44180838701b10a4604081052216394c2fa803b0726301c602829101b30ccc318822b010216dc00186890d4e39343ca83a90fba217c3b88797001644cc06c8d028f2b000c6038c05085210c47c58d728e8b17d438a46cb8102177c89287928c471e4c15491248757000c6f98393010201ac6018e450b6e00ec3118e510e42132c72983ab059a143c3f182fd02ae212413981030f29188e6f980031806391401d80810bbe0e4c3a283c70fd621840018c031c8a02042db83930fbe0eac26083a90852301c602911f058a0afc7c58d731caa10c431186cb1c991d16277918b21cd188e04085b70006301c60288330fbe44441d4862308523e2c6b984311c9a173435e8744a1cf000c263c06b098d414682886108d9717343a086cb0ded340e0348db69807011420690268f1f000c0368e4701021e3c1ec83dd011e0114722478f80060efc03681411ca606746f980811c8e177c6038c050e4239448848e45039e382408284f321fe442c15481c905fa0bfc1a4828706ea0ccc125918e839f0204001806d0282394c3908e51033a391c6038c05059207240e782fd05fe17e41a4828706ea393c199824b227d131e0ab80110111130e05180e4877f38ec0408e4700060efc1ee8e45221246621dfce3b1be6020472385df18060efc704878f1c8a16dc6818e330332076c3928e53098606fc1549130898700ec1c987b10f6e21843e987df0fe20ea41d583c7098e130c20e88138a5e204c27c4d0380060efc704808100d638ec6819148a1b702247e7c00f01c93e2e7b981589a07067416c8fce8f1f000c884840d23190efe71d8df31c8e000c082878f1ca60efc719806d079d0efe04081db077d0f3e72385fd079d1e3e1c990fc879f06748d481cc877f02042ef8393000645d488187271ca61ec43db8e5110c21f4c88487df108239142db803b1f160eac72684c122a23952001c0811a06000c0f28e3b077e01748c18e46877f340c040800303ba38cc1df819d00f617fc8b843bf8102391c681800303ba38cc0ce81e51c760f3c1df8e08879f020472385df0726340c1f283cf09de0f1c3f588610fbe1e3c68180810006391c2ef839307ca0f3c27783c70fda21243cc81dd1c6645bc277819d04820724154919f027d1e3e0408d0300060774719800d00e6469c8a643cf8102340c723800303ba38cc0ce81e51c760f3c1dfc2c900ee0efa1e7c0811a06000c0ee8e33232e0f3c704463b833a073c0e682bd047d0f3e68180810006079471d83cf1be6391c1c983e503ba38cc0a08e5321f61fb4424879909e606743018c05116228bc20c84e5009e18ec0e681c90b220aa41e0813d020600a4093866f8ae219ba31dce470102340c00181dd235238ca1e7ce47079e1e3c31d8e528f1f0204681800303ba38cc0398db7001a0f941c990fb0fd6218407687df234e35ca31dc0811a06000c0ee8e33033a07948738e3a879f340c08280811c8e0f941c9800303ba38cc0ce81e51c76050472990fb09e61fb44248799027a0aa41dfc1cf039217e48a14141833a1e3a001cd030102000c1ec83eb07ca391472383990282015402d80591c6638242ff90ee8283340c040800307d639141cc83e51c8e0f640a084e5009e0efc2c885d31ca20f3c28591668283340c040800307d639141f28e4707b205042868399234105066818df30102000c1f28e4707b23824082814109de142c729863b027a1e6442487b321e23d2471941418102340c00183e51c8e0fac72283d921b601d48918db71ca216d40a050db8102340c00183e51c8e0f641f58e4507320f4281fc5fb21b505060a080ed0b9e45146b9480990ce20227f0c6930c213ede80f854b021e12fa7d0c24121451e2e03d8fc68c770aa415991931c65000e0408d030c7613bc001850b1ca6143470487251c76301c60287211caa39443c58e33220a0acc3d787b310be21243c38799220d1e2e1c5819d00f617fc7db81cd057a08fc14883008c77000c681903f230618ec8808e09207e340c0408c050f16394c3908e551ca244b408384e7052e147c09581290df6161c0238fa08f17446431dc0032202382403c8d0301021e243c6878b221e21843e988251c6620cc3ef88410f6a06642f081bf05523fcc0ab8df3002200bc7f08e530736020438487211caa394431d8e4507e6448231dc081072216dc1d4858f0c22))) (q (q (ReplayFast.packedGroup 6 0x1cc12081c9039a0af41618591036606c4146820f06653f8e2018d59196a32cc3ca8e7b03aa076472d8ea70b9606cc0d88219041e0a0c199824507063f8a887c4031ab2443c72d81d51cf6078c78384031ab21e5488cc0f31bcd44462388de6a21f100c6ac91191d4e443c73d81dd222144662018d5903ca4446783821b2039443e65a8cb30397089410d81b121b216442c982830c7608fc00b81cb03fa0b0c1994225851a0892886d0351f4a1842885c0690115441e01d82750351441603182ab2225440e405881ca1e317540d950e78b223f4280ec5cb0361089611281ac9fbb17b47ee4ffd8bae06ca204c045081202327e0c5d703611dc610d81b08807100c6f380930802104c3b88ee290af010c0d648338f4a0bac0d4477188d63bda20ac6c71e31100e03480890ee239ec049883300d2003c0218e5b03ae3c1c20184151dc63bdc23480e504923c423b8c0690ee120ce03488331d960114206808c906720e404983d90802105c2098ee31e0e3bdc2ef88328f53215c3d44f59808a103c04640a9815240d26f9c4e7025536fe2c48f189b7b1c9c78a48338086010401f8e5b1c0636647298db30fce1a5c3bd8f111e3220cc12490f11d4d36ee1ec83f307f23b2c77b86971e4111962f081dd0379117e22f853508c909361268df29b6b00a40a180e09b673d6472947938bfa3ff2030cfc1079e36d403080031f6e36ea316c333042f085c31687929b63041c7fb4da584ca0a726d1c5fd039907e60fc85ae9ac704440144baf89d60f023c9c09d03f91a867c6903a828317b42e286a10c3101867e08daf175e2eb404983d90006105c200840d1b7240746da8db300c2358c4288dbb21ce36c43c990e11b7a1c840a04793a1ce36c4428806b1b4a2ebc5d68da300761e4c27981419b7e05046e051018ae2402a0a0c38b0d6243c438c81410601439e392872721ce36fa87fc42b204543f6356903aa1f708ac12d50f187161ac412f50ef87160982875c2bf02ad439e3a28dbca1b7158c22d4e53806e394a3a2c6d30e8943462df9116a19b13948bd50c9862a0b92829c5c9077940f629d858aa03b17842f58e48a03717bc30e500b869a05c2801c37702fd3f9e04f80c29fc3099c0884e6d8bde39b27eec6a90c2d3f66036808c9f8b17bc89d4fc181ee000a0b7c57102dd1f963f283c69f6f01b47044f8b8aee06027bdc4eb0fb13dde0378fd29edf108c0524f6797fe30042a54f5d86f23dea7accfa51e413d4679085b7007620f47a7cfb9222d3c862db86109cab44744244e53885a408a728c5cf0779393e361861e9c9b3e3c3a24e4786f639162bb8f3a9c770d4c0b94e338ace05ba6b1c0f701fa358a6ddc46b08d236ea704c2431be717e40e64db78bfe0f526b9cf631f6d340e02d90ea980f0584866487382c23d42433c34521a121761a28f5c87a30e641e8485580e60232428c03f011120e60348088906f0e4c87d483580ce4652417c197200520b6398901a904b172481e48238ae23dda0d5c197035506a60cb81a8874b0e441d243a787220e9a0bdc15f02f507060cc81c0878f0e4c1e341bd833206f20ddc19903751f6e1be8f668f431f6c3d047d1905e1f42401c82f10591f4e41788028f1b1f4c3c6400b904a002a3f7c8250fdd1fee42887fa8fe721443f946d190ba1b423e5c85d0f951ee642e87b88ef3219c3bc431390ce0c4a3fbc8670fed206643988188da32154368458f9072163a410c8370b1d207e41a858e8a5f208c297481d903a14ba40dc81f0a5d206640c852e8fa320842974779903614ba189c7d10625002e3bc800a980b168c333486182c245ca42fc5f721c921260339138854f0e6c15341d1833a07422dec19b2191069e2de81a690830e7c829474d8e621d32419c1e120391fa61cc900a8fc701e47ee47df80f23f623dbc1611e4104460b281108dbb1ccc36e41fd833e07f20e6c19d0399072e0ce81ca884f0e74213416d82c205b20b7c16102dd05d60b08174836b066c0da41b3833606ca0d7c19b035d06c60cd81b0839306740e443bb87320eea1e0c399078118d639a86348e971cc43a547498e621d223a3c7310e8d0f561cd83d484e3068413844bf873e12fa0d6c19b035906060b18180830f058c0c3417f82c605fa3a7c7310e9d1ebe1a38f4e877b0e641de43b987320ee2289c5fb0a251e6603b91368f2f067c886479580e645fa3c7c07b1f891dd61cc8fe68c4715bc7b7406180c2019c6d743d1889a0ef2040c0290b3e0732001c3d11c8e02040338e330006188c03580611b6e1dc604486cb801e1a2612080e487a3000c311806b0736100428683d08c471b2c001862300da382403286891c8d1b2e001862300da0204344c5ff0c6310047e846239c1238cc031800301020f3e2008092877f007c06043ab80de0ea62fb8fd085c710041cd850b05c50b5e3148664858f01b404441cf8b9e45120dfc25f1e5609820a0c26101b30de47ac40818006035c040409580da0502040c095000601040408e470bbe073c719819901b238ec0df8e531caa0e2c17f82a9011201a46db82c70fde20943da81c1045608bc12f86b11c9d0b1e04085df07260f1c23884ef1c9e1d143588f8e85831f4c3db41bf81021c8472a8e51052e0e2c18040d981b202042ef83930e4e1c940ed8e511ca6395427386d322a239340df8e092206) (ReplayFast.packedGroup 6 0x16dc7658051036606c413982890532045c00f813302fa056a08bc4031ab200bc7888cb5196603ac7f8817d02060ccc08b821502d2366220fd07700563c441268e7b0bd63a9c2018d5900b60464701802f010e43d441f8d03045607b6308869101d104ce00780a11fda06ca08cc6891b790266788807100ea3b8c2018d59219a3c1c1f291110056093473d85eb1c4a016c83b80991dee07b41498e03005e021c3c3868b037a04144248367080635641f2907700b60a4c701802f010e1e247f582951e2a09cc08c84c5026507b604c84031ab23c4403a8ee3219a3c1c1f2800d0056093473d805b20ee06cc2d885d70baa3b2c20c8f1500662ac404387890dd23d3a099c4031ab20f942f5839300b6066483b8f11019a00ac3388cb104e60a4c14a8e031e2a00bc04387890f0e3fac3bb868b023206f426481ed08ce08d43e2852e81531e0440d409980563c441268e7b00ea3b8c2018d5900b641dc0388e25219a3c1c1f291190f6a212404c80a90066101476540a988fa100c6ac83e50bd60e4c02d819920ee32c404387890f0e3ee481883c7026610143bb8ecb083e16dc0549142813300ac788824d1cf601d477185eb0806356402d907700e238948668f0707ca44643da81bd109211f41c98199019a19c4658911f010e1e243c39031078e04cc3bb841f03da03e404c511f88063564019802d1d9636642eb83d0a23341dc2018d5921ea021c019802d1d9645246cc511180563c441268e7b1c4a41dc75382e121f30aac4df50cd8b9600ac232c465207541de788802b080635641268e7b03aa41dc72d424d80e6093283bc02b080635640ee90059e0e172c87e4fe38b461bf27e3cef71e321abc0744f7b850a1eec1054f11880644646ac41cb8bae072a6f3c04d227d36fe2bc8f3a8daf1b5c1384dbb8b62175c2ea8fe31d951ea603b90048d1301342ea829b0365163602583ba89d70fcc86644af8bae01441e044658d523c62227c033010d0fc608584be8587090412d420f852a06ca0e5c05122f500ae01586888273141427f854a8057447c783820f0806356401583d907da0f941f58ef71dc63b2c025844d07e21dd41dd85b10b22174c72d84c109ca1f7c78a80311c06389413d81050f5206a2015c4031ab200ac02b8de700b639ec02a8fa08057447c78381391cb616e401582c31dc63c442ed820f08063564043878921ea3ee43d2883f105e06a430881ff0d221a5c77b8f1921de3a9c13a91371c063c540238f7b1b76162476584af085240d209cc02b041e100c6ac81391bce015c04381390396379a09cc049033600ac1618ee30736447c783820f0806356404d80750052040c839817708ca021c3c3868b0b1a113c277814502723892232c4031ab2016402d8e251cf605147e3444f80ea100c6ac80e507ae08ac2ff844e82d701241cd819b00ea026c0148109196a32cc83980e506fa05ac8bb41cb8806356402b8049223e3c1c78887870d16072c73d822f08c900ae1618ee3080635640198ecb0062396c2eb83f11dee000488f8f071e2211b46f3809b00ea0394115802b10761a2c232915e8057100c6ac802f1c0600cc76580311cb60b0c77185d707e23bdc788846d1bce026c03a8ff102120394839837d223e3c1c34b802b0bb6083c65a8cb30c2216d478a84eb05361bec0da8359042a0cca1f8c3f107a10b0e2018d5900ba3c4488f8f070bb6083c161802b009601240238ecb1cb6380c2db8dbf21f218426dfc20f0806356402e90f7223e3c1c78c86910b6e083c3d59107105e3a9c0ff90ee889f119473d42c39e220b0c88841cba23e3c1c65a8cb3043606c40e585d51b7a3a9a161c4031ab20b0c77b914d1e22100c6ac805d223e3c1c2ed915708de0f1c1618ef7014e083c658844f010e1e247dc87a522c23b2c2269077213e07fc1ab882f02e2396c2b685d70781113e788911f1e0e176c2018d5900ba455c1e384ef05863bdc22784e71b7e147a7bdc4051ef545862db9142a2bf090473d444f9e22100c6ac805d223e3c1c2ed915708de0f1c161911f1e0e3c542da8ef7014e32c4227883d1f72450c765844d080a457627287e8889f447c7838f150b6a3c442ed820f0c221a443938f191d4e05ac2c4838b09561dbc227874ea2af0b0c77b84031ab2017410787f10f1a021c2018d59229b00c40198e5b1d9645262eb840507a1101e2e4840707a145160278f7a87a3012c1e85143a22e40d42aa84b1228310e43fd881aa27f172c89ec293036544de13b9136a277170c81a51398cfe06f289bc5c1035144d607c8d988d131a246cc51338d8a187a898c4210c6944b62f8861aa23f44a488f47a98f520462894c6c5221d449e2e4840b0c3944961558abaa243100c07f8d58a23f100c6ac911d81fe3bda161c4691e21083e78884031ab232d4659820f001a0b0c78386891b32012472d81d503be39ec75385f30f2a18ec6f38387043e447407a8ef6a23b1b14130510f8822187a344c40301f23562161c00d001e100c6ac81dd03c639ec72d80491b320b0c77184710d12379a161c4031ab20b0c88e4fe3a26a3c52107cf11221e36642018d59041e3b8c7f1911d81da379a7f1c4031ab20b0c7838fe301f63bda161c075080635640ee8e7b04820af62ff81cc841f100c6ac8cb5196611a477b84711bce3f8c78381dd03ca078c73d8ea71cb6)) (q (ReplayFast.packedGroup 6 0x47661bd814902fd083605d817484130834183820894b3064c0c78a589d773aec69f83df1d9d475e1ed83e91a3147561f483e71aa520167618d3107da3b22264c805099228728e9c6e71e2d47461ad874aa32f15cc8cb51b38ae646ca8c5c2f323153e5e2b9835b0e961af43a74e379a0e395c0ee8e3685033e5c14051cf8baa06d221dc54f10da10ea8e6c641236941563ab8df320a9472e32191838906460a82ac2f320a946de3858f5e9b771c2c258841d0aaa36ec3ab51b386b605c28d2c35b1f4e11443a647cb8dce0d14320873b10d221ac3e587c123493c961c08f250ead423e65a870d211d3d162b291b28eb719fc7a2875a8f7f1ae43e7845a840b1ba48db87bf040947262a88f9e90cf07ac43351c786ea096a8e2c1a505ea182c1c58e3ca387200c246857ea36b0dc40698491236947061a78fbaa35f0dc438991aea37f01cc0e451bd8c163c2a8ddc5131b6e0b728b8d17110d146e61b88758a36f0cf40d282f50501405e3389016a36b19cc7968f40a35b18fc24a8f4ea34f17440d84fe381b61f1611a87c508f11ce63b0874b1f7617347f18668899326b439c91ad0992469a8d9c7611f7546c62ad873ea3033ecc105479b8db212fa264c4c9031e28c2264c9d9069a1a442b3846502e2132451a87610e963eec8c084510951132623280a7069a159c1a286410f3621ac3e09199099227b23cdc73b1d961b9c5168e5b13fd13261ba8641068a218c435879b1e5e1f044278cb5041a283c4e181a50d3e27fc07b82f904ca13228d3d1a7135946be09a875b1e6205ea8d6c739135a2764519825513da036c1b8867f03d63d1412a8f1513d946ae03b81c8a35317440d751a78312264a118c1b9046146960d28207062209f28d1c26305d609f28d0c34d071905ae7a7887901ee05aa8cfc54d0afd466e2ea85d10e9d46660f5820aa32f0d6c7dd5195892219048c1518f8ab610ea8c5c33923161f5c1c0830d0616082c13f87bf8f961efa8c5cfb30f92462a8c6c5750b15462e105831104fd460e1b29134a303162c2ba917f89ce14828bac70305c945ce1c087d51e5e43428b8c80b09a145be0e190b0a2db1c2c8b5c3650ead1ce64d68739031a2872438c4b10e1613444388756a2cf0dc48684f8186e21c2c7c08e7a9fdb0d647f6516186e23d028afc41d0ef1455e13282a0a29b14ec23051438b9e45ea89fc33b10ca1cf289ac6731e9d44862a08460a11b1c4c15b908d0ead447e305872e8f3b0da409a870f02f60adc3e6879c9fdb15947f6511d8ace05c288cc6731dd912de25b81109fdb1d747f6511190ca3f1a868c70b0ead4336434873c8d3f182c34f50879f4e15cc1118fba9f3312647cc507784ae1d9282ac6e90e590ad60dc82b4a073107423c472b8c161caa802c6751e9d1aae2ca86aa9fe30bd4374860b1d451ce61a58257146609444f68189031e0db44c98a311e4611942b38a2b044619d47f887610eb228d443a855b0c7e3cd439c4ff1946628ac24c8fbb146a18fc2548ef88e733e7c39c89ff0dca396c5164fed8cb63eea436c86d1fd7200c2bf4fcf8e1a380c65a4fc78aae3e7a7ccc63f1e9f3e643ac4805831a26b23d0c5fb21c913c606d867f08f21ffc40287810ef21e8443c817b09e21d6a79ec80108e53c6620e8ef69e2b19fc3ac4f118e163e02783cf351f3d3bde3ac880108f13b8e38686e506d61d5c7bf87ae9d97155c372873c9d4f107421c4e7b8dca1eba72dc12302e139463868f1a9c4b3dfc39e4e038e5a37ce3bf88769b7b3dfc65a4dbb8fa221ea6ccc80b0999136626c854a9ab3159c8054d038e261d5a65ac36b19671c343ab47c58f8a2012658c77f10d1205e40b887a903717540d74787809e3942355c5a30cc914be27386fa835b01340d644c986e205ec3ab812f0e060b7a262c5cb035d11962b38fa8883f159c0b9441580f23f4a201c5cb0533010c0d841ed8b9245aa0bec107008e37ca0b5c7c30469056e0388f3c826717ac0de41178dfa1bdc1329054805f0424138402b80563c441248f11005e01d42018d5901ca026c89a402f8806356488e8133080635640178e5b006241dc0ad87a3205607fc0158f11082a045a0adcee300563c441268e7b0bd6100c6ac805b20ee1a2c0de822b22423f1a099c02f1cb616e4783802b0b62119208bc24904b5026603a83a8805f00ac2018d59013200bc1ec83a91dc60f941f18f071dee17b42e586ab0c3500be04c84031ab200ac788824d1cf6016c83b81171dc60ea40178e0307fe3c1c1f983f91d963bdc01981330fce1e3404341339e22394c0b58d98805f026408b8ee3005617dc1eb83a902663b2c0178f071e321aa42e58618805f100c6ac802f00563c441268e7b00b641dc2f085b707f2146c77b80872072421a099c099022e3b8c01583f30751045e01581172009046626590d0822f100c6ac802b1e22093473d805b20ee045c08c8e03009a1a241498f15036616d42eb8ecb0066021c3c48fb9222e1ba44de4119822e00ac788824d1cf617ac2018d5900b641dc01780870f121e1c87a868b107e06f41158119052a3c542da81ec8233100c6ac802f1f7236ec04c8f111f9e06ca08bc02b1e22093473d85eb0132100c6ac805b20ee32d46598ea722220464701802f010e340c3c4878704563ee47f5868b206236ec42483c7055213bc3938f15083e) (ReplayFast.packedGroup 6 0x2d6462f8c2696b324ac1918b4b18be30225a7c6b923e92d2e5a58b5916ba074c5b043238a8a24ac2a483230a720ca40b18b69169e171435c91690c3e18640a0840b0b3a166c2f98b6d044611743328b7d22fa2eb4073807104a20b9417f4bad865a0c8c127825f07162ffc5bc4b7d865a0c6c1918539001a014c7d1915b049e1d2c1c5825e96db17140a086b90c3217cc30f840b065a0584191816702c62fec12d902f049e0304006907296d3152418d85390ba20ea410e8049035e014422e8b690e96481c3354b698d7a43ba5a7cb6524122d3c7048b7923fe2eb42368c0c969f2d9403d8b7d16da2da42358b4e96fb2eb45be846b181b000c0f18c8497ff30640ea8c3697f71ae47938c0c97ef013c88a4b7996da2d3c2368b7896cb2d947998b70975b2ef40f18bac96fb31cc0f18bfe96a732245a94b4b9696077c0ec8bf6969730740ea8bfa8a8b15145be8b4b001a01cc63b8b8696972df42a28c9707f210447ac8e09169632a40f18cac984f310c0f18bfa981307946154b8781e603e45c34b4b880a1afc5a54b7d8a8a325c20284110d7e2d945a5c21d04c22d2c18d8323071a16249024b6596ca309c0ea8c0896cb07740f18bf696a7310c0ee8c1c9697087413085d1075201242a4831b0a7206bc1c5874b0cd63f0c9024545992e1014208892b02c214e42a28b7116ca435c5ae81db03ae2d845ac85d1075208748fb81af00922d4c2768b7d169605a42658996a1af325c49590d7001a01cc63b912d969e03bc5a550d787f22da47ac8e09169e11c45bc4f3396ba075c5ac4c9782c613240428163099224ac894860f16e132260f281d9184d316e0f081e516b130ae5b881df181124ae4958092971f316c642461b8d7217cc30d492b971e30ac4958f331912105c64b4f33880230ac5c78fb700da3d6462f8f329eb3059c0b1824101c13cce65481e1195b2ef46398471193532a62a4853f0a7215147b38bad08e230425c7c92b02ce058c5c78f3317652e3e495816102ce03bc5c7803f04460302113c5d1044e06c264bcc0903a6309a644cc8903c2076c5fb4c8997f6075c60e4c7788a241d262fc5f322a5242e472818912150fde1fb808c98b7316c6394c2b80860ea2606c6b90b8a19a25e0c6b90b8a44b2495c53f0a72024c4958ba182c22dd60b1907a92570e2c86b92048d1b05940b391fc875308748d341ed875207b46448bc116ea31dc02e868d18be24ac606803d07520f640f68c890822325c0f18087125630341d481ed1912104464b81e316ea31dc2ef868d18be170c01e83d9063614e43c490f51f721e9441f9117206a06a430884c1085209cc3748691195a12ac37d85891f752dd61d481ed07f23222495c92b00862dd402480f9174124ae0f68c89075224ac5e0c41316e9083e2ea820e925703e49088ba08d1b07b46448405075307b464483a923d21a345e0807500d231dc5ba83e518551a363468c5f03da322449580ef17411a360b184c903da32243468b7507d630ae8948c968d1b0ea40378c7707ba437464b43a987522e847d180ef17810fee2e991f087530fec64b81ed1912058c4958c5f075200fc5ba83eb09910ea61fd8c9703da32247ac8c77075232a42ed839b1256317c2db816502c2059c8be80c1242600a415381ff1856066c5e08c0d00be08bc01e81d70d193d661fd8c9702c63d64264492b809624aa7acc1ed19120f941ee8b7518be00fc495c44d20e90fee0f68c8902c60fec4958c7716ea3d640f68c8912562dd45d08fa301da2f027acc40718be0f7c264492b8a9214e42f286c51eb2118c25445e5807e02320f6c1ed1782483c49592031742012c2f283f700de48322f2c1ed0bca2f02909c16502ce067403d8028925711f429c854908b607b45e09203174241d401f85e581ea2dd20f6d213181a480c5d0847d0a9214e40b38163242a07fc495807503da038462f845b04560924120803d0b8641d46548c2b007e17945ba81d500b61a36346902a9257058c49592178492039a495cc7708d232a20f6d2031742012c1cc847d242a484c606816502ce058c03a80e1005245f4124824104a632a461581ed192e075c34b892aa42b15240b0853902ce031c060804b08b5484e9018ba1009248460b0816704360302901d20301f62dd2904c2412411480e07892031781483e2358c76a41b45f47e8520b8b660774308520982ce058c03980eaa40f1afc35e85390a7e162c902c16102c64222901c0691f4548062af83470e7d0af603d82bca3ff30440f18c9aa22b05940b091148c37171430d51fd8b2e166401451fb87c20f9c6294c5b87b6316a8fcc27513fd47de0b28161009a0a4c09251f1880a47c27e4cfc90ccd47d62f986188d1b1a340de51cf809a473a8f9cb6907ba2d928f8c4e3077147be02e83c6a3db18a482b51eb85961c5a8bec16502ce45f28f4c1630991462602c91889733142c16f4b93973210bc2158b9297332e642188c56905b15ac1aa882c94b3065452c41af852a06ba32bc64f0cae16ba8f3c56d0146026c2a5831d02e547967d380472365052e0a2814b0051473e14d91cea3c70e641ce845a8de7153c753464d8caa19342d746ef8dde1bcc2d751db83d603548ed51e186f615e40a68182a3bf16742c886fca1173e9c2b9835b02e2011c1e0908b0caa1d3a8eec7811029476e1b7867f1e8d)))) (q (q (q (ReplayFast.packedGroup 6 0x3c447b452cd8b221be2965c1e31d493ff60288ffca593171c37c52c78022006404450f1809243c2962c0210026030a961d26d0ed94b06024804705394afe1aa925907194af62488af8964b1c345924b1f963e4a4c59652bb9afa346c0768dc8a5730d947a05229a56248a406252b78b7206a295ad07300ea01a420c51f786aa47dc3a752b38542013414f52b1802e003406252af89224a8a956c7191d5d4aae011801501814aa61aa86f5254f15ac3a752a5807e3f62951c70d1f114a8657c8aeb15523e6e2488f9aa4eb0df493a45418ad2118c2a084ec9e9f19cc24886411e9d4a7e022845ea4eb490406f929e964749d4591529f80d605fa94ed28b00860a7294dd20914494a662ce8618a52f01dc127529584aa1d9268ac1db1a292ce63228b38a5270dac934529183ee02d47b7473b84021cea947c14922dd4a362e68666a5170a7493881b0a51301a483952878ba2199a8a7c735229d49a63399268a50b166c33352838292050c01442698e6609a27f7c5691fdd4a0600680e4a4ff003c0445259a4b2317a93ec851007e005c060527ba1a2292293cc6e10ee508362b883530419188636986210ded49de40b84f4a3633d141a981610ae21f6c33791b10d0549d62ab90b3892242ca939c8631d9549c614e85d505411f161b780d50cfe121420e87c49eb309947ac51f7853e17448fb526f868a3b2a936c56f0cb21d3a935c67506de49a62488f4e9f3b17447ce52679e5e2e3a3c2c36f0f0949967978f1586de3c52931c75f0719498633a836f24c132262158c88846b0dbc33a8234a4c308d43e18879171d497e1bb8f3aa4bb15a422d525b8af205340c34d118bf61c5a685c5fd0e2d33f66858cfd03c2344266fc0fb19bd202640484d0a4b30a5c8d95257893236da92ac35123660a5c92852538ae646cc14b874ea4a315cc7d382230e9d481e9038a248eab0d9c3aa524f8b3e1694342524d86ee0e320fac1f50d0d492e00b81c8a49314dc3414b258e162c92923c3dd1a65491613282daa487060c0388f3a823f0d4408f80b902d949060448851008205b291fc863247b3cbc64d50a3a14605fa91dc6f7053d48869108d14a4732114324523798a2329c0f08c1aa46b17bc38b523380d2428a918c6090d3948be1b790d0a45b19d47cc521f8372487c7a18f14a45701ac0ab42b98f9a0ae2914c01102ad489e1be8f2aa43f19fc90f5225825e060a81fc56d207d488e00681c8a44334240eb8d52a43f035411b426784ce041c14e521d84ce0a7a909d213164d486e19d873c99670d946595219864208a290ac6590e99484e57281b916114536298914c83eb1cd40fa8332a4230f9474a520f89160f1423a41e7810a183c0f351fb81be47ea106c11f0419483679d809b220d073603b81cc9f6b3ed4324520b8236047c01451d1815a4742904c2ed142d481e17b89caa407132c7a851ff8296060a8fec423220d07e61938319065a07e28fdc0dd00513d960c18f6502ad47de14f82a1009a06c2579c64115e547ce248869ea3e3099c01451e98ab61914057918f23cf21ac8e8c7fb200932162b88353190a1f6c0b886d70cde46c608d8028a27705c489d817283f33dd40fc8332a2fb012480e51538092430a89dc047018944d60b98171008e427a88ac1e3000509a613483328e3716542c8871aa20f060c79d807101c943de0448418a1df012c1e050eb803e055a36cc6d90b5d435e22884aaa10f0eb422d506b814207f2828c283066540fe0918174987f15b461f5005890a3a9a7e0c1f522613e86248869a9eb30dec199477180921dc27a2c35319093cfe31f84991e6e3c9a799c54108b53c9e31f91b09cb708a40f8825e8d070d4c0b846818d021a0c2d747bf8d8a1efa6dbc36f20092d7635e8b5c9b6717849054d0382c2479a5ffc3e71b6519be007866e971f0dbc79f45c18b822ffa5becb7d171d1bce24086f28f970bd43e54c09981247ca656c359210d32a608690ea99370dac6814c9780e63e82644c03d227504ce0338132835f17540d7411980760462642c56d1cb51e4e287879289d7013c27542258092089263bc39b207d20de032883690470ddc72247db82c2208a36bc1630fb50a2e14586d6975f174c5d74c7380a23f02637c34f1e89317e2b991d098b701ec6db45bd80a216f262bc48d2269314e0b991e5018930fe0b8817301363f2a61bc5770ec6162a615cf3b0991309e19d8eca8e3b198c3a644538e3a3252185c44308a6152a15dc07b07e6142c6db42b985760c2c15c41d183a2060a36bc1090dad2ebe0278bae983b01ac7f94b6982ca059c5b44c198e8230362c4876498130f941f58c5297ff09ec0d44bfb899609ec55a4bbda2463f420ded05103792ece03880ea975b01d47d1478f85be1e3a5bed1fb18de0f7462b4b798a2a162c2914b71803a41aa5b6cb6d0f5743dc3d54b6d8b86441a5b4c19b009200a25b0c5b72069089e024822696bb1d045acc38b0ecd2d3e02683a8969701441d4492b864607b22a2c22308a2031a191c92b0a9214e42a28323169617441d4821d0092014422e8bfb16a648245a74b5396a62dc45ae81db16c12d3e2a28b4b07520034191892b1c122d3c5bc8b6916b230fc0f28c8496d331240f28c9a96b311b45de81e517652d3e2e88b4e96970c8c4958b4b16b22d8462d8c5f16e12d6649583231696) (ReplayFast.packedGroup 6 0x3aa67548e5d03a639f28ffc37723fd486e3b0874a90b7216c90d52bd909e20aa950c34f0ebe4852945c1a5000549462f890e4866f0cdc926c2f3162945c67e386eb22e1306638584fa8d770d64928466f8d7630621b4c1610cdd05ee1b4817a8b830d34926426f8072170209fc26f027d4a0601880028e73159439c44f186e213c26dac0711b6946ee03c91baa0ab0d9482a524982c20a4c924828ca4ff22240c58882a43f143490f50958736067484a527b868a1cf2922c017001a0322040c19d010142662e49098a477138c1504ce781fe03dc673522d9a8e03cc6ef521f80f20f52909c017001a0302738c5ff0b5d0a6e2b991b30536484a6c0c4571b0118d60f181d51ce107ee0fd863489c31384276521386aa1d3a8f8c01f002203128ccc10b024d45ce0ca889ca2d315cc3a750ef88320e641d785aea07f0d4c81f4f5982c63d62875c1cb0436117a859d20b02e14266025917aa12b17fc32b50518eea0ee43f485d305453e6e2b98fa70136314a7ccc5c70b960a7a7bfc193130d3d3e2e4917a9e870a5c9364a6f8e1a29ba377c3550dde1d3a733c18f134109a613486f69c7b049c9454e358ae2116a0e8c5fd21320742270c7750545136627084d89c5f0a8c150835103612e4e5c981ec9c0b173c1dc4d818b9e43ba6bec31f062a0a92682c06f19ff010c0464cfd8086442a146c28d20a133664df82ed13812db65b68cef19b2075c0f18cfc99df2db40f281db19f9336667f81dd1c5d2db65b68cd903a6077c67e4cd99cce075468e4b6d9c7a38d40ec8d049687174c37b4b37864e0c641524b2d8b3a12fa594c07100e64912593c35302c23dd48f88332964716742c886f6963f066c0d085ab0b3248ea15ac36705692c5e00b90ea82f704d40bd4b1586ca45ca103cfb3040d2c3663991a921b2117a29cc53925a624aa584d0d9035a05b2582c5d50df12c0e58192db16312c0e3738b1495fb3a7c6c080fb1a492bde0198b6c95db15b40b940e1a5c203842d74ab780e2054a556caad1a9203f466c4aad81fe03e46c84a7794ee03f407f8ccc953b03e46a24a779afa03e468d4a718dd604546774a5b80d249fc071474d801e4a0236ec00f001a038a36cc043011117167b186d90a9503865b8802301c116f62558d8a83eb0354976416b83ea0d940b586dd2026293c2de919683eb1b740fa8cad0b891cb685492d883eb05ac59686dd15da17141ad81f50e5a2c7a3a4c37124d11cb636e85c52366317c0b58a5b210517160b5901283eb18dc321874d165105ae36e85c5195a171412889f506de1cb436e9089149e171412889f506de19d40b582f9140e07d42dec63724d107d617c837702c609441a791c10e9214c42b58183025216f48ef82bf03ea381252dd1e12001171636e8a4f069e278452d90b3069e278452d89cb02d60be450392ef0c16069472c8e5d24d205042e28e5f22d21d447314a5b8c6e190c3a68a3a82d70d3c1c6835f06ee0dcc1ba89f52112285c33a9197195a18dc4f081eb02d61d523e5c3710c7e49a23c2c7850322063452d478594e2062454e46dd8dba29423bec6731e311b7652786dd20261df47918a3b0c7e1264841878509563be41ab822324ea364407c8d488f0b495c4fa477d8dba1f2c57687850c8219cc248830d0d361df442680ef1f6621723e5d19513c11e167a78aec8dbb29443c28251149e1b744fa90890cea0dbc3e546dd949e2adc3c282510dba2c0c396ca1713ea487c4e546dd85ce478417c86dd1e461cb457e925716251cb61a08aad0e5a4bcc582472d8cea0dbc9168b370dce1cb236eca0713ea19d41b786e70dba29dc396c70b0e591b7636e8f7f24f52ade3c282510696293c1c6837706e62adc5528b09242619d457b4ab786960e341bb835f04a22ada57bc0d123723d0c1194aad955a425456b4ab793ea422433a87cb9e463e6451d47bba19e08223c2ca4f0f762784528878513962d0c17c87cb140d1e161a29089069a0e341ba878513e91eee52787bb069a493457b8ab7161a2b947cd8b26961b4a843209293068a19045868f4516452ade8f082f9162e4af455b4af7949e2bdc5a1ca5113c219048594af7a3c22bdc8cc8ae516864af6305849125e92bde55492bd15ee182c97ac70b1f1146661a086410ce61244934877d0d360c340779181a30221323ddc7bb14a142ce9498a168f7727841a286411336157c85947858cea19043c287bb1096466407e869aa3ff15e48ff52f38c163cfa8e8c1d71a7d16f68e8899a8a83206c8d490d90b7a06b42a04b158dca2c52978d1c707194bbe40d91a90e914106111825c9be717ec820472d8e5a37cc3a951fd8a7647f2976c67f25b14bae656825ca5d346cc8f2812a96773cd479342d79df23e3416b4b3995e62cec57d864316892bce59c863f15e52ce659c8af88e3b0d6438e52e786b20cca918c84f24614b962e986fca5c7174433252e18042006c07052df803e006407252dd8ad2152c22284eca5b71ba459f46dd9ed2294213ec26304f912f61fe808a827f12f436e413b8b42169c3424005827e001409d52d9883a121423c4b078cfe19cc58352578c7e495a96bc49108e54b56338824ea5a718dc8e052d18be216ba92dc37b24b5474608a8a428f8b07ac3e24b0386de0dac581508d86d642327e4c5cd1f9108de8e8886a846708dc1868232a59f)) (q (ReplayFast.packedGroup 6 0x452406b87350e664cd49d093a30bbe4ea438a871709de143c15482cb0fca019c9d290630d0e1fc411593228fcb30845e88be9023201943f253a9a66a17f461c85f5160a035c8a4933527424e8c9d282a90e3213bc9c29062a74b2c1499a93a727494e169c287eaa74f4e143d853a580ce177c99a93a503814e167dc9384a74b19fc65e53a398ba2f6c9cfc1190fba1a2c81893a30bb217f42fa8c29193a019c83184ef273e1c629d1c7330e2a1c5c27782cb20c630a29d0d14901ae1ccc89e8293035a16c42c885d105fa1c5416584ef27024e8462e8b73193230a401990630fd63ee410d903508622e7a9d0cb85187207749a3538ba71618429cfc2a90cfe07029cecad115921bac558538d80860a4c9c3d2c702554dc69c3914926e24e329cdc71120414e662099397a71e4bf29c3d38d22921b1c9c35395a6ea31729c9c41319fd4e3699a938ca72330a438183250656311416e81d9055a2b0a834c73520d14e3e0218413204d4e368a49387194d4e2e5c2938983ba30e29c3c70326f22c1498e5385998631b49ad8be6a27b013489e408f8826023a9c1d335196d4e062098092a6f3329c8acc721198545262089148a2a707648ac51498d8a4de425446798eca2e1206bc3d901ae45248a987750cf24dfc3609326a6ff4dfc1f183df18b14dfe5b783db16cd19e606b83d922a61dd433c914916d631541f48c7126fb1b046415153a2920f649be8c730c3e086c8a9537da6f24522360c5890d814de699685470a6e4d048be84628d831cc4360532d8a8e14dc22e822708b51b063608764a2a7151c29b915318e6117435b8462a2a7151c29b865d0d8a11828a4d15301ae19e49838b7318ea0f8c64391492659454e33c80d726520f643ba904b22a64de42c48b84a6f30f942c48c82a6534ca45b583dd16cd454e33c80d720960f649bc915304ae12b28a9c67901ae412c2a3853d064a14dc639937d2682118c8a98f3b21114df61ec831d0a6e05c458481230a494de618e853d064a14dc0cd901302e23c8c0b987db016a2c240d8811b0b2e00a49219082a097412c5b783e518e14dde9bd8774a65731d462e83db190d19e61ec86791a0a4caa33cc67921f20f649bb8c5d0eea4de49bdc5470a6e2d2c97a8460a6f34ddc87c8c0d8e62303465353778cf20fb499bc73126ae4c3c9bb87250e424cdc5828c8f181a330a9bbc53d0736066c29b87350a8e0cc42eb8df30e6232446068cc4a6af1ccc9ba935718cd4dd6392872118762c1463246498c4a1a4c324532b833619e45b385d70a7a0e6c29b87350a8e0cc46f98b8121f22dcc1ec81cb09c61c845bf46798cf20fac0cd93751ce20f641f38d0516be1ccc39a839b0b5e17dc5bd853d0a6e151c1988df317022dbc192832b0fc62d5c17282b32656183c56186c717094dd633c83e707d60f648738d0516dd4dce3938c40a1cf17542e885910b6e0e4415390e700aa01e403d806f16ae2d7c5bb8b7f16a217849b78b7b0c4a08bc2c7936da6ba2e022c7c1990d9a0acc2c793238582070233cd0f90cf22dcc1ec8d04a1f3066c2e592d08cf30fa41c883d9190e43e4582935d1942328c2df86cd0fc62fbc02c936d232630a415985e926de19e41d0832f0a8e0c9429b9371264612a423180490436430c92482fca6e31b1c653536f8e6a17dc35986848cf32efc6148199193a08bc0e087b10cf240829b6d35d064a0cac9b5cf4905c943e61ec87e3188a0c941958bef173230a416d81d921f12e668c98b9918b54da63578c82a6cf01642275203988a30ec6268bd30d32480a9b2c03321fd39c639a8733073639c29b1c1cb2477139491d53618a1e4d7e399912e986b2c14619935d0e4230d29aec73326ad34463998d10a6b70f7408c5359960a2dfa9abc5fb0a161c529aac5b707d645529a9c72100554d461f58c58a69f1c8465d4b058e661cc4582534d80e23fca9a5c7330e6231fc3908c7d160b0a5458253498d4e4c8a9a3c7330e2a1c5c27782a91ca94d163858cc4a6871c2c72ace5520c54b4639a873307364b4284fc0490436427a9a0c6bf26454cfe39a8547066214f429b8c6718aa0e6c6f94c0d8d8e303299ec7330e621bda99dc46919714ce6392802aa66f1cc43908c4d09c62c8a99ac73118194cce2189034a663138c37b532f84364cb607c8b9ea6471cd43989322a0cb1cd4832532b8e6a1cc4348869316ee4c8e10e9286889f0fac22747ad87361cd4399819b0b5e175499587ad26454cae39987ad19454ca61f283eb18a94c9e63683df1709254e3858952a46b1ccc91a532589ce1bda984d309189e4c8e3938cbea6131c94984532199224c7e3928c4094b31c9461d478594b21e1298ecc510e4a331298dc50d08294c6698c83e107ce315298ccc7107ba316298bc5d50ded4c5661e8067183d4c4e2c88714a62317d4347530f8e6a1ccc0cd83990bae16ba986c72519754c2e3938caea6131c84626530798ea31741ef8b72a60b16dc2da8c64a607072c25084aea4370d3c90d4cff80da33fa980c58502714bfe1a6816c837b17840de52fd8306132297dc57706ee060a97cc0330b76445a878c29521e14bde15488489c0f09d413b8e06a5eb086c639517d843645f2831c5eb20c506ae01e81aaa5e7074c6874ae78862080c57352ed869a2bb2970c19314b94b6e51e89e301622672969c0411fb1) (ReplayFast.packedGroup 6 0xe9e2ea87350e620e9c229c21d0cd90e9e64c8fc500550e9626087350e62177c7a886910d2e199465b8c4719561d9439285170e8a00aa01bc009265a035c23384c108a60e9401b842d158e24941d385190a3a1f747dc8ad515ae1a2c41e870b0d121ca433785df091a2ffa394c7350e661cc40cd85cb0b5e17bc309866500551a2606b8bd30fda19be651935f0e324bdc61443a588a619bc34484670982002499683c301ae1e4c5a4872908562b1c1d284191f7220f45e98b55173d2f4e2ef86991e411ca6394913d052617440d6821b17451ca63448ba90f262f4c113872897a7311c3938c98975332bc1138ba8969316dc2df8ca08f2701343c987ed8b96035c39a87330e62066c2158ac7124a146428e85af15aa17bc309870b0eca3312229c46700124cb406b819b08a6321c2e58c4f19161fb4218877117351fb639a87330e622b1c492851d0b5e3254309876488a719bc3448009191e119c99680d70fda322c2298b9b15672d545e9445388622b1c28e8453192a1c9c1c58c4088cf19bc3448009265a0f0c06b873108ce323c5a48be317362acc20c8bde95671a246478731189e2acc6454c4f8b962fae39a87310dc619925f1c009044e2f4c6454be18e622f7e5648bdd8dca2b425e9c009265a0f0c06b87310ee2086c2e5841915a22b1c3228aa69693119c004932d16922e6c5aac21b02b12d262338009265a19bc3f68c8b0d12323c3988ab38862298e56d86e515a520d601b93328fdb1a2464787350e621744332913d18821b8c3938c868dc71ad464a44678cde119c215842d0fda1b8a409c5cb0ee22e8a3f6c04d0f27172c3b883a917451b8e216842b0d121b8c3948689044e311c9858c988e532e445d48727173d1b8e34480090786035c398913d0526174465786e32739119e3378009265a0f0c06b8ac715a6119c6f386e3a71a1062233c009265a1cc456d86e50cde0024996873115b6155c06b86890e6a2d243718ca10bbe119c65782270ba219945d4869117fd119e2db85df0d32184441e883b1f7240c487f800108ce0f1c25891031ec11b8e62689250e6a1ccc192832b0336172c2d785f30bde0b746198cbf055a2af2337c009265a2f643c986e30cde2b4c3988adb160a4122371c00917b21e4c99680d70a6e150c27685d50e521b8c5ed4793885610b45ee822717151ca6563851915aa3f143858be28dc71cd439885df0ee22e2c5ff86910d3219945ee466f80124cb45ec866f0e661cc437b800917b20f0c06b87350e660c74398832b03362f84150939d0366005402185af083211a42f68bde8cdf0c7429b87310656150c2e885d524e22f745f084ed08562b4c56d86eb156506de2f793468013002433781b717d21b8a237c46f10311b8e3938c5084f3035c29e8325272e2e12047c0d70a7a0c949cc4009a6e245246518c5d0cde06dc06b87330a7a0c94195808f0b22174438a8717193213bc28782a917de0b6c0048b7308264bf2004c009193a1acc8344009806601942df839301ae178c31283c70fd61fb43f78fb921be445c09e80090dc62082047d3712292328c0db8c5d0cde1cd43998279009a06c439485fd16e2023c9978b728e53311406b8c290e524e045b9472980ce00cc0ec93470bea32742388bbf230a1a2c81888351092418c5f782a909de4d3213ccc4518ba1b7c39a8733063a14dc195854303360a842768bdb036609e4265801500862ad42d78b730bfa0764614466f836e4dc48a480d70e660c94398832b0f2631746228ca1194617543448bdb0dee00ec260866f193216ec88b87dd20621ca44098c2903b2418c5b984ef271d204e39885d50e661bdc06b8735033617f49c247298f26452465087310baa4dc43378c990d1231742a3831d0a6e1dc45cf846302ea10c456d8a630e5232c43d7466f8cde329a3c9c7930b6e16cc9828c610cde31b23c9c1b726e2035c29e832517a620f441d883f1f7240c487a8793189a2d24632932310264e645bf48138bbe00cc8aa936723de40d4258841d0aaa204a3c9d37101ae066c2ea86890f262d546338bd517d6104c5b3805d22552fae34587350e6624842d785fd0bea3084631867f02652d5634485d501ae1ccc39886f70982445c9aa803b16a92f4e2ef81b701ae1ccc29e83250e624d6c2ea86890f26184434893350dee13046368be70076445c3f3878d17a64e645c24bd380ba113a3c9c6890baa177c0db937101ae1ccc3989393189e30ec5e9803b0dee130488b87dd20624c543c9935f17d613bc03283c6a62b177c1e180d7064a0cac98a8c1f078e07742778b63271f1c649c782daa727035c29e832503ca076c9c9939916bd4e4e2ea80d70e6a1ccc398819b27262e042fe86f7270b4d7c2d7851911414d6e06b8c4d270a4c8e0f281db16fe4e4c61941b7a6e2452406b8b05036e328465f85df260a2f44619935b10764c8c9c2c6110d224cd4661535b97a230cc03385df0d1640c41e384ef0e320aa4424932383ba4e045bf41b7a6e206dc8f5ccc517d31b1c99a47e58d224cd466241b7a292035c3f281b723d62fa45ed51eba73e31720dbcbd1036e1b1c61c4be98d8e4e825e8c7330bfa47aa0dbc6910d8e06dc58293050bbe035c29b8543274213b49c2906309de1c6415493a7109207745aa8bd126b63ee441e938b082614825e8d38116cd2d569c08b548fcb))) (q (q (ReplayFast.packedGroup 6 0x14dc0cd85d51be62c149904037991e1c849ae8c908013002499683c3074a025401b8b9b009206c484f8bbb08e232347c686b1192900de004932d006e05041e18453190e18e464783a5012a322c2ef839301ae1a8c0d6829326e51a8e2db88351fca10c464785370e62150c5ec84ed09962bc44b78b350c7a1b84410409583fe050400483c308a6321c2db80d71916025464686250d26086c5cd84310d133ed441a40958786002404a821b173502561e1800908a6321c01b87350cde30940ee8b6f012a03bc5dd46398b6e035c39a85d5074a1dc46458b9b086220d43f088450d1207fc3248c8d0cde30940ee81db0c711a262ea81b1035e010c62081e516dd18e65b7900f1881114e00483c3265a172c5f585cb0786050400480d70e6a1ccc0cd8c8b08a632342f186250c7216bc2f785f319223094344917d17351a260cc85bb072620d43ee90310ee61c1c8314639878600246458453191a18940a085bb0b96035c00a901d03fe1dc45cd8431106a1f84339923888a70f0c00484530d523252229c73520dd0f0e39a8453078617b43568684878705041e1842b085a002499683a51746427c2358bc28787114c34483c320c211ac5df43c38d12002499683c301ae1a8c5978419008620e400483c301ae1a2499686a3165e106402184530e6203a47c68771036211ac1288b890ece18e2351c4530d1241a4004932d074e00dc3988699185a32dc0ed8b59188d1a2622986b10d12114c01b8009265a1cd43378ca708d61a8c84f8b8d03ba02545a646a3865e0c945d88b8903b6086c5da90d92492031a344c69108a61ac465386398e6a114c337814108d6394c7dc883d0c7119be12185f90d1d18e60a085b70bbe035c5e780952715119e99683a488a70024996846908a60e94655445388a611a40a0803701ae16ec215846716f600cc81a87dd206218e43618cbc8c732dec64e85df03ca07748f78c4b18621c2c5e88cba88cf11a42a3853d0a6e150c04a846b1fd1114e2348453193a172c3b88ba708ce03ec5bd44678b961dc45d385470a7a14dc2a1846701e23fa2233c41719f9114e0a0846900124cb41d38cab08560f0c06b86030d322cbc2358419012a2f1a1d3c7350e624b8a126c2570ed10506004932d0e6a1cc41268c5d0b96050463086650d6a31b20a0c24d18ba002462c873502821a4434a906f18c505060048c590282093462e85cb0012316499687350e66066c2f685af074e2e5421786ad12e90e9e126917d18b90e9639a87310ba2114a126c00918b200dc234846b18c62edc1268c2103ba2d9c04ac043107100de01b8095172a089c6308009265a2aca04ac037074a317404a8bd5009a002462c932d07523184217869915b231b43588140874b00dc004932d0e6a1cc42e583a718c20e943324095801200dc62c932d0e6a1cc404a8c610ba219940a086a318d90256004803718b24cb406b8731012a2b445638645085e2a9c10d8b94812b00dc1d38c5d0bbe035c0048c590786106423385910baa18e46338095268e308204acc6518ba044c04a8727240518e601b83a72729119e1d3803718ba119c9ba8c6688cf00dc0048c590e6a1ccc0cd84670b5e17d40a04467801200dc62c932d124a10bc3b88b94874f00dc004932d0e6a1ccc398819b0b960e941d38c670bde16bc49789250c7e24b21d3c0d7001200dc2e583a523ea1c343858e5518410e9662c8c6d0d5205062348c62806f0024996839301ae1cd43998731033600dc01d81410b760e942e583a708562b1c56d8925124640d42d787dd0bb217b42f7861315b21a5431c8cbb0e0a1dca1d3c3a50b9605042dd80370076002499680d703360e9c99e84c1222e1f743f390310f1a119c5b78043082e409c80d8bed106e3242233c05d010d0e9e08987350e6614dc398854309da323c5f084cb14c62b7c493863f0b5e184c56e43a5828200dc01d811300124cb406b85370e62150c1d285d509da0e9c2ef8467191e132c56f8ad30c7e3d42233d0ff1f4a2f4a1d3cc87194210ac2658ad2874b05042dd803700760024996839301ae1cd4399873103360e941d38c8708562b6c4928923206a2b6431c85af0fba1a542ec868b193a1dcc82b85f51852328c3888848874f0e940a08009265a0e9c215869915b10e9e2ef81410b7600dc01d8009265a0e4c06b87350e661cc40cd8771074e2e6c3498431106a323456d892512461f7431c85af0ee617d43828c90874b05042dd80370076002406b87330e621a4423385df0c223d4441e84c109963ee487f83a488cf1a440a085bb006e00ec004932d0786035c6438ca708562b1c81a84190fc2010c42281b103fe451c3588c9c874f16ec2ef8611107a3ee487f88351735050601b8009265a035c39a87330e62050464585d10cca1a443718c870bbe3d4426084cb074b1bdc6474141806e002499680d7074a0e9c23381411752132c56489270cde204c64c466f8e6a1ccc398819b044e17445cf85af0c2619920a0c42d15a6132c657933b02823282233c009265a0e941d380370bbe119c2168bff15a61a5c2658cb9269232ba233c03700124cb41d283a70bbe035c5d484cb15a6120c7a843a78e661cc498b43a5806e044c004932d01ae14dc2a184ed0baa2c141d283a70a32145c563848115990e9e06b83a708ce1c2c565851d09022b82233c70b15a9) (ReplayFast.packedGroup 6 0x35c15ec0931709035e0048099049a023c01d930f0742035c99b860081af00247fe829501320934047827917d230e4126808f0d66002420280d703ba2b3c08c87e484f300ec826424d8012102c8949376811f002497a803b190e2e7c04780f916e50266004803b261e17bc04c8c0d190d02660048b4b261e17d42fd805117d230e465e8199001210143ba8ffd052a4c3c2ec8c7303fe0264004840501ae1cc456881dd04f102662148c83198632dc1c985b50c4a192493c884280a3002497a803b1ffa31cc398937726f612bc28e80990eca325201dc00900a200ec1268b4b18f1093623e800907e64dda028c03b00124c3c5a58051049a11a4655424d988e17b42fa93391931014601d8009169611f49bb930f00a2083c657840b193211a465585f526a501fe2358469178d00ee004847d26f612bc9bb851d001211f401d9377049a1cc42068678807711f4004930f0e6200ec205807f0bf2093497a937b095e14743b282cb057a4e2465342cb8d32329a15ecad9085e2eaa126c009007611f4126851d26f612ba126c00908fa4dec0048c731ffa12bc97a8099a07e095c809407f801200ec1f9840b0c6e11f4639873126f612bc28e807f049a1b2203fc7310eca015e65e8469190500ee23e9377001100ce88384c88013066c02b800921f200cc15e85ff00f639c42ea8e0904820f5c285807f007632e42368bc8807700ec236934e80771c845e54033806600ea03fcbbf08da327201dc00921f200ec02b847d265a03d407d8bbf213e2e7a019c03326ae0022019c05700661a64004803b01ae4d947dc883d1b6601fc0f28c35183d01fe06b803b0066015c34c93651f7220f46d9842b08fa4cb456c8f210bb630e43588c3080670b2c02b803318c210b45d1803b08fa4cb407a909f178500ce02b847d265a00cc1d28c608067002487c805708fa4cb404c803b0066015c81187dd0d160b2c03f800900760e9c61685e100b6444c154870d1a2200aa1d3c009033639c42ea845280ff002401d805708fa4cb40f283a5188e2c14229400980ae11f4996800900fe0e9463c407f801231541d38c750b6e015c23e803b00fe10641c8932d01ae1cd4398842b26ca2cc44b18ac70fba07940ee8c3d18462c143378c7d18f618942ed9278874f00ec0048c550066015c23e932d01ae066c2e583a718f216ec21590350fc2211420981ff08ce31ec20186912075119e34a91468827002462a8057074e31e4215803b0066035c2dd90350fba1a2c2e583910e6a1ccc0cd84c5203a00542d785ef0be61a1463f8c2318fa454c14a8c3c88071cd439985ed0b5e25d43548c82874f002487c805708fa4cb41d386b5190500ee01d800921f22dac20181ff18aa172c02b847d265a035c39a819b074a1dc463c8b970b7610ac41a87e1108a104c34886950c71104e39a8733228e31ec2f686ad12ea16ba01dc057001200ec5b5841301fa2e5a209c05708fa4cb45aa414188da2ee201dc05708fa4cb401d8141074a2dda165c05708fa119a0a0c04301ae14f41928401204e4bf204cc3a5193100ee01d81410132015c23e932d01ee03f45e3909f174d026606b853d064a100404c8c2a828300ec1cd87350e66066c5b98b7b0bee16bc2ea809596fe1c849b6403b80ae189434a803b16e62d9c2d985db085602545a68bff1ca61f743f088450c8e11b45a8814116be090415e414196ce0e440cc81db0ee62d8c3709358812b015c23e932d213e11b45a8403b812a0b2c02181b1043600240cd8141008606c40ff85b300de015c2158649108e3f9472990ff00762e2c20080908597010c02b86950c4a035c62e85bb085602540d8877103fe1a245cf409580de1644318405780ae025400482cb082631d2342c5d90bda17bc2f98c7b18fe308c31286cd03321dca209c00926f90cc639886c716b10b2e02b90f9181a025202bc0950012015c1658c5518c641943578c6c8597015c04a82cb0e6a104c1988b7b0bee1a143578b84882700240478b6a8597015c04a82cb001231ec9b483c3a66a320a165c057012a0f0c06b8413160a4dbc65c82cb0d22113e99a8cbc85971cc41658c3103ba36cc41e8fb907f22f7497c42cba3260b2c9a7441380ae02549b783f90c06035c192832b1896079420987df17320b6c5f88abb055e1eb2209c5fb2619015e04a844f00ae104c2ed83c30d2616cc06b87310d461b8c7dc83f90e0a07945688acf0d8e4cdc019883516c21914553821b17551c161e185b301ae14f41928c3b006620d45b08b910852427c61546e38bb61a4c2d980d7107a18446d981e50dc6307a351c3c30b66035c5b186a3107a1844393872527262dfa351cb67078616cc06b8fb9106a2d343518770889f015c08c935d23d50466582860317d24de202bc41307861a4c2d9800901ae31545b5805702323ee441e8db318462f449a5411981ae20d45cb821b21e2436463e829302322f5a02bc0330bb61a4c2d980d7187a0794790883d107e3ee487a883516c22e5c214909f1772015c227441380120cc420980430ce2035c197853d064a33fc885808d18462ee4127806b045e061c0698a928dc717fc03d83f91fa11a8e1fc90e68c7341bc63d4453995e1c849ae802a87874d045f48cb686630ff46824141a6ea4cfa04ac00918e243e46438037001231c487c8c8707361cd42a383310a7a)) (q (ReplayFast.packedGroup 6 0x95c1a58619071a0dcc38b89228c6303ac2b385630aca16942cb801d00460e0c371825704a2199484086308dc70e0c3ef80eb0b0a159c2b185650ac216942cf8597003a008c33685ad04aa1b24840861d0d13146c37145ad8b4a165c33687df073617547728f1308d23be21cfc3e107da349a075c0eb095e1a22075c39f0f7e129c075801d002a0232075c39f0f7e03ac0118015094a030c2c084a7003a00cc34a8f628067008c19285ad04aa00ca3dfc39f186e1a26075868911051b8e441895311551a260c488888d0b11c45dd46398fbe0e6c63d814118e1185e9bf8c7116d60fa462a45ad87360e648948842873f167c2cb801d002a16a41cf8581024e1bdc28e8f4d011622841cd8399108624147b1439f81d6162c2bb86170fbe19cc2488efe81d716942cb834d02e216b41cf80eb0d0a1992075c6390d9a15d425785970b5200ec8ad91a106e6167c38f80ea8c7316942cb85a906ea09448d0866722b600ea1cfc34d02e211942cb80150b52008c3718c6f0b5a1f7c00e839d073e008c07288230f7e250c31c867f1fd216043448ddd090a25d23dfc01d0046039441186730f7e035406988fa8f7f1f7c6f646e386ea09448d080c522b61b8c20945ad84ae16b2075c8ef003a008c07587df07363c6c77484711be116b60b089191ec616042328015004603142bb834d02e20e743df801508ca008c06285ad0b4a167c1cd801d0b520e6442890ef100924662328015004614f412b858b094a03123efc5a50b3e493c48c8927117224942b3897b12de1cdc4c187df024d260e358924e92f7249c45c85770d5925be4b788c492f30dec0c1496f924e22e4492924f0eba1a9c8cb49638e164152371c581024f049c3714805900a13224a9c8b1118a3e044444925a49e24944a5c94b113925366bc81d71b11252e0c88882924f249c8b949478326220a49dc4970936259a497d325053924b67618ed907be3522493d24f124b16942cf891984aa1a3a436cd31123234f239fc86d0e7d248e49189251e1e1c8c75249258e421c9c75749239d5a3c743928f0c92330f746a948eb91d6190c46f49159df217562ea89831276190c4bc443b9232249421d892e9223317c27391b2920b302465248db8b3e165c1cd801d002a0e6446d48ef8e1a254a402c7ed23aa201246dc61921ed211e1818f2690874ca498348378b4a165c1ce83992556117422f856f0ccd20d60c788888fdb0e6c1cc87ed1d760f74410c3e51a51204e0698dd68fdb0e6c1cc8eb1074e3b3a292c3d90a491f9e2bf8f071051196632c91968fcb05842b88f628fc30be41c647738ee63e9a3efc5970b521be47a286f68fbb1be48e9465b8ae60d6c8cb92150cb6314a3d6c4831d4d1ea63af87938cb647023c6cf9f24ca218a3bdc77116d91dce00a802325421d7c062865b232d1d161ad817485430d2415047299e4e18fc43587fb086d1c463b6816a8e0b0d0488846cd8e6205842b98f628cfb3b0c2188d908543099417c82a08b7f099417c837305b5119e240843a871f220c0c988b88163236c4b380b11265049e1c78f63073231ac1cd8c8102c2058c00e801508ce049c28e84c907be022c5c14127873231ac0b08027002a049c5f284cb11550e3e1c787310dca23121c7c39918da16fc004831d06560e3c382894b053e19f436683d90e0d1b36277839918da002460d839b1906167c1cf80510fba40c48318c3917a21ea428a467d8b3e16a44bd85e78e2a4d121c7c39918da002460d803d0b7e0e6c641831d0656167c013801d0b520e3c139829f0bce0f6428c80510e2a1f743f38cc520621dec41b81a917ea4de40ab82c9082e30e40ea8b848bcf1c1c450438f871e179c28c8707128d179e2cf85a90e2a4d144a6438f8012306c0cb839918da16fc1cd8c830b4a167c1c78027003a16a413b8c510e220f6428c80510e2a1f747f28cc50d1640c42f386cd106e20845fa815705920aa461c8067038208ac33e868f19791c4639887070dce25b2383c39b19060e6400e801501164c9a382c0091836009c00a827304f604ac5f346e3873a0e7c6608cc30a951b862d28597073a0e6422d845d0446199a359d0070afd1abe17b8b14895f1594398839d073e12ba356c889031a2272354c6a919aa03cc6b446a981f203bc67244f1883a121427846a381de03cc669469999c603e46b346959f462e1c89646898b4a165c20986859e46199a33cc4911bb919be3398caa8c8f0cec79388631e5e4ae2257c163095d18c630b801d0046038c3188915031223ba318c0150046030c318863f120a062446f4639922203444a146319b3603bc6f446179222062447545d58baa25d432289388bab18fc32089348b771074339837101a63bda2dbc3771b7d141e3988766895f15dc2a544538406114a233d27f1171114e2188934885b0df479d44138ac6478a165c5070595100e2cf85970c2d0e9e1f59246874b0df40c142cb8b3e16a438a42958b0e160c7b14279890212344ba424d96e2039208cc5910b3619a204cc0590131035e2dc8610813300c40ef8086811f0d1432085510e7d014601e91168077159490d400980123ff418e832b007601442029362807700ec004930f1ffa0a5404c85fd011e41340048be9261e02642fe8cc50232023e004930f013217cc0474099813200247fe8295049a023c13c840517d2) (q (ReplayFast.packedGroup 6 0x126c62881df03a62e149698c38893700540048c1b0e6a1ccc0498b8503c607546538c39033a1e642f985af0b92121e8998c6d0a7a0c9464a83e925f910be65b8c950012306c1978547063a14dc2308bab045210bc1018aee88df0c9c18c829c889f19ac2e7845c8877069410444319a3234741f08d1a8827270417989bc873b0044876439b9e5e45b21ccc6e51e2d022e40587f880471c2c00ec4b10a9a15fc4138f2f101e1d5c3a984f5061e11ba00ac023113a0e6c45c839d0ace0584011801d002a1ab42bb84af06ca3d8c462831d02e2044c209808b11420e642c4870688270e6c45c851d0a3622ac45884118dca155c438439d8046252a1cdc02322e50e661cd83990c2d09e68d9917f18bd03ae29b853d0b1502c63728870810314c488340238102008c07588b9106a3c8c07588b9073a09e445f87df0b3e16a4255867320221d9436685790e2a02c4458440385f23fe21cec25700450e3e3598cb48047008c040c0eb071d00ce2bf90072031009e339901880470e740758525117200cc450883506ee0d340138023094644ec298808080670e7401980eb117210443f284030a3d104607584ab004d0e761ce856d069a008c89d439d82c200cc2b68f63004e03ac45c839d0946148c201c57910690e761ce834d0ada05c40138fa908a2104c273874e873b007400a80890b2e3d140da80270ada0d340b8816100663d8c07588b90b3e16a41ce92f1106a15e4256863b0822139c38a840311160f0e1e192208807398c73087211cb10f0e0ea81e31cf10e762b68fa902c200cc7b180eb1172169400e802304aa07f441a834d02c20ddc2bc85c121460b2e6548332852b07940f08d08849b401c8cf40c98aa21f9a040c255220d009e4478081004e236c07588b9073a0e64950848f118a15441a289471c6a18dc39f408181022282058c70b1df9020604080c9080602c43f640c9804e020400e883701224402058c0eb090e22e2040c0b11142009c00a83990046030422f80eb1172007400a849b011a0202058c02711420e741cc8e35069a15c407588b9003a05c4048848701030e6c1cc87ed0d6a24b2013c0eb1172032449d80c90b3e165c30e80c90b4a165c013801d002a008c126866d0cd209543b983a9018a023404080030fda2484058894c849b0934064839b07323b4475e8eeb07ba259c49980150046031485d424d852a03243ef8637078610c4126801d002a0b2a218c75f0d910f0e14a80c9003a005431882cb811a1fb214ac0c90b3e165c30e424d9266259c32189688193165c00a824d019206c400140c98b4a165c1e18669049a16b4064844f078609343ef829505963bb42188673127110c600a8023040603146c442cb852a09343ef801500460b2c2188203087510c63ef83991d7e00540118935086210ee0628d8c85970a5434983c3127216b42d285970cd2093407588b9002a008c0628fa708750a562d28597078619a4126844f1dd607b42d68033052a3bd43a18f6307163a5c39282cb005516b61e1824d01d61d942d642958e4e0e2c74b40c9802a0e6401191971df2032433e82951b2116b62d285970cd22452227c0150046031420b85a50b2e0f0c334824d089e17546c580f91a81113e00a8023018a16942cb83c30cd2093407588b91f4e10ec0c988d0887710ec0c988de887702bc0c988eb1b15104e075876487870f0c209839b07321064361801500460324556441381d622e412685970736007400a83990ee60f0c20c81b1000610ec12a86c31ffe35240ea8e748787005400e8088849b03ac24788b8824f0dbc33f80d51ded00ce29e85370b3e093401984110d821b147a6812680670f0c12685370e620e741cc80330826118c955831d0a6e0e6c00e839902e2024442188a0806700cc12683c30e6216942cb84a30cce4e0a019c24d07861cc401984a3117e2314320888e80670e741cc83c30a6e18dc23192ab063a0074019809102e100ce1cc824d0a7a1cc41cd8843126625b4320803312d10f0e1e1824d0b5a113a318c967126619144b645ad803a008c8c3444f8b4a1cc42cb866d0baa4e0a1e1c3c30a7a0c9429b80eb1172005401180c51f523cec93f43c38736093422783c30d8e320a1e1c39b0785113e126844f0b5a4cd45e745ad8d8e2f3a227c7df08e2093422783990fbe11c463184a308a60f743628c9c88a714f41928c2a882716942cb86bf0ccd09363ef839b08a63234638868508260e6439885a50b2e14dc1ce845b0cce167c2d480230499114e39885a50b2e14dc1cc839d0826116c333859f0b52008c229824d84aa0932229c7df00fe18e2209c7df07361cc407588b90b4a165c33685ad002a008c06280090732123c0018c5908a62e6a14ac203126903ae3ef85a50b2e0e6c07587630ec2161c2c18589052a199c20985d503da3d8c2d6cc79195611a46454295873603ac2c485830b0e1d843b185a50b3e165c00a839900460e1437082510cca18648838631052a058483a8b9316fa16b44b3463184a20074013801500460204075859f0b2e1d8c30c87610b4a161c2c486e10cca0e2c1a5832f001208a4061924100120e6c1cc8b6d1086106449045ad8a3a1a22075c7df01d616142b385630aca15842d2859f0b2e007401186310cda16b412a86c901ca187441186888c6303ac31885650ac2165c2d486f70b3e) (ReplayFast.packedGroup 6 0x14465e85e300ca1fc4160807b1872019c89c407b8a7a150c03d4065a0c60f1c61c80650f322fd2028c0151596015465380391906002c0048c1b0e6a1ccc29e87310a8617b448f8ad121e616bc66185b10b9231b402887eb20c630e403dc79917a21452028c03d1f721e9402886eb0351015615e800b00f62f4461c80550072320c2ef8009183614f4192803107ca4d1c2c885f5197a02348f784ef0e320b3497e408d8012306c39a87310fd61fbc3d2883f105e035c0ff86910d26199c65b407b80aa00e4641853d0a8633140498b8507ca01ec5fa851509e62b2a03dc0391906024c5c283e5198a015403d8c39011a0aa49a1408d8072320c1f28009183600c42ef85b9011a4d0c38780cf23de40cc81540cf83fe180c9bc83e50012306c01885df0b720e4c0cb87310e1e1c248f787eb0fde1e94810883f035218f406b8273196e1a447e4408d8e621c34590407b8072320c00582c907ca1c3455d40558012306c0f182bc8073002460d803900f6329c0eb805480f700e424d8be726ba33140048c1b063a0c9429b832b0a8617c48798cc3054a09ec8938c6d09da132c871870d26d62c2a01cc08d0072458c6534039811a4d746628603019e00e464a83ed170a44249bc4039811a002460d85b900f62f9c01c87a7108a4d74662936f197a04cc2268131175504ce30183fb26f104c60048c1b0b7210a42258cb70406192203dc009183616e404685470a6e13ac27285cf0fd232dc214807b1756118410181a70f4e2114324936f197901ee04684e50fd213ac2c880cf089a32541f6807a819f14f419280cf25f900e60048c1b00721ccc39881a904de09cc85f8cc2819f02349ae8cc50a1a392c8ac408d811a033c09887e317e904c629e8325025e4bf2067cc9501262e140468c6d26ba331439a8731019e2eac0998ac7085632dc111866d178204c2099c08d01262e140678bab0012306c63685c3007a4d7466287350a8e14dc398842908b6088c5e08ca70bba44343908691251a330a098c5cd26f1033e07d8c94811b31b40468ca707d60af2046cc6d011a2e141f48099a2523252046c5f118da002460d831d0a6e0cac2a1806f012243cc5f382a5198613b45fd407b87a62e1202acf491871002e0058c5100aa48d466287230556330a02acc5100121ccc18e87310656329c393931d19861c5c3108591036d002e02a807b1906316c0058ca70a164c72005c05500f6320c2ff800b064a0cac274921f05bd01ee00a8055033a1cd4399807b194e17cc06785ae80f731440048c1b011a2e140ef803107ca16e403d8bf501321e243d28179035101ee02a82d9263901561548c510012306c0468b8503be00c4192832b18720b7416d8513190621243d887a5226e330c0bc850f03523f142dc8ca6801731440048c1b011a2e140ef8031064a0cac00582a900aa01ec61c82db029e01e464188490f621e9489b8cc31f8a05e495b8ca680f7002c0468b850e6a1ccc29e832500e601ec0e38c8316e2033c65383e51855033e6288009183602345c281df063a0cac2e385c91f32330c993827715610156192832b05ba01dc16f400b98a2002460d808d170a077c29e8543001601ec03b8c8317ea01546628515055e13cc55f40558e66342a005c00b198a01546888c8280ab002c6628c3918a2002460d808d170a077c39a85eb00aa1ed4099910504562fd40388bcf045e4c4465e4055987217ac0058cc518a2002460d808d170a077c01887331fca015466191370f461a2c099910517ea01c42878bcf0e3e08bc2fa8cbc80ab1cc43109123246a13046369355194d002e61c805518a2002460d808d170a077c018906d0f621e9489b8cc3001601e464180cf0b3d002e6288009183602345c281df006230e402a906d0f621e9489b8cc30f6a43d43d990df055a2fd404c80cf190601d45e7800b09de034c00240cfa2464c9a005cbf5187201540048c1b0062065c197853d064a01d45e7818701ea32549b78cbd049e08bc49f8a8f160204c4067800a85570024399831d0e620cac2e3892f259106de86084e7053905e60048c1b0e6209cc13b8275198614bc5f3416989ca04aa046c409187206dc628853d064a0cac046806900d62f3c5fa82db030e0aac0bc8a80811b06dc628800918360c7429b832b0bca05a40464409836e31440048c1b063a14dc19592a51fb205a65d5804117ce0a740ba827502d2297a0dbc1b718a2002460d832f0a8e0c7429b832b093648dc0e98be7053a30e413a92a500da186c5d58409196e08a42318ae718d906de00484af036e48dc653931d002a325439a87330a4a30e40ce92a51f6e17f42d78bab085e32f42e785db0d2e2ffc636452585c6320c2348cbd0bea4d1a0dbc4af18a2002460d85971872074c61c8c510a4a320c2cf81b71989167e192832b0e060b748164597a54a186c217452598a20c9419590e305c62fd416f8cc5055e2aea257cc9518a2002460d8547064a14dc19584af1872074c292859718da0f6c64190e305c62f045fa82df198a32dc22d82af08562af22cbcc95095e14946288009183630e40e985c918a2002460d831d064a0cac3e791091806406c14e8e0717ea0b7c66282af155d149665383e119060b8c98e44af992a0c941958fb7095e329c1f083e7190631b46018b98895f32f464a879508da2f3a24dc0091836)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c420f91e51c8a060c04d8014807317d47dd8629007106de03a8fd2832f339c9164179809636041e085d30e9d056e315809f084d005600a815a82d300548ff414b802a42ca0a0c0150ddd04ce00a8b2682630054905412d802a4a0a07dc0152361035e00a8c84819f00548fd40a5802a07e204cc015187d025600a8b68812300548f6408d802a1a02043c015029501ee00a864c80e7005432b406d802a3f2a032c01520e1014600a86f0807300540964037802a16ba014c015005100c62f0805b03be00c401b9113010e16e44198788806f016c0ef803121d1002e7e8859b084d001e3b2816a8003002c0008007007200dc5f4805080bb13946d8405180a24c6c028832506560b6c688805d011a019464883e718cd019603283e7263d01960468a5880bb0144192832b05b6344498440518126412a01bc001000e00e401b89c280730004032805100ba001c036803926c24c22036c00906560c7414e87330a7a0c9439886f90b22073497e406580a201740008009063a14f419287310656019414f84e7164601b40398c2a80db3f342648067a3c21482032c001000e017402887310a5e14f419284c924860744984405180ba002c00080071e9201445f4904a80a30c94195806d201a014202ec00b000e3d240ce8603065e151c195854304822fa4033806d254a024422980a500ba0192033d04b08a5017600a8c03008a358a02ac55722e101466d182df039100de0048051006e2ff2028c00903c2076c5fc40398a7a0c9497e403783c2075c60f4007807200540048c0b0002311400587350e660c94195809316e6077c01880071852016c01b805100aa328c16e82ad20da24743d887a5226e328402e85af0bee32740338c870d8e19cc9c8406787d2023462e405d8e622b140048c0b006216c42e985cd2056317464c83e90c82321c3638ac280ab1ccc192832b0a2617ec16d8716806f002c0008093000e30a40048c4518162dcc0ef83250656167c65180370a262fbc16d9124806f0004622800b0126001c614800918162dcc0ef859f194600dc23e86c71f122b3a01bc73500ce1ac47ca40078a7a0c9401b92fd16e600dc028800718ba0fa45f48c86800f0c941958007190e03d45df82bb04821e3a01bc0370a1a316a01bc077033a31140288055006d01465f4805080ab002418e832b00ba01548a2829f00bf013c0b440558012302c622831d06560a7402a405d8012302c622831d04ce041c02ad1f917b500de00a8b7318ea01740048c0b03be14f41928c5d10862bdc5ed810701f22e7c0238029013630aa003c0f301f22efc5cf82a70b220f42000c00b0662002c0048095000216e42d9807b16ba303a000c0010016015401b809500fe017c06782a900120264003883d10761e94818838b01f6035c60b40fb8012344438c84ef20c6300406bc0311fbe06a2003c5e10e62001c308409980aa0254000807f0e1a017a03fc00903ba078c5fc405f8002025401b800b00aa01fc004873100be304c618838b0bc2016c889868b0ece20ec34880d680bf000404a80370016002439885db0132016c889805f0d16000c41d838b0d2e36cc3b386bd181d033e07f8c248133015461280ff0001017e2ed91130d1620ec39880d7000f1a445ac4001802a026404a80370016015403f82e700122dbc5af8b7b16b62d1c1c581990bc21a5c2dc81d701ae11a441e883b16d63ee43d2868b00be2d4403a80cf014e026c07d80070002018c0d4882f16ae0cf40ff8513170204c40dd822d026608ac850825d029a1af41ea8b770b4232246da804b16cd04ce58d87510cf60e0481087d50d9e0a12098c33d000e066415882632736189c3128f7a81f700245ad81d70bc2035c41e87a5019e01d42dc90ab0379033e0048b5b0e6a151c29b8731169a00d40d3882f16ee07fc35e844f0ccd026601b809880bf08bc02f81bc813314f4192900d25f9025601c8094806f00e401b8095990e024c07f8b72806f024c01b808d012a0fb41f38b66812b4d445b74037a09602541f68036811b1ccc39885d3266101fe1c586b10a0d01ee00485b90b6a305202ac00b00aa1ac4834405580723d2402a8067990e32742348c7480ab00e47a48055001201ec0018c71191a01fc0f18b6f00ce1a1203fc67f08e22aac1208bba80f700e47a4805500f6023404c8c9700fd02662348b7b01f62e9a046c0090a8e14f429b854316d63d9c63d81e30cfe11b45558241177101ee033807f028231ea033c06d0d96215202ac0551e92019698c932a80ab3d2402880451fb101468258c8716e60f8c63a40399c9e002e01c805100aa329c00580091836024c5c281d518721e64243403980a2015465380390012306c29e85370a86172480d91270be630e40ea8b85180644a45bc405180a201546538039190601942f7808c80cb014402a8ca70072320c29e854300ca145403d8c03170a0f8c04c40658072320c02a8ca700a201946628067064a0cac3868abf05ca17cc046d12700f5019e02a8ca70072320c005879918721c3442487b10f4a014402a8ca70072320c033807ba1ba4c9a033c00900ce306a032c055194e13bc032934480cf392c8ce8cc304de2f9a032c7330bde1c52028c055194e01440328cbd0bda13bc39985e680cb015465380390ce2015c3398c950d8a2b3a028c055194e00e4641800b1596) (ReplayFast.packedGroup 6 0x58c2d385a10026006c0cd802101ca441c3478e450a7a3dd41a4834d018206844a08929126e253c472867f034a02ac6ba41a18326234c8ed88cc804b424404488c111320cec85b8399004a0dec45685a1033a16ac0d0871505ba2c52012c01b004a055c24d43998a2e478445385ad112e155c37285428663309c195c39b10c50b2e712916683570bac7e7403d917600f404488c0807b022416587670079067e420854a82671fdc426869a807b0b2c2438089059604cc0ff85a70b32067c0cd83571e46199411485990b4e1994198833b014e067400d819b065609cc42888a30c7e126479f87291cba39f46ad81d7007a06ac02d83eb0f550cae195863f11450cae2cc85ab06550cc62cc85ab12aa18fc1988f45089d0cc62cc85ab12b21bdc1cc41338596022412e833108120f4c49886410b32169c33385ab196e04cc227c7dd128904ce009819f00360084227813287a70f4c2cc85a70cce16ac65b818d08a60cae37c832b1e2d114e009819f00360084099837d1109102616584c086630b2c04485990b4e199c009802101820cc43b7847b1262235432080ab092216246c5433188f616642d386671262235432080ab1b350b2e198834b069a0e241c380890b4e16643338013004203040ce819b05963aa41e9c64111190b2e48b82cb0c82366a198c40906623dd429e845307a6008488388f711e218841c585e0866316ac2cc85a708a616840b180e107a6102425f838b06622f3225fc16311e2188447b445387a602242d3859904a2199c25f816308a607b225fc0890b32169c128866707a610240ce8f750a7a12fc2da86110c8223cc92f82490ce617aa308c611185a074c62345b58a7a0944478891724be1904124866e897f02242cc85a704a2199c1c585e1196e190448b43d3897e10240bb801b0042038c0ce819f07a512fe0bb84090b4e16842cc85ab01c222442d385a10d0e03440c484bf1eea05842da8bc4897f19d45e3442b868a4732204c5ab0b420dd41b984bf070a10ac20445e18b4216640ce8c390bc2075c30c8ca68c43169c2d0819d03361a1c33a85eb1eea312461781d3182117ae2f58c4b03a630c230dc2f3227d185e1be85a48baf15bc3a742d585aa0b3c19945c38b4619a22d9c5d7227915a6250925c88930d6c8b443bd877a45ec201c449087a135c2a54011802200340ab43258ad20c921e3c5b30c910e9e1f383a683770f1c0dd432186e6100a0d5c5c30355029619080a482b7111c0ad43fd8ca63f021d5c3fd075518460048c0e8bfb002460a45eb8012304a2f3c00916b5178e0048c0a8bc3002460d45dfa4863d922eec34f0e71176e58b922882970d4c0a545d5843a43aa2e3c36f0eb50a36004828c865f0b9c67740a5865e02922d2c73125cd14be0978263211913060448766897f169c2d0907e8857169c2d086870b3206742d5819b0e2e1864215870d1cc63a040eb8f0e885724f433a91bc8813246c48e86750e2e39421eac6370eda465a044c3d51132022429743d581120084204842b097e0f5448544bf8ebe4a841a785730f2644ea215c089081210ac1e384bf031e221225fc38502d510ae2048089121610241eac193031e231a044c0210aca02241ad83d51fda1d7490a8c5287ab0f5404483c708560dfc227c37d216d10ae45d808908563e9c2d5835b0b420f1c1bd871707aa16b42d3868706fe22442d286751d56410492982fa885742d41eac3d50ec222621eac08906b60f542158fa687ab02241ea83c7089e0df4975444fa16e0f56044835b078e11941ba8cad0856096a09dc3551eb10226044848681871afc2c5408982761d740618c6f0d7e004c00d8089155904ee09d801b004212fc071819d033e113c127837507a9113e25f83d518de18dc227874924d623da25fc4870813058c39884c0818710242c480c286b3182495140c38812004c01080c30182198c39885651fda1d8431184bf0b3216ac22d854906b21bf41ea81a1244e097a1acc19f0e62004c01080c106b2068406186630aca10243b08623097e116c2a483330036009428b83d520ce126a25fc4bf0aee0f5225fc0130042030c2cc80250b56138c8bd851b097e11540b183d488571d7421545b591a619d447345af9a1a075c69a42dd85ce0b722d6c2ed112d16a62bb81828b4b1c3444b459f83ae2d7a2cbc5570dca216a2a1c361227d14be0ca88b48a4b3cd48e445138ae61d12278c55124f513a633f80db235d132e26b8454864b128c84342df864a1b9c16f44c186ee0d3c7ba44af863a05c224dc577003600847c5818306fa0392243c89908f7064443f43d587aa23fc0c888c688a71904479444f921a0624473442f8d461a62215c01300423fb490a80c48813004c01080c10e3a4b121eac18d0312235213dc55504f50f4e09d824e878f0584398835b1ee90cc606a80d311ed0cae44986e711810c964a886e912f90b7e372894885b30de412742cb922e02ac46542c1890640e215ec017001a030a15dc3770aee490c97d882302c61cc41a78c6f0ec20e343cb82ca85630df472242ad89160f1423d42ab86fa073214fc33916290a767e38fb1233d09ee0af84f084df0d342b3841f03f205c2133cf3b24860262116c48f0afd07e697d81bd104507462bb86d6839b15dc72280150305071e110834f04c106f604d8047002906ee2b2857706b6)) (q (ReplayFast.packedGroup 6 0x244c26084be886f10d40ae808b25f604bc21b855f0576230a21ac08b115d0fbe23f8434872315740ae808b097e22ba184c7610e39022e1f788a50a2e22a42d3848907220e5c04585550b56203426781131ab2124c18485588927124c47645ab8b4e12241c883950ff610d405380ad08ca2202045c55509120e441cb839518de00ec31b86df0115169e05483ef091612144b243ef8a2e0fbc45445a18aea1d8c1fdc4a50b150fbe1fd85ad07f61564461880d0fe6122405492a107220e4c44f88bd093a0fba2acc55909120e441cb85a109990fee1fd888089270e441cb85a687f7158c244857501520fec249847d0b161d843b1896b093a2602249c3fb0912158c80581130722124c14685a18dbe00ec46144938912201c3fe84930ec2230a249c48904de158c2ba858b234a178448943fb891209bc2da888687a70f4c1fd87468913226c244863c886f0e5c1c98436891318ac24484930b5622a41b285170b41124e24988bd0bfa1d7446145fd894a159c2c585750cb217f44bf44938ace058424980a907220e4c4b9897706ca150c3ae87311f4e46cc8cb897102b61e1c2ba854b09fe3ae2315c0a9113d1226244862a8c8b012c3ec462b87260e54315462786ae1edc059817101720aaa310c391072e3f1c3759046892710cc28b88a90c4210a40548391072e0e542aa863d117a227c2d5849311861d747d3908b232e31a405386268c7b064444046278c6e4502219c5fd115d022e219808b09990fbe30483ee8c430d941c983950906189c7a045fd86ca150a054c0a906ca146c2d0c8af0a870e5c1c9870b24ee434227bc2ed206d129e2418ef6886f150c40884f68613157c1c883970dca1332054c43701521684461830902ba0d1c2fe84a68b5b157c1c883971cf61b9482344a78a3a22a2184c5ad0612155c253851d120d129e137864886130e5c1ca830910321f442a1886310f61ffc31e84a706060d14322826f11d2095c4674309861e0c2431e88631e5e1ff4253864504de208c47480cd186e18842b188dc8c8b16b428d90d1121118f62d6863d11923e7c76588fd1e8a241a31ec26f0a3a3b2c47045a1886e0e5c1c989610a3614744ae895b0e1616842ab86e509ea0c247d7873c894f0e4c1ca867325ad11de2bb85670b1510de21b8393072a11dc4af8673092211cc3c088791efa1c2c28d895c88ef16b4480857721a910de2d68611086e3fb495088f512061f1412a88f8886f18442d6890f092218442d6890f18de18dc1c983950ce611cc3fe884b0d3502a62d6847d0942129c054856508ee31bc31b8611086e240a308c51b057510de21b815d0c2110de2d6843707220e4c1ca88e90c9219cc2aa8644886f0e441c9839504de3ea448780a70ce618f421b46498a3a238223bc5ad07260e544ab895f120219cc23987ff0f0221e423b855d11ae06ec1af8f4088ef1fdc1c883950a8610d40ae80a71f4e235a054c39107260e54054896112ae19244af40a9872e0e4c1ca8477120625dc4b9826f0ce62374239815d0abe02a223bc39107260e54326882308ee03342ae80ad086a1fd43fe84748c9b0e441c983951226243c324c55b0c7e19cc322c4330c7b42a4239447784de11dc33988e888ef0e441c9839504de208c47688e9019a156c31f8477215210ca27ec39707261c2c27e46398ce6124477b46318ce63bda315d2b90c4f19cc79e462187260e5424284748c230e5c1ca855d015a45022fec397072a155c2f5c81924e517861c9839501a611d22e2c63f240116d60af85a08b570e441cb86e50aae411c61344c18b56130225fc39707260e543bc84be8b5b146c2d688ae8b43155c2d045ad872e0e4c38584f50b573eb443b91668b4f1b942ab84cc8b430e441cb83950dca366440e44bf902212fa269c34920bd0a36269852709a9085610a828c8b333a946a981d91cf10d9e1b38ec907be3b821b3c3eb07ca3ae2118c3670461150e1ca83970ef1130629384bf8e1613d224dc651006d121e34e8f85237111ee17682eb13f9114e2b2874e889f15dc204c12d03050f4e2258e0487870ce41c0439b86b63e6a1cccd5d1d56076473f43858022409a092c029024a04ac0598aec864b0d5c0b9431f863e3de216fcf4109223e1a0decdcb08d63a62009c013037900e600980388557004c15541cd802607320fcc01303f1099e009826684df004c1374015802600520b4c01302d10b7600992d08297004c0a54141802605020e9c01321dd068600985c48263004c098412d802604b207dc01301f5035e00980d6819f004c067409980260262046c0130119021e009808680f7004c03d4073802601ca036c01300d901460098050806f004c01b4029802600a20cec0632295066e20e920e81c314c40c1408986de3d1a01ec1a51b81009671b80251cee07546a5402583c6075c68940218786488471c81dd1cb1006e358824e802702242cc819d0b56008401e802504ae006c1c586c307120e1435886bd0d8e004c0b08f750a6e151c000913b07b20c9458f86ff05be31346508c8f0bfa30cc65c803108d22dfc2008c7c8037006c009c013110a062443f401b807a009412a8891007a009400985ab0b32169c12a85a101c2006c12b91db11e603441a68161033a066c6e28dc1179e074c7ba83831ba1006e12b82551236476c48b4013804a00f412b825506ee) (ReplayFast.packedGroup 6 0x1e141288125005e15ec3c28193031e295c12b8a5d093e2e3c33a8879109e1a743058a54856b15fc95e8f6c824b00bc0928251210909361b680db092504960c78f23005e26940e789ae823f09345c7402f82c615e48f082b506ae3c8c092837d03e23cec0c180dd0966021c05c811f02da0c94026853704520ccc12986ab005d049615a85c30af211cc1bb8183028a16dc2bd81250d6a1a8a092c37724860d5c072920d001e049497f46b58af20ddc0c181452486058c08f8065241a3ea497f8537051d1a8e83b85c08cab073c51f45c3856a06547918a1f039e27aa15cc1cf143d0ad615a857b04a2404a15ac2b920f908c63868cb505de21dc43c87cd0f860ad41888230857347842bc8377030604bc0c98f7f1316263c38682b9196915662d681f50ec20e0e52481c90326266215fc28b005e11242ca85c2849b127c12641c983ea15cc0b085ad069e3ea48d982bf0ebe196c8e08c5f013a19540e4837304da456c1c641c983ea15cc2d682bf0f5246cc3af8c5f239e3ea495092b10cb602748e0825502c20d3c398828b066605640e483830d721a8a15fc1f523ca46cc2b985ad1f5205841a787310ab20afc8e08c5f0b9a4bc492c82fd06e624440be90ad22b643848ef81090da618ec172459b8b46166c38a455983ea32b415fc1f50b5a0afc3b085588d330064006812a8d2f039c6f0465780824e1a15fc5ad04de07d4398857306ee402c8f286970c9a3ea415f80b50d32195c0b0834f0d6a3d1408e806d0d82033c21991d900d61b14800844908a237740798d428d8b3e3c017823d06651b064ef91db13e51ad62d686ad84de147a326c67314950afe34c869703ea1cc42b985ad06ee3ea40b0834f073644ec8f892b1200602740ab833309a60b5415f864d049e49d45848f8d21fa1a8e5b689c88d3316b40fa8573201609bc80086ba8d2f07d42b985ad1f52402c1bb8161069e1cc4950875f0f52196c1cd92b1071a02748018333057e3fca32bc48f09222d022d6c5ad0cae288a347c64324d116b62d6869686b312441ac45ad83ea16b4347868b04f20972347c68f0d2f288c0c889988d1f07d42d68f230d1619363268a388d170df40dd468984d63dca343c0b9005116b62d68a488d0b1c3458e42b983720bbc15c88768d031654602467d9b1e03fc66b467b8dce1bec6f7466f894a453211bc3470abe18fc11b8f268b5719cc2d5466d868619ae867885c800b437c002466787263eaa332c1e51a29198e298913483eb07d4526465188161b22278c09316d907d60fa842b0ca228e40c8818d133226cc0b08f230aee277c1b291db13e60df40e882b101ae037450286e705e63f3c3828a15148213c422746518ca2195e0c689b28ca306444cc91e913be189c326c1cf13e509b6399826c8c4f159c313458f908a1932045c08b0b1d1936045881e8c93022c3bb4621819a04bc7c5442b83ea288c310864904aa292c215899904a23e0c4ef442b84de26cc791842b13bd19265118a390c92095c8f489de8c9328e42ad8a4b0c7e19244cc80ad23ce4802324ca4b03ea288c51c862b88ca029c2fe4621944607d44f98621133218ac32484750c7919264f98a3904ae219c4ef462b83ea27cc3158a4a8c7b06244d9462b8c4226641b786750c5614745208e7b24ce218a315ca2f0c120b7a310c1cf14723c8c8ed89de877f0efc0a9461b90460334339841d058218e43ff8303167517f631f855b200a1fd43fd8f2f10d6211c7a045e18b1a1fa471945b586a612fa0faca4903ea16b60ca8a2289e302ec21a41f589e229220e7c1cf03e913c62788a4d04aa292c339825113be16ae1a290c48133037c04c45a79f561f6c08e80b5025a10ca278ca4d13e60dbc0c98999091e13c452586751b6e46b432085a689e31544278878d140913c67a28a410dca467c4148f3509e2095c4ef45a794723c8c4ef45599492150e0c789b28a0b1c341768f2489fb0334097900289eb1b9c30d44cfa52200a2260c67f061d09e62bb875d21aa09e225fc567083e05c402384bb86f6113c04d8e44896746cc0098fa6892719fc2408f18891315cc3d4447f9b7a3b2a23ac563094a30da054c761257d022e0548193011510de1bb8579086e16da0c3c579010e061a1c9c0b5017600a2187c1eb011102a60548881011611d4457847f0aa215e40ca889b06ee16dc1e09243019a22a4187889501f6229424b857f104e1ff41c94475815222bc045888108ea230c239847f831e221a23ac08b032a226a045c08b116d073e3c088791e29048e259856d0a321bd49548123207e073c27644738af216dc1bb8fa7236610de0098182823712ec0a2811b1fc10e56282850d03050e4e1c9839508e910ce1be80cf02fd0c3e2ab86208153022c45b830f0a9e22942a888c309de10cc44d92a1117a123c3858673015110d6036886087830d341bb826682f30d6c2b981790a26013c5d783c10b9e11221cbc12d183903861bb80e120150c3e25f830f0a8502a61cb8393072a11cc8ee84f48117022c45780a90a860dc444343918ec22442054c3910912022c41192fb04de033409788e309fa20543c0808b11c602a446c8395241d0e462448437086a0e440ae8393097e11fc260890288ff10d421b84cf092611fa267c15d0abe12fa249c43525421c2c1cb839309ea3eb443b8f7d117911fe21a815d0726))) (q (q (ReplayFast.packedGroup 6 0x16b440587fb0a3613241d184cd051a14b40898e33014e0fba182c18d13610ade1b290d110ea3cd4613918f13b908d63868a1482bf26944f889f302be36ea0ddc01b03760f0c15b8a3d143e06444ca862706ae12fc4f78363046a284215bc01b056e289c1e181cf0ce627ac15880cd0fba4b641b58781141a21e48f090190b590ade00d81bb07860adc0c887bf13390ade1e181cf09060df41bd80e90fc2129c38089e903f61edc33980cd0c7e3e2c4fc84b30b5a13bc38787191d56495417d423585da1d5443e878310f21f0c43b87cd0e1a40dc1838305046a188415b45bb8322263a241c4831c89129e1b2841d0ce6129a2aec191132d0f0e1e18a1f217212642dd89aa878742e40c6836505ab19cc16f860b134106ee00d82d503760f0c51e8439a3d2278a1e1c1bb0786275c3f88a1e878706ec1e1919513b50f0e32381bb837628f451389e314a606444ce868b04bb1f144fb41bb84ba287c4ed8a3f0322265434581bb13de0d7c1bd92670786284212ec25d14521ca48c1425d84ba275c32180af08721f144f5443989321a2c1588991019a1074339855d0e5a10e212ec25d0562120e24180cd06ca1df21e1c7d505da0f0a3f8c7370ef10b5616a8a1f031a26ba16ad0b905aa275c4d586430e910b560c682d48fdf28a40c689b885ab26dc4d591cb1345006e00d87ef147609543f8401b8fde28ec00d8a5123d20b544f0401b8fde28ec00d82d584a61fc200dc9e10e6228943f78a3b202648141ad839b1f4e47948d99083015e47c40628113013a006c8cb8c5f0c6e1b7c8c58a071eb249649048dd101ee1afc74f401b8f8a27d41be812508662c5c16a801a8fdf28ec3888807039e1fba403ca4f147627843218499015e19cc934869b061a0c0c8c0436d89060db2402ca35010a273a3ffc9a30f8a26923fec7c513f11fe638589de8fef1c2c4f947f58e1626623f9c70b149907de18c81f722751fc60e789f48fdf09444fa47ed84ca0a9231dc16106ea0e3495891350c76093a3f5c9ad097e283a3f4c3010d1e0bfa3f2c60913851f8e510811513f91c068c189ea8827104c17a870083f707ec4f547e193d606444c540ad815e02b44c447df84a21ed230dc61b13091f7620e84a68fa31de450f47bf8c4e1ed60e789f68f5719cc52947a3814e10ee320808f219e10ea2e0c5c11ef91e662b586f523ed1e5624687168b83470c43d44898ebe12242e0479386921f820bac13102e917061ad857302c21cc41bb85c1257e0e6c89d8fa705fa400c04e91788f1f0be46d2478d9cca077474a478983ee1a3a3c3c1650255144e289882a8cef1c4c00e448190f612047f5447fa3ca42948d9407b80f606d40ca8a1e836b01ec33b8a3d036a00bc12689db08e6127c51f808f0c8221ac427869f138906d603d81b483730d1423f41b58326265203dc497036a01ec2bc81b906fa3cec066878723c2049420e819323d21e248f28a530ea6286a3c4c99d0ea6263a3c3d1e1005e278c4ea8785883a1d4e1b586388de706544eb407b836a15e40dc91e1005e0df479d854f0ea61bcc1cd807a8ef347a4514407b8a9e47a403d46f38af609b612a9012836b42140dc818f005e268c0578255136e190c24a854f0de61fdc414857e80f70e3c50d405186b615cc89d81f71f4e47c40b0873106f23d74347826d038a4ba47cb807b036a0142347c37920bd19de12a81b88a27213c34f41b9837227bc0dc802f0927476c4ed424d831e26ba0dcc24d037200bc85391e113ee27a44e8836b0d1d0936289849304990db60f5836d083a19dc7f14773a3661cc41a6816106e6134c0b292e88373144c0dc87730eee11cc85347778326262a3b9c1b9005e27e43b7d1e913a11d0e0c9898c8d9f063c4d141b98a261d0c3af824d06ee11cc8f08257018e1b3c3ad81931efe02bc0dc898e8eb7064c4c44743805e09348f0854f0eb61d0c50d475b8a9e125c4338753871e2752126c02f049a1d468ed89a28e8f064c4cf47458d661d4a3a1c481071d1cfe3e28988892716dc06684928e7319cc4fb47298c7e190c4f241b9837235ea392c987138e04544de456986de2692249c36f0925022e1b5908e80c7018c045442b8e6e10aa269c37309a5113e1bd844e875b0eb42b445e980d22142045c5e90115035e0b080d68e470334044436386c60d8457f471f931627e42e289f68a270654289471d8dca280a38bc36f0cfe1acc3ac4513805e287c4f587c513ad10963868a0c83f70bb44f441b5884a07ea026c1b5009a012428946cfa37e1b3a384c3730fc11b3e92d924b0d9d1c1e1d884188dff0a546a946f98e423c02378c37304d91bbe3748aa08dc714c488d46e189720c2a367d25b2446061a366c0030b87170c68d81d51cc9170e0ef92f28b3316642e18d2503ba39aa365c74d06ee15e40b1818302d2028c284416582ca3f5a362c5510a9e28fa360c5331e651ad624f8db6828315bc0a0461783e2185a349c35702e11a1e69f8d430d26350223dc68708f62832343c47b0d0d1aae0a7814700511a8e0698a948d0f0bcc4fd466596562c443728b0e8cc3099417246538cc2194c01b45c38cca1662268c6e509a112f675d83a710423ac2259c0b309650d9e1b3886c81db35246f080ed1b2112ce05c8086864b02cc343414580de12f2092c57906fa3cec0c18145019d00be2bd802f024a) (ReplayFast.packedGroup 6 0x1d8c28b82550a36039c26485e1042e37541d1836681b71afc63740c38186036c4d781891329036e0619097007a014408b87cb046e2612028c57500a208d2061c03d01b628f44d7837101861d8433980d322c228fc863863910ea276c2948f351f3e28047a28a371d960c1c044825113dd036e23280a7007a030c3b0841d039e036c8f485fd050e278a06dca5313720dc414640c38ace15d42c580518a3612a201ec0db0ec604640618a39007a09bc97d8257132a147420a80c713b628ac0558050807b036c3b18119018626bc0c480d3132a119412a8f4501ce280412b89c521b200f44ed40c381b6030c12b815f84aa073c3b740c38232030c41192fb05761474066812f03ea066c51a40c38186036c08b82551fda0562061c0db0232095413781c91e8a057c12b82130185085e06a80d31349057e06d825701b6095408c815f0ffa27920afc7631221046608c80db04aa27bc12b84928233036c1bf81190856057c10b825704f647a44ee427b84ae07ec97d812f04bb1c2c7af8faf1d95085e06d815f04ae09540ac415f84aa09bc10981cf02bd084e1b885688233036c08c821303ea291c4cf811725f604bc0ae855509621fcc7af915f1021084e12a8fed057605660ac81890ffd056639f898a8233036c12a826f0392046452389f904f626e208cc26f01b6095407381c908ca3fb463782170ee61c6438581590d7e065a06dc0db03ea084c51e8a3f023209744ca8347031226bc1bb857710464bec92180cd0e16432c33990c71efa3cb44ed88750c6e0d2c79a825121263da48838009140202847ac8b1684bb09bc7a289af14020dc412e8529051b034c31c411981b6084c51f81f5146e0a344ca8189023226ba146cd5904de044c4d783710821084e06d821314a61f7c21c428784a227da109c0db04260a1c0fa828d02ee0ade11b861a851b18fc24c82b7130a1714146886a856f126431f916710f20a36427869f04f10a1e08b8823019a1fcc3d58f7d10020b02109c0db0c56084a12ec6e706820b2a109c49903771fcc7c889ce823312c4372870b0f5e4bec431812f1ea9045e4dc8189133d036e63782bb0c6e036c51e8749135d036e15d876118de036c1c89097022e094433980e701d237b407782231b3d045e1c8803b0dda31bc2e68761023219a406380ad0e2a18a46d08d9f0e16193206dc2bb04ba425c3b0803b18de0d3c39880db04a203a40dd83730b9a18dc109827912561bc408b4279930e06244d040db84ba00ec63785cd05761d841a781190cd2177406380ad0b4618a438a80db06ea0e34143914f0a722e9433989cc84bb1d84656846502c200ec63785cd0ec215941a787312276046433485dd013a18a4269863b037609744f142358aca1d842c541fb868e0d144c441bb8e3219cc78d81798e1608d20adcc9b1e6205ea06dc0e902b6292c4db92db13ee1c2c33f80db1b3a37ac92290a082b719cc78d870b0ff21fdc1b689b281873c440bc40b18962134201cc01b0376056c01c8a1f039e094c4f540398072275c05880c3018e478450f80af0aea10943e885650eba435428b858b143a28841e987c50746360c4f5850f0749030e0fd87d0816300e483d89d70aea287c3bc85670eba030c8cb4039943e16b401c80b10aee287c7f68a290ab616b420e81cf13d6189c1be82b11322060c066815d068e04bc13c8a210a3a28740cdc3c50336477460c4279896217aa058cfed1452156c83d89ab0ace0d5c1b881710226434443a8f351f3e27f47a280b1144100e64eb87d1143e275c05785ad0aca1d743e289eb007215dc0fd837d21aa031c0c18a1d263601461e28d868073287c4eb87c513d612142d6907b135605841ad8fa7232e196c1cd80d323e24ac404e870b02a600e46ef8dab0d4a04d40288a0c80731cc401c871905a20b620adc1bb0036056c0c68191135e26540fd8a3f06760d9413c8a3923c21414508427986760cc451b8f45249a28020fdc75d1fda09e4182847682b7056c14681fb056e145c2d642b786760644357898682b70a340fd815b1e8a0cec1b282b710c621bc797878321a216b48f0847b07010ade2ad8f9f02f2189c0e789e6851b07ec0ad8577051a41e43ae8fed21aa145c06380ad204a16b41e2870b1b0e1e846d0428d9e8a145c2d68279066e282a0fdc15b06c607ec2ae8c2710c63cbc19885ad23c232d42dd41fb86c6056c15b85ad0ace05dc28d81fb06ae189c0b88113051a0d9e0e789f0851b1b94613886310d23cbc405828d074632d43f541fb8ace0adc2d691e106ca0cec2bb81fb0dae0ac406e814b08f621940bc41fb83f6277443389f083f7156c372913f03f60bb443389d4856f0d9419d833121a20adc43e83570c4e1e0c25f89f109ee284a1b1c15b06ca15dc1b19079039e159c4fc86d70c4e0ac44f280dd0672052c50582f3162a0e042d687d523c23cbc6598a1a86c7056c2bb85650eba3fb486a858b0a420f4c182855d018e02b481283a31b090c162b2873102c647947d3839b201214247c5415ba0f6056c7a28365060a1fbc2ad84f507850c163ae891082f3156c8c78f9f13a5056e83d83050aaa0d940ad83630fdd056e2b381610e621d747f681791f4e46cc8cb8c5f2562044c0ad86df10e216b42ba858b21aa04e42f286b706ce13221e1c18d134d0d8e2ad907b0dca309c198886910d6)) (q (ReplayFast.packedGroup 6 0x153c26740318af612ac8658f1510f21f0c4278031147a153c26840318cea1ad46a1869d0c6e03cc301821b071608cc85786090062000a0c0d0cb031e426c12689a50cea153c0194133a0fa3e9c8f29085144e04cc0e484a7005e15e409280b50de627ac043867503d61c8c0c04133944e127c8428fa7014e0d6c8f291b30e6215ec277828b00461bcc19289eb0ce604cc50f80b5099a00761be812d086605fc08e826b02ca28841259175003904ce2a78132864b289c2bd83d50d690a2e842835b23ca46cc7d387311e46287c2a7879513d60df40f8849702ca0c9406791d905161aea299c0dd252114be1a685a68a5308ec0b242e985d214ba293c7d10de5149618c8f6e8a3f008c0c789a68a271b3c247928a83e7143c0f990cb0fcd143e0c789b889fb035435144f98e1629ba27bcddf1b5213cc6eb44f580d6054a274c985131e13a44c544d58a6205ca267c4ef099d0cee293887710f63eb419d84fd09f1062e08f81b503162632268d0cb0e2d133e3fb85c0899b1db417d847b0e164ab2259c7e7133d06d608f81b5134d12062ab8480894f01ec5114281867e0a020a0c349028102c62ab80b0891312245514305869a0c1216cc34d05b1125e0b1861683e71b1400d411f84e6047a05bc0b703e50b7e33982de877b10141de4495834a35da249c60b034a471472c4489831e4b82242c2f5034a182c72084c51d4500e617a803883cf069417a81e689031bac7e3904509a910261b8863087df098c175879c874745dc79d408b825e0bac131808a85833c542928874856b0bd4395422d891e1f9a105c26305d24232011c0230aa615342a7822d04160ad47a2818f13610ad601185530a9a153c116820b202908b64ca8f45146d082e139811f004615f42a98551056a3d141168f7f133e262495482550c6e267434f867318ae2134429830d06063ecc19d80ef041508b615a8f45004608b415a857b05810ad601182b504e6047c08d83a2856b15342a9899680470ad40a5807b0b5a123c83e8f45032a008c510414ba0fa3d14139811f210a052c08d80df23b216b40ca8a0d090a2882099c64302661eb21c7c18307de102215ac38f056a3d141a4830507450e3e139811f0af612241c7826505f212043cc851e89130ad48f0838f891e0e3c0c9898e856b09cc08f82551cce15ec84e848f0ce60ad2242c48f0ced0d161a28f3889030dd424087928907190c24a85130afd120694a8768852b0a5437f8d24852b0a549658e42852b077c14a8e5888e73a2c2798e9c8873059c3c4442589c6109221bc37903861982026c5910b2601321b4d04f156d052e2b88369029510ae12081c3099d109663984e5054510762999120881305fc0c190c322990fbe8a6804b0dc50f4e2f4929e87870c9c18c92b2874715ec28f418784ca0d2411f85be82370df408d820d019e4a440c3411f823e06d42bd908909de15ec7a2851e873726ac4d88331137108b62a88553133d048e1a48708823f06d42a1818f07460e6c0da811f00f64a841cd81b513721544116411fa02a00bc03d83490af615c408f8173014e26e484e89a303d619ac047411f824615ec84e811f13610e8e0da9084873706d4853439186aa48521b1c70f06c5028696f80a0836b06d44f3839b036a1ddc1a4830503921fdc7a2839113e10e6e0da819513d50e46247801c86db167496641b5836a06541b68743005e07241c88a091e461c2c24f86751402153c3a2439193fa0e44791922f14021b14240436d836a0db21cbc6e514d50e46950848886db476c4e94367872e48cc801436385de447a050c0a100510d5e38586848677200c3e98f290afd06d60c9819503690b460f582d0836b0cec0da836306ce01ec4ca835713310d9e950899d0d6a2e3c24f863710f64aa4401919f132d0d8e2bd8f4508e6147a19dc1b5067601ec50f85ad06af153c24b86b3245d0cee2bd82c114421534116c22d1e2906d60da899105723c8c8ed89d6836b0d2419d81b5005e0b648ed8988867707d419d83570d8a19fc247803286af3d140fa8f2323b6123c4ee87f900390cee0fa836f133e43442a8822d90f6200c1164305836a0b662b8900b086e05ca168c7130b8d0b2e15085de83e707cc7b742c186aa1bd4961882c850b1da4956427d84c60cf43eb82850f9209f2142c7d50fae0a1479a873a85033f1c375811505010ade0ee8dae850f0dec20441db862e43220ecc28703b2076c0f28d1283b339dc0ec8d4a851b01c47fa8bb2850f3a8468f81dd1cd109ee5818eac846f041c82c419b83d6171a0afc131236505660f5870b0b8d050617c82651f3218648fa85ef0641046672f838b1c7d030e339830e80a300640068e3c809b197c0a0403d86b615cc8cd804c80731c2c701922e8037006c01c803d018609bc8f080510a2e04644ca8a11146e036c7718a3e8233030c0288257007a036c0af89e504aa1ff206dc8230e6209542b286ca80a3030c41180cd007a478406d8a3d1422014451f90c713b609444f782311389036e01e80c300a209bc8f0811902ee036c15b82510871036e06d87b48233208c06691e114a61e1450d40dba4ae1c7c6de89e8818700f42ba80c30ec6145c08c89af146e06244ca85671ab209542c5811301b627bc23e8a3f1e2a1b94093855710ea14b440441198186095408c80c304ae056208cc03d0186) (ReplayFast.packedGroup 6 0x342e886370012068c12a8f9d02d2029413d416983120ba4103820a814b24ac36e80a4823b0d245a7822702da09448d3800d0ba218dc00481a304aa058c0b48f9d014a03341378271057e0c1414584910c160472138c209218e127a104c0ab04123ecc3e0884d10d60d0c8f9829c84df0b5c2538233040f02ac3dd920082d30dd41a4838d02da18dc12a82510a3e05a416b8233143202ac1b5870d04121ef43ab416984a202ce0599293057102ce305849124d24a8c34f830d06060c94103884c814b0dd434080b3014a093c2699164823b3cdc90040b9a41a441c8fe845d026e1a0405985cf1082064c2a540b38b224a12040d1912539005600a82d90035007607c8d8a802b09bc05980e1003a0ddc1a68015002202e426a8182802b3c8c059801d0a5e2c5c1a68081002a14a426a408181024bfa059c25104de095408e80b30689059638c8d22823b00741bb834d00221f6c8018663030502ce12a834d061e124493a801d04de059492f90030a622c5c7d4900b2276041c08e807702d208f401982c1016619cc1cc86030e361dea0b4c1652006497c298900b020e007458b834d2276047403b853d04aa0ddc0b08333049e3e3c1388f4502d1059606e8164861f095413782e58716008a00ec01d04aa007412b826f01c3038425941fd86660b942cd81fc81c3476c255401d84de14ac80180cd0a6e3c8c070801d09560c3c25940e18a56400c1bb81830a623ea404d80e1008e0596067823b02c914de295852f86ee060c1a690030a6244d42948fa88a5705240a18667003505a60b486ac81673e241a2401586ee497c00a8182810302cc1bb8081201505961bb834d02c2059492f8183021a00541998537201505961bb834d0a6214f40b2900a8a5302fc00d45279e46404a292cf2321110d6e224835b0c5a3e9a28fc35504ca1d043b682f92565007600e8b068037007400d4513803a2bca287c01d1671134600e929a899f007490344cd803a26d2259c01d13c112ae00e89f4894f00745a2449f803a29ea24bc01d1665125600e8a42891f007459f448d803a2a7a241c01d144911fe00e8ae888cf0074589443b803a281a1eac01d16310f0600e88b286cf007450b4345803a293a1a0c01d13350cee00e8a50865700745184325803a2baa182c01d15f50ba600e8a8a85af007457c42cf803a2bd2160c01d13950afe00e8aa885730074560429d803a2b92145c01d14d109f600e8a7284f70074532426b803a2b5a126c01d15c508ce00e8a78845b007459e420b803a2a920f9c25123f906ee03c806b083106d62c484188357037409641958aee391468181cc83271ccc39a8036831f367407e8efc8317159c341416b86563da20a5d23110f104ce332818d023f047c54b86e51531047e37386ee823b15c41c980290a4a05ca064c01d0df609ea056c0ad15be1b9c55a40ad8dca1ba455c4007803a001a047c37105bd022e1a08381227e14ac13e407ba47e1cf201ec01d0e2100ce00e8b24806304d43898daa805f1d7432c402382d600760ca8193003a00bc0188033007a1d0c1288022807b123c2a88737096500ce4c582c1031500c683e802f803a00bc0188255007a3c8c011803313a616ac5044033807a3eac053834d0fb600cc2478737060a07d414e807b011614bc08e8433025e023c4e6820b1431023e047843b10c648f44df408b948a10ec4e3407b869a1f6c79189dd137614bc08e89d505d210ca01ec03d04a2008c4e98467140100f6019857b0956123c182834d24ea0dd40b0827306820a741288b09000600f42b692ed078207dc89d9135256214f48018333162e32a416785c3049e273480b89c4807b28dc23389dc8067399c84d803d00663c8c7d587a30d9d00f6128851e80671cdc0f940318062052c4fe848f01920072018c02f0062007439b82530a4d00c65138673091a00742a880311e460d144eb4031944e12342bd801d0e6e1dac50f84ab0c7e0b5c808402f803a1544116818f03690076017801d0e8e00bc00e818f0af6404c9508255069e1d7c4ca811f036a095c063875b015a3dfc9778494803b0074514803104aa27e200ec57b23660074950875f00f6400462f401d86b647948d98731210a00f44f581250392123c129802313fa00cc93685330dbe00740d58a0c8067421401e89eb04a6123c8f2812503920df41ad85731f4e1cc40b08a1f0a9e44d40fb817f0666176c16792d5006500f615c8f2323b61bca017c02f0e8e28a42878a53060a127c0dd8a528063195479191db13c900be0998031202a267424f867306ee00f401791e10af2008c4c7818301161d0a01ec9990fea00cc19d9018806304cc119803d060a07247d3824d006247948d9834f0af60a2c08e852f019e10cc38c870b183a065c86b826a85170dd401191b3069e1cc423f92e90a52400a01ec031004600f40c789a30046269c84d89a10926443c289424d84660dd401880230ae647948d98fa702c20d3c398818f0af601ec89a92b123e207dc0e48333057e4904126843309560b4c3858196849b426c12689a31342153c2414233806208cc18281c9091e0a2c4fb87390fee133c19d8f7c85170a2c8ed89e2851746cc2bd86b50c6e09ae8008448849701d403c90028467063c0c0c751134900c6128802f03923e9c0598f2323ca46cc0c08cad06ce03a401889f713de)))) (q (q (q (ReplayFast.packedGroup 6 0xa5c2bb85631c8a147486a87190306037406785e900260a8412980c085430df40c1810f00ce009c251816301ae05c437d831d027e177c22a842102be184c30a8036850b0df400a825105090a5e348826d859e1cdc136428982fe019c01384a306fa0bfc00a8253050b05041c7428182fe019c01384a306fa02ec05e8011071d09b6267828482ff019c01381250176146c1364141962e0044060408f8dc201ca033c067011e0df41ca406784aa0bfc0fb83d90126019c25286c705023492047c25505fe07dc38c808f094a1b1c0a0408f84aa0f64049817f01be3f4c0fb82ff00cf019c3618d25011e3a7a07ec0fd199d082627c819106ad019e218820900ce3a2a0bfc3d90d220df415f8e45059e1cdc12a80330e321da46f880f302fe0e146b0428580660a120fbccd905ee0bbc50641ad81ea03c466641738512475c68b83e31d05057e20c81ad004d0346068801b1e460382068c2a10392028421d8337090502860508737059e0d9c1b5811d0581030e06880c30965028639882650142420c8448373024605847d3804d0ebe3dcc87d40a184ca0d5439880a1045610e40b9928f02be0134809417382c61cc405080d906aa3d6417c90130ae646cc01e8f4303ed02861bd816304ca1cc405082f9202646cc14b835a81431cc41aa8f5903d20dec05091e505ad028639883551eb207a41bd80a11e7605fc298812d013a05cc16bd01309560b5c1a280d524c1028659480a08543420c8f2812482eb0d4c0ba41f9809a476c174406787da0f8c746402780ce0cac18784c901b607d41728993003628d423a8a33004e21644318f690f5e48041a189ff0dbe18dc4ec81f90542270c1b18a0e804f3cbc26480db003611d4519830f004e07d2187c32b09920ddc2bc92fd0b6e03348f08a0f02c6006c2b184750002142420d875314650b2e1bb816309b20b2a186d1db00990c163b091a504690b96172806780ce2872172c015099108fe11f8f5c8577097c313826085171c2c2d640679ea61324195828b0d16019a145c20313da476c4ec42039e46006a045c37f0079019e264808b141e47841b2837f00ce3d142d690d11eae0cac43e84bf0f060cd41c040678992022c0338a0e81173d4c38682ed01163d1451a85971459022e4ff836105da006c51a8f230dce022c4ec41f98ac64bec00a837703f208b412891fd08c505a60e28258822b0d0421d81150929036e2bb81630aca1cc497d82bb18de036c3b0858b051610fc0b441a783ae069c10187a7108a0f1a16cc38b14ed0b5e1a7926284f70d243c740afa10609ec16b837d090602bc24a857906620e0a16bc01b0a4e0382167c3450676006c95084832106404c29384d123ca12cc19c8b150706049407042bf8af210b215cc737000d0ade115804c853b1ba453a429b8b2a4c4a14cd16113410a2e2c2850885133a1474583df1a350a0604282c084fb19f407e8a9c815f404c057801a84f73d1480940c98ed2032213ac65f0935077e0ef8275137909c61388ce11b8607546dc427184e233740eb8cda84e3078c15b41dd83ba39bc0ea8e4883bb078c0ee8e3084df18bc230426b9bca078c6e0424d800618d48e88d0e846f0d443f64233854a099417f422d89ca08da105c78d1a3508261f19210840f102c30f41e5862a48620d6c1ad097a0e9c1cf41ad897a06b41f483db1a6906b669583e31d65068e8a183bb0fb2175a0b6c535207905a62bb82350c2212a2040c08121a105060198eae81671c2c8db88171ef902be92180fa814b058c7ac854b047618cc835408f87c60fa474991631d11020640b91b680a315d43b1856307f50136255804d04aa001a026c4ab0582023c0b4825500461cc41c480a5009a094417a843b0282099405992050f3208fc0288081065d023e0b4825500461cc4052804d04a20d14259860b02da02bc00a808f099902ce12a8141016502be305825109660e24052804d04aa49f4057843b02820994621823f16d905b67d38341015635c46bf81a5028210ea0b4c255068a182c9578366823b182c16f40af834a471435080ae816710e46d2826502c204c40c3823f00d62db2057c6731c7d029612a82e4809b0954172825504a201348d490d9098a06b442b881b00460e2458480a5015e02cc16b8233141202ac08e8115045a1504953850e816746a440d80af10ae06b426281a301661904289828b08fe150416782810dd629c408a81e51c0102ce8d4881b015e1314059830508fe1d3c2b58ff1059d02ce8d4881b015e215c0d684c521b2190c05983d50a1e127c2a080ab091e045408ecd6d1ad6079466340b38bae1d3c233856b092e1ba424240af849a0afc321864104d6175c14e40a584aa09440268857098a43648d480a5049a09540118251009a43648d4838910ae12cc26280a5103602cc14e85d7015e09aa052c0a503b102ce39b8b0910ae13148d481a301660764104827a816746a442b90d9014b0904217404d84aa001c052834904a209541ba8345009a10a400d40af893210a432180af0b79013663980b30036058c004804d0ade175c3b88463051214ec1d140b385360024059804d0bae1dc40d882990512003436e8695066619cc11e86a8816712340c4827c814b0d24128825506ea089c8d38b4f071a05b408e80a50a3e18dc0d180b30911029608e8349169e089c0b68251234e) (ReplayFast.packedGroup 6 0x148c018836904fa376404e80ef1b0d014601180110ce63b9c83088228023006c0088a27217240a41b2899d1e46278c19c8051149647842828a1880a3006c79189e3068a0cdc14f8a0905da16d450c4011868a00c484b80111432478452580db14a60144522851d0e164bec0978823133a06dc05880c909f6204479a87af1ed201ec5048589024501ee76b82cd05363e4c74587271d9d00461a28031212e036c529899d0022145c7718a4480230dac15483450062267484b80db14a6157c1a383770aee490c97d882302c6006c2b18a4b00222c5c0ab805100f64b3c0e6810f021a291436f8a0909da14741a483b32476000488582cb077a0b9c96e82d902d901461a28031133a0d1c7c0825d00a226da13ec01b1e4609f4128826c84fb03a40738217212e19cc6f6427788020ffc5b641eb83d619b2136c01b04af3c8c83d425588d211ac6e540e584ee1c74505409b89b62d0a033c09b01ca019c07141c9839204d408d818914cd0696697815b1a7506067608ed702fe351a0acc4a10035054e006917a81ef032427d40619a9e3bbc0c98edc80a304bc97d40138036084c02880610072004c00d821308ea1d8c950825503ea062407b812309d103de0c4898c813b0e7490983be80c300c410940398036084c23a825504ae060200fcc7321b6089c7df4013842600c412a801b042611d401c876304e6034c07380132542007c28e867a803f006c1098563094a1d8c030858b0a7e095412b8475007209cc02880d301ce4a840fa816d01d60bf41c3852101ee116c23083b52426030400f809d1fa6054c85e80b109ed03de04982570036084c252805100264a8435c815902be392c22b80f682b3024c13990e51fa60db490980f78dce09f2030c01b042611d412a80e70036084c01c80d32542004c25280310dce09cc0308dc91b9a02c428e86fa80c30bd40c489868073004c00d8257042612941398b0d08ea4a8412a805103ea039c03086e701ee29f401c8a8681ef06948ed8a7e80c3000c03080ff01ee336a009c01b042611d4950825704aa1a4402881f509fa09b40c483ef13f2004c0ac898884db2a540ac8a8c8427095c12a80e0840b12842c541fd8b923f720fcc517015907a62d2826080c7189403141e783ce29520e8c1d1026a06240f3c18d14c1074609a8a83032229520e4c13502362a12013c60d004d06e61f58026810b021401340838106009a0d6c49d004d06861f48026832f0f9c013419587ca009a0c9c3e3004d061e1f0802682ff0f7c013417b87ba009a0adc3db004d052e1f68026826b183c013412b802a07e2090c121032902061b28080815302a4050411983260682020c5671c66010443941018202376c0798d3e820303fc82d40a78ab216b48e081f48063006c01884a5020200544db80d3014e04640ad81c88233006c01884a100021294080846508a231bc5298f2313c6029c0b0857502fe06e452241018ce6006c01884a1004e11f4053814b106100c6080851b0062029c1ac80268203029c0e48713002a0aa40aa803106d61c6416a81351c3a326c09a887710f63eb43cf84fb08d605ea018c031014e0aa400a8101136e04640e481550e2604d438c8e1c8233040400d8f2313c6029c2ba8517060a29140dc8a52820300c405382a900363c8c00a856704aa16840738217039205546d48713026a268c0cd89a480630054018821704aa034c4db4031814e006c79180150ace00c44db89a304aa16844d282d1039100c601880b18916009a018c0a70552119400a851b0392055438c870b026a03fc018928919f1029e009801b1e46005405389a306e204744dd40a7802619cc00d8015014e03ec058860b09220b7c2438f89042626a438181c30641029e0098673002a029c4d38491090e182c4de40a7802619cc00d8f23014e02c60098673002a0a644d088790922034c427869b218e18dc63789ce814f1a441a681a505ea2c2424986a10231011e20880b10dca155c181880b2199004e00d8d59022600540808a19136e0dc44e68013004e146c0e480a703d204ac25083731ab21194023834d024603ac28e8786814f119400d8f2313c6029c6ac8113030e048c504851d067a06941028a44830f146c0e48015136e0dc46ac811302571d8452984110a3a2912080c01b1e4600542b382550b42085c0e4810113aa05644f44109855a009a080c01b04aa3c8c00a81810ec6048c1b9801b094a03ac23285670b42072400a825501ce02d47918d59008e0d340b080130e16009c28e86990256195c8528109032e368c0fe401380363c8c1ec8465014e35640b0848b01a6024c0d689e31432273430f860f010a2dcc670810104b6004c3c881870f72079c50441ad8036005412a8763094a1a5a0bfc4411fdd05ce95d81ad19be3592035c06b2456391c0a9411b8c12009a06ed1df1fa1033e0b9802681930f1401340678d2209540bf80670aee09b434882cf015e0bea033c17f00ce111c22c865d06fa3cec0c185df0282004c257406784aa032406e857700ce0df40c182530281019e06e85770192033c3c58067004e128c28e90d503a2035c37d83d708020ffc17d847b0b221dc45b680ad1d3603fc69040dd81921a4417f826c8193019c013851b04aa1a44167873700ce009c17f81f72026046c28c80c8819f05fc033802709460df41408289050a)) (q (ReplayFast.packedGroup 6 0x7fe2f0801483f708d400a41f5897600520f9c44f002907be158801481d703ac00a41eb9ab200520e6d2fb002900ee01d801483374c0400a418fa60600520c5c82300290616637801482fb107c00a41719f1600520b5ce3300290576869801482b33f0c00a41498aea00520a1c583002905062c080148257146c00a41258ac20052090c75d0029043e2bb8014820f1d8c00a40e18ec2005206fc4a50029035e2508014819b162c00a40c38b12005205cc587002902a62c280148143159c00a409d8aca0052048c5630029022e00a85f90ac60244137803680f7061c0ca8d4680ab00540ac8000809b447400a403d8bce167c5b940398a3a0052018c517002b005406f4023819216b200ac213004600f400a84cd05720cec04e81890681005601e8039002a00c413980550172006c2bc837702c6008c02684b30eca1cc40f98fee809b01541b38345106221e4427803104c60dac01e801506820cfc0ae887506263cd43e4867300360d0c7d0833b0c6e08041a785d70dbe468a018c08b0906013405084b300620d1403d8341018604aa050c01b0072149402a85b706ce03341608231009900c621d80a10675001e0188006814b01d47ea4007814a004c00340a5813a004c05280d7238e02a417e91a081af46cc2b9834d0e96139c0098fa7232e1734398816102461dcc37e817d04b60c9c11e87970da608fa052ccad013b1d8415b8761002a02740704081821e029202ac0550066404a02ad1e100a1011e28d80510a3a16b4023801b005e1d741c88054808f035c02885ad008e09b41cd916710ea3cd40c68a2924de275a023c0510b5a1c2c2bb80811452011c089810710c63cbc4078757236e0d7c91241079f8e39ec4fe818b132102062bb80510b5a1c2c00d8331010204bc0c88f8b0306267c066837d1e4627e40cd89e481af01442d6801b144206440c6899713623c8c2bb89dd23b60cdc4f880d71405015627780510a3a015486a857720f50156277805100aa28845238a0302d6265a02ac4ef00a212c4090810713fa28a43f18054820f0cc4083412189de01444cf83311321041e4b18a0a81bf404c0199082816b01d40af406d8ac2147427284d709c61382033c4df07e1019695c86731f0d00ce019801b1e4600542b8806502e21f6c20f80b505560962032c01b0aee0c540c2924300ca02ec25d806701bd019600d8065094a037a032c353003605bc18a85770306041c0368f23002a019423b40df802a0aea057c14102910266180811680db3fdc26e812080cb117c35e82608067063c101801500ca02bc00a8365003615c42598339058210ec1788705070212543ea82591e5e0df4299875922d619c406f826702e202642bc806d23b200ca06fc01b0a660c5c18c80df00da10d405d8393024a12dc0a1803281bf0df400c800d01be4a5c219418f802a120a09bc563026d02960528ec282b719cc008415790460614229876682933af4768817f1a8105060a0815b032634b20a0ceb5034234da093c2330601045608a8d251d3e064c0a58e9322c63a9208ecced030e33a208bc11d022e06840cb8d1c823b3a1468d81b91d29045e68b814b1d0d04566928e8903423a7a087c10f02b6064c698410f9a7a068475c410d9dd606846a54109832e06e46a040ed853a29b2072cd5b1dca05fc76640db8982275a06ac78305ee40da068c1ad0ce6046c24340b9822a0d141a08367092a10ec19f82630dd20bac13f8f4b0f8d02966a4817f1db1019680980d10675014600980110072029402892fb0062019432081ff03f619cc24891b51eb62612032c0110072019402892fb006219cc80c8879109e045c0868c6e814b00e402892fb0062029401c805125f600c400d830903ea00443398491017226144dc901910ea21e479a87811cf648044d8863701aa094410b40d588f2042420d83ac81730dc408e8278814b26240c489a2807300e418684b280730e0c00d8039067602842b787a90c4610ec00886df0ce61c2c80c88770efe0ad416040398e6e02740bb8039000d0276292801a80a3014406a838280f702ac0f5405180a20196018899903ea036c31e40518022014406a809d01d201ec1a580a506e619cc00d84a10ac602e40b185771046050c0a491fd0a3a1d3403286f109222104646854a817319cc14680e480f7027400d801100a2035403d8761014a0dcc05c828d01d2128433980e5842e19e205cc4a10ac6058c2bb851d017102960aa8b1706ee15dc883409d802201ec06a867300a2006c250803104a202744118491014a05e40a087190492063a052c823003615dc28e84a10ac61d840b1801b07120e2c11d82491d321bc46468841014a1bec5868efb01ca000a04ec251002201ec06a86730ec200c4028812f06d20274059901910f2213c076810d8c6e3e82076c01b0942117c28e8c0313ba291c320842e81ab0adc07080110956035424883c1003610a40ff80ed0e6e188c36f8b8f1b6e49841b7812705be1c2c43b831103de14b430386050da2163c32540ed8eca01ee0118051003600c4008807b06d209f404e801b094205b47df840d092203b203dc0230ac615dc102405181921054028807b0a4600440d688230b1219cc8308ed280f70e7402880c9082a00440d68369204e01ec26684ad102501ee06481ad0b12375c0798d3280a310540648051082a) (ReplayFast.packedGroup 6 0x16540cf40a7a2860052043c11d04ce052c6fa407b80f63bc46a881931dbd01de0418c030132143403680990a06052400080770106300c01a80b9014e0eec09b8087180e3dac0b38100814f02e404c850d000201dc0418c03006a05440b18509014e0e2c17f40a7818e013c0a481cb0742029c05781fb03160ddc00980c4818f110c70240c5818e031453b40c7823a021440289c7090226f2062c01b002247f40d682490006077c34340a782c6013c0e59051054611bc1db80a7015f07dc53b40a783f60ddc1a48268813300d42904097848207ba03bc083006a08fc025858d0c8a11148bd85951082000403b809708aa043c0aa409782c6055203bc03522f6072c28481630652058418d8bf70d1a068c152807705fa13c40fc8167193d020e806931b02bd00d60188051006216b404180350072024c00d8099012e0b9c20981f71e8a099483d8163021e0dec0c191bb014e015406f81be814f00d401c80930062057c73681808133006c301811b026a00444e080df032202647a28986812f1cbc42c8f2f101e1d5c8b3916b06be26ac0878183025e03da041c0310e1601442d640358072024c01884d709ca00d40a180010106041c00d83b5026e031404b907b03e60bfc0fb820902c9025e042898703222702041c01b0072025c04180850fca0042041c097006a050c26b84e50072000409b83b5018a187c0618031014e020c82e40a782c6014483d4097806a00e430f80c30126025c0588d3e812f00d40a184d709ca00e40008137076a031401885590186138c04981c902c6020c1858157036e025c0648d32812f061c07e408389ae04942a584cb1fcd016e0c981951c3100d60188051003600d402a814109ca1134201816f16e900b6180802c806b00e401a83010826024c08a40358072024c01a82ff03ee045201ac01b076a00d427284e304ca020c152805b075231cc004825f25ea03642a48ffa80b731cc32e805a810700e40498315010601b604b826300da064c6a940979de63b640ca8d48810700c401c8c5b18ee1054330406d830e098a02fcd1b1a32061c68e40358062139427180390126172430e901b0be600d43ba905300be01b4016405f824a0bfc09381db073a043c06640358072187c2e4861d0bda406c2f9803109ca138c1da86b9006a0c0417f805b024e35f459b823703b6096412781ab06d1016e09292f50462033201ac03909c61394049803500b6045410c8ffd22ae07da02dc093054600b201ac03901261094016c413022900ae3718091019900761d7815c802f00ac01a8017015e00b47a7804b00b602c400e402d80be0494018802c80bf016c00b802b01fe3b4202dc017005602bc01a8d371a82356c0fe84691aa900d60158017006a34dc6a081871a9500d601a814b03263b6a01aceeb032a3b42015c017005600d40bd801b01be1134008805b032a03e46c9405b82363b6a012c0a902824574272844d087a00940f44035802e039401580f9080e030c6cd402d8192029a015c0c31ab50096027810b10e6466200bc025002e00ac0618d5b0372030c784402b802e0094084810c802f393c92881490be20a9c7ed81ed085e00ac27f80cd0c3e00ac00b81e901be109c2c9861c8057028404882bc804b006c01a80dd00be3d24081813d1cee066402d802d010600940ec81cb0b664bd40188dff1b26439420a81b710be1e842ec8e211bc6070401582b3020a025c063402d9e9239dc0f6931b18ee388401582b3033a1ec43d987a521be054c277814909fe00c48c48455039637fc6c98e5709d600b42d8859103523f44139869882a707b400c8eeb036e03d46f1413d80b2040e01a8ec50036068401a8ec50be20a9c6e9805f01ea3af206ecc9918c2172416e405f806a34b46a580598b9249447ed800d006245ea01ac0591a5a006c02f80310396341c2dc850d19ee142c01584ff02922ddc30181ed08aa334c7a480351a2600940ce87b10f4a06a413987211aae448c06e405f82a6138c11a8d5680b306940a581ed0036006411e84ef0062142c28681cb0056386c00192811e9201642dc81e31ce60acc0ce87b10f661e9486f81a9231204f41398dfb0206017a11ec1ed003600640a984e31dea08d663b935282a73f4c872859102a500660548141087a08f40f484ff1fa6439400c8b2c834b052c75e80c31d9905ee0bd8ec51a5a065475a417b846a06e40bd8d36823b047467540c5824a0584349886108aa031203dc07b1a76052c76b400b887e002a0d0c0df0c3d06060c081a50342064c75b4267832a061c67542639dc2052c69e425d8602198417f423f824a02442c640e58186039211ec1250282135c0f442359db605fc6a5422f8186079e0f38ee11d7206e469e41e783ce05ec0ca8d3083d301542a541e79aa605fc7644099882602620ebc16302e2060c03a81b706fa130c09c41d183ce06440c48a82838339dc6f1822f1e09059e0e8801303910116022806f07ed031e32487b1038103060f48766813f0304063809f040904de04881671ee103c6126827101e203d46688cc903ae332a00ac1370029055e0ab801484673ef400a406d80da0052023c0470029007e00f8014846319bc00a41f983f20052020c041002901ae035801484273efc00a4205a1b60052101d18d002905b60b68014840316a400a41b5836a0052017c02f0029))) (q (q (ReplayFast.packedGroup 6 0x6fc103803c801b00ac01f825f04c20074006820716a62db401e80d91ff9003601f825f04c20074008802b01ae003424886cc803b0de406b8243048207140e183fd016e194c01b801d075e02f402982050052151c344403f83ee097c130803f0056090c02486a116d9012601580d70492086c0b9403f8022056c0fb80d709223a62015c03f01264b1c0158291025601ac0b8403f807e00ac009804584ae096201fc03f0056014412f40418c261854022403f8256024a015c093025600ac0f78093082e007c2f4809310720ec4109854700d2464401c83d30db208ec124824100560df4019810f02c60124004810b098e05b4062803f0c0209d40288766807f0b4c8a8833305460e2411081c706b900ae52d80510126103420b92c709ea012400f80090b5a010401f8851058e00ac02682610d620c7c8b781f70e32018c06e81bc809b02fc83d402b809a00ac130404d8b5a0134364824701720b840fb806300fe03dc707407f89e611cc2358dce80c71c2c748404d80e61a9c300831f22de1c62020c035258e010483d40498126007c048840d00920944081853b02b2001c93e4049803e024c206805305fe0c04026804880a715241918204809b07c4129826506f23cac06080ea8093024c0238260803f035c0494017881e024a004c00907e6002400f8049002e035c0ac902f0a76151c02685ff01ae024413b810305fe0c0413080d904bd0136004801f02b214ec0ae8049002e035c0488653019209dc0818260809300241ff800907e60024009801f002e035c0488159205e05742a3842300e642542fd83cb08022db4180817516da0bfc01a907b06f609740968053018e1e5c078401f8012011c024801f04c10126024806f10a101260048049002e04ac3c58b6d071604ac3c58020808b0244022404987fe0022022c0371e3e193c30c401f80120ffc0048401003e005c00480d7012204ac3c582230dc601145b680bf017a004c83d81f505fd011601e8b6d16ca040c108821f0fd2097a01ec03d00fe178c0ea8c28802f005c00fc3f30011005e0048045002e01342c883c90796012411380d7003e00340d780630076004c943406382b214ec06b80c504c1012689e80d702ba08143608049012a108c0d981b100520a0c10a8111058a020c17f404d8012035c0228017003e00dc2e8815d02560f5c112800d161a0a4c0269212803f024400f404581ae02442f883f50b9600dc00fc4211e3e089c1094017802e002406b840107e604ac3c5800d0b5a007c031815d008a1dc40198591053602941eb81bb05c207dc1058079013f03d40bc8dce80f31c2c69140638012035c1f9800d003e14ec00b8261044e031200bc00907e6005a022c0d700c6057200bc0d7001a007c210853b002607ec943815d0092001c04f400d843a086c0ae4009808a014408a8f49023e34140068b53008a0024048931b02720734052801680c7012404f4017839a004c00381c90b32030c080400d808a047c08a80130716038c006824b002e3e3413e81b0802f0264022811f1a0a0454071800d0752005c107824b00f20e2c0098f49079a31dc08e85b104fa096c1158011004e3c3c7118e791e16018c786411d806e0ff40d840e38716004c00480911fa63f440a485910ee24c6c27f81d7026e038c00880271bca03bc6cb4045823e04540228f491a0a047463b931b05c207dc08b80c30b31047604c8149023e002417f8301023a14440a6813720f60834355411d823e0bfc0188f4918ee047409280df04bd04962ea8258823f04547a48c772636047c04984f105fe097408e837b01ce085c138411f822a02640a48f490122024c27881031e92030c010411d86f2097208ad13324a2052404880af0c3d01168b1804482070e2c0664045808a3d24081811516ca006208ac103006a063a081c103006a072a081cf49008a00040488b6d02060e2c0018c7702860bfc08a81d703b611140be907a8207024401a8102822b011401a852103962d9409c41139a36445474a410d8256017a085c10f074904260a0843f03d103b637d8109089a03b40e48d9501f2353a084c6fb01da072476e8ec702fe353a083c16701da3bba082c595253103b608f818901da1b9c1cb41038406148206fc0df003503f625c84b50a4103de2358da681d303a412481ee81cb11b46e340dd88d211c46e440c982561e2a063c28f0251016e0ee805a818b024422f86bd0199018603080c5032a061c6a240c59a72052c76a40b98e3217d438a86db05b502be36180cc80b716bc680404f809e016a012cbf70049029e70f81971c450176087897880b70174678404f80b638540a58e12802b07cc0fa80148097012c027816a810f04a482c83492439020e1bb815480ef270403b818d0066268203bc191130d00ae111802a80bf017c03b8e8b02963a3203bc19503263a5202eccf5030e33ca001c035010601dc04c8149029e051c02e8003014200040ff80af02d5000e053808318060264286803500ee053c0a3805d010e05340e5800303a209ec39240038a1a05340e58003035a0044009907a814f020c60180990a1a00d403b814f028e01740438085017101768ae822d00ba013c0988393014d02e604c8077029a044c4d0827903d606344e040039a7e000c12681e10592017a043c11d010e37dc0c98df8815f012c222917b0d1a) (ReplayFast.packedGroup 6 0x14341d2800520f500367ea854a800b006c0028149004100160028161001e037c00c801d0d861ac400a800d079e0084095850d0a1613fc0008f5d08aa0bfc0fb8116801b001400e86b1001e005418f80190176003400f8021808e026200fc00f252204ac355809300fa42c407d8300802b00743618019017600d401780df058e007c04c8f4900a6012c00a401f803a1ac435e800f047244c400c80bb058e1b0c01a8005005e02840b080df02561e2c0da8445075e007c006842b038a074c08c813e801b037c17f81f700190076050801c803f02840b08b43088a407a00cc005014238ec06f8301082600640b94005800a003c1208033242e028406f8047015e026401a803314b6413c36e802f001e094c050816101be000c000887320e600ac03a912318e61154029806100c6140421b80ac800b0014019921701be052437181430ca20262002c00f0482091401992170d7a1ae400281490066413c36e80a101be00d404c887308ae4ad2002c03314b6037c00f812b0006001200fc0df006a00cc52d904f014202641b4801f02be360422180df006a02840b080210a961e6c12e82e103ee2bf2010c0571929007e052807507e641cc22e4019808e024a007c01300ee003c08780df008e000400d80930132024400491e1004616542ce82ff03ee187402f401784ca043c1bd8f3b006a00cc0b180cb050e028c2a58d7310821654717400f802641ec10b800f00ee005c4d2867f1e2a022443e830701a9005e54881cf23b62a6c7918a88801f085c0c6826d01b627aa006c00d1d16037474c400d84aa0394747400b8126001406f800d0b22003c1e880170c3e037c008800b1aa5005e00280df02360042007c0050152050400080170c06079c0eb800f036e2eb4052819a802f001406f8011001a005c0f385f70ce63c2a00bd1330009003600280df0c3e00340f382a7001f037c008811b1aa603cc6f2400d800a037c30f801b00221134005811b1aa5002e08d80f91b2d0016002860300da002c00b8d49032e34c4301806d001e14842858d611fa2448c00640178372052c7618c771e061c845de8f00801f00c4872400b800a180c03680010bf6003c0dc814b1d86324c781800b0df1003e301806d0bf600046a48b831ac2065c698800b001b1c846af400b8b22167427191df0dee14841dc809d0466110c09c4005800a02c46a440058002002c0588c931de600143e78dfd0036016476c800f1e0600342ce85f30052410c73a400d80b2209401081490062023c0068514801f172480d4005801602042f88f4924a231dc1538e7509de3c0c6f082b30036003c0ce87b301a60012007c0090b2a1872005c00b1c46005c70f801b01ae0092005c0171c3e006c06b800b1c2e065400f8cfa8017005c70f801b01ae10a45f98bf500320eac0378f49028a3ddc71485e51c1a003c021819b1ade382c00581a71c4d009600b91331c3d005e0138e11004a00b401b8e170326005c67d4037805a009401380591c2100b601280271c22388c0a5818719f6385c88482e31c561c847164025804e00947084027804e00b420b8093004d00b6013847d014e10040138e1708d211ac7148dad04920a42015c0690169009e07f8cfa804b10342028024803333ec5f983f90372384400c801a804b33ec07f8e1e804714340eb40218026008a00ec0df0199003684c841c801300ac004803f001a00560af80d7045d003601a8091001a037c06b844d087a112c0a08025031e015404c816f002a098472d81e5063614240c1907a802b00d4006844b030a035c012844d005601540c780c3028210f401f80150692007411480df0022009c0108d971aa60b0c077826a803b0cb404d8b36802b0054006844b030a035c012844d02de00d40c780df007e00ac00482fd09e200b40764015801a112c0c280d7004a11340b78099005600d40c780df007e00248f0827b01d90036006804100510036014801d001a00fc0158009006e00545b6803d16ca41ec02d824d05fe0c041a9846b04e2039c11d868e802b012401b8029001a005435e8045025644bc2d6803f0056002412082392262074c0e281f705fe01e404f8112802b012401b803f002901260068029075e0234045804d04b100de006825718e5005601586c900d60bfc14a400d821e00ac01f800900521c1c01a8091019a0054006850705fe0dec0f98183108204da00ac091021e033401483af005600fc004870702561ac435e80150e320bfc0168b6d0c020472016c097237e46ac0b84029809202640a48035039600fc0158009012200b45b68b6502060bfc0148300805b000c0278099029200d4048802d039a040c08680371a1601ec00382af131e06244d44037839a01b407081cb000e004401b827b25ca06b4083403783964514043402d8002014c12f8261038a070c12183fd006e0edc2e9868d0c4603643b3802c809300d40e58099007e00ac00480130092014c031806b0d920484025406b802619740b4807280c7016c126819308d2061c6a6405383ee0bfc02f404ba3c241ec791804b04b21f640e1806101f604ca024c03f00560024358806c807f012401f80990292037c04880ae8093187c00e861f008304ac028403f81be102c020401d801a0bfc180826501ae00ac12f826106f200745d081bf0052151c1098223040900a612f837904ca)) (q (ReplayFast.packedGroup 4 0x11f406b80050236000a003c013000a06b408d8007000a007488c4007800a046c0d6800380020044002806513550006028812b0026000400380510256000c0e64001800e006c028812b000207341bb91e10122009400780c3087a002c04981e6801701440958012800f001c028812b00360244000801f0186002c281800c800f00440c58007130a0014028812b023606b400d86730046030c01889a301563d6c95189b91352061400c854522522e72011c18b003f004400280510256046c0d689a10126004c0428d3e802f099400f805d0256035c1aa8731013a005c1d892c107861d0422f400d80e2003200cc1850cbe00ec04e8035005e048c08480d701fa1bf2008c189000a03440c6801100822642008c1610142034c0bb818d000e0014136849108120dc433980290836121c39891b324d200b408d863702560064224400f801e008a002c005002100c6002827c805f003c0fd402d801e152a015c00f019900360078fa3001900a600280111452431c4eb4027800a3932012c00f02c614242ef4021800a1d9a00fc7310275007600280e880331b540334015800a0412009c0050c3d003e0a48051000a043c1368260800b004c023800520f6005404c8149006a024c00780df06fa060c8f0800305fe07dc067909914ed005604c8149001e) (q (ReplayFast.packedGroup 2 0x46c23e91e10002001403292a31419001e0018001000e04ac004871906f6009c04885ad007200140158201092219cc010812f059a02cc00b8e9914420bcc501400980160004002849100ee182c00480151de1002e000800702560a2a001c0110002000c003812b0b5a09b44d589a3053e0bdc03b40038036) (ReplayFast.packedGroup 0 0x6c00380d70132000c00380d7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30323 : (runProg 6 (evenMask 217) (s30323,get4 s30323 0) p30323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h39 h60 h63 h64 h72 h76 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s30323 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1102,(R (R Z4982 u12 12) u76 76),Z1102,Z1102⟩,⟨(R u108 Z1853 108),Z6368,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2626,Z7280,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z147 8),(R (R Z4051 u12 12) u76 76),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1333,(R Z5196 u84 84),Z1333,Z1333⟩,⟨(R u39 Z2032 39),(R Z6598 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2817,(R Z7632 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4211,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5526,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u108 Z2218 108),Z6797,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2998 u124 124),(R Z7816 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4715,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6024,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u108 Z2466 108),(R Z6991 u64 64),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1136 88),(R (R Z5005 u12 12) u76 76),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1905 109),Z6412,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7383,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4084 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1356,Z5296,Z1356,Z1356⟩,⟨Z2067,Z6664,Z2067,Z2067⟩,⟨Z2867,Z7718,Z2867,Z2867⟩⟩,⟨⟨Z503,(R Z4276 u84 84),Z503,Z503⟩,⟨(R u93 Z1490 93),Z5670,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6836,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4921 u12 12) u76 76) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,Z6082,Z1712,Z1712⟩,⟨(R u113 Z2514 113),(R Z7036 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1180 88),(R (R Z5036 u12 12) u76 76),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1954,Z6504,Z1954,Z1954⟩,⟨Z2749,Z7519,Z2749,Z2749⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4114 u12 12) u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1390,(R Z5358 u84 84),Z1390,Z1390⟩,⟨Z2136,(R Z6706 u64 64),Z2136,Z2136⟩,⟨Z2883,Z7746,Z2883,Z2883⟩⟩,⟨⟨Z538,Z4402,Z538,Z538⟩,⟨(R u29 Z1507 29),Z5853,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2322 109),Z6858,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3195⟩,⟨⟨Z962,(R (R (R Z4941 u12 12) u76 76) u84 84),Z962,Z962⟩,⟨Z1763,Z6150,Z1763,Z1763⟩,⟨(R u49 Z2531 49),(R Z7094 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R Z5077 u84 84),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1974,Z6552,Z1974,Z1974⟩,⟨Z2779,(R Z7565 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R Z347 u72 72),Z4163,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1410,(R Z5403 u84 84),Z1410,Z1410⟩,⟨(R u108 Z2174 108),Z6742,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u60 Z2947 60),(R Z7786 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4547,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),Z5986,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),(R Z6883 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3306⟩,⟨⟨Z1004,(R (R Z4961 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1824,Z6224,Z1824,Z1824⟩,⟨(R u49 Z2579 49),(R Z7151 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1118 u24 24),(R (R Z4987 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1857,Z6378,Z1857,Z1857⟩,⟨(R u60 Z2645 60),Z7312,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4056 u12 12) u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1342,Z5211,Z1342,Z1342⟩,⟨(R u39 Z2036 39),Z6610,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R Z2836 u103 103),(R Z7696 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4231,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1471 29),Z5579,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 Z2222 108),(R Z6805 u64 64),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u60 Z3003 60),(R Z7836 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R Z4906 u12 12) u76 76),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u88 Z1647 88),Z6032,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u108 Z2478 108),Z7010,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,(R (R Z5010 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1924,Z6428,Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z7394 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z251 8),(R (R Z4095 u12 12) u76 76),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1360,(R Z5322 u84 84),Z1360,Z1360⟩,⟨(R (R Z2079 u72 72) u103 103),Z6674,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2871,(R Z7726 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z508 u76 76),(R Z4294 u84 84),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1494 93),Z5720,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2299 45),Z6840,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z907,(R (R Z4925 u12 12) u76 76),Z907,Z907⟩,⟨Z1735,Z6092,Z1735,Z1735⟩,⟨(R u113 Z2518 113),Z7060,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1184 88),(R (R Z5042 u12 12) u76 76),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1961,Z6518,Z1961,Z1961⟩,⟨Z2757,Z7533,Z2757,Z2757⟩⟩,⟨⟨Z298,Z4123,Z298,Z298⟩,⟨Z1394,(R Z5375 u84 84),Z1394,Z1394⟩,⟨Z2155,Z6717,Z2155,Z2155⟩,⟨Z2887,(R Z7758 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z555,Z4442,Z555,Z555⟩,⟨(R u93 Z1527 93),Z5942,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2326 109),(R Z6862 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3206⟩,⟨⟨(R Z983 u84 84),(R (R (R Z4946 u12 12) u76 76) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1799,Z6160,Z1799,Z1799⟩,⟨(R u113 Z2551 113),Z7120,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),Z5097,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1983 39),(R Z6565 u64 64),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2783,Z7583,Z2783,Z2783⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4175,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1415,Z5438,Z1415,Z1415⟩,⟨Z2179,Z6755,Z2179,Z2179⟩,⟨(R u60 Z2962 60),(R Z7796 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4576,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1565 29),Z5994,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2360 109),Z6897,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z1042,(R (R Z4967 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1831,Z6244,Z1831,Z1831⟩,⟨(R u49 Z2590 49),(R Z7166 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1124 88),(R (R Z4993 u12 12) u76 76),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u108 Z1861 108),Z6386,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2651,(R Z7361 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4066 u12 12) u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1346,Z5224,Z1346,Z1346⟩,⟨(R u39 (R u8 Z2040 8) 39),Z6624,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨Z2840,Z7703,Z2840,Z2840⟩⟩,⟨⟨Z455,Z4240,Z455,Z455⟩,⟨(R u29 Z1477 29),Z5606,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2230,Z6812,Z2230,Z2230⟩,⟨(R u63 Z3012 63),Z7844,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z4910 u12 12) u76 76),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6060,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),(R Z7015 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1169 u24 24),(R (R Z5016 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1943,Z6436,Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z7492,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z267,(R (R Z4100 u12 12) u76 76),Z267,Z267⟩,⟨Z1378,(R Z5342 u84 84),Z1378,Z1378⟩,⟨(R u45 Z2084 45),Z6681,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u88 Z2875 88),Z7733,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z525,Z4326,Z525,Z525⟩,⟨(R u93 Z1498 93),Z5759,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2313 109),(R Z6847 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z932 u84 84),(R (R Z4930 u12 12) u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1751,Z6120,Z1751,Z1751⟩,⟨Z2522,Z7084,Z2522,Z2522⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1229 88),(R (R Z5049 u12 12) u76 76),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1966,(R Z6532 u64 64),Z1966,Z1966⟩,⟨Z2768,Z7543,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z308 8),Z4132,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1401,(R Z5380 u84 84),Z1401,Z1401⟩,⟨(R Z2159 u44 44),Z6725,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2916 u61 61),Z7771,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z559 u76 76),Z4462,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1531 93),Z5960,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z6872,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u63 Z3229 63)⟩,⟨⟨Z988,(R (R Z4952 u12 12) u76 76),Z988,Z988⟩,⟨(R Z1813 u103 103),Z6184,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),(R Z7127 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1304,Z5143,Z1304,Z1304⟩,⟨(R u39 Z1996 39),Z6572,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2787,Z7606,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z357 8),(R Z4190 u84 84),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1424,Z5474,Z1424,Z1424⟩,⟨Z2205,Z6770,Z2205,Z2205⟩,⟨Z2989,Z7806,Z2989,Z2989⟩⟩,⟨⟨(R Z720 u80 80),Z4599,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6006,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2364 109),Z6948,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3317⟩,⟨⟨(R u93 Z1070 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,Z6280,Z1845,Z1845⟩,⟨(R u113 Z2604 113),(R Z7172 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1132 88),(R (R Z4998 u12 12) u76 76),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1867,(R Z6398 u64 64),Z1867,Z1867⟩,⟨(R (R Z2676 u84 84) u124 124),Z7371,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z218,(R (R Z4078 u12 12) u76 76),Z218,Z218⟩,⟨Z1351,Z5245,Z1351,Z1351⟩,⟨(R u8 Z2046 8),Z6656,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2852,Z7708,Z2852,Z2852⟩⟩,⟨⟨(R Z483 u12 12),(R Z4256 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1486 93),Z5645,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2270 108),Z6830,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7848 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4915 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6070,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),Z7029,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1175 88),(R (R Z5023 u12 12) u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1948,(R Z6448 u64 64),Z1948,Z1948⟩,⟨Z2736,(R Z7500 u64 64),Z2736,Z2736⟩⟩,⟨⟨Z290,(R (R Z4104 u12 12) u76 76),Z290,Z290⟩,⟨Z1384,(R Z5350 u84 84),Z1384,Z1384⟩,⟨(R u109 Z2121 109),Z6692,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2879 88),(R Z7740 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z534 u12 12),Z4356,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1502 29),Z5807,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2317 109),Z6853,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z941,(R (R Z4935 u12 12) u76 76),Z941,Z941⟩,⟨Z1759,Z6136,Z1759,Z1759⟩,⟨(R u49 Z2526 49),Z7089,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3858,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z5062,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1970,Z6540,Z1970,Z1970⟩,⟨Z2774,(R Z7556 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u39 Z316 39),Z4151,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1406,(R Z5386 u84 84),Z1406,Z1406⟩,⟨(R u108 Z2165 108),(R Z6730 u64 64),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2933 113),(R Z7775 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z563 u76 76),Z4526,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1535 93),Z5974,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2336 45),Z6876,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z997,(R (R Z4956 u12 12) u76 76),Z997,Z997⟩,⟨Z1818,Z6204,Z1818,Z1818⟩,⟨Z2575,(R Z7144 u64 64),Z2575,Z2575⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1323,Z5183,Z1323,Z1323⟩,⟨(R (R u39 Z2001 39) u47 47),Z6584,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u63 (R u39 Z2801 39) 63),(R Z7622 u64 64),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4199,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1440,Z5499,Z1440,Z1440⟩,⟨(R (R Z2212 u44 44) u47 47),Z6777,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R Z2994 u124 124),(R Z7811 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4616,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1590 93),Z6014,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),Z6963,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3325⟩,⟨⟨(R u93 Z1083 93),(R (R Z4977 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1849 108),Z6352,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2614 113),Z7266,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3686,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,(R (R Z4984 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1854,Z6369,Z1854,Z1854⟩,⟨Z2628,Z7285,Z2628,Z2628⟩⟩,⟨⟨Z157,(R (R Z4052 u12 12) u76 76),Z157,Z157⟩,⟨Z1335,(R Z5197 u84 84),Z1335,Z1335⟩,⟨(R u39 Z2033 39),(R Z6600 u64 64),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2820,Z7688,Z2820,Z2820⟩⟩,⟨⟨Z406,Z4219,Z406,Z406⟩,⟨(R u29 Z1468 29),Z5527,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2219 108),Z6798,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2999,(R Z7817 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z773 u80 80),Z4716,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u88 Z1637 88),(R Z6026 u64 64),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u108 Z2467 108),Z6999,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1137 88),(R (R Z5006 u12 12) u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1906 109),Z6416,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,(R Z7387 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4086 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1357,Z5303,Z1357,Z1357⟩,⟨Z2068,Z6668,Z2068,Z2068⟩,⟨Z2868,Z7720,Z2868,Z2868⟩⟩,⟨⟨Z504,(R Z4277 u84 84),Z504,Z504⟩,⟨(R u93 Z1491 93),Z5688,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6837,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,(R u60 Z3056 60)⟩,⟨⟨Z883,(R (R Z4922 u12 12) u76 76),Z883,Z883⟩,⟨Z1723,Z6084,Z1723,Z1723⟩,⟨(R u113 Z2515 113),Z7039,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1181 88),(R (R Z5037 u12 12) u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1956,Z6510,Z1956,Z1956⟩,⟨Z2750,(R Z7521 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4115 u12 12) u76 76),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1391,(R Z5359 u84 84),Z1391,Z1391⟩,⟨Z2145,(R Z6708 u64 64),Z2145,Z2145⟩,⟨(R u88 Z2884 88),(R Z7747 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z550,Z4408,Z550,Z550⟩,⟨(R u29 Z1508 29),Z5855,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2323 109),Z6859,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3196⟩,⟨⟨Z979,(R (R (R Z4942 u12 12) u76 76) u84 84),Z979,Z979⟩,⟨Z1765,Z6152,Z1765,Z1765⟩,⟨(R u49 Z2532 49),Z7101,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),(R Z5079 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,Z6556,Z1975,Z1975⟩,⟨Z2780,(R Z7566 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4167,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1411,(R Z5408 u84 84),Z1411,Z1411⟩,⟨(R u108 Z2176 108),Z6743,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u60 Z2949 60),Z7789,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4553,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z5988,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6887,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3310⟩,⟨⟨Z1005,(R (R Z4962 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1825,Z6228,Z1825,Z1825⟩,⟨(R u49 Z2587 49),Z7158,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1119 u24 24),(R (R Z4989 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z1858 108),Z6380,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u60 Z2646 60),(R Z7319 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R Z4060 u12 12) u76 76) u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1343,Z5217,Z1343,Z1343⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6612,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7697,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4234,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1473 29),Z5591,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2223 108),Z6807,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7839 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4907 u12 12) u76 76),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u88 Z1650 88),Z6036,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2485 u80 80),Z7011,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3357⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨Z1148,(R (R Z5012 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1936,Z6430,Z1936,Z1936⟩,⟨(R u113 Z2713 113),(R Z7396 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4096 u12 12) u76 76),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1368,(R Z5330 u84 84),Z1368,Z1368⟩,⟨(R (R Z2080 u72 72) u103 103),Z6676,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2872,Z7728,Z2872,Z2872⟩⟩,⟨⟨(R Z509 u76 76),(R Z4298 u84 84),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1495 93),Z5736,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2301 45),Z6842,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z908,(R (R Z4926 u12 12) u76 76),Z908,Z908⟩,⟨Z1736,(R Z6100 u64 64),Z1736,Z1736⟩,⟨(R u113 Z2519 113),Z7066,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1186,(R (R Z5043 u12 12) u76 76),Z1186,Z1186⟩,⟨Z1962,Z6520,Z1962,Z1962⟩,⟨Z2759,Z7540,Z2759,Z2759⟩⟩,⟨⟨(R Z299 u72 72),(R Z4126 u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1395,(R Z5376 u84 84),Z1395,Z1395⟩,⟨Z2156,Z6718,Z2156,Z2156⟩,⟨Z2893,Z7761,Z2893,Z2893⟩⟩,⟨⟨Z556,Z4444,Z556,Z556⟩,⟨(R u93 Z1528 93),Z5954,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2328 109),Z6869,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3207⟩,⟨⟨(R Z984 u84 84),(R (R (R Z4947 u12 12) u76 76) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1801,Z6164,Z1801,Z1801⟩,⟨(R u113 Z2552 113),Z7124,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),Z5120,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1984 39),(R Z6566 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2784,(R Z7587 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R Z352 u103 103),Z4176,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u60 Z1417 60),Z5449,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2182,Z6756,Z2182,Z2182⟩,⟨Z2965,Z7803,Z2965,Z2965⟩⟩,⟨⟨Z714,Z4583,Z714,Z714⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5996,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2361 109),Z6906,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3314 u127 127)⟩,⟨⟨(R u29 Z1044 29),(R (R Z4968 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,Z6252,Z1834,Z1834⟩,⟨(R u49 Z2591 49),Z7168,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1125 88),(R (R Z4995 u12 12) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u108 Z1862 108),Z6388,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2660,Z7362,Z2660,Z2660⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4070 u12 12) u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1347,Z5225,Z1347,Z1347⟩,⟨(R u8 Z2043 8),(R Z6626 u64 64),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2841,(R Z7704 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z459,Z4247,Z459,Z459⟩,⟨(R (R u29 Z1483 29) u61 61),Z5620,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2235,Z6813,Z2235,Z2235⟩,⟨(R u63 Z3018 63),(R Z7845 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R (R Z4911 u12 12) u76 76),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6062,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),Z7022,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1171 u24 24),(R (R Z5017 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1945,Z6440,Z1945,Z1945⟩,⟨(R u113 Z2726 113),Z7493,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z281,(R (R Z4101 u12 12) u76 76),Z281,Z281⟩,⟨Z1380,(R Z5343 u84 84),Z1380,Z1380⟩,⟨(R u109 Z2110 109),Z6682,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u88 Z2876 88),Z7735,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z528,Z4332,Z528,Z528⟩,⟨(R u93 Z1499 93),Z5797,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2314 109),Z6848,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z933 u84 84),(R (R Z4931 u12 12) u76 76),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1755,Z6126,Z1755,Z1755⟩,⟨(R u49 Z2523 49),Z7085,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3503⟩⟩,⟨⟨⟨Z87,Z3831,Z87,Z87⟩,⟨(R u88 Z1231 88),(R (R Z5052 u12 12) u76 76),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1967,Z6534,Z1967,Z1967⟩,⟨Z2770,Z7544,Z2770,Z2770⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4134,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1402,(R Z5383 u84 84),Z1402,Z1402⟩,⟨(R Z2160 u44 44),Z6726,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2921 113),Z7772,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z560 u76 76),Z4492,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1532 93),Z5962,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),(R Z6873 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z991,(R (R Z4953 u12 12) u76 76),Z991,Z991⟩,⟨(R Z1814 u103 103),Z6192,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),Z7132,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,Z5160,Z1307,Z1307⟩,⟨(R (R u39 Z1998 39) u47 47),Z6578,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u63 (R u39 Z2795 39) 63),Z7607,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4194,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u60 Z1426 60),Z5476,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2209,Z6771,Z2209,Z2209⟩,⟨Z2990,(R Z7807 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z721 u80 80),Z4607,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1580 93),Z6008,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2365 109),Z6951,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3318⟩,⟨⟨(R u93 Z1076 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1846 108),(R Z6290 u64 64),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2605 113),Z7207,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1133 88),(R (R Z5000 u12 12) u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1871,(R Z6400 u64 64),Z1871,Z1871⟩,⟨(R Z2677 u84 84),Z7372,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4079 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,Z5259,Z1353,Z1353⟩,⟨(R u8 Z2048 8),Z6658,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7709,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z491,(R Z4258 u84 84),Z491,Z491⟩,⟨(R u93 Z1487 93),Z5653,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2273 108),Z6831,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3049 u124 124),(R Z7851 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4916 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6072,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),(R Z7030 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1177 88),(R (R Z5024 u12 12) u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1950,Z6496,Z1950,Z1950⟩,⟨Z2737,Z7514,Z2737,Z2737⟩⟩,⟨⟨Z291,(R (R Z4106 u12 12) u76 76),Z291,Z291⟩,⟨Z1385,(R Z5353 u84 84),Z1385,Z1385⟩,⟨(R u109 Z2122 109),Z6696,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2880,Z7742,Z2880,Z2880⟩⟩,⟨⟨(R Z535 u12 12),Z4364,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1504 29),Z5809,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2319 109),Z6854,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z958,(R (R (R Z4937 u12 12) u76 76) u84 84),Z958,Z958⟩,⟨Z1760,Z6140,Z1760,Z1760⟩,⟨(R u49 Z2528 49),Z7091,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z5068,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1971,Z6546,Z1971,Z1971⟩,⟨Z2775,Z7559,Z2775,Z2775⟩⟩,⟨⟨(R u39 Z320 39),Z4152,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1407,(R Z5388 u84 84),Z1407,Z1407⟩,⟨Z2170,Z6734,Z2170,Z2170⟩,⟨(R u113 Z2934 113),Z7782,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z564,Z4527,Z564,Z564⟩,⟨(R u93 Z1536 93),Z5976,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),(R Z6877 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨Z998,(R (R Z4957 u12 12) u76 76),Z998,Z998⟩,⟨Z1819,Z6212,Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z7146,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1327,Z5185,Z1327,Z1327⟩,⟨(R (R u39 Z2002 39) u47 47),Z6588,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u63 Z2802 63),Z7625,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u8 Z366 8),Z4200,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5501,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6778 u64 64),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R Z2995 u124 124),Z7812,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z750 u47 47),Z4652,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1591 93),Z6016,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,(R Z6970 u64 64),Z2435,Z2435⟩,Z3328⟩,⟨⟨(R u93 Z1088 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1850,Z6358,Z1850,Z1850⟩,⟨(R u113 Z2615 113),Z7267,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1116 u24 24),(R (R Z4985 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 Z1855 108),Z6370,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u60 Z2633 60),(R Z7289 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u8 Z160 8),(R (R Z4054 u12 12) u76 76),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1336,(R Z5204 u84 84),Z1336,Z1336⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6606,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7689,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4220,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1469 29),Z5554,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2220 108),Z6800,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7833,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4904 u12 12) u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u88 Z1641 88),(R Z6028 u64 64),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u108 Z2472 108),(R Z7000 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1138,(R (R Z5007 u12 12) u76 76),Z1138,Z1138⟩,⟨(R u109 Z1917 109),Z6420,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2682 49),Z7390,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,(R (R Z4087 u12 12) u76 76),Z244,Z244⟩,⟨Z1358,Z5305,Z1358,Z1358⟩,⟨Z2070,(R Z6670 u64 64),Z2070,Z2070⟩,⟨Z2869,(R Z7722 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R Z506 u76 76),(R Z4280 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1492 93),Z5693,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),(R Z6838 u64 64),(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,(R u60 Z3061 60)⟩,⟨⟨Z894,(R (R Z4923 u12 12) u76 76),Z894,Z894⟩,⟨Z1733,Z6086,Z1733,Z1733⟩,⟨(R u113 Z2516 113),Z7054,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1182 88),(R (R Z5038 u12 12) u76 76),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1957,Z6512,Z1957,Z1957⟩,⟨Z2754,Z7523,Z2754,Z2754⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4116 u12 12) u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1392,(R Z5361 u84 84),Z1392,Z1392⟩,⟨Z2146,(R Z6712 u64 64),Z2146,Z2146⟩,⟨(R u88 Z2885 88),Z7754,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z551,Z4426,Z551,Z551⟩,⟨(R u29 Z1509 29),Z5864,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2324 109),Z6860,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3202⟩,⟨⟨Z980,(R (R (R Z4943 u12 12) u76 76) u84 84),Z980,Z980⟩,⟨(R u39 Z1770 39),Z6154,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2549 113),(R Z7106 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),(R Z5083 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,Z6560,Z1976,Z1976⟩,⟨Z2781,Z7580,Z2781,Z2781⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4170,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1412,(R Z5410 u84 84),Z1412,Z1412⟩,⟨(R u108 Z2177 108),Z6744,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u60 Z2958 60),(R Z7790 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4555,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5990,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2358 109),Z6890,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z1009,(R (R Z4964 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1828,(R Z6230 u64 64),Z1828,Z1828⟩,⟨(R u49 Z2588 49),(R Z7162 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1121 u24 24),(R (R Z4991 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z1859 108),Z6382,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2647,(R Z7331 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4062 u12 12) u76 76),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1344,Z5220,Z1344,Z1344⟩,⟨(R u39 Z2038 39),Z6616,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7699,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4238,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1474 29),Z5593,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2224 108),Z6809,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7841 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z4908 u12 12) u76 76),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R Z1655 u80 80),Z6052,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2490 49),Z7012,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1161,(R (R Z5014 u12 12) u76 76),Z1161,Z1161⟩,⟨Z1937,Z6432,Z1937,Z1937⟩,⟨(R u113 Z2714 113),(R Z7397 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z4098 u12 12) u76 76),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1369,(R Z5335 u84 84),Z1369,Z1369⟩,⟨(R (R Z2081 u72 72) u103 103),Z6678,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u88 Z2873 88),(R Z7731 u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4300 u84 84),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1496 93),Z5743,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2306 45),Z6843,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R Z930 u84 84),(R (R Z4927 u12 12) u76 76),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1749,Z6114,Z1749,Z1749⟩,⟨(R u113 Z2520 113),(R Z7067 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,(R (R Z5045 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1963,Z6524,Z1963,Z1963⟩,⟨Z2762,Z7541,Z2762,Z2762⟩⟩,⟨⟨Z300,Z4130,Z300,Z300⟩,⟨Z1396,(R Z5377 u84 84),Z1396,Z1396⟩,⟨(R Z2157 u44 44),Z6720,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u49 Z2895 49),(R Z7762 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z557,Z4448,Z557,Z557⟩,⟨(R u93 Z1529 93),Z5956,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2330 45),Z6870,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3208⟩,⟨⟨(R Z985 u84 84),(R (R (R Z4948 u12 12) u76 76) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1811,(R Z6166 u64 64),Z1811,Z1811⟩,⟨(R u113 Z2553 113),Z7125,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),Z5125,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1987 39),(R Z6568 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2785,Z7597,Z2785,Z2785⟩⟩,⟨⟨(R u8 Z354 8),Z4183,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u60 Z1420 60),Z5459,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2187,Z6758,Z2187,Z2187⟩,⟨Z2978,Z7804,Z2978,Z2978⟩⟩,⟨⟨(R Z718 u80 80),Z4584,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1567 29),Z5998,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),Z6911,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u29 Z1056 29),(R (R Z4969 u12 12) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1837,Z6264,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R Z7169 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,(R (R Z4996 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1863,Z6392,Z1863,Z1863⟩,⟨Z2666,Z7364,Z2666,Z2666⟩⟩,⟨⟨Z194,(R (R Z4071 u12 12) u76 76),Z194,Z194⟩,⟨Z1348,Z5233,Z1348,Z1348⟩,⟨Z2044,(R Z6628 u64 64),Z2044,Z2044⟩,⟨Z2843,Z7706,Z2843,Z2843⟩⟩,⟨⟨Z478,Z4248,Z478,Z478⟩,⟨(R u93 Z1484 93),Z5633,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2241,(R Z6817 u64 64),Z2241,Z2241⟩,⟨(R (R Z3046 u124 124) u127 127),Z7846,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4912 u12 12) u76 76),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6064,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z7024,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3769,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1172 u24 24),(R (R Z5019 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1946,Z6444,Z1946,Z1946⟩,⟨Z2731,Z7495,Z2731,Z2731⟩⟩,⟨⟨Z282,(R (R Z4102 u12 12) u76 76),Z282,Z282⟩,⟨Z1382,(R Z5345 u84 84),Z1382,Z1382⟩,⟨(R u109 Z2115 109),Z6684,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2877,Z7736,Z2877,Z2877⟩⟩,⟨⟨Z531,Z4336,Z531,Z531⟩,⟨Z1500,Z5800,Z1500,Z1500⟩,⟨(R u109 Z2315 109),Z6850,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z934,(R (R Z4932 u12 12) u76 76),Z934,Z934⟩,⟨Z1756,Z6128,Z1756,Z1756⟩,⟨(R u49 Z2524 49),Z7086,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3837,Z88,Z88⟩,⟨(R u88 Z1236 88),(R Z5057 u84 84),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1968,Z6536,Z1968,Z1968⟩,⟨Z2771,(R Z7545 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4146,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1403,(R Z5384 u84 84),Z1403,Z1403⟩,⟨(R Z2162 u44 44),Z6727,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2927 113),Z7773,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z561 u76 76),Z4518,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1533 93),Z5964,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z6874,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z992,(R (R Z4954 u12 12) u76 76),Z992,Z992⟩,⟨Z1815,Z6196,Z1815,Z1815⟩,⟨(R u113 Z2557 113),(R Z7136 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1321,Z5176,Z1321,Z1321⟩,⟨(R (R u39 Z1999 39) u47 47),Z6580,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u63 Z2796 63),(R Z7611 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u8 Z360 8),Z4195,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u60 Z1428 60),Z5489,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6773,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z2991,Z7809,Z2991,Z2991⟩⟩,⟨⟨Z722,Z4608,Z722,Z722⟩,⟨(R u93 Z1581 93),Z6010,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z6955,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3319⟩,⟨⟨(R u93 Z1077 93),(R (R Z4974 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,(R Z6292 u64 64),Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z7257,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1134 88),(R (R Z5002 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6406,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7375,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4080 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1354,Z5263,Z1354,Z1354⟩,⟨(R u8 Z2049 8),Z6660,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7710,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z492,(R Z4266 u84 84),Z492,Z492⟩,⟨(R u93 Z1488 93),Z5657,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2279 108),Z6833,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7852 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4917 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6078,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),Z7032,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1178 88),(R (R Z5025 u12 12) u76 76),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1951,Z6500,Z1951,Z1951⟩,⟨Z2743,Z7516,Z2743,Z2743⟩⟩,⟨⟨Z292,(R (R Z4107 u12 12) u76 76),Z292,Z292⟩,⟨Z1388,(R Z5354 u84 84),Z1388,Z1388⟩,⟨(R u109 Z2128 109),(R Z6700 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u88 Z2881 88),Z7743,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z536 u12 12),Z4374,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1505 29),Z5843,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2320 109),(R Z6855 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z959,(R (R (R Z4939 u12 12) u76 76) u84 84),Z959,Z959⟩,⟨Z1761,Z6146,Z1761,Z1761⟩,⟨(R u49 Z2529 49),Z7092,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5069,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1972,Z6548,Z1972,Z1972⟩,⟨Z2776,(R Z7560 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z340,Z4155,Z340,Z340⟩,⟨Z1408,(R Z5399 u84 84),Z1408,Z1408⟩,⟨Z2171,Z6735,Z2171,Z2171⟩,⟨Z2942,Z7784,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4531,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1552,Z5978,Z1552,Z1552⟩,⟨(R u45 Z2338 45),Z6879,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3304⟩,⟨⟨Z999,(R (R Z4959 u12 12) u76 76),Z999,Z999⟩,⟨Z1821,Z6216,Z1821,Z1821⟩,⟨(R u49 Z2577 49),Z7148,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3632⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,⟨Z1329,(R Z5193 u84 84),Z1329,Z1329⟩,⟨Z2030,Z6592,Z2030,Z2030⟩,⟨(R u39 Z2803 39),(R Z7626 u64 64),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4203,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5516,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R Z2215 u47 47),Z6793,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z2996 u124 124),Z7813,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z767,Z4666,Z767,Z767⟩,⟨(R u93 Z1593 93),Z6018,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u16 Z2450 16),Z6984,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3331⟩,⟨⟨Z1091,(R (R Z4980 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1851,Z6360,Z1851,Z1851⟩,⟨(R u113 Z2616 113),(R Z7271 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3707,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1117 u24 24),(R (R Z4986 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1856,Z6372,Z1856,Z1856⟩,⟨(R u60 Z2639 60),(R Z7291 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4055 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1337,Z5208,Z1337,Z1337⟩,⟨(R u39 Z2035 39),Z6608,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2835 u127 127),Z7691,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4227,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1470 29),Z5577,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2221 108),Z6801,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u60 Z3002 60),Z7835,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z776,(R (R (R Z4905 u12 12) u76 76) u84 84),Z776,Z776⟩,⟨(R u88 Z1643 88),Z6030,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u108 Z2473 108),(R Z7008 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1140,(R (R Z5008 u12 12) u76 76),Z1140,Z1140⟩,⟨(R Z1920 u103 103),Z6426,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2694 49),(R Z7391 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z247,(R (R Z4094 u12 12) u76 76),Z247,Z247⟩,⟨Z1359,(R Z5317 u84 84),Z1359,Z1359⟩,⟨Z2073,(R Z6672 u64 64),Z2073,Z2073⟩,⟨(R u88 Z2870 88),Z7725,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4288 u84 84),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1493 93),Z5700,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),Z6839,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u60 Z3067 60)⟩,⟨⟨Z906,(R (R Z4924 u12 12) u76 76),Z906,Z906⟩,⟨Z1734,Z6088,Z1734,Z1734⟩,⟨(R u113 Z2517 113),Z7057,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1183 88),(R (R Z5040 u12 12) u76 76),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1960,Z6516,Z1960,Z1960⟩,⟨Z2755,Z7531,Z2755,Z2755⟩⟩,⟨⟨(R Z297 u72 72),Z4122,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1393,(R Z5373 u84 84),Z1393,Z1393⟩,⟨Z2154,Z6714,Z2154,Z2154⟩,⟨(R u88 Z2886 88),Z7756,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z554,Z4432,Z554,Z554⟩,⟨(R u29 Z1510 29),Z5874,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2325 109),Z6861,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3205⟩,⟨⟨Z982,(R (R (R Z4945 u12 12) u76 76) u84 84),Z982,Z982⟩,⟨Z1789,Z6156,Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z7119,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),(R Z5084 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1978 39),Z6564,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2782,Z7582,Z2782,Z2782⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4174,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1413,Z5434,Z1413,Z1413⟩,⟨(R u108 Z2178 108),Z6746,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u60 Z2959 60),(R Z7793 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4556,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z5992,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),Z6896,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R Z1015 u24 24),(R (R Z4966 u12 12) u76 76),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1830,(R Z6232 u64 64),Z1830,Z1830⟩,⟨(R u49 Z2589 49),Z7165,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1122 88),(R (R Z4992 u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1860,Z6384,Z1860,Z1860⟩,⟨(R u60 Z2648 60),Z7345,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4064 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1345,Z5223,Z1345,Z1345⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6620,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7701,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4239,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1475 29),Z5601,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 Z2225 108),Z6810,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u60 Z3009 60),(R Z7842 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z4909 u12 12) u76 76),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1659,Z6058,Z1659,Z1659⟩,⟨(R u49 Z2505 49),Z7013,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3363⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,(R (R Z5015 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1940,Z6434,Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z7490,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4099 u12 12) u76 76),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1370,(R Z5340 u84 84),Z1370,Z1370⟩,⟨(R Z2082 u72 72),Z6680,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2874,(R Z7732 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z512,(R Z4308 u84 84),Z512,Z512⟩,⟨(R u93 Z1497 93),Z5757,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6846,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R Z931 u84 84),(R (R Z4928 u12 12) u76 76),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1750,Z6116,Z1750,Z1750⟩,⟨(R u113 Z2521 113),Z7082,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,(R (R Z5047 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1965,Z6528,Z1965,Z1965⟩,⟨Z2763,Z7542,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z302 8),Z4131,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1400,(R Z5378 u84 84),Z1400,Z1400⟩,⟨(R Z2158 u44 44),Z6722,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u49 Z2908 49),Z7770,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z558,Z4450,Z558,Z558⟩,⟨(R u93 Z1530 93),Z5958,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),Z6871,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3209⟩,⟨⟨(R Z986 u84 84),(R (R (R Z4950 u12 12) u76 76) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1812 u103 103),(R Z6168 u64 64),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2554 113),Z7126,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1299 93),Z5132,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1989 39),Z6570,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2786,Z7599,Z2786,Z2786⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4184,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u60 Z1422 60),Z5464,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2189,Z6761,Z2189,Z2189⟩,⟨Z2979,Z7805,Z2979,Z2979⟩⟩,⟨⟨(R Z719 u80 80),Z4593,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6000,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2363 109),(R Z6931 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u29 Z1057 29),(R (R Z4970 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1839 u44 44),Z6272,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2603 113),(R Z7171 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1131,(R (R Z4997 u12 12) u76 76),Z1131,Z1131⟩,⟨(R u108 Z1864 108),Z6396,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2675 u124 124),(R Z7369 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4074 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1349,Z5240,Z1349,Z1349⟩,⟨(R u8 Z2045 8),Z6654,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2846,Z7707,Z2846,Z2846⟩⟩,⟨⟨(R Z480 u12 12),(R Z4254 u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1485 93),Z5638,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2269 108),Z6829,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7847 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4914 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6068,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),(R Z7026 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1173 u24 24),(R (R Z5022 u12 12) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1947,(R Z6446 u64 64),Z1947,Z1947⟩,⟨Z2734,Z7496,Z2734,Z2734⟩⟩,⟨⟨Z283,(R (R Z4103 u12 12) u76 76),Z283,Z283⟩,⟨Z1383,(R Z5347 u84 84),Z1383,Z1383⟩,⟨(R u109 Z2116 109),(R Z6688 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2878,Z7739,Z2878,Z2878⟩⟩,⟨⟨(R Z533 u12 12),Z4350,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1501 29),Z5802,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2316 109),Z6851,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3158⟩,⟨⟨Z936,(R (R Z4933 u12 12) u76 76),Z936,Z936⟩,⟨Z1757,Z6132,Z1757,Z1757⟩,⟨(R u49 Z2525 49),Z7087,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1242 88),Z5059,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1969,Z6538,Z1969,Z1969⟩,⟨Z2772,Z7552,Z2772,Z2772⟩⟩,⟨⟨(R u39 Z315 39),Z4147,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1404,(R Z5385 u84 84),Z1404,Z1404⟩,⟨(R u108 Z2164 108),Z6728,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2928 113),Z7774,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4519,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1534 93),Z5968,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2335 45),Z6875,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z993,(R (R Z4955 u12 12) u76 76),Z993,Z993⟩,⟨(R Z1817 u103 103),Z6200,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),Z7137,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1322,Z5178,Z1322,Z1322⟩,⟨(R u39 Z2000 39),Z6582,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u39 Z2797 39),Z7618,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4198,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u60 Z1431 60),Z5494,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R Z2211 u44 44) u47 47),Z6774,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R Z2993 u124 124),Z7810,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z724,Z4615,Z724,Z724⟩,⟨(R u93 Z1582 93),Z6012,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),(R Z6958 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3320⟩,⟨⟨(R u93 Z1082 93),(R (R Z4975 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z6350,Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z7259,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1135 88),(R (R Z5003 u12 12) u76 76),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6408,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7376 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4083 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1355,Z5280,Z1355,Z1355⟩,⟨(R u8 Z2050 8),Z6662,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7711 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z502,(R Z4274 u84 84),Z502,Z502⟩,⟨(R u93 Z1489 93),Z5658,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6834,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4919 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6080,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),(R Z7033 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1179 88),(R (R Z5027 u12 12) u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1953,Z6502,Z1953,Z1953⟩,⟨Z2748,Z7518,Z2748,Z2748⟩⟩,⟨⟨Z293,(R (R Z4108 u12 12) u76 76),Z293,Z293⟩,⟨Z1389,(R Z5357 u84 84),Z1389,Z1389⟩,⟨Z2133,Z6704,Z2133,Z2133⟩,⟨(R u88 Z2882 88),Z7744,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z537 u12 12),Z4375,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1506 29),Z5845,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2321 109),Z6857,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z960,(R (R (R Z4940 u12 12) u76 76) u84 84),Z960,Z960⟩,⟨Z1762,Z6148,Z1762,Z1762⟩,⟨(R u49 Z2530 49),Z7093,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R Z5075 u84 84),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1973,Z6550,Z1973,Z1973⟩,⟨Z2777,(R Z7563 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z343,Z4156,Z343,Z343⟩,⟨Z1409,(R Z5401 u84 84),Z1409,Z1409⟩,⟨Z2172,Z6737,Z2172,Z2172⟩,⟨Z2946,Z7785,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4539,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z5980,Z1553,Z1553⟩,⟨(R u45 Z2339 45),(R Z6882 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3305⟩,⟨⟨Z1003,(R (R Z4960 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1822,Z6220,Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z7150,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3633⟩⟩,⟨⟨⟨Z141,(R (R Z4050 u12 12) u76 76),Z141,Z141⟩,⟨Z1330,(R Z5194 u84 84),Z1330,Z1330⟩,⟨(R u39 Z2031 39),Z6596,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u63 (R u39 Z2807 39) 63),Z7628,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4210,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5523,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u108 Z2217 108),Z6795,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2997,(R Z7814 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R Z771 u80 80),Z4687,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,Z6020,Z1606,Z1606⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6986,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3333⟩,⟨⟨Z1095,(R (R Z4981 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u108 Z1852 108),Z6366,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2617 113),Z7278,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3682⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30323 ok30323)
