import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s22483 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 864790095440904244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 7822338327135587500096) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 1163352) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727597867093)) (node (node (lf 7453250302387237781643) (lf 1135024764781297750) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669491) (lf 91269868142630) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901719) (lf 134151425392676) (lf 8120901719) (lf 8120901719)) (lf 1007723)) (node (node (lf 963870385950048390) (lf 7822230229749414133804) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559213) (lf 6789077433839769534472) (lf 12953559213) (lf 12953559213)) (node (lf 15638241477) (lf 127556637229126) (lf 15638241477) (lf 15638241477)) (lf 3506479)) (node (node (lf 11879637129) (lf 8855401021365870575662) (lf 11879637129) (lf 11879637129)) (node (lf 1646665) (lf 7305649320498383061004) (lf 1646665) (lf 1646665)) (lf 139104396091627) (lf 3252619))) (node (node (node (lf 1089541) (lf 1080963977066709046) (lf 1089541) (lf 1089541)) (node (lf 16174686383) (lf 9298077857433082495048) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 9002803822876323872788) (lf 7583965257) (lf 7583965257)) (lf 136905641074869)) (node (node (lf 918828892453707914) (lf 9150359765465805717532) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4362543159) (lf 85222218203158) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 101166881374256) (lf 1810525) (lf 1810525)) (lf 16510730430)) (node (node (lf 1269907) (lf 9150449846254446313516) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 96766150443016) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 16375513176) (lf 7986798631) (lf 7986798631)) (lf 3522881)) (node (node (lf 1044936280432230564) (lf 9298023803242437673012) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729259970569) (lf 7305793435686459179020) (lf 57729259970569) (lf 57729259970569)) (lf 8855504637150434525356) (lf 3383707))) (node (node (node (lf 13221601413) (lf 1116998271643877440) (lf 13221601413) (lf 13221601413)) (node (lf 16308920467) (lf 9298276018015710412876) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 792716003695263766) (lf 64327403610181) (lf 64327403610181)) (lf 16712130791)) (node (node (lf 149538950479880) (lf 7527136358968959959068) (lf 149538950479880) (lf 149538950479880)) (node (lf 1116998273120780468) (lf 882806692436803640) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980353181) (lf 135251742343216) (lf 16980353181) (lf 16980353181)) (lf 3522833)) (node (node (lf 2342974) (lf 9298122878036193493036) (lf 2342974) (lf 2342974)) (node (lf 12953526449) (lf 8560226073697495678984) (lf 12953526449) (lf 12953526449)) (lf 66528037642313) (lf 3359055)) (node (node (lf 90673421184014633310388236) (lf 9150666023434607001652) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107132035209) (lf 129751768203276) (lf 128107132035209) (lf 128107132035209)) (lf 62129856946281) (lf 963856087936163868))) (node (node (node (lf 13355835527) (lf 1080976071694614604) (lf 13355835527) (lf 13355835527)) (node (lf 134702322458773) (lf 882790748243132424) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 129752439291926) (lf 65426915254295) (lf 65426915254295)) (lf 66528305946681)) (node (node (lf 117108525670547) (lf 9298113862040845713436) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564843) (lf 15570526312) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 891820484265033796) (lf 1925315) (lf 1925315)) (lf 3522847)) (node (node (lf 15369347237) (lf 7822284274044454305838) (lf 15369347237) (lf 15369347237)) (node (lf 125908377215173) (lf 792711609138413580) (lf 125908377215173) (lf 125908377215173)) (lf 16712016073) (lf 3514795)) (node (node (lf 61026184060967) (lf 8855355989767643299894) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344237589254090412032012) (lf 828759097989333040) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507057856721) (lf 963864889196724268)))) (node (node (node (node (lf 1335429) (lf 963869287243235380) (lf 1335429) (lf 1335429)) (node (lf 4362477615) (lf 9298077853035035983936) (lf 4362477615) (lf 4362477615)) (node (lf 183623811153990) (lf 16375726196) (lf 183623811153990) (lf 183623811153990)) (lf 112434528969722038816768052)) (node (node (lf 5167751181) (lf 1135039055815114819) (lf 5167751181) (lf 5167751181)) (node (lf 135802102669463) (lf 114359612325968) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900403601495457864) (lf 101166210285606) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 14020088513050675216444)) (node (node (lf 5972877333) (lf 9297969755648862617644) (lf 5972877333) (lf 5972877333)) (node (lf 12685058205) (lf 82472499068936) (lf 12685058205) (lf 12685058205)) (node (lf 15906676901) (lf 135253218738246) (lf 15906676901) (lf 15906676901)) (lf 3424565)) (node (node (lf 15637733513) (lf 9298239972726016966702) (lf 15637733513) (lf 15637733513)) (node (lf 40136939708425) (lf 7305658327697637818380) (lf 40136939708425) (lf 40136939708425)) (lf 130307900154029) (lf 3408249))) (node (node (node (lf 4630585349) (lf 900825483422728227) (lf 4630585349) (lf 4630585349)) (node (lf 132504104607917) (lf 9150548940839411433544) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948553) (lf 101165002326036) (lf 16174948553) (lf 16174948553)) (lf 134705544077493)) (node (node (lf 9597698182) (lf 8855220867485170778140) (lf 9597698182) (lf 9597698182)) (node (lf 66524816023605) (lf 882795697320525860) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369933) (lf 107763951239216) (lf 8389369933) (lf 8389369933)) (lf 3350935)) (node (node (lf 1279072873654419468) (lf 7896107278036934131756) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1564855) (lf 7674728314962298044424) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 130857453863016) (lf 15638257863) (lf 15638257863)) (lf 3293509)) (node (node (lf 1044936280432214152) (lf 8855337974269622157364) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57730333745161) (lf 8707745985290935238668) (lf 57730333745161) (lf 57730333745161)) (lf 1957999) (lf 819744752848519196))) (node (node (node (lf 1105927) (lf 918844288233209928) (lf 1105927) (lf 1105927)) (node (lf 64325255864357) (lf 9298276022413756923988) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319253) (lf 7674674279463350894614) (lf 134704470319253) (lf 134704470319253)) (lf 136905775440055)) (node (node (lf 12013707411) (lf 7822320292945868685340) (lf 12013707411) (lf 12013707411)) (node (lf 1007677) (lf 107762542116932) (lf 1007677) (lf 1007677)) (node (lf 827459) (lf 108863999754296) (lf 827459) (lf 827459)) (lf 3490073)) (node (node (lf 303139) (lf 7379508373079091216430) (lf 303139) (lf 303139)) (node (lf 614467) (lf 1062924286098604040) (lf 614467) (lf 614467)) (lf 13282196226605860044872) (lf 3195219)) (node (node (lf 130304007577741) (lf 7527136373262611120182) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044945627757707400) (lf 828743704826544148) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129722695761) (lf 1116982328255512604))) (node (node (node (lf 1122313) (lf 1135019264605519939) (lf 1122313) (lf 1122313)) (node (lf 9002839869819446395028) (lf 1044920334828765192) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 91270471270436) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 13872496542763149099064)) (node (node (lf 954848892909928580) (lf 9150666010240467468316) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855787295240175770) (lf 675618018558132232) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8929278100447367282850) (lf 8560226106682844512324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260709)) (node (node (lf 56628540203047) (lf 9298023799943902789678) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412634141899923931268) (lf 78074721533964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906726091) (lf 3178857)) (node (node (lf 11142328850567662002214) (lf 8855401025763917086774) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 114912724082885) (lf 96766553423920) (lf 114912724082885) (lf 114912724082885)) (lf 1085498367650955440) (lf 1135001675037114412)))) (node (node (node (node (lf 1335431) (lf 1135006073083625524) (lf 1335431) (lf 1335431)) (node (lf 62126769446957) (lf 9298113881832055013440) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712209) (lf 9002749779680795328532) (lf 1712209) (lf 1712209)) (lf 139104664576213)) (node (node (lf 112711552835723) (lf 6641602571436743295004) (lf 112711552835723) (lf 112711552835723)) (node (lf 7010591510958326464662) (lf 1269902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558312547454173258) (lf 11140792358) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 139104597278908)) (node (node (lf 3825377289) (lf 7896026213243641315372) (lf 3825377289) (lf 3825377289)) (node (lf 16980091037) (lf 90169080578056) (lf 16980091037) (lf 16980091037)) (node (lf 9003074085041038983332) (lf 127557308317776) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391803)) (node (node (lf 12416491657) (lf 7896026217641687826484) (lf 12416491657) (lf 12416491657)) (node (lf 57730333745223) (lf 6789194529629104635916) (lf 57730333745223) (lf 57730333745223)) (lf 139104396091565) (lf 3219847))) (node (node (node (lf 4630683653) (lf 918839888039215168) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 9298276015816687157320) (lf 3691421747) (lf 3691421747)) (node (lf 102158438002440724053245970) (lf 9002947938064399990804) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 9150688575524852891828)) (node (node (lf 95667109314694) (lf 7527082315773431414812) (lf 95667109314694) (lf 95667109314694)) (node (lf 12416639157) (lf 11141341222) (lf 12416639157) (lf 12416639157)) (node (lf 1810637) (lf 936845485422542896) (lf 1810637) (lf 1810637)) (lf 3514795)) (node (node (lf 10537312397) (lf 7822338316140471222316) (lf 10537312397) (lf 10537312397)) (node (lf 1441187619047702584) (lf 107761266884616) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577781959) (lf 135255768875116) (lf 16577781959) (lf 16577781959)) (lf 3293511)) (node (node (lf 11611234443) (lf 7896125296833490157620) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 8707754992490189996044) (lf 128106595147973) (lf 128106595147973)) (lf 132507192090799) (lf 900809546141335580))) (node (node (node (lf 4764917767) (lf 1080973869248479299) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337380) (lf 9298276037806919712880) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364932) (lf 101165136543766) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16577650871)) (node (node (lf 14161436819) (lf 9298059818845317169180) (lf 14161436819) (lf 14161436819)) (node (lf 417835) (lf 108862053744710) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 1107986671322464312) (lf 1925349) (lf 1925349)) (lf 3473693)) (node (node (lf 1400995) (lf 7084369475098456277038) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 9003074032256896827400) (lf 1663171) (lf 1663171)) (lf 16712016103) (lf 3473751)) (node (node (lf 6936768500368374268044) (lf 9150449851752004452406) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 630859) (lf 936831195395260438) (lf 630859) (lf 630859)) (lf 13577312605488510795824) (lf 1135014318951071772))) (node (node (node (lf 13490004101) (lf 1080980471888609364) (lf 13490004101) (lf 13490004101)) (node (lf 31339772796967) (lf 698140415009931276) (lf 31339772796967) (lf 31339772796967)) (node (lf 135254360342726) (lf 101166076067876) (lf 135254360342726) (lf 135254360342726)) (lf 136905641238713)) (node (node (lf 1237015) (lf 7379481350381815316524) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 78074453098504) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 127556503011396) (lf 7047258181) (lf 7047258181)) (lf 3211559)) (node (node (lf 11745419399) (lf 8855337970971087274030) (lf 11745419399) (lf 11745419399)) (node (lf 5839069255) (lf 9530605580) (lf 5839069255) (lf 5839069255)) (lf 1071986469458493610) (lf 3244397)) (node (node (lf 131403384938639) (lf 9298239977124063477814) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 11812323376) (lf 130306155323589) (lf 130306155323589)) (lf 16443662547) (lf 918829992434565166)))) (node (node (node (node (lf 1597579) (lf 954863187500105782) (lf 1597579) (lf 1597579)) (node (lf 11879702701) (lf 9150666030031676768320) (lf 11879702701) (lf 11879702701)) (node (lf 663625) (lf 792714904183635988) (lf 663625) (lf 663625)) (lf 139104933028053)) (node (node (lf 112711552966797) (lf 7527046286976412385308) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515577) (lf 85222083985428) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 7305739412282139934768) (lf 1728715) (lf 1728715)) (lf 2015470)) (node (node (lf 1261038683465875464) (lf 7527136367765052981292) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 532543) (lf 6789194527430081380360) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 1062977062656868440) (lf 7047274535) (lf 7047274535)) (lf 3408193)) (node (node (lf 15637881009) (lf 7822284277342989189172) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874309) (lf 9076590794773249785868) (lf 57729796874309) (lf 57729796874309)) (lf 130307497500845) (lf 3441021))) (node (node (node (lf 11074084997) (lf 963875884313002048) (lf 11074084997) (lf 11074084997)) (node (lf 12282405043) (lf 9150548943038434689100) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 127553281785876) (lf 14430134419) (lf 14430134419)) (lf 66528440148023)) (node (node (lf 5436219401) (lf 7379517370382741323804) (lf 5436219401) (lf 5436219401)) (node (lf 12953526453) (lf 96767425839152) (lf 12953526453) (lf 12953526453)) (node (lf 16980353237) (lf 127555160834096) (lf 16980353237) (lf 16980353237)) (lf 3375377)) (node (node (lf 8117414155484147122316) (lf 9298077842039919706156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575609) (lf 8707754990291166740488) (lf 12953575609) (lf 12953575609)) (lf 1908841) (lf 3391821)) (node (node (lf 26941055082509) (lf 9150539922645040398388) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 1044912086343942156) (lf 128106595147913) (lf 128106595147913)) (lf 16040943791) (lf 918820090991370268))) (node (node (node (lf 11208302727) (lf 1135017070347386952) (lf 11208302727) (lf 11208302727)) (node (lf 103916265447573) (lf 85221681725448) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653250196) (lf 114359276273686) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 66528440393817)) (node (node (lf 3557007381) (lf 9150503880653881835548) (lf 3557007381) (lf 3557007381)) (node (lf 1548467) (lf 1044949473161969744) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 130854232637496) (lf 1925351) (lf 1925351)) (lf 3408159)) (node (node (lf 10773348923200854310916) (lf 9150404811357684154414) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 135249057988616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241481) (lf 3391835)) (node (node (lf 8707709974640019669132) (lf 8855337975369133785142) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 792723703900536868) (lf 1679437) (lf 1679437)) (lf 132507192107217) (lf 864785697394393132))) (node (node (node (lf 13624254603) (lf 1135023662652096579) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 1044920335097200652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 114360215797796) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 136905708339384)) (node (node (lf 5838921751) (lf 9150368781461153497132) (lf 5838921751) (lf 5838921751)) (node (lf 4094009373) (lf 5534689829625983565832) (lf 4094009373) (lf 4094009373)) (node (lf 7852564517) (lf 8560226107782356140102) (lf 7852564517) (lf 7852564517)) (lf 3391789)) (node (node (lf 8486322024707295297670) (lf 8855355985369596788782) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963880284776317062) (lf 81373255860236) (lf 963880284776317062) (lf 963880284776317062)) (lf 68727060930605) (lf 3457393)) (node (node (lf 8781442908838841073806) (lf 7896107289032050409536) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886822541) (lf 13154500676) (lf 130305886822541) (lf 130305886822541)) (lf 16309182643) (lf 1080959579020197934))))) (node (node (node (node (node (lf 1106053) (lf 918833290969448500) (lf 1106053) (lf 1106053)) (node (lf 35737416622125) (lf 7896125303430559924288) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436432455) (lf 15570419816) (lf 5436432455) (lf 5436432455)) (lf 68727597867061)) (node (node (lf 1155085) (lf 1135024762163740739) (lf 1155085) (lf 1155085)) (node (lf 135802505339063) (lf 96767426281520) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385289) (lf 6789194543922755797030) (lf 5973385289) (lf 5973385289)) (lf 2072701)) (node (node (lf 117659959222406) (lf 7896017206044386557996) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953559197) (lf 7674521149379438624776) (lf 12953559197) (lf 12953559197)) (node (lf 15638241445) (lf 129755660517446) (lf 15638241445) (lf 15638241445)) (lf 3244337)) (node (node (lf 15637815463) (lf 9150548926545760272430) (lf 15637815463) (lf 15637815463)) (node (lf 44535120453701) (lf 8707601870102859120652) (lf 44535120453701) (lf 44535120453701)) (lf 132507057873069) (lf 3277175))) (node (node (node (lf 872488965) (lf 1116992774085738550) (lf 872488965) (lf 872488965)) (node (lf 132504104607919) (lf 8855392028460266979400) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027432137) (lf 96766955749396) (lf 14027432137) (lf 14027432137)) (lf 139104664461525)) (node (node (lf 7527046286980775231620) (lf 7084333436405832597532) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 66524816023607) (lf 82471627194390) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241820749) (lf 7674728336952530599984) (lf 6241820749) (lf 6241820749)) (lf 3187075)) (node (node (lf 1269899) (lf 9298023798844391161900) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 7674674271766769500168) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 16509747288) (lf 6912794663) (lf 6912794663)) (lf 3547567)) (node (node (lf 1044931881714614408) (lf 7527172400960118521908) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57730333810761) (lf 7674728317161321299980) (lf 57730333810761) (lf 57730333810761)) (lf 9298240007368015970476) (lf 774708756574732316))) (node (node (node (lf 11074183301) (lf 1116998268757762112) (lf 11074183301) (lf 11074183301)) (node (lf 8929043885775664726162) (lf 8855401042256591503444) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 96767089967126) (lf 48933972254741) (lf 48933972254741)) (lf 16712130775)) (node (node (lf 1225023082331209736) (lf 7896071240443822080028) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 516157) (lf 12349300792) (lf 516157) (lf 516157)) (node (lf 1810641) (lf 107764488110136) (lf 1810641) (lf 1810641)) (lf 3391763)) (node (node (lf 19193643030) (lf 9150666019036560490540) (lf 19193643030) (lf 19193643030)) (node (lf 869299194305118384) (lf 8707800026287440527368) (lf 869299194305118384) (lf 869299194305118384)) (lf 13282196226605860044900) (lf 3408207)) (node (node (lf 90673421238059478307651596) (lf 9298239976024551850036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044949476249747652) (lf 130851279847436) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 62129856946225) (lf 1080953531236483100))) (node (node (node (lf 11208417415) (lf 1080976068271767619) (lf 11208417415) (lf 11208417415)) (node (lf 6936804533563976614036) (lf 891797947497889800) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 130851950936086) (lf 65426780905495) (lf 65426780905495)) (lf 66527500640313)) (node (node (lf 117108525670533) (lf 8855401011470265925660) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564827) (lf 15838961772) (lf 1564827) (lf 1564827)) (node (lf 1925283) (lf 8560181070686570725444) (lf 1925283) (lf 1925283)) (lf 3178789)) (node (node (lf 125906229502117) (lf 7896071250339426730030) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 882783601685987340) (lf 125908377247941) (lf 125908377247941)) (lf 9150666052579048063176) (lf 3162467)) (node (node (lf 61026049810471) (lf 9150503894947532996662) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827885064449117683724) (lf 882802293517877296) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132507057856689) (lf 963864884029186092)))) (node (node (node (node (lf 1597573) (lf 963869282075697204) (lf 1597573) (lf 1597573)) (node (lf 62126769446959) (lf 7896161332227578953792) (lf 62126769446959) (lf 62126769446959)) (node (lf 183625824469066) (lf 6789077440436839301140) (lf 183625824469066) (lf 183625824469066)) (lf 139104933028083)) (node (node (lf 42334217805837) (lf 1135039060579942512) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968418967) (lf 10403037272) (lf 135801968418967) (lf 135801968418967)) (node (lf 761939) (lf 107763280150566) (lf 761939) (lf 761939)) (lf 14020088513050138345532)) (node (node (lf 3825393673) (lf 7084369473998944649260) (lf 3825393673) (lf 3825393673)) (node (lf 16980091061) (lf 7305649318299359805448) (lf 16980091061) (lf 16980091061)) (node (lf 16443547845) (lf 1044949469739286608) (lf 16443547845) (lf 16443547845)) (lf 3506485)) (node (node (lf 12416589989) (lf 9298276001523035996206) (lf 12416589989) (lf 12416589989)) (node (lf 48933703852103) (lf 747674509863337996) (lf 48933703852103) (lf 48933703852103)) (lf 139104396091621) (lf 3424633))) (node (node (node (lf 2483134469) (lf 900825489529700416) (lf 2483134469) (lf 2483134469)) (node (lf 16174817457) (lf 9298122893429356281928) (lf 16174817457) (lf 16174817457)) (node (lf 131955422757064) (lf 9002893894868871446548) (lf 131955422757064) (lf 131955422757064)) (lf 9298276040563618513108)) (node (node (lf 95667109314694) (lf 9150368772665060474908) (lf 95667109314694) (lf 95667109314694)) (node (lf 8120639541) (lf 891802896575283236) (lf 8120639541) (lf 8120639541)) (node (lf 6241755165) (lf 7674737344151785357360) (lf 6241755165) (lf 6241755165)) (lf 3416479)) (node (node (lf 1279072875734867988) (lf 8855337969871575646252) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1564847) (lf 882780299661443080) (lf 1564847) (lf 1564847)) (node (lf 16577847527) (lf 134155988795496) (lf 16577847527) (lf 16577847527)) (lf 3342661)) (node (node (lf 3154485291) (lf 9150485879449511854132) (lf 3154485291) (lf 3154485291)) (node (lf 99135754527527676485877828) (lf 107761535320076) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129856929839) (lf 819740898585133084))) (node (node (node (lf 2617319431) (lf 954873077803057219) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864341) (lf 9150666042126304673878) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 828744800714293270) (lf 134705007206597) (lf 134705007206597)) (lf 136905775308983)) (node (node (lf 14161191059) (lf 7896107269240841109532) (lf 14161191059) (lf 14161191059)) (node (lf 516147) (lf 1071964473856475204) (lf 516147) (lf 516147)) (node (lf 843843) (lf 936849883469054008) (lf 843843) (lf 843843)) (lf 3375389)) (node (node (lf 319523) (lf 7896017207143898185774) (lf 319523) (lf 319523)) (node (lf 680003) (lf 9127526408) (lf 680003) (lf 680003)) (lf 13282196226605860028488) (lf 3359063)) (node (node (lf 130304812884133) (lf 7822284278442500816950) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249747592) (lf 9933275156) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 62129722695729) (lf 1116978477548462108))) (node (node (node (lf 73735) (lf 1135019269370642508) (lf 73735) (lf 73735)) (node (lf 9002857884217955877012) (lf 10402988040) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 6789194542823244169252) (lf 135804116164807) (lf 135804116164807)) (lf 136905775554793)) (node (node (lf 954862087519248530) (lf 9298239962830412316700) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548349) (lf 738668413341433864) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 114362363281476) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 10847144907794593103878) (lf 7527172397661583638574) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670170696942895236) (lf 1044913188271620108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040943819) (lf 3211625)) (node (node (lf 105015240155279) (lf 9150548930943806783542) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323595) (lf 1044931880103510064) (lf 130306155323595) (lf 130306155323595)) (lf 1085497268139327664) (lf 819750800632234030)))) (node (node (node (node (lf 1597575) (lf 864791194952532022) (lf 1597575) (lf 1597575)) (node (lf 7583703085) (lf 8855401031261475225664) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 90169885884436) (lf 7583965261) (lf 7583965261)) (lf 139104664576181)) (node (node (lf 95118293049477) (lf 6715389547731715719196) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651925158) (lf 698140415546802196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 8707908129171172032550) (lf 1810643) (lf 1810643)) (lf 139104060407996)) (node (node (lf 5972860937) (lf 8855256905078282829868) (lf 5972860937) (lf 5972860937)) (node (lf 1564735) (lf 747672310840082440) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 129756331606096) (lf 7449944167) (lf 7449944167)) (lf 3506491)) (node (node (lf 15637880997) (lf 8855256909476329340980) (lf 15637880997) (lf 15637880997)) (node (lf 48933166964745) (lf 7305703363693911605260) (lf 48933166964745) (lf 48933166964745)) (lf 132507057627309) (lf 3375485))) (node (node (node (lf 4630814725) (lf 918839882200670272) (lf 4630814725) (lf 4630814725)) (node (lf 7717953587) (lf 7896161338824648720460) (lf 7717953587) (lf 7717953587)) (node (lf 14430150867) (lf 114359142055956) (lf 14430150867) (lf 14430150867)) (lf 9298262528114529304756)) (node (node (lf 3288440841) (lf 7896017197248293535772) (lf 3288440841) (lf 3288440841)) (node (lf 12953526455) (lf 882802294390292528) (lf 12953526455) (lf 12953526455)) (node (lf 2072797) (lf 114361021104176) (lf 2072797) (lf 2072797)) (lf 3547567)) (node (node (lf 12684861589) (lf 7896125292435443646508) (lf 12684861589) (lf 12684861589)) (node (lf 1441187619047702576) (lf 7674737322161552801800) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16577781927) (lf 3342663)) (node (node (lf 15772000427) (lf 8855355988668131672116) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 108861046964236) (lf 110514274869385) (lf 110514274869385)) (lf 16175194343) (lf 900805692213452828))) (node (node (node (lf 4765048839) (lf 1117002669690388552) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337364) (lf 10403037307) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 107762206408726) (lf 990909030104334484) (lf 990909030104334484)) (lf 9150697582724241866934)) (node (node (lf 7748434236364146507923) (lf 7822338307344378200092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1007667) (lf 1071965573368102982) (lf 1007667) (lf 1007667)) (node (lf 1990885) (lf 12348751928) (lf 1990885) (lf 1990885)) (lf 3490077)) (node (node (lf 1466531) (lf 7379517380278345973806) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 129751499767816) (lf 1728707) (lf 1728707)) (lf 136905372803301) (lf 3539287)) (node (node (lf 8707709976289488486564) (lf 9298023804341949300790) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772262603) (lf 82472902262806) (lf 15772262603) (lf 15772262603)) (lf 13577312605488242360368) (lf 783720904101576748))) (node (node (node (lf 109960357789828) (lf 1117009266760155220) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339772698647) (lf 738675560435449868) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211594469526) (lf 107763145932836) (lf 118211594469526) (lf 118211594469526)) (lf 136905708437736)) (node (node (lf 450583) (lf 7527055302971760164908) (lf 450583) (lf 450583)) (node (lf 8389140541) (lf 1062927586512699400) (lf 8389140541) (lf 8389140541)) (node (lf 7047258149) (lf 129755526299716) (lf 7047258149) (lf 7047258149)) (lf 3260711)) (node (node (lf 15503581351) (lf 9150485876150976970798) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821732469624815622) (lf 6493920523659648335884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941613) (lf 3285391)) (node (node (lf 131404458745999) (lf 9298276005921082507318) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724033677) (lf 882806691564388408) (lf 114912724033677) (lf 114912724033677)) (lf 16443662515) (lf 954858789453594670)))) (node (node (node (node (lf 1335443) (lf 954863182198366262) (lf 1335443) (lf 1335443)) (node (lf 106114751783085) (lf 9298239982621621616704) (lf 106114751783085) (lf 106114751783085)) (node (lf 925777) (lf 8560081965106489327636) (lf 925777) (lf 925777)) (lf 139104933028021)) (node (node (lf 774704907278172292) (lf 7822194192156302082076) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737953558581) (lf 792718756635082774) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 7674674293757002055728) (lf 1728667) (lf 1728667)) (lf 16510730430)) (node (node (lf 1261056277933637652) (lf 7822284272944942678060) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4228309039) (lf 7231916385199915925512) (lf 4228309039) (lf 4228309039)) (node (lf 7449927751) (lf 15570108504) (lf 7449927751) (lf 7449927751)) (lf 3440961)) (node (node (lf 15637815433) (lf 7896071253637961613364) (lf 15637815433) (lf 15637815433)) (node (lf 44535120437257) (lf 96766418878476) (lf 44535120437257) (lf 44535120437257)) (lf 139104127393965) (lf 3473789))) (node (node (node (lf 13221568645) (lf 963875879145463872) (lf 13221568645) (lf 13221568645)) (node (lf 12148170899) (lf 9298122895628379537484) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 134150351650836) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 113038991888536552793096246)) (node (node (lf 149536802701320) (lf 7896026204447548293148) (lf 149536802701320) (lf 149536802701320)) (node (lf 136902151184565) (lf 1044931880975925296) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832803997) (lf 129754184122416) (lf 14832803997) (lf 14832803997)) (lf 3408145)) (node (node (lf 19193643030) (lf 8855392013067104190508) (lf 19193643030) (lf 19193643030)) (node (lf 12953575601) (lf 9002902895471056437256) (lf 12953575601) (lf 12953575601)) (lf 66528037642343) (lf 3457357)) (node (node (lf 59926672416805) (lf 8855401024664405458996) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035269) (lf 1062926485121859596) (lf 128107132035269) (lf 128107132035269)) (lf 16040911023) (lf 918841536836894748))) (node (node (node (lf 13355786375) (lf 954875282128011340) (lf 13355786375) (lf 13355786375)) (node (lf 134702859493557) (lf 698140414741495816) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761367) (lf 10067050518) (lf 1761367) (lf 1761367)) (lf 66528440295513)) (node (node (lf 5704491029) (lf 9298077833243826683932) (lf 5704491029) (lf 5704491029)) (node (lf 1548459) (lf 1071971070926241872) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 134152767569976) (lf 1990887) (lf 1990887)) (lf 3440927)) (node (node (lf 10773348927598900822020) (lf 9297978763947629002798) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115941660810297348) (lf 675618018826567692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 136905372803273) (lf 3473755)) (node (node (lf 8707709976289488437388) (lf 9150485880549023481910) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 11007016996) (lf 44535388872717) (lf 44535388872717)) (lf 132507192107185) (lf 900814488306286627))) (node (node (node (lf 11476787339) (lf 1135023667417153620) (lf 11476787339) (lf 11476787339)) (node (lf 93696104703966975552176150) (lf 85222084427796) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526426882133) (lf 11006574628) (lf 66526426882133) (lf 66526426882133)) (lf 136905574121656)) (node (node (lf 100065692762246) (lf 9297942734051098345516) (lf 100065692762246) (lf 100065692762246)) (node (lf 8389107757) (lf 6493920521460625080328) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 114362497499206) (lf 6778560549) (lf 6778560549)) (lf 3457325)) (node (node (lf 12416508069) (lf 9150503890549486485550) (lf 12416508069) (lf 12416508069)) (node (lf 1035937878814244998) (lf 6493929530858903093260) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 62129722466349) (lf 3482023)) (node (node (lf 8781505959783715651726) (lf 8855337980866691924032) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132676) (lf 108861181329478) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1108019665060905138) (lf 1135002774548742190))))) (node (node (node (node (node (lf 1138821) (lf 918841538447507508) (lf 1138821) (lf 1138821)) (node (lf 3288719405) (lf 8855355995265201438784) (lf 3288719405) (lf 3288719405)) (node (lf 7449747527) (lf 15838855276) (lf 7449747527) (lf 7449747527)) (lf 66528305913909)) (node (node (lf 3020136461) (lf 1117024659922944112) (lf 3020136461) (lf 3020136461)) (node (lf 101717107859607) (lf 107762542559300) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 7674638259462424887334) (lf 8120901717) (lf 8120901717)) (lf 14020088513050675347548)) (node (node (lf 1543675913) (lf 8855247897879028072492) (lf 1543675913) (lf 1543675913)) (node (lf 16980123837) (lf 675614716802023432) (lf 16980123837) (lf 16980123837)) (node (lf 16443613413) (lf 130855172161606) (lf 16443613413) (lf 16443613413)) (lf 3375413)) (node (node (lf 12416508041) (lf 9298122879135705120814) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964805) (lf 90169349013516) (lf 48933166964805) (lf 48933166964805)) (lf 139104127639757) (lf 3342711))) (node (node (node (lf 1409359877) (lf 1135007172595253302) (lf 1409359877) (lf 1409359877)) (node (lf 12953460909) (lf 9298113886230101524552) (lf 12953460909) (lf 12953460909)) (node (lf 132505178579145) (lf 7231952420594004721684) (lf 132505178579145) (lf 132505178579145)) (lf 139104664461493)) (node (node (lf 918828892453707908) (lf 7379481341585722294300) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8120639543) (lf 10403102742) (lf 8120639543) (lf 8120639543)) (node (lf 8389369941) (lf 882802289893998640) (lf 8389369941) (lf 8389369941)) (lf 3195139)) (node (node (lf 1286173) (lf 7527172396562072010796) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 101164197019656) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 9003074085033454960744) (lf 16040927463) (lf 16040927463)) (lf 3178821)) (node (node (lf 1044936279761125512) (lf 7822320306140008218676) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 48933703852041) (lf 882782498684698636) (lf 48933703852041) (lf 48933703852041)) (lf 9298226494919463764140) (lf 783715955829489692))) (node (node (node (lf 13221666949) (lf 1135012670153392192) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 9150548947436481200212) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 7231952421693516349462) (lf 134704470319301) (lf 134704470319301)) (lf 16712130743)) (node (node (lf 10109185075051545919507) (lf 8855301932278463594524) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 499763) (lf 891820488761327684) (lf 499763) (lf 499763)) (node (lf 1802448) (lf 891813887195267128) (lf 1802448) (lf 1802448)) (lf 3375385)) (node (node (lf 1581213) (lf 9298239971626505338924) (lf 1581213) (lf 1581213)) (node (lf 565315) (lf 114358336749576) (lf 565315) (lf 565315)) (lf 13282160193960349040712) (lf 3457359)) (node (node (lf 90673421238059478307602444) (lf 9298276004821570879540) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 936859236700815496) (lf 134149814779916) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129856913489) (lf 1080949679992627228))) (node (node (node (lf 13355901063) (lf 1117004868713644108) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759972) (lf 936833943771676680) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12617969311018801217558) (lf 134150485868566) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 13872496543863466033208)) (node (node (lf 117110136348821) (lf 9150548916650155622428) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466539) (lf 639588122027458568) (lf 1466539) (lf 1466539)) (node (lf 1990851) (lf 108864805060676) (lf 1990851) (lf 1990851)) (lf 3195173)) (node (node (lf 8412526040113556504708) (lf 8855301942174068244526) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 891790800940744716) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449976939) (lf 3195235)) (node (node (lf 11142112670088899674150) (lf 9298077847537477845046) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 100344827939109294114947084) (lf 891809492772634672) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057660081) (lf 1080958479508570156)))) (node (node (node (node (lf 1138823) (lf 1080962877555081268) (lf 1138823) (lf 1138823)) (node (lf 7583703087) (lf 8855392024062220468288) (lf 7583703087) (lf 7583703087)) (node (lf 183625824469062) (lf 675621313871790100) (lf 183625824469062) (lf 183625824469062)) (lf 136905641320661)) (node (node (lf 81000834017453136196747268) (lf 1135043456478969976) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 135802505322647) (lf 127553751859304) (lf 135802505322647) (lf 135802505322647)) (node (lf 761931) (lf 108862791794726) (lf 761931) (lf 761931)) (lf 139104597410012)) (node (node (lf 5972877321) (lf 7379517379178834346028) (lf 5972877321) (lf 5972877321)) (node (lf 12684992669) (lf 738665111585325064) (lf 12684992669) (lf 12684992669)) (node (lf 16443547813) (lf 13959364688) (lf 16443547813) (lf 16443547813)) (lf 3359031)) (node (node (lf 11879620745) (lf 7084369478396991160372) (lf 11879620745) (lf 11879620745)) (node (lf 57729796874311) (lf 8707610877302113878028) (lf 57729796874311) (lf 57729796874311)) (lf 132507057823917) (lf 3449251))) (node (node (node (lf 4630618117) (lf 900825483422752832) (lf 4630618117) (lf 4630618117)) (node (lf 1080969475564880044) (lf 9150666034429723279432) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1728595) (lf 107762072190996) (lf 1728595) (lf 1728595)) (lf 9298276040563618513076)) (node (node (lf 11678113930) (lf 9297942725255005323292) (lf 11678113930) (lf 11678113930)) (node (lf 8120705081) (lf 891803996086911014) (lf 8120705081) (lf 8120705081)) (node (lf 8389369885) (lf 8707755012281399296048) (lf 8389369885) (lf 8389369885)) (lf 3449251)) (node (node (lf 1279072875734867980) (lf 9150485875051465343020) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1581121) (lf 8560172030501967134728) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 135255500439656) (lf 16040911047) (lf 16040911047)) (lf 3162439)) (node (node (lf 7181017131) (lf 9298059832039456702516) (lf 7181017131) (lf 7181017131)) (node (lf 99135754527527676485861384) (lf 891789697939456012) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7584210991) (lf 864780749122306076))) (node (node (node (lf 4764803079) (lf 954873085252239432) (lf 4764803079) (lf 4764803079)) (node (lf 64324987297813) (lf 9298239994716249522262) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 8560117995003019984918) (lf 121510330671253) (lf 121510330671253)) (lf 16577880279)) (node (node (lf 12013723795) (lf 8855337961075482624028) (lf 12013723795) (lf 12013723795)) (node (lf 516139) (lf 13154607172) (lf 516139) (lf 516139)) (node (lf 106994141370981130044981282) (lf 114361557975096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391773)) (node (node (lf 1351843) (lf 8855247898978539700270) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 8707908112678497615880) (lf 1614019) (lf 1614019)) (lf 136905372803303) (lf 3408215)) (node (node (lf 130303739076749) (lf 7896071254737473241142) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 792716007319142422) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 62129722499121) (lf 1134996726765027356))) (node (node (node (lf 598025) (lf 963886874261880899) (lf 598025) (lf 598025)) (node (lf 9002857885867424645268) (lf 85221681758220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 7305703376888051138596) (lf 118211661586583) (lf 118211661586583)) (lf 136905775554745)) (node (node (lf 954862087049461892) (lf 9298275991627431346204) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575925) (lf 792711608869978120) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 1044942872669519940) (lf 7315726437) (lf 7315726437)) (lf 3326245)) (node (node (lf 10847144912192639614982) (lf 7822320302841473335342) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 1062927586781134860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040943787) (lf 3228009)) (node (node (lf 131403519221903) (lf 9298122883533751631926) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 1071953477867782192) (lf 114912724082829) (lf 114912724082829)) (lf 7986913395) (lf 864786796906020910)))) (node (node (node (node (lf 1204363) (lf 864791188510081078) (lf 1204363) (lf 1204363)) (node (lf 7583834161) (lf 9150548936441364922432) (lf 7583834161) (lf 7583834161)) (node (lf 663629) (lf 91269397528596) (lf 663629) (lf 663629)) (lf 134706483601589)) (node (node (lf 112710479093893) (lf 7084324429206577840156) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076626847213796245654) (lf 828747553519894548) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 130853024677926) (lf 1810635) (lf 1810635)) (lf 1139544861982818492)) (node (node (lf 5973155861) (lf 9150404810258172526636) (lf 5973155861) (lf 5973155861)) (node (lf 4362592311) (lf 8707610875103090622472) (lf 4362592311) (lf 4362592311)) (node (lf 7986815079) (lf 130855843250256) (lf 7986815079) (lf 7986815079)) (lf 3350935)) (node (node (lf 15637717129) (lf 9150404814656219037748) (lf 15637717129) (lf 15637717129)) (node (lf 57729259986953) (lf 792710506137124876) (lf 57729259986953) (lf 57729259986953)) (lf 139104127590605) (lf 3391869))) (node (node (node (lf 9463472261) (lf 954868685058244672) (lf 9463472261) (lf 9463472261)) (node (lf 3691405331) (lf 9298113888429124780108) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 9932832788) (lf 14295916691) (lf 14295916691)) (lf 9298276040562678857908)) (node (node (lf 5435924489) (lf 8855247889082935050268) (lf 5435924489) (lf 5435924489)) (node (lf 136902151184567) (lf 891809493645049904) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810589) (lf 1044931877553242160) (lf 1810589) (lf 1810589)) (lf 3383707)) (node (node (lf 12684861581) (lf 8855355984270085161004) (lf 12684861581) (lf 12684861581)) (node (lf 1441187619047669808) (lf 891787498916200456) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15503777959) (lf 3457353)) (node (node (lf 8633859947400709554314) (lf 7896161325630509187124) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 936825694213242892) (lf 128107132035271) (lf 128107132035271)) (lf 132507192058031) (lf 900827138327379996))) (node (node (node (lf 9597689991) (lf 1117002666804314179) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740197) (lf 96767426125872) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653364884) (lf 108861718052886) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2039929)) (node (node (lf 1220629) (lf 7896125283639350624284) (lf 1220629) (lf 1220629)) (node (lf 11585104751533025017898) (lf 13288824902) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1876163) (lf 127555697705016) (lf 1876163) (lf 1876163)) (lf 3522845)) (node (node (lf 1351717) (lf 7896026214343152943150) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 130851011411976) (lf 1613893) (lf 1613893)) (lf 16175145189) (lf 3277145)) (node (node (lf 8707655931444491223180) (lf 7527172402059630149686) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 1107967981235650582) (lf 13758980235) (lf 13758980235)) (lf 13577312604388730732592) (lf 810742501865848876))) (node (node (node (lf 5033271307) (lf 1117009263874179139) (lf 5033271307) (lf 5033271307)) (node (lf 65424633159703) (lf 828747552983023628) (lf 65424633159703) (lf 65424633159703)) (node (lf 135254360342678) (lf 8707755005684329529380) (lf 135254360342678) (lf 135254360342678)) (lf 136905708437688)) (node (node (lf 712727) (lf 7895990184446622285868) (lf 712727) (lf 712727)) (node (lf 4094074909) (lf 1098956383531728904) (lf 4094074909) (lf 4094074909)) (node (lf 7315693605) (lf 130855037943876) (lf 7315693605) (lf 7315693605)) (lf 3309863)) (node (node (lf 12282290311) (lf 9298059828740921819182) (lf 12282290311) (lf 12282290311)) (node (lf 118210990497927) (lf 7674512144379207122956) (lf 118210990497927) (lf 118210990497927)) (lf 68727060930667) (lf 3375473)) (node (node (lf 7010555477762724118670) (lf 7527172407557188288576) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 1098979473678565432) (lf 130306155323533) (lf 130306155323533)) (lf 16577880275) (lf 963865988708352046)))) (node (node (node (node (lf 1597587) (lf 963870386754863158) (lf 1597587) (lf 1597587)) (node (lf 132503030849709) (lf 9298276011418640646208) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436448841) (lf 8707655917696434176020) (lf 5436448841) (lf 5436448841)) (lf 136905641205973)) (node (node (lf 918820095354028164) (lf 7895981168451274506268) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3825655861) (lf 828747553654112278) (lf 3825655861) (lf 3825655861)) (node (lf 1663131) (lf 828759094365454384) (lf 1663131) (lf 1663131)) (lf 2015422)) (node (node (lf 1261056277933637640) (lf 7896071249239915102252) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 516151) (lf 792708307113869320) (lf 516151) (lf 516151)) (node (lf 7449927719) (lf 15838576728) (lf 7449927719) (lf 7449927719)) (lf 3473729)) (node (node (lf 15637880969) (lf 8855301945472603127860) (lf 15637880969) (lf 15637880969)) (node (lf 57730333745221) (lf 8707691942095406694412) (lf 57730333745221) (lf 57730333745221)) (lf 9298240007368016167116) (lf 3506557))) (node (node (node (lf 10000375941) (lf 1080969474624847936) (lf 10000375941) (lf 10000375941)) (node (lf 16308936883) (lf 9150666036628746534988) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 90170020102166) (lf 1744981) (lf 1744981)) (lf 16712130803)) (node (node (lf 149538950184968) (lf 8855256896282189807644) (lf 149538950184968) (lf 149538950184968)) (node (lf 16711622837) (lf 1071953478740197424) (lf 16711622837) (lf 16711622837)) (node (lf 16980353229) (lf 130853695766576) (lf 16980353229) (lf 16980353229)) (lf 3457297)) (node (node (lf 2342934) (lf 8855401020266358947884) (lf 2342934) (lf 2342934)) (node (lf 12953559225) (lf 108860778528776) (lf 12953559225) (lf 12953559225)) (lf 62129454243913) (lf 3490125)) (node (node (lf 59926672416781) (lf 9150548929844295155764) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455598217) (lf 9395961868) (lf 114912455598217) (lf 114912455598217)) (lf 1080995317913796782) (lf 954852741669879836))) (node (node (node (lf 10134610055) (lf 954875284275494988) (lf 10134610055) (lf 10134610055)) (node (lf 101716973625493) (lf 747682759421771784) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 8707908120375079010326) (lf 65426915254343) (lf 65426915254343)) (lf 66528440295481)) (node (node (lf 5704687637) (lf 8855392004271011168284) (lf 5704687637) (lf 5704687637)) (node (lf 1548443) (lf 13959913552) (lf 1548443) (lf 1548443)) (node (lf 1892515) (lf 135252279214136) (lf 1892515) (lf 1892515)) (lf 3473695)) (node (node (lf 12148121765) (lf 7379562416274619760686) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115943859833552900) (lf 738668413609869324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16712081641) (lf 3539291)) (node (node (lf 1433647) (lf 9298059833138968330294) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 91268995285030) (lf 59928551661581) (lf 59928551661581)) (lf 132507192074449) (lf 918828892922937388))) (node (node (node (lf 13624270987) (lf 1080981569252753494) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 85222218645526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 127554355527716) (lf 5973401685) (lf 5973401685)) (lf 1024123)) (node (node (lf 117657878806662) (lf 7379508371979579588652) (lf 117657878806662) (lf 117657878806662)) (node (lf 8389107741) (lf 8707529810309797806088) (lf 8389107741) (lf 8389107741)) (node (lf 15906709733) (lf 1044943972181147718) (lf 15906709733) (lf 15906709733)) (lf 3359023)) (node (node (lf 11208532105) (lf 9298077843139431333934) (lf 11208532105) (lf 11208532105)) (node (lf 8486466154191170060422) (lf 82472767504396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68726792233005) (lf 3539313)) (node (node (lf 8781505959783715618958) (lf 9150485886046581620800) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8117504253868195217548) (lf 13288718406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007157) (lf 1135002771931029550))))) (node (node (node (node (node (lf 1204357) (lf 954862087988478004) (lf 1204357) (lf 1204357)) (node (lf 62125695688749) (lf 9150503900445091135552) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449698375) (lf 15973073006) (lf 7449698375) (lf 7449698375)) (lf 68727329169461)) (node (node (lf 5167620109) (lf 1135039058432458864) (lf 5167620109) (lf 5167620109)) (node (lf 135802102669479) (lf 108862054187078) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 96768163708966) (lf 8120901705) (lf 8120901705)) (lf 14020088513050675347516)) (node (node (lf 3825393685) (lf 9150395803058917769260) (lf 3825393685) (lf 3825393685)) (node (lf 12685058221) (lf 8707538817509052563464) (lf 12685058221) (lf 12685058221)) (node (lf 15906676933) (lf 134153707094086) (lf 15906676933) (lf 15906676933)) (lf 3391797)) (node (node (lf 15637880999) (lf 9150666020136072118318) (lf 15637880999) (lf 15637880999)) (node (lf 57729259987013) (lf 7231871351402665394188) (lf 57729259987013) (lf 57729259987013)) (lf 139104127639725) (lf 3375481))) (node (node (node (lf 2483101701) (lf 1135007169977540662) (lf 2483101701) (lf 2483101701)) (node (lf 16174686381) (lf 8855401035659521736776) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 8560117993903508357140) (lf 16174948557) (lf 16174948557)) (lf 139104664330421)) (node (node (lf 95667109314694) (lf 7895990175650529263644) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362543157) (lf 792723704772952100) (lf 4362543157) (lf 4362543157)) (node (lf 6241820701) (lf 8560172052492199690288) (lf 6241820701) (lf 6241820701)) (lf 3219847)) (node (node (lf 1279055281468375052) (lf 7822320301741961707564) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12819292335) (lf 7305793433487435923464) (lf 12819292335) (lf 12819292335)) (node (lf 16577798375) (lf 129757942218856) (lf 16577798375) (lf 16577798375)) (lf 3195205)) (node (node (lf 1044936280432230536) (lf 7896107282434980642868) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729796874249) (lf 8560172032700990390284) (lf 57729796874249) (lf 57729796874249)) (lf 9298240007367613317292) (lf 810737553593761820))) (node (node (node (lf 13221798021) (lf 918844280247222339) (lf 13221798021) (lf 13221798021)) (node (lf 31339638464533) (lf 9150666041026793046100) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 7305739397988488773654) (lf 117112149942421) (lf 117112149942421)) (lf 136905775440087)) (node (node (lf 10134659219) (lf 7527172387765978988572) (lf 10134659219) (lf 10134659219)) (node (lf 499755) (lf 936856485035114564) (lf 499755) (lf 499755)) (node (lf 843877) (lf 9076689898154307928120) (lf 843877) (lf 843877)) (lf 3424537)) (node (node (lf 1573020) (lf 9298276000423524368428) (lf 1573020) (lf 1573020)) (node (lf 581699) (lf 1044909887320686600) (lf 581699) (lf 581699)) (lf 13282196222757368004680) (lf 3539279)) (node (node (lf 130303739125925) (lf 7379562420672666271798) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 675621317495668756) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129856913457) (lf 1080971123422527516))) (node (node (node (lf 13356032135) (lf 1117004865827602499) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759956) (lf 85221278679048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788950) (lf 135249997512726) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 13872496543862660726840)) (node (node (lf 810733704834072708) (lf 9298122869240100470812) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1400987) (lf 76974940848136) (lf 1400987) (lf 1400987)) (node (lf 1990819) (lf 936856480538820676) (lf 1990819) (lf 1990819)) (lf 3227941)) (node (node (lf 1368103) (lf 9150449847353957941294) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 936826797214531596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040960235) (lf 3260771)) (node (node (lf 11142328850567662002218) (lf 8855392018564662329398) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 100344827939109294114897932) (lf 936845489046421552) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1085498367919587504) (lf 1116987276527599660)))) (node (node (node (node (lf 1204359) (lf 1116991674574110772) (lf 1204359) (lf 1204359)) (node (lf 4362477613) (lf 9150539929242110165056) (lf 4362477613) (lf 4362477613)) (node (lf 183625824419910) (lf 82473304375316) (lf 183625824419910) (lf 183625824419910)) (lf 136905641320629)) (node (node (lf 95118293049483) (lf 6420241642551826022428) (lf 95118293049483) (lf 95118293049483)) (node (lf 135801968320663) (lf 130852286742638) (lf 135801968320663) (lf 135801968320663)) (node (lf 680011) (lf 114360350015526) (lf 680011) (lf 680011)) (lf 139104597409980)) (node (node (lf 5973155863) (lf 7527091331768779194412) (lf 5973155863) (lf 5973155863)) (node (lf 16980091053) (lf 8707601867903835865096) (lf 16980091053) (lf 16980091053)) (node (lf 15369543845) (lf 8707908152260916215888) (lf 15369543845) (lf 15369543845)) (lf 3424567)) (node (node (lf 15637815461) (lf 7379517383576880857140) (lf 15637815461) (lf 15637815461)) (node (lf 44535120453641) (lf 91268860657676) (lf 44535120453641) (lf 44535120453641)) (lf 139104396091597) (lf 3187075))) (node (node (node (lf 2483200005) (lf 900827140743299136) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 9298239987019668127816) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 108861583835156) (lf 5839167571) (lf 5839167571)) (lf 9298276040563618382004)) (node (node (lf 11678113926) (lf 7379508363183486566428) (lf 11678113926) (lf 11678113926)) (node (lf 106115288719541) (lf 936839992360697894) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810645) (lf 108863462883376) (lf 1810645) (lf 1810645)) (lf 3482023)) (node (node (lf 10478164998020038557708) (lf 9298059827641410191404) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11806208975238779568176) (lf 8707745983091911983112) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911015) (lf 130857722298476) (lf 16040911015) (lf 16040911015)) (lf 3211591)) (node (node (lf 11745468587) (lf 7822338320538517733428) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 8560181039900245147660) (lf 114912455614661) (lf 114912455614661)) (lf 16175194347) (lf 864776894858919964))) (node (node (node (lf 2617434119) (lf 963880282359513160) (lf 2617434119) (lf 2617434119)) (node (lf 93089501971846011145191444) (lf 9298276023513268551766) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 9076626829067826954262) (lf 134704470204565) (lf 134704470204565)) (lf 16577781975)) (node (node (lf 14161207443) (lf 9150485866255372320796) (lf 14161207443) (lf 14161207443)) (node (lf 1007679) (lf 936857584546742342) (lf 1007679) (lf 1007679)) (node (lf 1892581) (lf 1044936275599753272) (lf 1892581) (lf 1892581)) (lf 3440925)) (node (node (lf 1368227) (lf 9150395804158429397038) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 127552476479496) (lf 1630403) (lf 1630403)) (lf 136904835915977) (lf 3424599)) (node (node (lf 130304812884109) (lf 8855301946572114755638) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663051) (lf 828744804338171926) (lf 1663051) (lf 1663051)) (lf 62129454063665) (lf 1134992876326379548))) (node (node (node (lf 13490004103) (lf 1080980469741125716) (lf 13490004103) (lf 13490004103)) (node (lf 1499191) (lf 698139315498287116) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 96768029491236) (lf 135804116066455) (lf 135804116066455)) (lf 136905775456441)) (node (node (lf 954862087519248516) (lf 7084333445201925619756) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362575917) (lf 936826796946096136) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 13154058308) (lf 7852597349) (lf 7852597349)) (lf 3162407)) (node (node (lf 12282355879) (lf 7896107279136445759534) (lf 12282355879) (lf 12282355879)) (node (lf 1630279) (lf 1071934786035892236) (lf 1630279) (lf 1630279)) (lf 15772246187) (lf 3260777)) (node (node (lf 131403384971407) (lf 9150666024534118629430) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 1098975075632054320) (lf 130305886871693) (lf 130305886871693)) (lf 16577896691) (lf 864786790463569966)))) (node (node (node (node (lf 1335435) (lf 918834390481076278) (lf 1335435) (lf 1335435)) (node (lf 11216124835161333678124) (lf 9298122889031309770816) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7583965257) (lf 6789194534027151147028) (lf 7583965257) (lf 7583965257)) (lf 139104933028069)) (node (node (lf 112711552835717) (lf 7379472334386467536924) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651826838) (lf 882790749048438804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 7231952435987167510576) (lf 1810587) (lf 1810587)) (lf 16577847487)) (node (node (lf 5973155849) (lf 7379562415175108132908) (lf 5973155849) (lf 5973155849)) (node (lf 4362592303) (lf 91268592222216) (lf 4362592303) (lf 4362592303)) (node (lf 7047274567) (lf 134154378182736) (lf 7047274567) (lf 7047274567)) (lf 3375425)) (node (node (lf 12416589961) (lf 7379562419573154644020) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852101) (lf 8707655913298387664908) (lf 48933703852101) (lf 48933703852101)) (lf 139104127590573) (lf 3416479))) (node (node (node (lf 10000343173) (lf 963875879145439267) (lf 10000343173) (lf 10000343173)) (node (lf 7717969971) (lf 8855401037858544992332) (lf 7717969971) (lf 7717969971)) (node (lf 16309215443) (lf 8707908119275567382548) (lf 16309215443) (lf 16309215443)) (lf 2023543)) (node (node (lf 5436219405) (lf 9150395794262824747036) (lf 5436219405) (lf 5436219405)) (node (lf 16711622839) (lf 936845489918836784) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 11811881008) (lf 14832804045) (lf 14832804045)) (lf 3195149)) (node (node (lf 14832345229) (lf 9150503889449974857772) (lf 14832345229) (lf 14832345229)) (node (lf 1441187618913452080) (lf 8560181037701221892104) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 9076870068535266164902) (lf 3375437)) (node (node (lf 1417261) (lf 8855392017465150701620) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 114358605185036) (lf 114912455614601) (lf 114912455614601)) (lf 16175194287) (lf 918823944650850332))) (node (node (node (lf 10134560903) (lf 1135017065582231619) (lf 10134560903) (lf 10134560903)) (node (lf 134702322573461) (lf 698134917183275016) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098995421161226388) (lf 936831191771381782) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 66528440393833)) (node (node (lf 46731190509587) (lf 8855355975473992138780) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564861) (lf 114359611883600) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 129754720993336) (lf 1876131) (lf 1876131)) (lf 3359007)) (node (node (lf 10773348927599370608674) (lf 8855256906177794457646) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 46734412161093) (lf 134149546344456) (lf 46734412161093) (lf 46734412161093)) (lf 16712016101) (lf 3359067)) (node (node (lf 8707709976289488486540) (lf 7896107283534492270646) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1053954476615417994) (lf 10067492886) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 132507192107241) (lf 819749701120606252))) (node (node (node (lf 9597722763) (lf 1135023665269669972) (lf 9597722763) (lf 9597722763)) (node (lf 93694038668630720082395158) (lf 85221547114508) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135254360244374) (lf 108862657576996) (lf 135254360244374) (lf 135254360244374)) (lf 1121531563521933496)) (node (node (lf 5838921751) (lf 8855220876281263800364) (lf 5838921751) (lf 5838921751)) (node (lf 8389107765) (lf 9530572808) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 936857580050448454) (lf 7852564549) (lf 7852564549)) (lf 3326247)) (node (node (lf 100617059360903) (lf 7896125293534955274286) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575462789314) (lf 8707529812508821061644) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 68727060930637) (lf 3408241)) (node (node (lf 8781505959783715651750) (lf 7822320312737077985344) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 12349194296) (lf 130306960629957) (lf 130306960629957)) (lf 16577880243) (lf 963865983540813870)))) (node (node (node (node (lf 7158066364012550996100) (lf 963870381587324982) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953460911) (lf 9150503904843137646664) (lf 12953460911) (lf 12953460911)) (node (lf 7583965261) (lf 8781442893991406600212) (lf 7583965261) (lf 7583965261)) (lf 136905641205941)) (node (node (lf 918828891447050372) (lf 8855211860285916020764) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 66524279136309) (lf 882790749182656534) (lf 66524279136309) (lf 66524279136309)) (node (lf 120960373571738) (lf 9002839867066505691184) (lf 120960373571738) (lf 120960373571738)) (lf 1949886)) (node (node (lf 1286299) (lf 8855301941074556616748) (lf 1286299) (lf 1286299)) (node (lf 516143) (lf 8560081958509419560968) (lf 516143) (lf 516143)) (node (lf 7986798663) (lf 15972810840) (lf 7986798663) (lf 7986798663)) (lf 3506497)) (node (node (lf 828759099600830600) (lf 9150449850652492824628) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166948361) (lf 101164465455116) (lf 48933166948361) (lf 48933166948361)) (lf 9298240007368016167084) (lf 3539325))) (node (node (node (lf 11074117765) (lf 1080969471201927232) (lf 11074117765) (lf 11074117765)) (node (lf 16308953267) (lf 9298239989218691383372) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158341) (lf 91269531746326) (lf 64327135158341) (lf 64327135158341)) (lf 136905775538391)) (node (node (lf 149538950479884) (lf 7379562406379015110684) (lf 149538950479884) (lf 149538950479884)) (node (lf 16711688377) (lf 11812429872) (lf 16711688377) (lf 16711688377)) (node (lf 14832738461) (lf 134152230699056) (lf 14832738461) (lf 14832738461)) (lf 3490065)) (node (node (lf 19193643030) (lf 9150548925446248644652) (lf 19193643030) (lf 19193643030)) (node (lf 12953559217) (lf 936823495189987336) (lf 12953559217) (lf 12953559217)) (lf 66528037642341) (lf 3539277)) (node (node (lf 59926403915789) (lf 9298122882434240004148) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 127552744914956) (lf 128106595131529) (lf 128106595131529)) (lf 1974385) (lf 954848888547205148))) (node (node (node (lf 11208351879) (lf 963882481382768716) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025301) (lf 792718755695558664) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 127553416003606) (lf 48934106488855) (lf 48934106488855)) (lf 66528306077785)) (node (node (lf 46732801187861) (lf 9150539909450900865052) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 1269848) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 7674737355146901635140) (lf 1990891) (lf 1990891)) (lf 3490079)) (node (node (lf 11611185285) (lf 7527136368864564609070) (lf 11611185285) (lf 11611185285)) (node (lf 117111747322053) (lf 747675612864626700) (lf 117111747322053) (lf 117111747322053)) (lf 16175145161) (lf 3318163)) (node (node (lf 26941189349415) (lf 7896125297933001785398) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947140) (lf 11141234726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507191877809) (lf 954857689941966892))) (node (node (node (lf 13624500363) (lf 1117010366271782998) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730988573316399126) (lf 90170356514852) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973401673) (lf 130852890460196) (lf 5973401673) (lf 5973401673)) (lf 1007731)) (node (node (lf 117659959222418) (lf 7527082324569524437036) (lf 117659959222418) (lf 117659959222418)) (node (lf 12953559221) (lf 81372987424776) (lf 12953559221) (lf 12953559221)) (node (lf 16443580645) (lf 13288276038) (lf 16443580645) (lf 16443580645)) (lf 3457327)) (node (node (lf 12416589991) (lf 9150539919346505515054) (lf 12416589991) (lf 12416589991)) (node (lf 1035945575395639430) (lf 6125057699778824273932) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 110016382146554406048989228) (lf 3277173)) (node (node (lf 8781505959233624260750) (lf 9298059838636526469184) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 13959807056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 64329148440629) (lf 819754099167117364))))))
set_option maxRecDepth 524288 in
private def p22483 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x364c715c34509e238aa73bc6cd065d387e1a38e7686b7113470f428f868a0d6a0b6c14b02d905e6031814f051e05e273cc4ef0cbe388a73bc45f06e538de0a58e369ceb01846d44da789e2144c2e3854488df019c6d3437d869e0194237837c9ce70494738c32d028d39be1c080729cdb00ec0394e6b860e09aa734c09901d1399e26f85bc9ccb09cc71e4e63806e01ca1bdc34f0a520ee41bd47858c761e1437b44598c960a5222bc45709261162730c30103a10dae1a6836a9cbf13442de4e5d85b607d272dc03500e539561a680411ca9396615c81469caf097c07547318262051a37ac6f50e6139561fc83689ca711ac24f4e51826200f404e4e4f8c7a13a23c2c7150f091d963c887650999393609880e89c97159c2d04e49868a00a41ad4e478ace16f2722c5d70a4a16f271ace350b39390e35f86d89c8300a47194e3f8296148413a816c9c7b052c291816c9c770774058451f868e147c22e83729c731c9c397475f8ca614ac6f046f58ebe1bd271bc1e102d538d626f862a9c670d1427b844106b538c62dc84e89b67019c6d94e2f886611d2716c5ef0a1613a2715c44306b535461a68d50852f00f40988e10852b0a5416f82969bef05246fb490982962422714c007000603ea484c519009e05b21bbc34f06ed0b66030837a84db190c32280fe84d309b416c82688c6b0eec280856282070bcc17682ef121103fe081800f01fd18be06380e68b4f18d4269862e8b47169c26885a29c4f0b5c34f479b8cfa12a40448de50afa070c3cd86fb8ef61bea712c6030c0a2842711c5170a8d38860d581e69c3f111c24f4e1d88361aae10986aa9c3701dc04d42838bde18b2140c28305020ba270cc3270521385e06380fc82b3052401581bf02b1385606380ec8a67053c0bcc53302f10f9e19183e69c270d3425784b106d91e362bb8d128e1f1e343874e1180ee0272707c123023e0272706c0770151382e0a881b1003d38260ee85bc9c0f00442744e05868e014c1b946e98dd21dfe3b9877e9c0708e41744df3808a03a23c0c0551be51c0e3c087029c0315140b58dff815e1da23c7c1af03e91e2e15282ad138d1ab6356878a86b30d141ac472d8f1e1cb26fec14902b11a1e33e86869bf7015c0394df9868a13c41cc83588be317c424f4df7848e13cc017815a9beb13c41ce85469be706bc03d80a6814b189c34840a1814200140524df1896e0d7c1fe4def8ca21a726f6c31d1bd703cc09f4de9863e05026f3c3250c7a1a726e9c3171ba51846311861109d1379617d857d0d15378e192869d0a560c1425986930ace03ba1f3c1af043607ea1f1c3e3091a0f9a6a6c4a90aee35326f0c3250d3d377e07a813d1bbb119c3a786da9bb712f434940ef8d221a4c2f7850509d103ae075800701dd1a9e02283668d4b005400780a88003000435386a49bb315ac1eb437f80ca0dfa363c78d0d8d0dfe1a7846f0a620dfa6ebc32b0d41112e2798158888b1114225849e9bab12d40a3423f847e0ba26e9c2f30665374608f849e866f0cdc46c80891141373e06381009b9b0d340a68047003d372e219849e87ef141c1fb836c951f2a3c24f4dc98dca1daa6e3c50f008e0da2394c75f0e511b963c886e49b8b0ed46e1c5291b79370606482e88ddb010c13080ec8d531aa43764081824602023aac7730ea936fe03e80a886f30d3c1bc4dbd869e0dea29ac52d0a6a07da6d9c34f1b6536ee6c88a829b7310246dbc6af0db91a1633e86849b6b02a400a80fa9b6714d41bd4db1829e05e26d7c0c701f536b617485f70ca536ae25b84529b530d3c1bf4da7869e14d41bf4da5829e14d40bc4da38962108c1fe4da18b5217423a0c7a10e811dc63c087709b3f17bc3154d9d89620ff23a5c4b306161a4a393c7910e4d1d163d0874a8d5f1abc3a246f98f2e1be23a7c6ad0e9d366e10f83429b331ca43af86ea9b2f0c046be4d958ac20f32384c7090f1a1b3a6c9c7270f221daa6c8c1230151363e30182f70d1136362b3859e9b171c243c687989b1306bc0fb4d878a4e158a6c2c1af0b3205840e94d838da61e726c0c0830ae635f23bcc6af0ef1357617c8d5c9aef0bd46bb4d7f82a2054c17446b3891a1b0420586b30e8d35f60d781d68ddf1bbc3c787249af70854107892a9aa719f46a94d7980ba02a235ac6b50e1a09e26bbc67d095a180c3444d758eee0cc26b9c6af0d7a02fa366c7190d7f1e5c36646b18e3e02fc35886be9ae30c1c0d7821902ba35bc1fa81d29adf05746b6c30703a135ae17982ef125d35a612987190e0f1e5c3834d6786a20d4c24f4d65885e119a6b1c2551a75352e6a585d49ac308541994d5f869e14b4032837a9abb12b42bc868a9ab708e469d4d5985e60bc44684d3b835e0c1c1744795895a04aa3bbcd490e311aae33e82fb0af217443ba87770d6a1aac3a087951a761a2a6abc6b50e96119a6aac1e705a209e26a9c4ad0d113546285836a8ec71b8c057c78f0ddd02b6056800d015d1c8635987208d471a8c3b184cc8dff1dec37f46fd8f421bf26a7c43308a935362e8868b1a971ddc6a4c7970f29351e10a8d458632350e1998d41828234fe38b86d78f421b5a36fc7610dbd34f604181d69a7712342054d39860e074a369c6b10da534de042812d017e34d636687970d750cde0428087126d0cd619b82c3066934ce15083150669) (ReplayFast.packedGroup 6 0x3dee6c88a889ef336445474f598c1617ea53acf5914e93dde30586909eeb1d8c0a54ad195a20e4c1c48ac895a32b141cf8ad094e7009c0118a729e9b010c7a64f739b2229fa7b8cd9115093dbe022862e9edb01340b54f6b822e29aa7b4c5071ecd011e27884f31566011c5534f6787e20da27b2c6190d212b5e44b808712492ab62ee842a81632a1c0588aac95832b0456783a515a12b061c7839315ad2a7e09180b0850b2a7c56082851c513d8e0258e369ec30c641984f5f9b222a427aecd9103e91f7604387dc9eb73ab42254f59822e29da7abc0f50279029625c830b0149022e045812c9eab141c28284509ea70c442608f3f0d26182c7a44f518ad6127a7a7c151029e07d27a6c2611e753d2e1a6835107f53d262c5858109d1184e309862509d13d1e26d84cf0c61025604a8138838b126423a41c1838a0b1c0e04f4585f202140964e4b8bb2392a7a1c4bb0c323cfa7a0c56907ad3cfe18886909e7b3b3c24f4f1b89823c6a79dc50d02c93ce619581fd8c861a720fcc1fd05c207e279bc16f05293cd62db8f309e67128c7624f3186561a7a0ffc1fb02fe07fa797c73b0db93cb625986929e5706ac10282fa81a710e40694f2981122f02793c3050d253c9624984749e0303547804f2389521a2a790c4851a3917d62fa843a9e3f17dc76a4f1d9e3a079a322c6450d393c7636f87009e370c44349476189521d8278cc3d107c9186e30d86909e2f18dc14a4f158b1a160c2744eed8f3e3bb2789c2f70c0e1a22784c4b3061e0ca4349869d0d3e161c7844efd861e3bf2788c6af08151e6625286650f321a22787c7770d153c3618784b30d21362e17b8d8b0d113c2e18e80f90c72050e0a182790e1e1b6a77ec4b31df93c2629580ee9e0f0bf425685730d153c160ae82649e0710cc2394f018bfa099a77fc3d108151e8620f87a09dfb16443494efb84be169a77cc0651b5d3bde6db840a9deb14c41bb4ef381b204aa6c5cd8b04a53bc617281d29ddf129430086889ddb18046a94eeb8afa23aa774cdc717513b9e07b82789dcb3b941f0412f9dca04ba3ccc6ad0f313b9639d86d09dc714c4744473d8e7a1e72770c3d7093d3b7e39d83e49dbb05bc0fa4edb80ca0de276cc6bd0db93b5e291814a9dab03241214db180be36c2769c05d01f902c60f880b09d9701847414e6789b6399a287c50f1d9518d62ee86348e2b13ec38a45f38be6090a015c4f300553b46287804706d93b3e03c8dd8836b15b40da4ecd819610ea765c04706d51e0e1d787829d8f13c47634ec98a020eec3c143d5808a0f523c1c0410f053b1e1478359094610bc762c3e51d871cec3a44e378a3a38da75ec2491d793b060328dc29d7f13ec1ac4eb78a523ada75ec4f902b53aee2218ea49d730e047524eb7876a0b6275ac3591b261512015c02b037237f2759c033070e056c6e48e229d63133c6de4eaf860e35f2756c6e50ed61512755c03309f63aac123872b0d52056a755c443051d3aa601984f31d520a3c3928727015e1dac0a582070a893aa61ce8ea49d4f0c340e94ea589f637f46cc828e9d470b840eb437b80b60dea750c05b1b853a7e00a80ec9d3b0edc039471580660a3c0ad843d0e2938ee2918053015e38ec0a54db183e214bc6d84de39bc6357270fc76b0e4e10546fc405180a2387a74dc60b09d13a6619083429d2f08e4131463b88c218ea74ac44f06d93a4e26c859c9d2318842284e8f89621312746c32905d13a2e259868c9cf3015c70b4e658a5a36a271ec30d027138e638986ca9c6312bc2294d5d805a35724ebc0f501e6275a716c03b1c5714041b44e018076016c039454b9c7205aa2a4c45309320ff2263c54b098e15221eac44f1aa102061ea80809bcb015c6fd800701f9378e6c98d849b6b361427880310ed61c9c1474d8f8a32052a6c2c4f10a891bd637a84f49abb0f6c6fc4d4d864e0a4a69bc52b1c611e8633e8d4c8f370be469b47978a32380217dc2fb0f351e4602e8db48f070d34745477b872239e23b9c34d1c591d9e0298e648897052422547618cfa37921b9cde31bc1055e0a4815682b705240ad435d868a0d720b5c34706e5052e0a5816a8ebb08646c2475b8cfa35723acc67d1b1d1a2633e86888d1719f43454723873a38aa370c7230dc11b5639186d48d831c8c360473d8ec21cf2364c7610d911cee3bd873a8e6b1dec39a46bd8ef61af2388c7970e211b0e3cb86c2818b1e5c06247398f2e1ce2389c7a10e251c363d0870c8eaf1dcc3c144318f2210c235bc7910d6d13363b384cc89231d7424847498eb61242389c75709211c463ac849088631d2421842d58e260b52361c71105a9031636180c489eb014c71e42d9869e0b620acc4f502b137661a88dd88d4f0d3435343f7869a0fda069c12101a506d60a881b487af0d441eb4139823e04e20b2c14d02c90d9e1a6836686db0d341b6424382a6090a21dc3530875354e17e8d5286d30d341b44365869a0d921bec53106f937be1948dee9b4b019c6d24dc7869a371a745c3f306d139ee219847083b70e7473d41d583aa0b6c0ed4e8980b636f2715c0311c553a1e073801501353a1602d8e838a5a36f2740c5670b390a3614680fa9cab141c72a4d5b864e356a38ac24501d91bde38a86f69cff00dc6fd4e7d80aa01ca700c14b03c2171c7004dff9bfe151273dc0311bea)) (q (ReplayFast.packedGroup 6 0x404680d701892a364e389f901f203fc5ea845d17a52a2e2d68c06951302fc543c6b9150b1b5c0a04a818b36376a53fc9ff117e27d417e8a7d810e04b253ac32b0b6e1a6a417c82b105e16342c18a710b2627d41e8841514e71a7434c83130b523bdc0a04a718c82393a534ca69041208344fd4a6992e208544ae427185a20c54138832e85ab0c5410181ab065e0b54138c27103c9298601f81cd02c909f628b802909e209f471184850902152c147427d80521dac3b487270e5a0a3c23e8f6c84f709f4165827a8d470cac05646819b7204f233fc67f0d021a8a164c2c90e91032606485f294b7012c6c747158e4e1b9438a4a55808a3a52529c3bf1d411e5e01984fb051d1e0e5e98ae902262f1a377c5051c691276126815a892f000c6de44078316099a0a5cdff02950a16278839d0f2d02c627d80b0804300847af8055152102c601980b084bb148c02980af1c12052a010c02114d5011e01984fb1bf900962c9809c80432b8c023802504ba008456880a31581097652b825d00c2383212ec02507022b8c72a825d15ba0e6c542425d95c6011c7be4025808e009424b8a56804b009456a8a5704ba383424e8abe84bb2afc030849c804b008412e8023004a29cc0c98a74804b2b8c023825d004e00a4142802515510a165718047023e048c53e425d808e2b8c52b8f7d04ba295c55f8285093a017c706428585ce0b8c0fb80ad0939097652b8abf15c6008427e85670bae09742ce859f07ea07341428ae307ea14942eb85670b7a077420381f1093b02e4544440795c60fd41ec804d01722abc5638ed70dde3afa142c0b918f109765718a57008e047c091809d0b36026a0fdc0131c0d02c61ac8d991bf9028e1dd8f6880cf0b8c34f404780063d7a010cae314ae00841c08e5514b6011a010c021008f295c55d804700063834546404795c602e47be8ad8804b0fe4707402194ae01a4571811f0246011c1a7825d00ce00840148027004a29a456380b101461e0c0e68c7880cf09740238a5700ce101c0fd849d069e29a4020803d152e044c56441fb94ae011c033834f03f629a4020803d007e2acc56585c7050907ee52b804704ba019c2038ae30242048c7b88dcd0f0631e456d8ab7155e13cc0fd47838a0e1e0a203cae3158e000c707406784ba011c52b8ae300ce000c0308f7d1511019e033825d008e101c24ecf7b15c60b9c1718f5d1f01101e03384f104ba295c0348407156e125c01f81a2892f3df457144079b222a0420381fb80961e5a033c25d008e0d3c52b8a69007e125c033806905ce047c1718d9103f636940d482b3028d125e1a78a69007e00f40338a9f14f62a24571811f07ea02840db8a7f1d762a2a203c49d092e126c7bc428595522a5c2798acb0a2615143b586e51bee0414142425d84ba000c05c8dba84bb097452b840715c6047c09180b9013629846cc8a70880f383c52b425d94ae2b8c05c8a5481632aa454b8509039a059412e81a6808f295c20380470162008401480b91f1a2b8a058cae3023e048c05880b9013a3df404d8a87036e07343958a5318f12a1e1ec8f85158d29f60e6809a81632b8c001803d14fa2a9c1ec80b10e4e3e1405c8ac694fb00fc01e8003036e02c4372844b1ee502c605881210e5e2a1c28b816b08b6364407e8a7b020a29f2543cd91150d02c6091804d009602c2553c11f01412a3e06e815a808f011c55a4a7187b20fd41fc8ab71bf22aca530cae3036e07342258aa694ab047c0918f8a808f0134571811f02463e2c571811f0246011c04e8f7d01360f641fc8ab7036e07345598df9154e1cac529c6a90895011e28b8a550106047c020803f008e2acc5538a53014206dc22586e30dd61cb4394816b06b20f4420a8ec694a70104559851715c60fd455b8e1f08363612203ca5715c6294c55a8abd009a2984010840694c32af47be8a60880f145c52a808315c6047c020803f15662a9c2028ab707ea02840db844b0dc61bac396872902d6101c7634a5395c6127424b849b017229c45298a8f15b63e247be4a538a2e2b8c08f85c714a62b1c70780a10042010401f81b7155213cc7ad4a538a2e013404180291b4e13c43b587690e4e1cb41ac816b07b2101c7078ec7000638345294a7195c6047c5698acf07ea3df453880a1004200fc56281b71556369c6e4844a9f1b383c563c3f507f22b1a7c5c0210052009c5598aa707f207340514f89800636427c3c1dd02953e1627883589f070ebc7b44f818ace14b42ec85bc9eff0fc46e34f7d87ea383a55cc52b0b792a0e01b80e88ec71d8c6fe4a7180820fcc7074a6d85ce0b7408f8123013a028401f81d294d30484091814f00ce007a533c1ed01592996276854494c712b417e868a94c32adc2028ab494bf37a452ecd3f0661296e1d083a91591296608f814694af2a0c7af8a5914ae29b402e8a71021a29da52cca8314be3d7c02482dd023e0b8c05b80b314ca2964030805f00ba298c52e8a5b0a46051c1a18a6708be298439986f71571298652e852305ce0b8c0b5838107220e140568a6914c207dc28085dd0a4a0afc2b14ab982962a6e0ee80ac95073d7c02b805514fa047c0a382e305ba0d0c7af8003023e051c54180551516042453d4a838242047c15c80e694bf3d7c541805500ba297c54d810d15713d9e283803b077a3d9a722c5671c89) (q (ReplayFast.packedGroup 6 0x1e743698aae9fe318742744fef802e002404e403f807e00f41314407880e09aa603c5b9180d3fb60798c42878f38340308055078d3fae00180e89fd30034001809e9fcf38a46fd4fe59a7e37b2233c48b08cd3f8e20d8fba9fc33b6409d44df89be13643294fdf86be36aa7a7c0a91e9d3f7602a8e0c9b0b0c8c17f83428e2b12dc6e541b58732361438a876a80f701ec0da4ee78c723b9a7edc439093d3f6617783329faf15840394fd58db63f4e363811a9f9f188425d8fce8c8b0ca43224fd184c6143413341e988fa07a27e7c0e51a9d06ae0d58e0682331b6c36381189f9b08ac7e14fcb8dbe05a27e4c05d01f53f1e3bb83329f37036c7cd4e078b5a381a7e2c31f15093f0e19283429f83105405f46cd8d9a0cc27dfc63903d13ef60d7821903a53ede2538fb69f770c740f14fb9894e0bc47dbc0db02553ed602a805903e93ece191821b068504a604381289f6312943424faf85fa09fa6fbcdf70db53eb617e87949f5703cc5eb4fa9886e18fc30785fa83d310bc0f44d558ae635527d3c6d702753e9615c83429f4708e41484fa18db601b42438df69f2b020c7ca4f9f9642308c0828c429de31b5c6f64be785fa12b47784b6182122bfa012c02503a12bb65768b61016a2f9a7cec05701f52b1e25d8ac69f370bf43ca8eed8daa3bb22e9c5410ba53e660798c509f2f1c343654f958da601aa7c9ccd318b63e460858b4a9f1f16a434f4f8d8182174c360877c82c7058c04645478702151a7c5c0590a653e162208cc29f03024c0e84d6588fa35927bec0f304f13dee2d481e69ed302647b44d4b8976352a7bcc41901813dd618a82a106611ba63748608847708ec132468985e61a22350c6510d413dce38b83349ee30b1c1974f6982ba089c0ea4f5d8b76375a7adc6b90d761d0435f840b091a04b279fc41b15113cf639c8ae89d2b3a5413f4e439c8609fa796cd6701dd3c8e20d80be9e3b163c6ed4f1385e209fa782c04f1ee93c062b0867a9de703c41484ef18d16360c0354edd83660ba26ffc0991bfd35ce6b986dc9daf3b1c1b8848f08d13b1e20c837108113a86750832e9d7f08bc13c4d3b824208ec69d4ebb895a0bf475d812a8f33180424287988e7b1d8439e8bc69d77360c6a946fb8df61b422bec57d01122e5a09bc13701323cf2759c62b04cd3a9637e86ca9d4334fc09d4e958d9a0cca734cd3f0665397e18c82ad14ba05a25e3c4a90afa2f1a72ac56703a5393e1168bf09c83133c72f4e3581ee046a716c59d007a39a2711c08300d5387e0d58e069c1f106c06045fb847a17ea704c23b003d2b2625b835f15921142703cde9063e3c726ffc4bf027137de363811c9b53358c001803b1b520f2a6f1c0610791377636683349b9b083c17d4dc98ab617a26ddc23d05d1134e26984cf0ca52aee55d826a9b4f3004601865f1811095618382549b3329746f64d919a7e0cba6c7c04106d9358e1e683c300b636a26aac1af060e00846b181d087f70d7c1fd425583a609541744d4b81ca04e2603c5bb09d12f761048dd297ab10540604bc781122ba620a8f1895b70c640a04ad98d7e09fa569c30d0132075a568c5b7043a179a17dc2f30ec20bec3cf82cd0e420cca567c0f9027d2b2e2bb841f1a962b12564c49907f52b1e18380e5013204e2562c5771e452b062568f448b6308842d885e6957b1d6c2568d831e892aee17281d8956f06bc0e945b18b6216d4274427d870e09f2532c51914c92ad627d8eb295670e646f1449d89f21272557c2f51de52aae1838f04955300cc7524431869610c253ec21914f9022e17c808a80d70bf40354aa780a63b5a54fc4a51e2529861cf8e4084af142453040c984ae032252ac50b14a92a5e1828f2c951b130479f4a7f877e38b253ec32b0b7605cc6c4408b8956022a534c4ab1cee022a4fbcdc71caa07424cbc17500aa068a071c0e3027120be17e84ad0d7e35240958f011aa520a625280db05fa04aa3cdc16f1c311e0e194869c8d6f12c421384c48d2f0bbc107832e853f129c7a2427f895629f2128c31d054a03cc09d86dd0db61bfc3878d5483d3377409f41e382823b64060416981ea04fa06bc2130f3503161938edc811b0c1c7788f0480eb0bcc777406b895a04b2000c325065625746f486d90d7e000425084b5096212cc53f4001864a0ca44e3832b12ba37a436e86bd0db602b4000806b01e6051c38786af098a104421380bf017a27d403a806907a204c42058a730f06078431b817904f6045c5ee406b80020cac056808300ea01ac20884c480eb0004192832b12ba37a436c87070652271c17082d70402081448b8d6f1dfa075c0e8899713fe20bc0aa823105ee27f414f860304a101ae1928329138e01ac0798bd1179a109c11389f50112245a035c325065625746f486db0e1e1b7437f8329138e0c4c078806b03d207942d482d10d3218dc13f406b864a0cac4ae8de90dba1af406086af0dfe0c4c03581e70b521a642628083064a0ca4170842713ea022448b822704da35bc5f4811705822f82035c1ab03c6245c205822707a22f9c21389f480030c9419580ad12ba37a436e86af0dfe1af436c8329138e0c4c1718a6913f6106c2d680bf0182102c20681e903ce01ac1e7848f00ea0f440b482d10356127c545869706de008c414882d151a116c219847702d627dc078872f0d6e) (ReplayFast.packedGroup 6 0x1dc1c0826f008a0dac1b48447089a0fa43958a6b093d1cae08b8adf093d1bde37b872b19fe0e3c686472b87260e9467d46f796962d141c58b3c84df09bc5a5811515fd09be08b8111186909261378cfb19ca0e5c67f4247848e092461d46a98d522cc45a5839716891aa635483a5073e33aa354ccef073634321d8c10f161109be1378cef07063432137c36f071642820c1d08b18f501de0c1838100ee19bc669826f008a00ec6148b25072633241be810518a109be1c0826f164a0e4c664837d0e5509be1c0826e830719bc03b8183164a0efc01d826f80e601545fb41838cde334c39580770cde060c66483b106f9097632580fa830719bc0c1825d1911060e03b866f030632840598b9f1d9202e4666425d8cde334c12e8733080a116c5fb805d0226385c614425d97ee017437b811309ea30a41378dae80ef19bc669825d164a1aa465080b3173e2fdc03b810d1af23142395c10d18a11aa63378cc319a619ac66d825d164a298439586a90e4a1cb484d8561031e060c638849d191230a40868c5106fa031c5fb8cc91da6116c2024aa9822630a212ec66f04ba066c65044058a46381212ec66f2146333484d866b19b6330c66985271552335c0ca8c71006638cc392872b015e1aa42b0855d0312322412e8cd9080a38dc664804f06fa427212ec56704ba33247658bf6955319bc852866b0cde334c7c28cc321362aa40dd90a5832a31c2851d09b0cd619bc6698f85198606542ae8c71155206dc0dd81b919ae2e7c1fa85a3151a028284dc66f1986334c293838121354286675838519f5427e661810f18a542766328c51187a00cc75e508da11a2d2a7c2cf8519b5426e1c2839f164a3a246645099895e114284bcc8d070a322a84ac499092a1142849c4b708a1424663c8d17049233327f5c00f1fd5423e8478117073e330a847cb31164a0e140878b3d06fa2c22846c389021633fc1be8c5aa11731dc1c28c72a11312d409c5087895e353a55dc30702ba2aea842c2111fb1420e2948376a01f0bb48074129895604a213ec04d04f9413e187904e893b00bc24e470185ce00842b982dd03ad0b5638082d49d5314647544a6985f229a2096c2f102590906090824082c713fc0b14d3d96560e645a346cd86260ba2096c6cd025920be18c816885cb20bc03582e51a792b9605c80b715c942060068003013541fe22a84530c5201041b4507d95e202cc5b44d8f87f2363a838d06f165641c45a3507b802a001c04f5079819603a2839c14d20e541de26086949a970c246a550758742339a837d06f19da0e2467e507382a2074a838c387166941be1ca83a119c141b62b98020a0d7082447950698a020daa833c14d029e0692831c14d20c51f4e10782090fa5419656788388b4b135c27185a4a0c7053c0cf506199ee342c1ca8b3e9b1f141c6c74ff186323502746c2391d193dce36b8f729f47017402f8fa29fa30bbc17987e89f8f08144b14e098612047c6bf8e0905d135d61798fc70d1101d603a82f31ae93ace58c8b1d0222306260bc2670bde3f447594b19993a2c640898c169f4f0c7c7d3460d8c1a3fc2802c4b92009119e2338758a0bf14142d0505d8972184434847098c0a1c225f6c5ad17d9416e3579012a0770c7481d8140a0b30a9408e505785e6351a330cc0117ee198460450559802300c3318bf69f030acc15c824283f740940fd84e882cb14240b2415f82be3e022e4c5c919650a2e0838c32819b0a2c0665053806a3842828c005000602a20fdc1fb0032029a827c5970c2e1a3a066c0cd209b17dc1214dff8462050e18e814289770c346ff40e389760c3404980e2a09736dc8094119823204fa824c64b01f9411e1188708a08b0c147b2504385da094a021c04303a141060e4822ca07f18fc21b8470a07b3fa472d503b8db61c3c7be50398b52404a81bc59315a53df6118829d1ef91e6e15b879aa06b020c79f4e9f800a3a7a819c5f10c652a061878a80a0630a9c6ee8aae812f057c04b4e439c8605027bbc30f1eed40be14d8d909e9f005c0088f4ea05b16a46c4502b87a62ae2814c1610341409e0e885670a121672384c2f50e1204aa2e9c5a90ba5409600b8011014d408e03e83d6a043190c717501f853a09e271ac4811c69360617e8d80a03b00f40734097812e0742350c3250d41362610c816f064e362280dd01b16422e6c05a8cb2a037406c05b80b915cd3f5e7eb819ea0372edc0598b44848309041745019802a001c04e5017802a027274dc3011d353a561048d8385e23a5254fc12b1b062a7a80ac14d029e06827b2c4b91ec9404e1e8841508151c2606f8708a0230c041129008a01f0aa419846b18d620cd2801c6d7200540362af85ea9ffb06847fe81a6a01712ac5744e9b8646087c350c2bf0685165618286908b0b0ca435044bd897a376c34885850b2a3a6a804c32105660d0a803c5ad0815401630c868ca0071c5c34b50018ac2069a7e9cfd30d9d3a1e01e8e8684970bf41254fff862a1a5a03dc1ef00f53ff601c8f3a9ff73fec7fc417782ee07d27fdc6d50f3e35da30ec61d0c1a301a7fcc4ad155d3fde30e867a82570bd425380df02553fd618a83308f2b0bf425686bf1a921e527f9c03701cd36067d78d8315892b3e18e8ace8f2b01ac6c0868a84971afc6a487950496354a0a1c0f902851c2638482528da7)))) (q (q (ReplayFast.packedGroup 6 0xc7c0f147d186720ba22c7c58f1e351f1e15383308f77080c70f420788263c620d5c20703551e362c88ab689c31ddc7b044d5862204e21fec2af1d310d3e1798e5e869b0bfc11c82af04cd09261798f74803b156c2f54013a0261d04365400b869e2984009885d001500661778e5e8017002c42c801904921f1c00984c50962027427084d50b3a12bc00e834d07fa1f44435887b0836021c5d18bb5088603a45ba43fd8f1a0ff43dd478d88361e323e3c8590492222c1fe87c690b3047c25a8d668f6b086c6cb4351882a2ffa1a7c34f0027004c5488350869f092426284b3096a21641a787b490e332b463681bf17251e3e191878e90bb12cc26248498376011a009c013003202a23edd06f07260ea41cf8ce28ecf0e141c88b2c86a70e7459b435186a20d4c39946a98aba08842f3434f87fa0926354834f04922b7c1c28ad484930d3c1a8834d06a61ccc12446a9869e0d34354841104911a8618082250d411bd64268fae89cb082c6e943fd8fb60ff43b3884909ca04940058019013a21c449286f510b924962618d0c90e32124492800b024a00643ed83fd013a1d9c272885d90ba21c40438429176d21c66c0887094c30d3c1a684290abe0f0a529c0e708ad21360438ee490931394354c84909861aa2424c34d19d5201606a8fac87fb108c1fe44e58fb610441a6834f07860f14424819d032a1044092868309aa007400584e50ece03a4315826907fa105442e8a9f10092126208834d069e15841e14767869a0d4c257876714b6114a3edc34d06a61f6c42484b114a621342288dab14b717f406a8eba94a712c435489258dea2b7c6b347db85fa0494005834d00320f64043827f013a1b543cf8d530bfa1d9c4268bab0dea2ef23b3c34d06a642621fec4b106a20d347a583fd0ae61cae0418be68deb11042218eba8d530d345668d668cff0e0427e85270306158a2cac4f30a8915fe019828e8acb12cc2ca451f83ba296a143ce331b260a1a202c5650b8215fa143c65f1be909f627883a11c9106a63528ed282af1e2c4ed82a113f9052e37a8404825f0a8450c40518a1e108c768404d884e17740508bbf009a109c0508ae7084e02842ec84290b7e3a140ab805100aa39b409781a917622e345d4851709e2052a0d4c0a1025e13b45d98b8f0a2e052e2a2876900aa38ec0028072825f015473681a880a3055c2148e85084e02840a585d9025e01420d4c1a9070e0e445d241a997420e745d6412f9d0a06a2028c427014210a420885bf00a213cc13e85190a8a2db43b581bb0dca04ba13ec4f3171a2e240dd85171d5a04ba028cb6d16ca13b421485bf0a2e2d7401c85450ed21cb46fd8b6900a22d6a0abc4291d0a109c050814b0bb216fc0be81a917662e1428b80a1082213cc2a2876b0dca04bc0dd8bc0825f249444b81571bfa011c1e884ab05ea00bc09783e083532ef41c88bb28297177c5cd404d884e02842ef8b9b0352109c05085dd0bb2177c21484110b5216fc143851f0d5202840268069029609f43b382090e56068c6e38b868297145c026834717762e2c2768a6502961da4102872d0cfe10123b3c04d04fa1d9c4928897122e0f4425583e1152e1cfc49786d51f5d1d9e102872b171a2e1c0dd8dc716fd1cae0a584ed17811aa621385dd01422efa28fc3950d510a1e21380a10bba10a4143851f0a5a3a0c1bb800d000637643b38a7917720e7c3958ba68ecf0e841d48ba514ee1cae1b3836906b61bde28590868a3f2ebc1d48bac850f06a421380a10bba176421485bf050e2ec47658b6c850f0a1c7658b70850f2e245d78b65009613b454d814a8353109c05084291b662ecc21385df0bb2177405085bf177e145c1ca81a9172e13b42a287690e5a1bdc5ca8f6d08b6013428f805102262e645bd8b73050e018c6e746f79722045c5ca41a98852109c2ef85d90bba02842df8bbf072a145c1a38069082216a437b81a909da15143b4872d1eda19fc0dd872b20fa2d7413e8dc716c51cae0f880ac835301a45dd827d1dd206a237bcbc1072a145c1a385a909da15143b4872d1eda19fc0bd86f68cff15143b487db124a225c33f83d10956404c3a186bf0e721c4409483e1085e36d237bc20f037608145ae8db103e20acc4ae46a987262ee20a5c519029519ae18c82ed065e3e9c38b461b861612cc30d44f785463fd2226c3250d39060e03b8381089a060c27b81891922425c1be810f187d13de226838100ee19bc847908d19dd060e335866f00ee113435486f703060e04847810f022a314c73f8c2c830719ac03b855d089a19bc35486f707020e7c1c2872b06fa092459e8d07032a13dc220818300663af4375872906ba0f6421547338986127a395c66b00ee113433786a90dee0e14395810f18a91cae3358077089a19bc35486f7021e316475b8bd68def0e046778d211a1a42340ca8c7b00663af437180af0dee0df467f8aa703ba02b460046f79d7a1b8c0578c5b0ece33fc75b872a8d530e0420886a9049206540cd818906fa1bdc3998cef1a4231ec65b8c5b0066013c75e86e3015e38dc68f8ecb18011cce1cb909e8def322c1cb8c90889b113439986f714fe155c1c086f700760dac25b84c48e6701dc226838106fa1ccc529810f1f211cce62c8c5b074a294c584444d889a00ec1c080771bf601cc02a872b9802043c5eb444d8aae) (q (ReplayFast.packedGroup 6 0x37481a820d0fda0c9c07d881301e6303a169c5fd0966131415380dd010615cc18984e3002e10441fa83d7093e10b4366904305a63ab443046cd950a1c12169c4a305a62a8a325c8351d5a21ba190c009002e3bf478e809e8153028c004801b01ce192c3d880a901b205440a98aa10d9a29bc0a3830505d20c8419c8a9510311b3604280870fbe2a0442d40a985ea037c7db86cb0dae051c18281510022054c00b80a9028229ec366464b8966192c26247b18036002407380a30966138c26b81510022054c0a68017154230343de80dd1532120c3d880a9098a051c53d842308520c1454b85a105d20cec0e84c0da08a051a54cc15102a62a640a3830505d20c8419c8a950f511ede3d180890f6d192e606864a9d33108c262464b8966135c00486190c96115c1b48e0b88521312606d0050c320fc422b4aa18012005c04d8a811fdd249680181408c97138c26b8f65200a0c3c2d04459a0ca204a051caa10146249414c814f02a6303432584590525303614c87ff152a0c1454e44599542028c492829905ae0c4c60686cb0dae382c0a7845901e204fa492c145153a3a62051c0a3100e2a8414c814f0022006c40489251cda051418980fd153a05b478b87fe924b1e9c051880715420a644928c0d0d961b5c5678e998c8a1ffa606c7a70146201c550829902a2054c60682e91f7220041908e0b952a1ffa606caa105322a4a492c2d705d60c144008319181a249436c4c0d829e054c567813f1de61ffa051caa10532002400d8f4301ce028a551c3d11d892a8625984c51c16202407a801b002203f4259800909ce104474c8619100e03b421d842f08fa2a8c6068aa101b6127c3d383cf06223c6c09c857307d6020c79988029c17002400d8e991c1618640764e0b8966131400480171c160c447368f1b028a04e4189880101060fd404f8efd101a3ab610a8f3e9c1712cc70588070f4e036c6148ead15020c3c0048151029a005c0a3809d06820742756c7a701b6002400b87d5028e026c0428339060a29bc6bf4e99951a15940a34e0b8c32353a051c4b3200a186422b867b0146131254aca950036004407d8f98953b0a741508800952b3a64549815102a60ba414e82a1064a2002549c0090022006c08f8e9901ce382c07d8a9501e62a74549811515412a5600d80111c1603ec004811f1d32039c3d487ff01b22a54549810f1531382e171814f0022006c0a98e0a9d33002400d8153029a0994131862101d11e3610e878c9cff08842af90149cdb047c1888d7e9cd31f9c724c7d50c061fa271dc7d501b21e8a719cff10669385e18c8a849c170a4482482929c13204415388449c0b1f2404287e69bff08c480f4571853637fa24ac5810d3e0b5c1708693092a15c2577c64f0d312bb614d90468827104c77f4ae595da2b9457780b316cd37f63b38b269b470034001809c88f711ec7df4a5d94ba04fa24cc4af06be368c24c84529b9f12ac043812c9b37166c5694a878cfa129438849f1863208247348de88027004c13f49e7883210361b8840c9227082405f4763828a273c41083191b3627c4188885d03d23c6c546832b0a0a255c1048763150e104441080bf018201b44ec842313c20f440448a731226161c6c9476393d203fc3b180f513ce11f40b68c4117a618dc53386989b37366c4c98145139e0c646dacd410f8d366e0a289cf05e60c646cd89ef1ac30ab46b04d9b9b36279c7e7876313d1366e0a289cf1b3607f419589571b632f746d5cd3f1bd1366e4f480ff01ea11f462d4d67855a359a6cbc5a91bc1364e327864d09d135e61798f0f0665359e18c8d619a823d826adc4551ede114269dc4c11e362a3466c905e9a6f0b3c0b44bd59faa04fa3b1c4af098a1d8c4e7882f0dae1c5c36d874f0dba1abc35e831908b603fc07a814717aa278421189d908fe0dc4763848f08c92f5680985a91e62255c05682091f822f4c5ea8083022e352c19782ed13251d8e07a882106e60c940a289f10d3a22f417e86371eae1b6436e86db0d7e1abc3a7827f1dae278421189d883d312cc34e80ef0d3d072e77b8de882db03d40f4404b804e012c3b1816c838f071c0e582e899b30c3c7bb904f0d26161c27440ef8a561a4c2b380ee99af01841bc4cad8ace14b4274477785e63bbc3bb824898db0f4420a8680980f3a3432946958082363c1b6850b0d2901e62b4807907ad002e0058e08976b002c82e460d8016183225ec00b09792eb60058c068c3b002c30e4a71801629c25d2c00b1e2916c600585b09747002c7a94ba180163d22309c00b0c252e660058f08972f002c69b4b938016382a308c00b0c210dce005837281df002c07744e9801613a200fc00b003d13666de84d907ad165628c85949723190c34c4b8d80760d9a5c5c073006e04e25c4c05b1cb52e1e01d8dfa94cb0a9c5324b85886611420bbc00b064e06bc11c8d5b1a76048c380803f003e3e8c0bb4b7f841e3f625bac2f109ed175610a85d48f8f0bb43e34b6d86521a7a5b4c20517e12d961918d9a96b7412c6f44aff9b2220ba1fec2ff07f92b9e0dd8b8495ab08145e64acd862e0cca12ac25506852ade10985d09537086c3c74a7986320bc46b041118222303253bc2ed054e3fd2532c82f1a7e3d82530c2b71e6d21ee17f887a924b1afc7db488b8abe01ca43dc2bb068521ae06c811a90b3) (ReplayFast.packedGroup 6 0x421a055c0ab0136040e15e80a2814f053c0048011029a15740d1807304920d7c84a409b81560a6412380a70206097404d825f09ee051c072826b0fae1f7c3bb8a8d0fd109ae14c825284b71c5c36b8dea826b0214093409b8f4e026c081830b1afe0c4c12e80ab014e0a6409a89250fad04d604d8103061604d405382470012005c12d84c10272027c1358011003603ec0798c4084d73c7422c425b848e051a04dc13504ba002400b82fb0fd2083c12d809b0f9a02145ca425b81560a6412e80a705f620943f48fff0e361ab4081888d04b604d40a780090022054c0a680170612352c135809f0bfa199433486390a7222040d184331fbe01ca17dc0ab0532029c12e82fb09ef1f9c4118fe51ffd0bee12e82f3026a040c05380ab0532054c0a684f70fae083c17d8335102e1c6438d86bf1a921ab456087a9061209ac2fe86870cd215cc4088539084e17aa27bc25d05e63f9427b425b89ae139c0a9814d0c5609ac184825b0fce1f5c3f487770fbd096e1078ddd0a4504d6081825b0269148e291829f0f521f243e6831500e9148e3de8ac110ed04d61238135028e115e1849088826b135c00484e702a6053400b809b013e04d4135862b1bb60fd442e425b84ba040c0048153029a005c12d826b08ae421c184830b0a4615fc04d820f0a960d7c2d2857d10ca120442f454b89ba135c0a7800900220534039836903461adc2b1425b895e097405581030532137426b814f001200440a6825b0a9601cc0d185630d8610cc22986b706d11b0e3d385230d8635fc18986971f961c7a361c87f090e213a2bfc88d090222022a5c103095e091c00480170a963a6404f454b9a96051a291c7e709021f8212ec103014e091c40987d900120544008801b002e051c07d80f300160cac3ea87ec8207029c05582470581029e05582b10206097412387d90022005c2918327014e2da43f64523848e1f64400884109ae139c73688450c5a180c7a787ed040a32fa12ec24710021f64004801b002e026c3d680e7010a03645bc410381560ac408140a981521b0c4034103820609743e94103848e051c14c83291cda040c18c82779fe20cba129c319124902ae1299015048e053c0a8801b02a61fd42a588411056157c29182a5102609dc05580c51c32194476940ab848e02aa13bc2770155152e3fa825320c64054123814f029a152c15082ad10a6157c1df83b90782221422c87970afe106c6424797883632aa2bfc4f50296106c3788c791962328c393847d0f2d152e12987f520c640541238009002201cc291855f0782221422c87fe8a47418c80a8247029e0024008814d00e6157c1df83b908b2325c64c8c6b1906327427d852300a61214240854b0afd1ffe20d8c9a8feb418c00480111cdd135626084d488b3116441e82130fb11f9654e87ff054e204a123c325048d1f560538ad48f472fc40f08bde884b3bc436543fb9046180c3ff4303901e200a124c42507f5091e0a88153048e0c143fa4247848e05440088153067a2032123c2490fca0bfc12380a30fcd091e3f482ff09ae139c32a8e490c5a0bfc3ea83030f46053475d8cdb1902035412347e58fca0922407c60310c920367af82e88fcb0c0c3f2880d101d204641285791041203e0a6880f15ce2e6c407c14d037e06f4637480d8012005c04d47f58f4e0ba2302c7f5111a204430288768feb1fd44038601101d20261cc8eb48feb180c30388728da712b43698a628fcb00846bf87f50fca0cf480a47e5833a20243f2830305fe053440680b718f206e426b80090036139c12980e71c7618b47028e49186120360ce8009002e026c27184d70022006c0a6807301ce0e042af83bf0b3e2ea45c18b9d17763aac5bb48098012004419e9015078201ca3f2ccbb0fca1fd619e90628fcb0cf427184d70b3e002400887b1911640523d3c0111ebd1e6e0a88153060241cc83682e88d9b20344428603110d166e2cd830f20e50096180800902a2053400b8229004a41ca361c0d90f7915c62ce907288b3083c10a87e484ef053c0a98d4c815720f43f6820d09c613740088017015616f45f6425d864e3d3a051c15102a6028c12e8341067e0cec54982e884bb028c15f8253829e0024008814d1fae4052124c0111ebe35fa0a1c4291b91028e0a180a309ae004400d84e71baa092431984c50c8a190c07d86731b8a11da124c1431baa051c12484c50866047c27184dd0022005c6de84231dc10926008801b1e06097473d41df85da29920a1c0a30d9a050c4008809105e1b5c38b88010c8a09243ff41438ae220e40a380f501461b3417b867d0036004407e84b50c8a1314409845908222a74118831d0db21b7436d81430e0e1b0c35e870f0c6e09dc34e832b204a1fb40ef8bcf17a603045e68199022619cc2fe82528ae3028c0a386cd05ee0a9c2b8864b842a38ca2b8c645054e15c443e881d1e6a03cc32587f48ae30a9c18c81690dae1c5c1978201041215c41958f4e8ae3080432284b50ff21f4c3f5830d0ae2131483986370bb21a62366c01b002203f40a988111c12211444082ed063220bc36b8717065e082410a87fb110e1e6c41285710c6e29d2325c2090cd510b61048ea085a712bc26240a981b603743d340a3815239b41898f431e362a34188811f014612cc0048011003603b40a2813901060c8432582d3107a))) (q (ReplayFast.packedGroup 6 0x80418183fb039e0cfc3f643fb85220a4c1128812867f080404582930f2e0a4418181cf09c6137426b84e703f620f427184dd0b7a2a2a0e7c01100360d0419f81cf0cd203ec561827315490c0e18c8303104a096c69943039ce20c6419682f306661c5c36b8303095212941fd854b158e27c43f9454ba0ae21821fdc4e709ae138c26e81fb01461f9431682c117ea37b41fd430385e60ccc38c8d491ce235e46ba85730bfa1ddc09880990a96028c3668ac506050a4614982910682051c08f830d065235fa148c14f0022006c0a9832905211e6e07982a11d411e5e11382928f1f047c1868d7e867712bc705429389ce135c27184dd03f60a4c19d833f152235fa149c78f05261f623c7c22d01160a4c42287ed1e561adc418429381163f441008d4485230a4c148865101f91e363018d748eef05440a6830d03b11db60b08fbc8ddb069c01c81a0889f113c37646358a4a18d23b3c5571fed1c8625483d10921060e33a81830cf51c7e18890768203001c001810088f70c7423d4703876e2e22276c3930ecd101627684048da70c047d9468b895e2e121f7c763117901e61f780788d0f0edc742425984b204cc07542d58e3e0b5209bc11f026d09c616282708bc70a94773459b854a38d20b1c4fd02c5165618e8f7c8b23364c34e445986322dfa198c32503f904e621a8452814f06bc81b409b8b3604e404d808b028a029a0e7c15102a60c9417440a7814e1fec012820d110d029e1008151029a0c040e8808320e615cc5f387a5004a08343e1409b8272166c0048151029a005c10081cf20e6075469c830f061a020c3438e71108a1eb4256806b153e1b5441a879f1aa61d642fe8841013a026c25b80a71079073e09c859b039e11641898595040205342b9814f001200442c8859304121fec3f882f309521a2c3cf872106620a643d8819e8b2b082404d87f888b315cc100802102a2054c174830d1ce109ae0438be6839f08042b980210272166c13581cf1afe004400d90250652204c07d8faa84d715cc2cd8151029a08040e8830f061a0c1c42287ad0da6200210bc08301322f9c3d6413984d6166c0a8814d0402085c0928459027221142ca86d50f3e298c2b98d390bb720047fd80a3108116562568151029a01ac55780831ada200222cc13908b1085e045859b029e0544008814d0402085c180878f1c1a074210bc26b03ba166c27184d700120544008814d04021eb4186907303a20264418859d0b7e176c10b87030eda178c0ce8073070216540a780111c1a1e9a2cac5bf029e053420a8d11191e165463c45e3829e05340d1855f0bc220ac036841d1689176e10080090022418c73f807284d709ac2cd4459829a0c3c3c6845884d7080427184d7011639c4186907302a205340e8809904d616722d0c32b05d1166e10080aa8a471e6c123451d863240bc5674305853608c4821426b829e054413541398646086c3cd409b842a08343f6408b811604e477e8f1b0f2e026c0e4c5e510b904e60458e6d065604e20dac21504b904e600d8011011639b419480fb204a04e47d587628273022c78d81b50f2e39b419481c9062212cc10a801b002203ec2919025065a2fdc160825f02724104621830501e61faa190c2091c650c161048bf084bb350419a41c9951a022a0dac08b062212cc5468f1b04ba0c140e485bf1dfa0c8478e85db0bc617943ec8139106229540448221029e002400d814d204a2dbc5ae8b6b16be2d8c5b3851d036907260458e6d0656097418287971082022c78d8a8d062239b42598011045a40940e481390652204c6d782a501e62f3c2bfc25f05810c160a2808a84bb022c0a2808b062209741908e6d107a0c4c182820d06561fb2182d0351079097604583110f2e05440a681d104b9022e1828e711542022c41e87ad0b3615fc20d8bb68aff39c418287ad0b362a8404587770afe2e6a2cdc085010e1f6454088308aff104473883050f5a022c41e8aa10eee1e5c25984dd09ae15fc2b1842310620f4404384ab0b361a4c2b983e50e7e1b047e0459b8956021c175830f04fe1f64368857b1dbd15fe7388797060a21043d6808b107a2a84259857f0d260c3c3ec8085178215ec41884230b3620aa2bfce710f2e0c1442087ad1542022c2d08a810afd168641e84e309ba135c00885a10fb2108c1f88085105636f42a08baf17720e145d3457f89c6135c2d088310432021c8128b70860b022c55083050f6e21743cb84dd09ae002400887a90846158c039906681172a84045822b0609022e3de8e710f5a1adc4188efd0fb2022c368873b0d7a12ac2bf8ae90f92013471347c9882a053463c81bb1f811ef673887ad0d6e20c477e87d901161b4439d84ab0afe12cc349857315d11ede1a083048aff15fc3db459b8a822efa22cc009002e08043bb84590b3602723d4c4e309ae2a5c11285a08f4f17642f281f88f2f186c051477782a20534100830508b20c3c0e8430582a2053418281d1048d1b0e6b98de88d0f39c44004669829e0c0419d8ab11afd09ae195826a8c73054c0a6830704c5148e1568522849317f412445a59e4a13122bfc0850fb915f638b82010665152e0a9814d1cd514e61328a5b04c5148e150882289c30bcc15484e10eb113de6218275198111ee079847a86132d2c62d810518690bee18b8a6884d716dc0fb424981aa) (q (ReplayFast.packedGroup 6 0x32445de849f1ca63474219846d1a46143c2748c7b037e012a2a4c29d0a921784198872a8bc3212c243833110e9152620881450bc2121c2a445e1853a1ecc2f0860f0e860c7400f8def0492209a2a4c145068e0d2419887cb0bc21a043a1801f049215223d2c84700da1dcc243833110cd1e3e2b98577152e1f3a306c60d0f9e12ac434463b8616167a124cd490d7e3eb41248d5289431e3c14e863b094221421d5c345068e150420b83aa8f3b0ab431c4797910611fc42b44a189420a7431d86b7108d18ee20c863a8ee70d141a387728f1f106c31d47779fc203021bcc37706f2133c00183688e270da4345461180ca36f2250c29d09420c6425a8611098917c61bb8ef50be1128618c871309421eca3b9cb4b19de380467f474d8a620b623a4c36706ca000c758472b8906121442a4713883a183a2f8c5b30d3101e625a811f151a3c6c282858106721a642d980a9014617c403c83d71d3e1352374c2f1054e39dc55746cd842a360a316c32b03d115c60cc81970799128620a862c859f1afc711416386be058c2fe8ac9212a15cc3958df0853b0a7436686e90822108c214801f106615c43f7860f06560b3c0f484a106221eba374c85d05391b3614e885d082218ea32cc31103d118ee18c860e8c5b0d141a48f1309562132307c3470692183a308c34706921044307cdb9028118160928146894b3c74188814689430d141a583490956021c38986cb0e6e3c4c1f0841f107d0a7625084290846104414e84a510c6415c3028832894b1284214842308220a74254867d06960d2430884910632183a250c29d09420b4c252461d8dc23d5a252c67d06960d24334861d10da1f042528e391051187633e834b069203d430e87bf095a18b4389863b10ea1b2c18e86450cb118761a5834908fa2a1c30e4669896a1312250c4c5096a1284169829d0cfa0d2c1a4871309221b2c3708ded1bde19663d58829103518ee1a5834909221b8409f429d853a131416984b1096a21e443487cf01b612841a28349010e04a4368873b082a0f8214ec29d11060d1c211886918da03cc6f78826853b0d1c1a480f5053a13142088680853b1284257887908fa164414e874c8c730bcc7b0462d86960d2424087110c3b1d342c841cf842a073a309c4b11d31184633e834506960d2425487130e6e0f7c2bb883f0c0b0514302460f8dc20502302c6050c1b12b425487b88c0b19f41a583490e921abc2f0c347069210222edc57714c50a762c887530dc234dc14e45b18622167e19481e88b230d2c1a380f508c915c61a38349082210243a386e11bd1152e17f8e028a9303cc6f789f2808704c402180ec8a872abc7cb8dfe853b0d241a5871082c712dc75d8d5301aa1e747ca854881d30a74150899e807b00f480b80e8818b0864062408d8aa2057469c8163011a06cc307801a8a47118422e8c4689d3324413a8c5a89cf045457d41cf8aee073a271cc47189e117462544d789ae036406e88c889af22bc06d89a4849b093426b44dd8bda196431d44d78dd2056a25ec4f30a850026004859086e7002465643398012364a077c00901dd0a460048cd8848f002469d41e9801207a20bbc00902ed08860048bb4842f002430641fb801212f20a9c00917590546004861c829f0024796414d801229c2081c009174902c600485b0815700245d140a980122e82051c0090c25027e0048b98813700245cb408b80121dca012c0090c21007e00483728037002427440178012007a008c04f1c7d002e1e88ec68013022c00580ab013e00240a280248013135c2738017014618b404d800b0156138c26e80111082211440082910556327c16080090f1e0c9c0fd8bee8013002c004801b0442039c06c8c208023027c0088e70802f002c055809f029a054469c85931ade005c00480110139027e00580ab029e05340548103013e02c40cf409f801602ac054809f0207002c27184d7061a02642b8409f8016027c058ce71042e0ce429140a9801602ac0a8814d048e35bc0e8830d1ce2152c110409f813e002c05584dd09ae053c0a8814d0342158c1df80a9048e074418681468153027c26e84d70016053c0a681a10ac60e0405584e302a202c40548fef0b3a3a9a054c4d709ce18b400580ab036e002400d83d90132294c05440b1813e137426b800b029e05340d085630702026c05581b709c605442738d390c72167409883d91ce2085c6c281fb17b202c45f1409f801602ac27184d702a2006c0a9814d0146040c5558d390c7235bc3108e2c8137002c05581b70135004600580ab02a2053418684b503a21314005814f00120544008814d002e10a42138073013e068c2f081d2852321043018800842f022c3d6854b107a022c42287ad001605440a682911b0235bc69c88310ae6085a2a5c5db108902a626b84e70c5a002400d80e7029a02a43028c11016230aa123c00b02a2053473082468a3b36ac6e943fb9bda34fc699433f85da1472110ce710f59073e2548d788017073c11081cf043e073c79881ed0b520cac0e7808b0402002c41e884508361aac10c87d88017138c26b800902a2004400b8e710f1e002c2cf80a3067e152c1fd8e091c65152e26b84e70c5a1b3460443fb8af2301219fc4d709ce18b47348c0886070c64149c2f31a850a4673887ad0fb220f455e8844839f0a443cb82930116) (ReplayFast.packedGroup 6 0x3b4c0f88c59191e03cc0a58e7519f50b260a884d3144e1d440368de1089a16ec20c8653127a0b24560465385fe0c8c0d78d7115ba1caa269c151157a0c8c6f0844d0b5216ec269874312523fec481823105fe15b61008fa489a70c8c18086d3043606bc15984d30ca6158c2fb82e900422afc2e58ae08a97292c7cd8a4282a3184c191844d0c8a18dc0a88a2713d201b420c903b1f7626ec100887a82a3379c6f081530aae152c0a882bf0cf5152e6f38de102a611342ab8ef504da19142a583230d4a07b40f7887b01d641342b686d50f3e354c53185fd0cf61d0419e85cb157e0ba23a0cc3918be1b0e0848d1a8adb12b455788291369152e5eb8bfd180630041c889d68593021416444df89960d4436184b11d3211346f08ab909be15b4268852b1c8e0c940568ef50ac630145fe8a911806152c3a885cb17e20d046009055072228a2361c6450c261b0c03586cb0dfb1b5c2a146c38c8a0214350893d11ea244410e892889970d442658f350d2a25dc361806b1f8a1b2a361c4ad010a24cc11483011f8637a436c86bf155e0ae44d8469585fa37842d480128c471b5c32285439bd2188a265c3510d2a132c6f085a90d5628dc51c8abd1ff624cc4d883010da6086c3ca82af0db237b44ef44cb895a378422686450b5218dc3558a3713be2af418e80f30a8624cc26589b08d570bf4009469586a21aac6f0844d064a02b455c8a9109a215b426f854b0ea20a0c6c0869518111aae226826d0c8a02b45eb80f313d236044ef4685930236044bb453b81e610645e8435186a21adc29d466784523f0a29dc35111aa378479a85a916b6229a1a8c8e306a2106c1928de1089a16a429586370d56227418086850da6086c0d782990d86239429d88cb08462b741408dac8a77121c2a086670f0e1b5c804853a8d87191426588bb207622ca342c8a7015a19fe106822517e108c6210823086a3238c46a857706a20c046f0844d0b52152420988a70e8e086c0d786d30dc20084140853b9bda22ea1a8c8d5113a168c0508f28859334d405e401d88520072119c0e3028d058e2118162846301b42a08f8c81c7051407141e59db202f2071c1e50d6e038a0bac0b716e1038e0f28f3503ca280c07180ad06a1038e50189631e56247418f8411085227e4056806d1bd20f4411881e30dba038c10086af08162bdc53987a300e605d47c541e58466079450982c90a7619a22d5c3c30a62358a29dca150656284c29d85730af2247429fc1af04322b4a29dc42313f2121c50985410d3a346c33f8d1c85930cac20d864501fe2734798869d01e616a42dc863717ae1aac0a6903b14ce24742cc899b01323aba119c1e51426280c25485770466285439e891d05922b143428759058618044cd81411416352c36c80831e790b263c986d70e8237b4209902d139908ce50181e50c8a27347988ded0b52412a118c9f91406282c241835719de0d9c01d8b4a843b08340368421059107965098963041a0c7c25a81e5140637a479f841b0b5a1b740f180830d5e1de4036840b0ba227e41e7857308460ffa0f2c963041a107c795891d061a1b0c041908901aa079450a864501fe27340568faa83cb012c10684a9083e15dc3618083063e20dc10e8a0b1a96266c17b82ab0c061d6456587a11b161e4c29d853f0b560b4411982310dae1bf40f2876502761bc448446b99f8a1ae210ec6010d0a3f143c940a7843a029a3a9c31512a9079e7b881e68997086c265475194963fec4dd4743927e2af4525472b9b76301a38fc2a11b311bd61078fc68d2b28e430189b08c8f0ae44f6903b137d188e6f689548c1f03fc7f689ec8c1b03cc4f545e18c821a622c8c30f03d1050e0fc814319ad15262d68de90a7336dc20944e9860e057411c853889970aec6c244c985722d92260c1af0432366a070c0e11fbd1286077837308e1125621984b90d1a1a4c31182d705ba00247a8869e8923142c1b2434d8c420d320a7c6470c7e006a033c69f00ce0b5c0a7849f0ad21a4a234c5af092910763288a74881f0c5c74a4253854e094a123cdb7081d07ee5c88f1b0a5a0c445c881fb0156159c12343e18672002434c832b0a5a16f21d5cf1b151a1604012836d8b662bba1a5c7470dc237b21a4cdb702810d1e2d98b9084e309c413c431b8b6e362214ec31109821a5426a804514aa0db4283871e8097012c250831b10760a74416847f0b221d443a987350dc205a46f6831f102a1fbc3228f3510860eac41f431b828a113431b801f00960a741a5831b11061e5c6ef431b809619f418d87c1095a0d2c1a484910dc21b546f68de9155e3d1440f87f710161f8c1a2c21b07f90c6e226863706960d1c07a84690c3a1d4a164c31b01e61dda025c2c900961284307831d1bde2052164c04b09420a7441682c910661adc20b883e8593012c250829d083a20b2025c14500960b246f784c88593132c02584e909560d141a58349010e0f8439f873b0daa0b2413f44e98996012c14e87b30f1e01b427487cf0ee6121c24187cb208a1efa274c34506960d2433e84a91d860f7a265c4150095132620a801f07b21834264888909961f12264c01f07b2183479a84c90c1e0c7c3fe44c9899613243d544cb868a0d2437a44c9863a183a025c29d0f4a3a3c14e8345099613241a384c30a922b7c67f8cef0ee636cc1f983e907e2))))) (q (q (q (ReplayFast.packedGroup 6 0x8c602d8e9c83932e4c174417380c2005a007c00f000603b20b1c1450049052e31b903a828702b45ff412d820a30a2012c0bb004a12940a380bb004a3bf479a8351015a0c442cf8143025a3c6c0a58163058207245f0414b8176009479a80ad0622167c78d8581151a189c051829d0b661a642988527017603fc77e8f3506a2217421485e5179a2f8c5f58be5070e275a0a1c12d017600945468efd0c3602ac2a6814b04020d442da81731ffa050c33685368297052c05d412d817600941888efd14062474044812d0c5a0d42096c41515120c4c0f440258176009409682310632050436b87170522238c1788a8105920cca148c23101760094096831902821b5c38b829114960ab434b893d09820a4c71942918c362a044dd8253127908c60968231004a02ec54082911fe229e2148c4cb113909de211835f078908c6096821501760c44012862d150202b4727414b862218b4253412d828e02ec1888a13004a18b4540896303562472012c0bb09be04b40a58a3714960f4420a823111c6021c78984ab0da21afc35e873b0e32244c1f289810ae612cc3168f310d1a0c2c18785bb0b7226ec49e802505521a5c52182cb0e1108c6188862d052613944c0414b828e02ec18884df042a04b43168a8d0b3e3c6c0568bf1208213542bf814b17ed04b626f80bb0c3604b451b89bb0462238c0438f1309561b4439d8ae90ae63a2c80285fd14862bb432289e88463186c4dd82ed146e10541e884b3151a3d0c78d85fd14860a742b984a30632050436c86dd0dae1c1c39c86af0e2e2ba41ef8409010602241ab836f09aa24f451380d505220c142a782a713d20f2419786491cf22984149412d8176137c2a182150c8a08c44ef8315025908c605d84df0a8608c425984350c8a186c26682cd0c8a133410a851d04ed0b3610a82cd062a22ec4888f130df6070a118c645042a186c11884cd0a3a14ea2a1c0bb062218b405d84df042a129e30d83190c8a147425382ed0a770cbc37e8716894f14744a584a71321147615082a71321139652582ad0622167c4f484a7862e03cc0f3412d8c3626c446a82f10dd2036415384a7065e28cc38c86190d7e3c34096812689bf02ec50184df0c5a3cc417583110b52004c46144df92c6284c2a48a02829b413c0a644d3855a0c82049c093002d133617882ed1165132e1778d46886b413c1488f7702a619046eb44078c7a054a070c43501c1070e044857b03850b9653e85b706561574568869b0c7a040a164c2e505910d4637a835084970bcc1258f6086a323d4104891c85cb083c1098a128593247410a893c85270a4c4b1821513010a4e104820d142509c66d18e0c844f09c4301822684e326d430089bc84630c5c3a942278c0e29120a8c6bf05c904ee1139028825b04b40448087113904b6499808511a902ee05d8293025a054452684cd02a2293421382010412081450b89410602164c80485eb13da0c7c2ae855f01e6293c515813b054a3e820a8c201042a084c1068a1712822614180844d0da6402431b8646825b02ec09681511e6a29320a8c0bb02a2285c1498351083608c20a8c12d1e6a0542118c6130c8a28ac4f6806d1f75054605d812d149a378422681450b520b2447389410836021406bc0d70d663c8a096c12d0176101a096c0bb142e02ec14989851bc216a40968a4d084e02b470f8151128104b605d8985052609c452782311456108c056812c84e3184c3228a2b043a27b20f3c271027618dc36e86d70d321bfc38b85a903cd09c618c82a101e604ec36e86db0dae1bfc387871704e10a4e05d8293142e132c10a8209149a133679a8984899702ec1498a17080f0fec4f6864506a3293c181c2ad1c650a4e05d8a3b017637842d4814511ce0a4c181801305d60bd45b282b9137d0c0e10080bb130a08144a08301201202b44f680ff1f550a4e0438293130a3cd4526801305863cfa164c3010da6086c0d78abf0502183a149c0870d723f02119c20f063235047ec4183842a350a0b1c2ad054e26f2071c6090efe060a05dc0e301763cd41798163060608546b38a4a82c70bcc32283190526085438f89e8817702ec0718233084e02b46d881630c2619144b780ff0a76255212dc06d1ef108ce07182f31b62351c4c0412d88362ffa05dc0e3025a02ea025c04b0ec9060e02584cc825b04b46d8816386320bcc6b0898282970ab415089ea825b0bcc18c812d12ee082432289df0a860a846c8412d89520c64056812d082a05045ff86d90dae10a46a4871712de1a2431c85fd0532060a096cbdd0c461c5a05dc0e30176415c51b8dcd127902ee0a5812d05e60c640b188e3146e2604525830d095208241568d750f1a0ccc03a85fd13761c5c38e8a4301ca352c36b86bd010604ec05d80f3020a04343b18c190472101a0b1c31905e6085419987191a922b144f88976825b058c25682150d0a36045ee9031062e28e438c89b11aea35e415686bf0bfa15cc0968fad0106035455d414b8296058c10a851d0d09058e51b840f1301052e0a582f313020c7c10486450f360fba0a5c645029625dc4ef831704b613920a5c21505e612a42bb87a11af216a4189869e81c7038c11984cb0d6e052a0a8cbff060208a42c98fc30bd62fc40ce80b981722bda0a5c4cb06a2137c0a882c90702108c0b1854b1bc216ec20d8bff0d4a) (q (ReplayFast.packedGroup 6 0x27fc0d88a17001628242138a1b083a0db42d6875112d110760d88313142d002e189800a869706c450b84230852282450d854912d20c4c3a88412862718743a341b1836227fc21184291412286c2a489690ea237bc809834b13a506c620e8147143606c4208806d062625a4106821d0ba50c4e1c087210d6610ac32683130a7d1076208842714120f4420e81410dba1abc20585a91e6a2e440568a1d090e30020d8c411124601b43608427141202240d88def13a5107618e831f08391b0649184111436084c0368fe30ba7383c4e986c10c8a16143be85d31439105e15584168ea316a479847218c9e3d72123c2470279192624286488e0304346214407880e1ace195869c880f101c798469385ae3a8a335c66b0d662862293c7510a4e1a4c390839b19d91a4e1d390748d230864800466b842a083c4a1458f8af215dc48c42d98a6a0b6229bc2010f29144607a802483cb06bc10d83010f6a1c0429b41b183ca37b207ecded01e637da05fc0bf013b3b6409e405780ae03f2020c1d303aa14440d8804107e60272250c1fd05be09bc16b864317220dcc79286170d21002679885b9001101e62c7807884df18fc335424d81a209ba0f8c4a10d2502060f880808087010c075415f8242057a033c0670d3100be017824c883b25a420e89d28eff14c473a4777886641fa384c02702b513b623a8471093e03c41b783cf0d01081e2bb820686a741c438487db09da0d4a3b9c38f19f91d96669810718690a2e62c828b1999132617f84c88223044458246ed98860d046284609840a38820bccda502f1154e7d48643068e2e442d786090036154c33945f985fe0ae47e6426f8bf2090a096c26f025905960d086ed02c9099e15c82668cbb348c669865d1a351d162c98f688c070c6457f44678c0619943c387890e8a352423347599c8e133c6c647518ea2149e3ac85270e411d661cb83a3074a2cb23a9cb4120c20e4459947519a7a2cfa362c04506d11ad603280fc89f3399c7208632897314ac00d4101820218ba20bc0d90236105c27c448b8866356a20bc48b0d89103616286b486db105c206413f827e1b5c38b9084854f0a9c6b486f481470db4051437388ee3c941b98692829b0cac798869d0b72053224ac4330971088618784950b0e08820f4c30b03d1115625784548e8716a45b647418b52072a38fc429201917868288e7c86ef1c7c1bb43ab8b66178203cc3ab00f11c866748d0b073e2d0238fccd70a591c2683887db1bf914b62968db303f11c1e6618b9f07b6333237ec2990c711ba608f830d09490576183815c89f31ba4557448b8916355a126c4f904991bee37d88b101ba234a37dc0d901b626ba37ac2a705da0cba374c0d91fa5199e18086668d73188433d46b38426248234dc2af1d2d1a3e161827e8d1b0ae42fd4689815e0042342c52b0e5505760ae83048cef0c6438f44b989723d5424a466b886e3d62329c57b1dd5192607982a517a9191e55e88d885ef0bf417b46418aee262a096c12d164915be2b783d682f305e42384631855621aa2b7c56f05d10a4621982908387084c0e1408d857a023230fc67d0e4114be297861e8c4f0ecc70040c5835e03122fdc21b1b090a6e14d866a85ab0bbc16a458b89e22022234c31914b90a1e1ce8ea882ef0c1c0bb40a9873a0a1a051c4690616189c05184930d1e162c05483390bf5085e10b8b908c4f0c2c0518690842f0d1c2d7821682a30c1c0a8461f8c3e259410988ee8c3f0834102891e8c1f23bc044895e8c133ea430f801a8a5f0854104820f11ed05466a4815087cf14a423841519e0e05420e4d04d0391034e047813101a509066e389f703a5025e180821b035e025c3ae832307ce2a6c304852f02f60904307801a896f16bc30c4453896e0d8c22946238b96344a096c12d18a107866598d1518b22edc6888c8f18f200ac28981e11e09095618082548c330c94004460f8366395205ccbff01722fc20bacbff02ea2fc2040c1af012e06bc3ae817102a609040404609953605c404045f38042295c2b98a6c894f391c25345e58216315a2ddc4330bca16ec03945e5807600dc22944a7894e16f22ddc05700b63c0a0bcc17908e516de3c081d08b6b05840d145a1a07e006a2c4c26f164a2aa466945819d8211c217bc2f71169139e7598b19022e139a2a7c4cf1d2515362f9904d0ced152e0908dc08a872fc457b80b316e114ee2498f251df211c20ebc1d70a12074229bc23f062504ee2aa813a81bf253c4bf80df1155149e1d4839d1651130618c8a5e842f085c260451d88663a42272c3390d310a4e314829289bf10cc23880651c5d130632186730ab61302266c52908ed132e1048acc898310cc32190210d32357c2384291861e124c21b869105221a4a048c1211fb502060408091002d129e0d981d6894b06bc2d044a38632403a1f2c05d1b5d0d7e2b5902281d30f94074835f13a110d655c869e88130854104898687cb03a415682a713290f1615089f286bf0aac4c6435786ae267c50e8607141d0d5e71289a10c0226621a8c439026d03a615280e8862716642c4801a8103020400b40a7814e02b2182c1af04320742166c67304be19e2165ccd318a2043459242c9886e11d2149c363212502065c98080812706bc10c809282bf005421c8ee081270c340af408f811e024a148c5970c61) (ReplayFast.packedGroup 6 0x27646f489530646088c2f98d770ec209ac4c7890d0ae606bc12a42cf85ca271c6f085a908b2243426589530c0e109c33382290b2602b42f58de9033a1b641678ae48c0f132c17289c7089a37844a989d9041a195417289c7015a39045f88d8706824152265c2e5138e3fec264898e88b312b456082f90daa254c3cf8f350eb62762172c3190c0e277417289db065a1e2c6a0863885cb0c6430389dd05e63fc422c84cb066624344a9821505ca2762303c607121a08cc00f89c68c0f181c4ed8a811dfa413c4ea89d9080e15244a94607865a1e2c303890d1dfa192c4ec4607841e0cb43c58e328a5b173c69344d786d21bdc1b34179824a135c7d689ac80c7018c0bc80cf01f510166ea84c4837f05640df86e70ee21012291cca1199a173c66a445388a60a0a1abc2ff0d35089e402834c818b018473240a7814e089c0628607028a23b417a8fb70d961b5c6f48f351315031611380c5028a237a113c357063236d405340c5814e29242568aaf0d961b5c79a8de912fd029e29682270a4622dc4e2835705e6351410782090cee241c4a78995018a029c18d452d938a089c4dc8f35129e37a436c81450d7e20a445b4227938a14b445b82fd13723edc36586d71eae37b41138def132914b60a28357138a0bcc6a382f68a4726e41ab8fb91c2e1b2a24dc69303e901fe03f82e888f314b47444435886a126c23c852316691c4e0db85ad010a231a360c61d0e25194e33981990ce9191e5ca8b7302122dea30ec68b008a421a06ec2f701b203722f1cc43196e042461145d3926e191c52045c98eca316a066ce7b019a3c0a2d6c087011201ea2bcc8a30a9223022b6c5491155017e07f89d700bd14e66248b23021a332a291c49b071a2d1a24dc43508f20e8c1c58b3688f30e9c1d28772886b1d4c83083a9072633e220bcf5107c1100e2918cc681fb0a9407e4317862e28140a288d7089a18dc00f8a3f082e0bdc7fc86cb0e1a16544f08def0c8a28dc51e80f50805105e18b8a05082e13244bc4417862e28140a288d7003e28fc2568de10b520be449a84170d4228f220bc435062e281422686371bc216a420b825113c110d618b8a0505fe0c942b64417862e28140a288d7003e28fc2568de10b520be449a822507f90c5e21a8a3708f225e418b8417147a0ab441784c10db60b1417782f30e1e178c49a8a3f013e278220bc47912f2191420b44799ce6235c1958659147e0bcc23c8a3d0c8a19dc4f044799ce6235c1958478886b39cc46b843512f23ce41958a3d08f319641568a3f08cb3fc431c44359bde105e0f389e0881b3e741e441b385c206bc0d984350d39037617b80dd11b9100e240841685cf10cc21c80ec85370bcc234428992e208244fd425b9976172465c421d857a19e2090c40308c9035e3cc840d0f0d01ee09088a100f6225c243821c80f739c444a8de10b52048445080d7113e01ec44e8def11260c7410e848511360b4c21188990a72050210ec121114239c444a807b113a37bc44982a519a6113431b82b92076224203dc121114239c444a8de1089a14ac192845b01ea120462d8adf01fe0a2466982ab11220bfc395807b18010486738889501ae0cc4090889c824703cc14d40d79e6a035a090c89f0c8a224c6f686db0e9e03e422683250c6e359481d889b11220aec43d8621013a3c0410e889681af223c6f085a91bd21adc36e905b1131027610f809d003e096c0918225040237840a285a9024222b420d80d684b70274112821f003e23ea04ec21f044a0b9c0918145111e106c1008d8111e602b45ff8423068223c45fb8c0104b6043c04e42e782460894115821f015a15e43418de10eb23012091c21f0456089447b81451152007c4c48ac102461b2c4ab86d71bde0b767ab80ba8247087c1158225028a007c4c488f7115210945604121915a021447d41119872317c0838cd480bf017c0888117022a2be202fcb011896044c605405d913215e446d4021913e194c46b4017843e295c19182e7043e048c0908f89002e017c0fb806100ba00842b982dd023e126c8408da30eba2a5c2d684790c9a026a2d6c0bb01ea2a92276cac31ed62b7a253c20d10b1126628085070bd510761df803b06d50bde17b841d028d0be618f8f451d4a182217bc41d003e270c17b8de10b52113445a80131366129c4a685b909da1b6436e86bf0d5e0be4414806b01aa26dc041849913522b044f3890513760c043ae861889db37b47ab89930ca226ea253cde1083a007c4e188b5089a14ac0ee8de90db21afc560806b120a020c180842d844a129a17ccfad0252270c4d98a81120a04d617c8134883b05144ce841d062218b42cf894d1326079e15080f3063208240f3441d828a267420e89c10c8a264c15080f313860bcc18c84ed13763ce4216894c89db13b44db8145133a10744e0864513260a844e182f3063213040b6894d0c6e1aca276c145133a10744e0864513260a844e182f3096a13b44dd86030982083c4a689050dd2101c186824d1eaa1db2276c4b5098a104408f8643086613b220ec145133a270c17982ad1cbe3d844dd87171bde1b5c6f68992869701546f1431b84320d2c18d8d8903620c34180814686db105420c88c686970d2c193830d035e047c11f82191b1203140a98e0d02c21db427e8996869709c406241b1835e409c6be400b8696))) (q (ReplayFast.packedGroup 6 0x1d4000869d0a5616a408184bf023e257418f8de90dba1bfc3578609122e0c3404c84bb098a1044213840b1c8e06cc1e7840103b20d6c287410380ea05144fa810312ba10541e880010e821a7a081c14500ea040c79a89fa815701d4055410380ea05144fa840700ea05144fa8f310b52104c3a386e11bda3d5c0c140ab8002196203ace7100ea0b3c0554075815601d410a85bf065a2174208810302ae39c432c8a8d1e360ca42fe85050ae61e2c19a871d0e361de435685d10b521a6431b8665036a08b465082c10afe115c1fa903d20f63fa41468f9e836b161c19c84810049040e05585bf029a03e2055c075020602ac35b8970815702ac2698156820702ac0ab832d0206028c1568075063206d40f48025069e20bc36b87170d2e082c41786dd0dfe0c6410481e70982088c1638f7b16d907a60ab82ad00ea01e46f782f9044625d4079829a836b02ac03a81b48307088c6f780248207040c11180ab02ae01d40c18f130da21b5439d879f03d2103c4ba8d77129209fc5e388f083d3027c04381250156055c03a832d0652217434f81e9009a0bdc144897112560aa417d41838206088c092831706521a7c0c18a211dfa217416a804c830701d46d8896a82070bc418a80ab02ae0a8c0c18209065e1c6435f8f1300ea040a0c1c0ab02ae0a8c18a80751b9e25aa055ce7100ea0b94055897082ef3c4c04386d10d7a3f0203ac23300ea3cd44958177125e18b41758d4682ef1a0c13540759e6a0cac2c8817701460c0c5178203062e060c254815709c201d417b42038406055c156846486070cac2c882cf842a415c16782030606055a167c2cf144105de19585911e6a0cb40bb8025067e0c641788307105e1b6436b871714f20ccc29b8a2e82ef3ce40ab842d1fe20c641788f6106662dd414c8176885b3cd419fcff114f20cfc17b4177840205dc111426b925609ac497433f94ee128c0ab82b18c8a088a13fc2b109d1094e27b8c86842315ec20f8ab682af0844051815704a6287a108c157028a08444fe4253842227f46f0801f0b521aac5184157885a27f418c8adb0dae1c5c0ab8a310cfa415c5168f3512e6051c104827f0dea0cfa0abc42d13fa2b6c36b871706322a0449682530d2e26ac31d8156885b007c2168ded1eae088c6f780ba885b0514051801f1462113431b843b13560c9436c86bf158201ac4968083085a17ec10d8d550f6910b60a280a3003e28c436c86bf00d6020c560892d089a18dc21d89ab05fe3784295842d0bf228b2216c5bf085910ee7fc86cb0dae1c342ca82231bde3d5c51444078a92257219fc211135624b43a28a2c86430bcc33b42fd8926131216ac71315ad0b3e16785bf06321b340c180a284bb0c6410a825c859f0c6410a821104bb0ab412e407586320cb4156834f1b9e01d401280a3144612d46a580e50eed06d61088319055a0c840da8970842308441678a2d143e0c640e78a310d9a16c405142cf943e3cd419489730d3e0f4420a87408423088c16a897307f6085479a8a2c841723c477e897482d30bc418c8e42820725ac17889f081571adc1d58f350c8a088c25a80ab098a018c08181e712e9018e79a86431722154c10885dd0b5e177c0318e290ce6057c6fd80fb0346019479d81610b41040e17984b5098a0eac79a864504460a840b181690bb21a6431e81030416083c30142118c862e4423b84750bba16bc2ef8db31d1210dc339801b0a1a068a0b4c2f30d6e3cd4322822305420c540b18169098225aa0b4c2f30c0605a410086dd0aba1abc81c85e68417130447842038d6e060e25a84c508560534172864504460a840c18f39080e058c105853f0405082e1508599040735ac6bd8602830725d482b8970829b12d4262811f0c8a186c5468f431e36182c21583eb07ea127c26a80cb001e10ec07d84a081f3007c0a340a381f2234400f88bf014605344668efd00f63cd410188a48147028c4678645044603e4468801f117e186c4578123067e229479c88ca829b03e4468801f117e028c46782110416225c0a688a4814703e4468801f117e0c6405188af0f8e077c38b88cb0e1a37bc11180f30b2a18dc7d386b31149028e07c88d1003e22fc18580a50b3e18b44648223114a11ec46580a3119a082c1fd40f9830622fc16788cb05fa088c22686371bc214ac19280f901fe40ec55288af05fe2f5c1b6872b03de02b21b6ca6710f50bf617e8645119d0bf616788cb030622fc226863705fa22bc07a84810556119a17ec183117e37842d482cf11960ff47ab86dd0dfe089404e807b063e182206bc2a50c02035c33242cf830622fc6f78223063a0cc4467844d0c6e37842d48325059e23346f682a501e640ec36d8e1d115e1c3c44b82ff04f206cc11782b915860ba2167cf350d6e2294463836d0395060e1678183062a37bc11141838306229416782f99bde0b520c1c6831ab23cd40c188cc859f0b3c46582f9069e233a17ccf35114a0b9632282d583ce088a167d057119909fe6f486df05aa1eec3a1822284d70c6417985bf1af6350a111c2e5138e088c00f89dc84470b944e38223028a22e20e5c3d10395088e17289c7095a09ac4a98223121a365c17c422385ca271c11186a113b509ae17289c70446276c1358e9b121909ae79a8abd13b1088e17e82e5138e0b3c4ea827f0d961b5436b879f0bb6) (q (ReplayFast.packedGroup 6 0xb5c72e42e589e200b414742e38f4e02c2067c0cf1f390b760898bca825b1e44096415182a20bda16acb3103fa2cf2167cb4f04d22cc2166cb2704d22cda164c7a7035e126a15dcb4b169e088c59e42b98426083447c41d39726074a15ac40912ce083450c405f895e10cc781805f093d0ac61588ec10e022c82158ccaf044e2c82157c03b06d2133c74442ab85fa11ca04ac13101290aa6289858a854f004413a8784826b0ab47198215026a3cd418b42a389c60a8c662846319a10a8e22f840282a31b6436b81510e2e1bf2045ce310116115214fc5ef0971022e295808a85371a1434f41418d1e0502149c3810a890a3e1c0828e851b0e041ac4289870212220b5c38102d509fe1c084c680030eb4000426f873e0002135c3a1000109a61ce800084cf10640004265890e0002131c4210001093e1cd8000847b0e640004239874a0002117c47f000108a61ca8000844f0e4c00042238722000210ec38f0001085e1c6800084170e2c000420787120002101c387000107f61c2800083f70e0c00041e9875200020f3c3a7000107961d1800083b314f400041c78a820002040c219010106f625482068377140420e414d85da0a9a040c32b010101b628086c480c7009400f80ba807f190c198803f17223ce40fe82e1037a018c35b86130376399c7208001029a18cc33a86730ca639140ce8ad30a5e01b45904063837a12d40fe82d705be3ce45c8864500c6071c7b28a8d1e3612840a681fb04de185c0f8829d1c8a10e42064063837a12d42628645068e382c03141c79e722e4401f8643038e00042b08673037613e20e3c1bd096a13141c0842a837b0cc40a341bb83fa0b8c79c8b910c86085c2578e7b0866390420b418f872e0002093c37b1d82049c29c408d9c5e10cc2c0403f8c861914046803f0a76131201fc643011a0b342a98561172207f416b82df1e7210ac2588e411f520af410e85510cea391400d862107aa15ac2008091007e3932046c1fd05ae0b7c2a98f3917220cc4321818f057a08741318e45011a065429784e6831f0af410e818f04c5052e241800082472864091832114a1048e091830b03762862091ca1905ee052c4c384090245052e0a586b2837718b40f389868353009479380ba830718fc1644179835e0c0419182e882e715ec79441578ade127a080c0c70ac2040415f81451fe61ae454141018202055c0b6c3c9019a108c52a4157818e0dfc0328679056a03ea080c67b056a0aec0a280eb020212bc245415580da00020a9c9e7000104d6107906a82572f240848bce824f049c08b85e48253149c1e68000824f2cfc0878b028207371c28783e90e29036e1b8800081b3036406d890081af21c406b8b8103762ec206bc1b9037a31d2066c3cb086a0002051c3530001026e24280d680bf01f40b9400180be00040a3405f803e017c08180010146026c0ab812905ea3fe4557812b01b20aac2558a25024e28840418135125e0c040a989750646086c0d787b514ae07440aa81c7045e093c382870b1de21b2411181d903ca14d406641538206000405181291ff22abc2558a21025628942468de90dba1abc16986b70822401c517412980be00040518103135a3ebc4d18fad01aa05e404d8157089a04a42198453210d04a64d3811b81ea120460081a918b5026e02f81030002028c04d89ad00d6046c02f86a111f9046e00080850145026e158903b0c6e113202fc01f00be046c00080a30206026c4148325158221ec112892682370004051810301363eb406a82ff0236088c11c82af182e113208dc31d02ae0004051810301363eb406a82ff01e60a9422686371bda1b6c3878279045e0ae460b409b820600040518a251f6e036c14f82c7058624bc04d8223089a18dc0b68a2b066219240ab409b868a25d41fe82010452381c517405f85fe017c11c82af07fa026c310867b031e099204dc11b00be02941fe81030002028c04d812906ad026e04d81568253035409a81288137017c157809b07f904a6112892e8237017c1fe82af020600040518fad044e03540ab8357013737840c78a6720a9017e00080a30206017c06a8fad0446029407983251bc2046c36e86db02521af43638a21013603fc515859b02ae0aec169887b06da104410080c1179e045c5e9409b889a378429584af08661934149801b02a607a202fc4af089a378402f8183210e10cc32686290672026c0f4c0ad15223d420c1c44d05fe1d7c30a823d04cd017e257862105760d346a7867b04d2065402f4103803e1b2c36b8103023737b47ab82231bde28aa081c6d50f3e00040518d5302061b2c36b82dc820717f46f0810303d2055c36786c700020b4c6f7868b210e1874111863501aa0a94079811b0cbe335462f82b90c5d040e0c18103134a1b2c36b8de9099225b20c1c0010146060c0f48eed02ad060e08186cb0dae26b4264818283d31b2c36b8203066202ea081c6cb0dae040c0f4801f0176080e56782b083d3040c36786c702ae07a400f81d883d31b543cf80011aee028a0ecc001014628ac24080f50c61040e6f78102830737a44ba4103884a088a055c0872015025680c901c800305140004075897e3cec7a68094800301d4000869f00ea000434e85a90206047c0c180ab03b2245a055c0751e6a27ec0558e1d13fd076618684a50bee06d63ae81528307) (ReplayFast.packedGroup 6 0xd4404740b18432068c0e685b5061a06bc12080a308560ddc05886a9086e04da066c5610aba10aa063c0c71b2a093a063c4bb061a422416980c680bf051410c830d035e033c39881d1032601bc09480cd043206bc18681450e6207440498119023e034c1f286a501da113c02f877f0ce5034e10c8ae4819f033c2b084290846034a08ec34b1c19034e03782190b6a024c0a98145061a12d408f87311afa06c42a7859d03f215a4352849f01da0b9c2238e750145033e0a281190432024c037830d035e1cc40e88d7d1efe064c05180cf085604741738376819f1cc416483770f221d341738474818f363c7688fbc80df086418681af00de0c147ee818880df024c0d7806f1cfa0622037c195032204ec0498145019e009408c80c7061a06bc08f806f1cca034c0c4c32b03e9034e0d781f30d4a0ba40e4854d01a504ee0d781f90d4607da069c0e90545033e08c80c7096a033c01b82e708e608c426240cf84320c3484484b51fba12ec08c80c7035e047c0fc81f51d9e0b7c069849f086e016c03780cf03220aac7de87a70855033e0fc82ab08562ab409d82e2818f0c340678f9d0432031c3529089026e07e20b0c219034d046608c8153861a18b2051c3c9014504fe0198eb8823b12d408f83eb093d046608f81af064e0c3411f831b036a362207ec5c51979039e0b3856280130cac00440db8c520a7a030c0611b7d03561048215131102f66908d07044634aa045c08b017a33bc1358d1a817b07a41378cf081170b3c5a5407982ce361a026c319027d010662a84611a11001e79a8007015a10a4026842902aa001c0a284b5084e104401f8def00f2022c06a8de903121b7436d8201040a1af436380bd0106039c06d89c90082242a06dc0f301b5039e01f8007028a109c2088a07124201060e580411f1d036e132905881ab05544b3895104ca03f2045c15506322b6c0f186dd0db61b5c104820f0d7a1b1c38b80bd0106022c15080f3023a046413280d51c7a23e2045c9590f3a256a026c5f102c608bc06d8bfa800f001c0a3404185ae0b8434981d70b0617642724007884e022c6f085af0bb21774115801f015a10a4003803f0c3217e42d38041009a0cdc1328c0080830c040b08040800f109c11585f3011637842d7844d01ce001400383d70bea1cca073c42700c603d4214822f0be2022c6f085dd06ce08a46fd8c5a811737842d7822b084e10a42f98153095e11346f084330c32057c6e5808b07ae0b34002862901cd054e6f085a90852018c1898152856333546618203199109ce664830b1985087e72d8b8a82af1124766407f80fe055a06bc0d7127507761f4804506b641a2018c0310ed61c9c3728a8f051d074e27886eb0dca1ca43b58df9083e0a4a0c4c15510b1061e18081d282cf0c840b385010ab2061c0c48db30605061e0b38187064215542ac850318f2140427f84cf09d633ac64790910066056c37180af043e39040ee8aa719f63a24127421f9e62050a0b3c5010ab2059c10f82731b66081a139cb17191609bc648421f8ab2059c28084cf03123a246488c8b03fa32320cdc19b195e32a40fe8cb682cf059c0c38559056214046618b2504de334a0b3c2b1056a15542ac8167043e13f427f8e8b030e14042ab82d521063b046f78323066209cc62d4323864609cc198c661065f27cc4e8905713dd0c8e629826f16110b562ac82b10a02081e10382d5044e09bc6724207969633bc1038cfe85630ad42ac82b10a02133c0cd8e8917d22f8c0fe8be4856b15542ac816709fa10ac25881870a061404351869f1c8207b40f7819f1f6a0c8a10fc1870a0615542ac8de11c82087c5b282b5033d0ac60b385550ab2061c2818201033e0ac41928de10686390415ac5e105d90ac62aa855909fa13fc0c385030402067c2808557065e0ad433082b11c810cbe21584b100aa0c8a15ac2010cc207e415a43239c1a36fc20042b98572261c1028942856308040c384fd0aaa155c19182ed16ca19aa153c521054d061e19c832f030e3adc2ac82b104de3002158c339065e061c75b82b1033a140c27e84ff09d62bac5798af500662124375872906620d742208af086730cbc0c38eb70a022fe20c3c187033a14045988ce50ab2089c2808cef030f15640c3820704de33fa0c3c2b1033a140c27e84ff09d6061c5858b3b167200cc42486eb0e522cd4220833106b9061e0c3819d0ab207f419f833916250cfe37182b1033a140c27e833f10922d2219fc19d16190ce61588053015e2a9c71b81dd033a15547208b5486630f642aa832f0ab210aa197c19d0a02156412743038606339c594822719bd0ac60cc819d0ab20ac465b43299ca63bd2191c2ed0ed90c862ac8266826b04d448c405d8d8a0d6c267805d001a36f2166c4330d821a2c267805d001a36f423984710ca236ba114c2cd19da08a467042cd864208a413582cc86430c840fe8207168d0b361668b348453088c114820316550c866718cfd04de2cda03fc07f093d04d609a893680bb13441b183d68043008403d857b00b90a6e14d869c81b3036403d43159a36079c686424f862a33bc686824f16950c5618a8ceb04722cc218ac18f04de2d12185c20716490c1e0aa811c85f30aec17c82270452346a181cb45040e33ea17ec5cd0a590bee1f4835a85f32cf468081e919fd0bd60e38d1085db)))) (q (q (ReplayFast.packedGroup 6 0xa6584802903d2316a014cb090a32108c1d78c5b18a600a40548c6503a3018412f8094836b0ed462f83af18a613c41db8b090052316c21185150cb6034c0e88b7d0a8e1dac393828f087a06d20e8c3b518be0edc1d78c53161200a4278851518b6196c2a3876b0e4e0a3437280b3011201846218047031630f2047c0071bb23d046318c610b82023a0e6c46308ba316a0dac131007906862b381a0832b00942b280ba82770cf43e840b984ca0c1a02ecf571bbe1b742478f10806b00d480d80b9028a383402e9080806b00d40ba8055027636fc0da413b996600d45db81750426017c1df8195039a33aa01ac145006a074402f8e8f1b46065409d41d183a233ac65982130286132412b8c79027e10f40758c33088634320e8ccb30b7e0efc688805f0b8e0fe428381d0836b075c1df803b036a13120ebccb3176e05d41098ceb1b3a07342848cb30b7e065468885c703a3345400f8e80839b00b40a28c79008e13ec3758729051a16b418085b6825f0a9409741cb89e61c220e4c2e708e506d625783f700bd0686282829e81fb32cc07e8cb8830f106c0f14041808233fa0a7c079029e1a620b2c52901cd04ee80c8187014104ae30d80ea80db01840a5822f04ca04ec01d81b502ca08040d080ed1aa201b433d8e33141d01b609d803b1cfa06840768d51045e06d40b2818d028a01b409541a1845e00ec73e8025017615941ea812a82cb00ec03980590342371c28784b101da02ec0d48a81014a05920dac1bb01da018a09dc1b504d207f40e4810902760dec62341c9836a07f41348cc900b6398c1bd8c26836b31140848c25006e39f45f941a7800e10aa042c1a70b5a021446d41a78b5a24e20cfc4b51ba1064e0768b8c8307136c308818282f3420c10340df81ea1832053c429098a029c6ea40d99876197c61a40a78bf20cec0a280a701d63cd40568179003a113400f80cb1bc2175c2d9822b08521adc26286fb0326067c24c858d0786028406c85ad06fe191c1028da701bd029e19d814501d63cd40568179003a113400f80cb1bc2175c61d8da7014d05e62af8178833f10a42628dd5096e37820bcc4290bd608ac202401d8852156c01f83ab1c160b4c0c981790039064e6d483f71ac505e61158dd48277333c0848c4c825b04b467f4137825a33fc09d8ce4825b04dc096417189620ffa096c12d19dd058607a80f313d1041662c823d18bd01b60758df305fe08ea02ec0ad0d1a005c0bc86a50da60acc826844c802300445a98d03044e3472017c1dd00d900460088b5304de3472008c05d005e064c67981711b66324c2588ae31a3208e468783e902c234c40088edb0352118462e40118a422b8c24f846d18ba09d400886f30eae041426e8c3707aa34920b8ccf302e2017200dc18307a6155c00d405d95c633cc002c37900ba135c00280031b7a13642678365088a1b020c9c02f165e2d34280852902e2125c1b441718962140457190831b86000c1b5871507d21312017cae302aa2cbc5a481e5168600bc5a883d515fa064c25883e902c234c40b8849f08da042458341938a1612441b4800500061364222402f969207945a18ae3005e34c40c4c1610a623bd402e8dbd0006135a0b0c4b107d20ca2017cb4903ca2d0c57185ed005e12c41f48db3162a05c422d849f08da0584583417183523b6c2308b06805f2d2432f8ae31b8e2c3c3a4843d005e017457e41618cae058202ec05d0d4d05be219907882cf059c6868b4b043a33fa0b3c1670472089c67d4167967a082c5a241618bda0a9a0a9c16702a605820b3c1531a4d058669785c71975054e0a985c10b9632f20a9cd290b8632e20a7c52501cd01be0378ca7196a09bc58f40ed895e16ea040c0ed010105061198942825330a40848c5081db04a40f280ec825304a4105818f19c504a60948ce8827709a46804137840607f468d412d844633c2094c1fd19f103b6040822304d2337a055c0ab0e6e1cfc36b86d50281033e20a841b062d0336073807907cd032e2828d9e818f10cc71840b199520f6c5cd409381ce01e4266408f87ba0c5a040c08119ce338410b8cec8103020467b82031a1502060fd823d19f901be0378ca504d62c72037c1e904d22c6a02fc25b05fa188c68840439e6a010c0b7830d023e1294126805f211204dc798405f80be047c18684a5065618b40218171043205bc0d7854b1e3e023c0d88dd680bf047c18684a5008605bc04084bb1e3e375a021c119028a010c160806f0b12017c08c814500860b04037816102ce024c0a98669076a01841dd80ff1c2a0b9c23882830d15017e08c814500860b0403780e900be2c9466982391999017e0a2806f0086046407482c100be08640cf811f00c203fc77c810304e5017e08c806f028a010c1608588808701bc02f85890232031c7148e15016236bc26f82e70086017c25a811f0ece053c7a8821903f1031e02f806f00c33e4c16581170761010e058805f00de046418681af023e04b41f281831daa0ba40f58061019610cc0214061896a047c2398061093d02c608c80ff028a009402f806f018e02c43488154818f051428840b1960a1a44117405f80de0464186821900be422425d80c7019a068c05880cf01fe034e18480d316c22c22069c113021a303a067c30d096a42240678051075e353c3368e7a819f028c08e837503f2) (q (ReplayFast.packedGroup 6 0x121432f8037007204a461980d9032e033c065871e807300f43838efb014e033c68b403791a63aec51a40299a22014468d803d021e2efc01d8cd4803b000c1db8613077200740158d10803b000c1db84c5096a12cc2d2861305a6116c1d9801d1a1a33bc06785bf04fe1dac39386e51aba2ef4050803d036e1724023819118f500760018005021e04240148129186630b40cb81850322033c38f8c15182600740658519006602a461d4029807a00a4675802b814e033a014c4f10052151c13f85190b7e033c6668185191d00a63b5876f0e4e1d5414484410052345c666866d1df500a60678d5d003a2e7c77d8bc4801b346c2308d2c800700e4014800d0006001402481970322061401b85e3026e1a1c02d8e5b00a200ac5de810916f101463618c388057014401586e30dca02bc3b5805519ea09a468f40558a26171c25e82651922013c71b405198e609a463d4037806e08c409b4049807200a40068003000a010401b82310562043c0964041800a172408781288073000c0ce8041000a00e42e440418006067401b8e7d000a300401cc10f00d900a600680030052398c02d80550072398c02a8bfe80732fe40fd8bfc8053000c014819d001a0014145837b0072041c61781fb185900e666481fb198500a6001800d0102016c0398e631cb600e4014828b1d0a065c0c281e08053003400280030102016c7318e5b0052041c020823d1756330c0cb80b71951010600680030102016c7318e5b02222efc01dc197016e32e2014cc2d047a30e2013c12f13de0ab44e7400d800600ec73e800d04ce2ffa00dc0f5000900360018f67007600143138073001a0164261801b032638ac6e38369035208bc07b850b1a3a33fc6488c7b09ea02f437886e502b212745de8e511869006e001803b00e601640248e7d0c4e3d9c1ec83f30036009c781805106d630040038003000a052c087806d032e0754601822301ae088c0ec8bb3191a31dc6818159037e1b8c68280af1f0e3902013c4c3000600ec73e86271ece00140d48c0108be2ff200dc4c30006189c7b381bb033a3c0c0d4822f15be00bc2e440038006059c12781050036009c6888239169d009e0f481e51689006e0b3824f020a0c545a5401194d607a457040038006022c003800501a60f54022801b045e052c132810d032a2d3c15d8a6b16ae040c0c48f8309de2c445ac867308ea38bc0088e8b029214542f68a4714920b9c2ba824501c5006e0aa8b4a8007001c001836f040e034c03083d5008a41a47818195045e0734691866f00f1000e0028029004e006c0018dc48037006c014ccff2106116c00381650caa0014030866f0ce2348c69085ed1b660a9c648401b800e006c103816502f2034c030866f08ea0af4173401b800e140471583f11c26006c0b2809300f201040d4401b800a006c013c10d1679006e715906907d2420c046871500ee042c5354005954a001462c80070046108c0138c5f005231542948dc502ca0dec84180031612006c38a8c5b04de41a46294029800a3164011842300522c241138c5a8053001462c80230846316c0fe8c53007639f45eb402798b6001462c8023084609a411181e918a631543138b088047001462c80b500462c241de8c53011e317c1db8c550a2e316c0138c0f0e461c9c3b58df500462c240478c5f18b6001462c80b5077a314c08a8c510e461c9439683b718aa145c240816b00a6061461f402780462c2401b8027187a02d40028c59076e31541de8c5318b6023c62f80290cc612146288185032e30fc6218053050d00a6019851709e237d455a876b048a1c9c0e4828f087a11f40b180ea804f023c62f80b5000a31640118b09076e315428b83bd18a6316c0138c65032231443318115181e09840be8df5187e02543b5876900a62df4393872d05ca11f40b5402780462c240478c5f016a001462c83b718aa145c1de8c5318b6197c01381db181d009e0478c5f18b602d40028c5900462c241db8c550a2e0ef462980a9005a00a2011c06901a6023c62f800518b201a40118c550146316c0038a5518ca047461e8027022e1dec030876b0ed21b94057844b036e01f462186ed02fe08b428f8c3e823b023c62f800518b201a401180a314aa319462a8c5b0ef6023c62f800518b201a401180a300a2316c5528769015e045c628818b02f6310c61f8f6306b6318c1af8bd6816b316c0478c5f04d2088c0f48c5318aa0abc584408f800a3164003808f078210aa047c08f03320182047cc431612034c03ec0b30051001600280a7016a033a002c08f016a01f46298aa514fe0014584821d18a902d630980b518aa082c62d40b5816a184c03e8c53082204166e1800305a641a205ac613011f01f46298c5f03ce085c5848e0118a901f60478613019e01f42af808f831e316a03ecbd718be02d403e8411020a023c6218181187e14641aa80cf078e16fc5598b7c816b10443098104811f316c0c78355016e2df408e8bd680fb2c2405a8b7d17ae0a5c069402983ae2df2011cb0918b6044c6078b0918b607a40da8c67075e314c211802916fa008c55280610986074461f8519015231942f7807d1ca6055c24f407d811e01f45eb41d182fe02cc621402983ba00a461f846f1612316c0f48423075e06d4633846b03a2130c0988451007907765848c5903ce184c0ebc29717ad) (ReplayFast.packedGroup 6 0xae0038a1a80430084003803f0c8a03fc0b080048043001c00e8adb0dae1c5c0a0802111d201e4178831700922a045284021800e0cb40918763013e04645288bdd130d00760218081000e0084021801d005623a418b80ab0ae62a5c34a8a508087051c015c007004205140218a188043008401581450087191401f80468057001c010814500e2281c20f854907a2259c1958659143a19f401584a90aee010c08c832f00ee37b404186d91a961ce46a48711141e0f7c21f8fb080e301c4010814500ea106c253805912cd01d6010841b02aa108c02c814280e300840a289210356259c1958659143a3e3c70e403581e60012010c147000e007400f844d1bc214ac038808f083600d403a83370142168c5e085d302e600846c08946806b2ffc82881ed1c3600d42f0901a811f001c038801d015a0ae45f8809d063e023c040c4b10101023e19b8f3e810311346f0852b003a131403ac0070846039c02dc05b007101c6003844d1bc214ac1928301036601d42588081015a40ac2de8e671c8e2a4424f8edd01a201c4046c301089a0c941a0828104aa090a040c6d3012e001c36981b306021134352801705023f240264075800e06cc1808de1089a007c03a821b0da617cc0d8813b203201f62fb8f8080eb001c2268de10a56007c00e80ad1c8e301433f80748093001c4748adb02820c6436b857d009101e6003816911d101de0038a19037a3cbc6f6402b8056001c6e69057128501d6320897a80e7085425a84b31b06073c4764071844a0d0a037cf73105d01b618784330966088424a84db03e22bba02fcf9d0145016e026837f00ca3a0c34c403980720be202cc04301320572011c2a50045010600384331bf6033417c4011855a0f12003c0a70d6e01040a280070142404480c8da301f6000a003c0070bc20164008400780b2001c0ba405984560106020814680a301441b9403189f600c202ac4af1b95014625980ee809f12c42004041896a001c262402b8e7a2482011c09b05861e6200ec2bf028a191400e802301fe38a401586131fce0b4c25784ed0b120bec28e862e8057007416980070c8a008c07f802b0855008e00e82d30006008c78183b700c1008e0018613003a411405d80f5004500ae08080c7077a162200ec0590cf209b402080590cf219ec02a8645028a03ac7f58261099214cc0d28071020201440a2804f003a00aa02cc56100ab051402a8feb0c8a36bc00140558c8a000c7f3858880a30514822812a809f006c05d404d8c26000a024c6d70e2e1b641258150808f00ec012403d8036009201dc0f5005303fc0024011800e406a007c029001e004401cc137170e000a008c00f00520be2007c00f1db6000a007c2bf080a001c21584b1056e00ec0078433002238bc26f80fb1df204e41f4819e8023003c15f8a590cda0624345400f800e10ac014800f032e0042007c03d00760afc003842b0962296415b82bd0052003c02384d500723b8c7448fe70ce607142679032808f00a41f9870300dd003e01d8007085612c415e800e807b00ec003842b09620af401e800f801e096410f8038807b080401d82bf000e10ac2588a591b660af401484bb0a5e00f4844870307da068c03a8e530ce500f66d982d705b60b64176403b800e10ac0c182b7057a0afc0148039032e03b40c88ee31d121c0c33984cf0c662a04001805b1cc61a1c0768a59000e10ac25883d908da1e4424f847907d614bc0a98c6f01ba307c60d8b73037e307201cc029000e10ac008c4b1098a000c045846d07d2127c0088ade805300a415f8a59056e19c42028039005e421c8348e29000500e60ce803680530adc014403780063b0410340338866055413281c701da03345a3402d81ea0132015c16f08e500a607f8002801b000c1db83b9076600740068029000600142d5846f0cba19e414a80de8053003400e8003076e016c1d983b9000a043c01485230b56399423782950bd20582014c00307660034002810f19860edc66683b919aa010400e818d030231c464480330a3200ac07a8163005100ae66a8cc309e2000c002843d051e16ac392868919b900a601984f101d609140e9815a801b007400183b707660ee40028571032200a46788051197231f40068e5900550036001800502c616ac006402b81d610f409f81b703723a1c5df40298322061400183b3076e15c40028029021200740158ceb1866323c6598c79009e0a1c21e844108fa345c0b18e56805706440c2800307660edc2b88029003a0ee401b802b005a321c05b8b8e805b0014027803901622e6c0168519000a02a465f8df90b161c9402f80fd015e06841298908807302dc1428b71018a2f0a01bc003000a32a46458c730b9e013c28c84f305261da40578e3719ea03145fc402b8322061400183b3076e15c40028029021200740158c15190e31a409885cf00662f7c0629053192a0f64154402b8322000c1d983b70ae201c4014801d000a013c0158c6f17b60a140628c7e80571464002804f0212000c01980a90056178c65f813104be03ac743843d036e04fa015c0330a32173c143858b087a11f41ec81631c2200f45e540298052000a00ec003076e184c00e802b1a1900a61d983b71a1a0ee40cb8cb7016e2ef41e38c00803b001400183b707720ecc1698613098a12d4014801d0caa12cc2d2810f0212))) (q (ReplayFast.packedGroup 6 0x4c056801703de0d7c01088ff12620bfc02a829a8027000c00080051f362af4226800b08362ffc54884c31802120405d86510026243c4988ded04921b62009c015000611343268de10a560c940028125060202f401082e90136031404c856b01220154046862b0cc1000620d8005002604f436c86dd0d7e352435e87350d5e01ac53180010182184c0aa4001800615cc041841b0166172c2e1840b079e05c4027842306aa0994000401381e20132007c41b000a2a2479182c31eb5002e0028087015600242e18f231e7e1aec1618ad880130014009901305860d22003c605000b001c002800900ea37a436e86d70d5e1c5c00680f9008601c48098bdd0b52378403b400980060014056800b000e03e40068009089a37845488c010c9e026c24280990ad6301402a88e10aee234a004c02d000a001c2bc4005800a002400780118c260072007cde10b52007c003802100f6028404b8e1d02e6236a004c007028d0016001832b000e001403b823315b60ab403d86d70b221c5c31c8070800b000c00a800b000e007c6f7844d1bc2002403880950c6e16e407980232076001404780811c520dfc020836101b61a2a005c0630236000a003c145000e058c007800b0052000c7ab86db0e9e1b6407a8481083600641a78093085e0484543400f800e002c007802904ce033407086b500ae09da007c01b02c5002e003803b02c5001e00a8003028a047c22d8007001610f402a800d079e0334021800f004e025418e8ded01e61b7436d86d70dc21a0435786c70e1e1c5c1b7840b017239ec28d8637207609ec13c808100a60b1411b8235014a05ac7fa872f005610c430f400f8ca216147178e7b0b5203c41b78246801719a40038015000610440a2800f008600a41e88027012a29cc18e8ded01e618dc36d80050e1e1e4413c8c01058a12142348092800f005400181450836001c0168669001e00a4008800b004a00bc04e8031090a272c50082a5063a37b407983d10a921b6c53989610e1e18dc75f86e88063000c6008d210f22180400280f3139500be001802f090a347460085770f2200d44e4402f939628040798577000a1e4460240258006025c017858f1e41004600a841b0052003c016814506222a3432c862d1e36009435180110a0a392c0798a8b0c1e02c405f402f9422246c39e8a00800f00bc00a8003000e0d8425a84c500120eec1de83af015a369c57b816d05ba3002017c015001a10cc08f841b028a12d484c80c70266039401480c90afe03a403f86a317ed00b612e80028053000c6f7878316da058c31b85a909020172012c9c90c5a15244a8401988b60064012802a8033000c08f82ad1cbe077c0378019058a0bac0408f0b014e167c05a8079035e3a32008c31109662a046f7806d053a3c6c2c3859702be02a427280af1c8a0042012c3110b3e011a00cc019000500866f0844d06021b4c10d80b70be6406403e84a4801b0054309800c803b000c00a800f0196098c17a40158caa000a008c05f00a1003e211800c800700741968003028d0036065805a8007000c188800d003a008410a832d1502196431686a300922fc2001c01d0042000c196800f004a085482b8e331bde0042007c01d063200340018021042a20bc01686d70e2e0ccc16382f3128e0164703898a801b000c00e8021042a003c00683fb13c5003600e83190042073c10a800302ee0054476800d00f60c3c316856c802b007418c8021039e003c0018215002a0f147194015803a0c64006800f0006008410a801507f6245200ac021083e003c00e8029002a385c3ba4029803a000c18c802100e6107c0078215065a03a419a806f0e3a00943bc8a8d00da3c6c1488f470ae636840334015800600740108215151a18943a585730b0e17442d484e501be00a2007c01d0632003c0068021039e000c19681470b62251c18d85491315003e00e80030042003c82b8a40801f027c001801d065a003c1198134801f007418c800300421b340e7800d00f616c44a3400d8042107c00e821505de42142bd80890e321c7437c87390d7a1de40e081c307c6030c10885d502920b440d684f104d6144c2a3876b00621c9c372804b04fa072c2ff814c80070074006800f007e0cb400183af077a01840698045007a0af40e4400f806e0072006c01d006e007401080cf005e00e40068069042a0c640c3400d801a028c1bf8679056e085414c80650822047c25a832d01fe3be43c880fb08da003c00a80330116422416b82db061a07fc024408b842a020c358403f807e191407f4039803a0cb4002803f0a2100362b0800c801f32dc590854302261cc4611400d842a098c0d3800d0072003c0934039840e0354001400d826e00e4006808a806f0cb4202402f819e008400e804d065a101430980d1001e047c10a803901aa00dc017858881ab379407681bb033503467608038819f39c400e4039801e00e41be86788067376424f4007800e00ca013c007004d033600380ce8197001c0a740c5800e390205ec007036502de00381b0816b001c06a40b1800e14ba057c0071ccd02a600383e0814f001c3b1409d800e1bba04dc007157102660038e46812f001c2d14095800e0fba049c0071419023e00388dc8103001c17b4079800e251203bc007118901d600388a880e3001c4754049800e08b2021c007062d) (q (ReplayFast.packedGroup 2 0x10c6cb8008800f00040028125001a03340218bff010e09c45db4003800605541328b4b0bc23002000c007003e001409281470022000c0008de10b52113431b800b000a04940079011004227944be820d04a1003e0058005024a24e40428213001d000600180151bc20c940058005024a2af47cd8ffb0002) (ReplayFast.packedGroup 0 0x28125028e000c00380010846))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22483 : (runProg 6 (evenMask 217) (s22483,get4 s22483 0) p22483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h64 h72 h76 h79 h80 h84 h103 h108 h112 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u111 := (R u127 (R u112 (R u109 Z2411 109) 112) 127)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s22483 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4426,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1201,Z5718,Z1201,Z1201⟩,⟨Z1975,(R (R (R (R Z7157 u7 7) u64 64) u108 108) u128 128),Z1975,Z1975⟩,Z2958⟩,⟨⟨Z244,Z4686,Z244,Z244⟩,⟨Z1390,(R Z6118 u7 7),Z1390,Z1390⟩,⟨(R u12 Z2252 12),(R (R Z7565 u64 64) u128 128),(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z562 u76 76),Z5436,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1528 93),Z6768,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2551 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3542⟩,⟨⟨(R u84 Z1021 84),Z5573,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1818,Z6950,Z1818,Z1818⟩,Z2762,Z3854⟩⟩,⟨⟨⟨Z35,Z4498,Z35,Z35⟩,⟨(R u84 Z1234 84),Z5759,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u8 Z2049 8),Z7235,(R u8 Z2049 8),(R u8 Z2049 8)⟩,Z2988⟩,⟨⟨(R Z297 u72 72),Z5099,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u12 Z1419 12),(R Z6266 u108 108),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2329,(R (R Z7642 u64 64) u128 128),Z2329,Z2329⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5461,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),(R (R Z6828 u64 64) u128 128),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),(R (R (R Z7831 u64 64) u108 108) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3619⟩,⟨⟨(R u84 Z1037 84),Z5606,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1834,Z6992,Z1834,Z1834⟩,Z2783,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4542,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1299 93),Z5814,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,(R Z7336 u108 108),Z2150,Z2150⟩,(R u127 Z3030 127)⟩,⟨⟨(R (R u8 (R Z378 u7 7) 8) u16 16),Z5139,(R (R u8 (R Z378 u7 7) 8) u16 16),(R (R u8 (R Z378 u7 7) 8) u16 16)⟩,⟨(R Z1462 u76 76),Z6494,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2365 109),(R (R Z7687 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3399⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),Z5497,(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u80 Z1649 80),Z6857,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2645,Z3680⟩,⟨⟨Z1118,Z5647,Z1118,Z1118⟩,⟨Z1863,(R (R Z7030 u64 64) u128 128),Z1863,Z1863⟩,Z2841,Z4167⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4606,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1353,Z5990,Z1353,Z1353⟩,⟨Z2199,(R (R Z7391 u64 64) u128 128),Z2199,Z2199⟩,Z3068⟩,⟨⟨Z492,Z5176,Z492,Z492⟩,⟨(R u93 Z1490 93),(R (R Z6670 u64 64) u128 128),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),(R Z7734 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3467⟩,⟨⟨(R u84 Z922 84),Z5535,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1752,(R Z6889 u7 7),Z1752,Z1752⟩,(R u84 Z2674 84),Z3763⟩,⟨⟨Z1155,Z5676,Z1155,Z1155⟩,⟨Z1946,(R Z7107 u7 7),Z1946,Z1946⟩,Z2878,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4446,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u8 Z1209 8),Z5723,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R u39 (R Z1999 u7 7) 39) u47 47),(R (R (R Z7171 u7 7) u64 64) u128 128),(R (R u39 (R Z1999 u7 7) 39) u47 47),(R (R u39 (R Z1999 u7 7) 39) u47 47)⟩,Z2970⟩,⟨⟨(R u8 Z263 8),Z4715,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1396,(R Z6138 u7 7),Z1396,Z1396⟩,⟨(R Z2263 u48 48),(R (R Z7587 u64 64) u128 128),(R Z2263 u48 48),(R Z2263 u48 48)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u12 Z569 12),Z5441,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1532 93),(R (R Z6778 u64 64) u128 128),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2555 113),(R (R Z7796 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3566⟩,⟨⟨(R u84 Z1025 84),Z5582,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1822,Z6962,Z1822,Z1822⟩,Z2770,Z3859⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4513,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1242,Z5776,Z1242,Z1242⟩,⟨(R u112 Z2073 112),(R (R Z7247 u64 64) u128 128),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2992⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z5111,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1426,Z6362,Z1426,Z1426⟩,⟨(R u45 Z2337 45),(R (R Z7651 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3328⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5467,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6840,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2604 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3639⟩,⟨⟨(R u84 Z1041 84),Z5613,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1838,Z6996,Z1838,Z1838⟩,Z2787,Z4142⟩⟩,⟨⟨⟨Z88,Z4556,Z88,Z88⟩,⟨Z1322,Z5850,Z1322,Z1322⟩,⟨Z2172,Z7345,Z2172,Z2172⟩,Z3034⟩,⟨⟨(R u65 Z440 65),Z5150,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1472 29),(R Z6542 u108 108),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2493 49),(R (R Z7704 u64 64) u128 128),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3437⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5511,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6864 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2653 u20 20),Z3699⟩,⟨⟨Z1137,Z5654,Z1137,Z1137⟩,⟨(R Z1868 u108 108),(R Z7042 u7 7),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2852,Z4178⟩⟩,⟨⟨⟨Z141,Z4615,Z141,Z141⟩,⟨Z1357,Z6006,Z1357,Z1357⟩,⟨(R Z2215 u47 47),(R (R Z7500 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z507 u76 76),Z5187,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6732 u7 7),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2521 113),Z7742,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3493⟩,⟨⟨Z954,Z5540,Z954,Z954⟩,⟨Z1761,(R (R Z6894 u7 7) u108 108),Z1761,Z1761⟩,(R u113 Z2713 113),Z3793⟩,⟨⟨(R Z1173 u7 7),Z5694,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1951,(R (R Z7111 u7 7) u108 108),Z1951,Z1951⟩,(R Z2891 u128 128),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1216,Z5736,Z1216,Z1216⟩,⟨Z2030,Z7212,Z2030,Z2030⟩,Z2978⟩,⟨⟨Z283,Z5089,Z283,Z283⟩,⟨Z1407,(R (R (R Z6166 u7 7) u64 64) u128 128),Z1407,Z1407⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R (R Z7617 u64 64) u108 108) u128 128),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u12 Z579 12),Z5448,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1536 93),(R (R Z6805 u64 64) u128 128),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2574,(R (R Z7807 u64 64) u128 128),Z2574,Z2574⟩,Z3591⟩,⟨⟨(R u84 Z1029 84),Z5592,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1826,Z6971,Z1826,Z1826⟩,Z2775,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4518,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1255 29),Z5786,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2107,Z7269,Z2107,Z2107⟩,Z2996⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5118,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u84 Z1441 84),(R (R Z6446 u64 64) u128 128),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u112 (R u109 Z2357 109) 112),(R Z7660 u108 108),(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,Z3337⟩,⟨⟨(R u80 Z708 80),Z5474,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6847 u64 64) u128 128),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2615 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3649⟩,⟨⟨(R u93 Z1076 93),Z5619,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z7004,Z1847,Z1847⟩,Z2817,Z4150⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4575,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1329,Z5869,Z1329,Z1329⟩,⟨(R Z2183 u108 108),(R (R Z7352 u64 64) u128 128),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3044 127)⟩,⟨⟨(R u65 Z452 65),Z5155,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1477 29),(R Z6574 u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),(R Z7716 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3455⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5521,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6875,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u84 Z2663 84),Z3721⟩,⟨⟨Z1142,Z5660,Z1142,Z1142⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7060 u7 7),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z2864 u64 64),Z4184⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4660,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1362,Z6038,Z1362,Z1362⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7521 u64 64) u128 128),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3093⟩,⟨⟨Z512,Z5421,Z512,Z512⟩,⟨(R u29 Z1503 29),(R (R Z6741 u7 7) u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2525 49),(R (R Z7758 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3500⟩,⟨⟨(R u84 Z968 84),Z5547,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u39 Z1770 39),(R (R (R Z6900 u7 7) u64 64) u128 128),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R Z2731 u125 125),Z3813⟩,⟨⟨Z1193,Z5703,Z1193,Z1193⟩,⟨Z1962,(R (R (R Z7117 u7 7) u64 64) u128 128),Z1962,Z1962⟩,(R u113 Z2927 113),Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4486,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1228 84),Z5747,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u39 (R u8 Z2037 8) 39),(R Z7231 u108 108),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,Z2984⟩,⟨⟨Z293,Z5093,Z293,Z293⟩,⟨Z1413,(R Z6206 u108 108),Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z7634,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5455,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6818,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2579 49),(R Z7818 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3615⟩,⟨⟨(R u84 Z1033 84),Z5601,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1830,Z6980,Z1830,Z1830⟩,Z2779,Z3876⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4530,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1281 93),Z5804,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R (R Z7282 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3009⟩,⟨⟨(R u8 Z372 8),Z5128,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u84 Z1450 84),(R Z6466 u108 108),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2361 109),(R (R Z7677 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3392⟩,⟨⟨Z722,Z5479,Z722,Z722⟩,⟨(R u80 Z1638 80),Z6851,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2628,Z3672⟩,⟨⟨Z1107,Z5635,Z1107,Z1107⟩,⟨Z1854,(R Z7016 u108 108),Z1854,Z1854⟩,(R u127 Z2828 127),Z4155⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4584,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1345,(R Z5958 u7 7),Z1345,Z1345⟩,⟨(R Z2188 u108 108),(R (R Z7376 u64 64) u128 128),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3055⟩,⟨⟨(R u12 Z471 12),Z5162,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1485 93),Z6606,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3462⟩,⟨⟨(R Z906 u20 20),Z5529,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1735,(R (R Z6883 u64 64) u128 128),Z1735,Z1735⟩,(R u84 Z2670 84),Z3735⟩,⟨⟨Z1146,Z5668,Z1146,Z1146⟩,⟨Z1924,(R Z7083 u7 7),Z1924,Z1924⟩,Z2869,Z4326⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4667,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1383,Z6078,Z1383,Z1383⟩,⟨(R Z2241 u111 111),(R (R Z7545 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u15 Z531 15),Z5428,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1508 29),Z6748,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2531 49),Z7770,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3528⟩,⟨⟨Z988,Z5555,Z988,Z988⟩,⟨(R Z1813 u103 103),(R (R Z6916 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2749,Z3829⟩,⟨⟨Z1197,Z5711,Z1197,Z1197⟩,⟨Z1969,(R (R (R Z7136 u7 7) u64 64) u128 128),Z1969,Z1969⟩,(R u113 Z2939 113),Z4406⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4434,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1203,Z5719,Z1203,Z1203⟩,⟨(R u39 Z1978 39),(R (R (R Z7162 u7 7) u64 64) u128 128),(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z2959⟩,⟨⟨Z247,Z4687,Z247,Z247⟩,⟨Z1393,(R Z6122 u7 7),Z1393,Z1393⟩,⟨(R u12 Z2257 12),Z7567,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3158⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z5437,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1529 93),Z6771,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2552 113),(R (R Z7790 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3547⟩,⟨⟨(R u84 Z1022 84),Z5574,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1819,Z6954,Z1819,Z1819⟩,Z2764,Z3855⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4502,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1236,Z5770,Z1236,Z1236⟩,⟨(R u112 Z2067 112),(R (R Z7237 u64 64) u128 128),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2989⟩,⟨⟨Z298,Z5104,Z298,Z298⟩,⟨Z1420,(R Z6267 u108 108),Z1420,Z1420⟩,⟨(R u45 Z2334 45),Z7644,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3318⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5462,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z6831,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2591 49),(R (R (R Z7832 u64 64) u108 108) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3620⟩,⟨⟨(R u84 Z1038 84),Z5608,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1835,Z6993,Z1835,Z1835⟩,Z2784,Z4130⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4543,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1304,Z5839,Z1304,Z1304⟩,⟨Z2151,(R (R Z7342 u64 64) u128 128),Z2151,Z2151⟩,(R u127 Z3031 127)⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z5142,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z6530 u64 64) u128 128),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u112 (R u80 Z2476 80) 112),(R (R Z7696 u64 64) u128 128),(R u112 (R u80 Z2476 80) 112),(R u112 (R u80 Z2476 80) 112)⟩,Z3403⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),Z5503,(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R Z1654 u128 128),Z6858,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R Z2650 u20 20),Z3682⟩,⟨⟨Z1119,Z5648,Z1119,Z1119⟩,⟨(R Z1865 u108 108),(R (R Z7033 u64 64) u128 128),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2844,Z4174⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4607,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1354,Z5994,Z1354,Z1354⟩,⟨Z2209,(R (R Z7394 u64 64) u128 128),Z2209,Z2209⟩,Z3072⟩,⟨⟨Z503,Z5179,Z503,Z503⟩,⟨(R u93 Z1491 93),(R (R Z6686 u64 64) u128 128),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2517 113),Z7735,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3488⟩,⟨⟨Z927,Z5536,Z927,Z927⟩,⟨Z1755,(R Z6891 u7 7),Z1755,Z1755⟩,Z2675,Z3765⟩,⟨⟨Z1161,Z5677,Z1161,Z1161⟩,⟨Z1947,(R Z7108 u7 7),Z1947,Z1947⟩,Z2879,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4447,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1210,Z5732,Z1210,Z1210⟩,⟨(R (R u39 (R Z2001 u7 7) 39) u47 47),Z7177,(R (R u39 (R Z2001 u7 7) 39) u47 47),(R (R u39 (R Z2001 u7 7) 39) u47 47)⟩,Z2973⟩,⟨⟨Z267,Z4716,Z267,Z267⟩,⟨Z1402,(R (R Z6142 u7 7) u108 108),Z1402,Z1402⟩,⟨(R u45 Z2298 45),(R (R Z7596 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u12 Z573 12),Z5443,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1533 93),Z6797,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2556 113),(R Z7797 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3569⟩,⟨⟨(R u84 Z1026 84),Z5584,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1823,(R Z6964 u108 108),Z1823,Z1823⟩,Z2771,Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4514,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1245 84),Z5777,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R (R Z2079 u72 72) u103 103),Z7254,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2993⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5112,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u12 Z1429 12),Z6366,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2338 45),Z7652,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3331⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5469,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6841 u108 108),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2612 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3641⟩,⟨⟨(R u29 Z1044 29),Z5614,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1839,(R (R Z7000 u64 64) u128 128),Z1839,Z1839⟩,Z2791,Z4143⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4563,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1323,Z5857,Z1323,Z1323⟩,⟨Z2179,(R Z7346 u108 108),Z2179,Z2179⟩,Z3035⟩,⟨⟨(R u65 Z441 65),Z5151,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1473 29),Z6554,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2497 49),(R Z7705 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3451⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5515,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6868 u64 64) u108 108) u128 128),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2654 u20 20),Z3716⟩,⟨⟨Z1139,Z5656,Z1139,Z1139⟩,⟨(R Z1869 u108 108),(R (R (R Z7052 u7 7) u64 64) u128 128),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2853,Z4179⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4616,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1358,(R (R Z6026 u64 64) u128 128),Z1358,Z1358⟩,⟨Z2229,Z7501,Z2229,Z2229⟩,Z3080⟩,⟨⟨(R Z508 u76 76),Z5188,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1500,(R Z6734 u7 7),Z1500,Z1500⟩,⟨Z2522,(R (R Z7747 u64 64) u128 128),Z2522,Z2522⟩,Z3495⟩,⟨⟨(R Z959 u20 20),Z5542,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1762,(R Z6895 u7 7),Z1762,Z1762⟩,(R u113 Z2719 113),Z3794⟩,⟨⟨Z1182,Z5695,Z1182,Z1182⟩,⟨Z1953,(R Z7112 u7 7),Z1953,Z1953⟩,(R Z2892 u128 128),Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4470,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u8 Z1217 8),Z5739,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u39 Z2033 39),(R (R Z7214 u64 64) u128 128),(R u39 Z2033 39),(R u39 Z2033 39)⟩,Z2979⟩,⟨⟨Z290,Z5090,Z290,Z290⟩,⟨Z1408,Z6170,Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z7618,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u12 Z580 12),Z5450,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1553,(R Z6811 u108 108),Z1553,Z1553⟩,⟨(R u49 Z2576 49),(R (R Z7811 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3595⟩,⟨⟨(R u84 Z1030 84),Z5594,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1827,Z6973,Z1827,Z1827⟩,Z2776,Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4519,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1261 29),Z5796,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2110 109),(R (R Z7271 u64 64) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2997⟩,⟨⟨(R u8 Z365 8),Z5121,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u84 Z1444 84),Z6454,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u112 (R u109 Z2358 109) 112),(R (R Z7666 u64 64) u128 128),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,Z3339⟩,⟨⟨(R u80 Z709 80),Z5475,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6848,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u113 Z2616 113),Z3651⟩,⟨⟨(R u93 Z1077 93),Z5621,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,(R (R Z7008 u64 64) u128 128),Z1848,Z1848⟩,(R u127 Z2818 127),Z4151⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4578,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1330,(R Z5883 u7 7),Z1330,Z1330⟩,⟨(R Z2184 u108 108),(R (R Z7361 u64 64) u128 128),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3049⟩,⟨⟨Z455,Z5158,Z455,Z455⟩,⟨(R u29 Z1479 29),Z6586,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u113 Z2508 113),(R (R (R Z7717 u64 64) u108 108) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5522,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6877 u64 64) u128 128),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2665,Z3724⟩,⟨⟨Z1143,Z5661,Z1143,Z1143⟩,⟨(R u109 Z1905 109),(R (R Z7061 u7 7) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2865 u64 64),Z4314⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4662,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1368,Z6046,Z1368,Z1368⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7530 u64 64) u128 128),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5422,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u29 Z1504 29),(R Z6743 u7 7),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2526 49),(R (R Z7762 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3503⟩,⟨⟨(R u84 Z969 84),Z5548,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1789,Z6905,Z1789,Z1789⟩,Z2734,Z3823⟩,⟨⟨Z1194,Z5705,Z1194,Z1194⟩,⟨Z1963,(R Z7118 u7 7),Z1963,Z1963⟩,(R u113 Z2928 113),Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4487,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1229,Z5748,Z1229,Z1229⟩,⟨(R u39 (R u8 Z2040 8) 39),Z7232,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,Z2985⟩,⟨⟨(R Z294 u72 72),Z5095,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1414,Z6246,Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z7635,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5457,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1564 29),Z6819,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2587 49),(R (R (R Z7822 u64 64) u108 108) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3616⟩,⟨⟨(R u84 Z1034 84),Z5602,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1831,(R (R Z6981 u64 64) u128 128),Z1831,Z1831⟩,Z2780,Z3877⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4531,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1286 93),Z5805,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,(R (R Z7291 u64 64) u128 128),Z2133,Z2133⟩,Z3023⟩,⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),Z5132,(R (R u8 (R Z374 u7 7) 8) u16 16),(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨Z1452,Z6470,Z1452,Z1452⟩,⟨(R u109 Z2362 109),(R (R Z7681 u64 64) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3393⟩,⟨⟨(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),Z5490,(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16)⟩,⟨(R u80 Z1640 80),Z6853,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2633,Z3675⟩,⟨⟨Z1108,Z5639,Z1108,Z1108⟩,⟨Z1856,(R Z7017 u108 108),Z1856,Z1856⟩,(R u127 Z2831 127),Z4156⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4594,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1346,Z5966,Z1346,Z1346⟩,⟨Z2189,(R (R (R Z7382 u64 64) u108 108) u128 128),Z2189,Z2189⟩,Z3060⟩,⟨⟨(R u12 Z472 12),Z5163,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1486 93),Z6614,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),(R (R Z7731 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3463⟩,⟨⟨(R Z907 u20 20),Z5530,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1736,(R Z6885 u7 7),Z1736,Z1736⟩,Z2671,Z3738⟩,⟨⟨Z1147,Z5669,Z1147,Z1147⟩,⟨Z1937,(R (R (R Z7094 u7 7) u64 64) u128 128),Z1937,Z1937⟩,Z2870,Z4329⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4668,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1384,(R Z6102 u7 7),Z1384,Z1384⟩,⟨Z2245,(R (R (R Z7551 u64 64) u108 108) u128 128),Z2245,Z2245⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z5429,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1509 29),Z6752,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2532 49),(R (R Z7775 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3531⟩,⟨⟨(R u84 Z1017 84),Z5556,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1814 u103 103),Z6920,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2750,Z3830⟩,⟨⟨Z1198,Z5713,Z1198,Z1198⟩,⟨Z1971,(R (R Z7138 u7 7) u108 108),Z1971,Z1971⟩,(R Z2942 u125 125),Z4414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4436,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u8 Z1204 8),Z5721,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u39 Z1983 39),(R (R (R Z7166 u7 7) u64 64) u128 128),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2962⟩,⟨⟨(R u8 Z261 8),Z4710,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1394,(R Z6130 u7 7),Z1394,Z1394⟩,⟨(R u12 Z2258 12),Z7570,(R u12 Z2258 12),(R u12 Z2258 12)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u12 Z567 12),Z5439,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1530 93),(R Z6772 u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2553 113),(R (R Z7793 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3563⟩,⟨⟨(R u84 Z1023 84),Z5575,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1820,(R (R Z6958 u64 64) u128 128),Z1820,Z1820⟩,Z2768,Z3857⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4506,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1238 84),Z5772,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2068,Z7238,Z2068,Z2068⟩,Z2990⟩,⟨⟨(R Z299 u72 72),Z5105,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u12 Z1423 12),(R (R Z6290 u64 64) u128 128),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2335 45),(R Z7645 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3319⟩,⟨⟨Z671,Z5464,Z671,Z671⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z6838 u64 64) u128 128),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2602 113),Z7834,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3632⟩,⟨⟨(R u84 Z1039 84),Z5610,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1836,(R Z6994 u108 108),Z1836,Z1836⟩,Z2785,Z4134⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4546,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1307,Z5840,Z1307,Z1307⟩,⟨Z2170,Z7343,Z2170,Z2170⟩,(R u127 Z3032 127)⟩,⟨⟨(R Z429 u13 13),Z5144,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u29 Z1469 29),Z6534,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),(R Z7698 u108 108),(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128)⟩,Z3432⟩,⟨⟨(R u112 (R u80 Z819 80) 112),Z5504,(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6862 u64 64) u128 128),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2651 u20 20),Z3684⟩,⟨⟨Z1121,Z5650,Z1121,Z1121⟩,⟨(R Z1866 u108 108),(R (R Z7035 u64 64) u128 128),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2846,Z4175⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4610,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1355,Z5998,Z1355,Z1355⟩,⟨(R Z2211 u47 47),(R (R Z7396 u64 64) u128 128),(R Z2211 u47 47),(R Z2211 u47 47)⟩,(R Z3075 u64 64)⟩,⟨⟨Z504,Z5180,Z504,Z504⟩,⟨(R u93 Z1493 93),(R Z6713 u7 7),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2518 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3489⟩,⟨⟨Z934,Z5538,Z934,Z934⟩,⟨Z1759,(R Z6892 u7 7),Z1759,Z1759⟩,(R u49 Z2682 49),Z3767⟩,⟨⟨(R Z1169 u7 7),Z5678,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1948,(R Z7109 u7 7),Z1948,Z1948⟩,Z2882,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4454,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u8 Z1211 8),Z5734,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u47 47),(R Z7181 u108 108),(R (R u39 (R Z2002 u7 7) 39) u47 47),(R (R u39 (R Z2002 u7 7) 39) u47 47)⟩,Z2975⟩,⟨⟨Z272,Z4722,Z272,Z272⟩,⟨Z1405,(R Z6146 u7 7),Z1405,Z1405⟩,⟨(R u45 Z2299 45),(R (R Z7604 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u12 Z574 12),Z5444,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1534 93),(R Z6799 u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2557 113),(R (R (R Z7802 u64 64) u108 108) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3572⟩,⟨⟨(R u84 Z1027 84),Z5587,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1824,Z6966,Z1824,Z1824⟩,Z2773,Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4515,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1251 u72 72),Z5783,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2083,(R (R Z7256 u64 64) u128 128),Z2083,Z2083⟩,Z2994⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z5113,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u12 Z1432 12),Z6414,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2339 45),Z7655,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3333⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5470,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1606,Z6842,Z1606,Z1606⟩,⟨(R u113 Z2613 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3642⟩,⟨⟨(R u29 Z1051 29),Z5615,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1844,(R Z7002 u108 108),Z1844,Z1844⟩,(R u39 Z2797 39),Z4146⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4564,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1327,Z5858,Z1327,Z1327⟩,⟨Z2180,Z7347,Z2180,Z2180⟩,(R u127 Z3037 127)⟩,⟨⟨(R u65 Z446 65),Z5153,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1474 29),(R (R Z6566 u64 64) u128 128),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2505 49),(R (R Z7711 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5517,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6869,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2659,Z3718⟩,⟨⟨Z1140,Z5657,Z1140,Z1140⟩,⟨(R Z1870 u108 108),(R Z7056 u7 7),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2856,Z4182⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4651,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1359,(R Z6030 u7 7),Z1359,Z1359⟩,⟨Z2230,Z7503,Z2230,Z2230⟩,Z3082⟩,⟨⟨(R Z509 u76 76),Z5190,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1501 29),(R Z6736 u7 7),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),(R Z7748 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3496⟩,⟨⟨(R Z960 u20 20),Z5544,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1763,(R Z6896 u7 7),Z1763,Z1763⟩,(R u113 Z2720 113),Z3795⟩,⟨⟨Z1184,Z5696,Z1184,Z1184⟩,⟨Z1954,(R Z7114 u7 7),Z1954,Z1954⟩,(R u49 Z2895 49),Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4471,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u8 Z1221 8),Z5740,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u39 (R u8 Z2034 8) 39),(R (R Z7226 u64 64) u128 128),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,Z2982⟩,⟨⟨Z291,Z5091,Z291,Z291⟩,⟨Z1410,Z6190,Z1410,Z1410⟩,⟨(R u109 Z2315 109),(R (R Z7629 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u12 Z581 12),Z5451,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1554 29),Z6813,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2577 49),(R (R Z7814 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3613⟩,⟨⟨(R u84 Z1031 84),Z5595,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1828,(R Z6975 u108 108),Z1828,Z1828⟩,Z2777,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4526,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1266 29),Z5800,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2116 109),(R (R (R Z7277 u64 64) u108 108) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2998⟩,⟨⟨(R u8 Z366 8),Z5123,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1446,Z6458,Z1446,Z1446⟩,⟨(R u112 (R u109 Z2359 109) 112),(R Z7667 u108 108),(R u112 (R u109 Z2359 109) 112),(R u112 (R u109 Z2359 109) 112)⟩,Z3341⟩,⟨⟨(R u80 Z711 80),Z5477,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6849 u108 108),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u113 Z2617 113),Z3656⟩,⟨⟨Z1091,Z5632,Z1091,Z1091⟩,⟨Z1850,(R Z7009 u108 108),Z1850,Z1850⟩,Z2820,Z4152⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4579,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1335,Z5907,Z1335,Z1335⟩,⟨(R Z2185 u108 108),(R (R Z7369 u64 64) u128 128),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3052⟩,⟨⟨Z459,Z5159,Z459,Z459⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z6598 u64 64) u128 128),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2509 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3458⟩,⟨⟨Z883,Z5526,Z883,Z883⟩,⟨Z1712,(R (R Z6880 u64 64) u128 128),Z1712,Z1712⟩,(R u84 Z2667 84),Z3729⟩,⟨⟨Z1144,Z5663,Z1144,Z1144⟩,⟨(R u109 Z1906 109),(R Z7066 u7 7),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2866 u64 64),Z4318⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4663,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1380,Z6058,Z1380,Z1380⟩,⟨(R (R Z2238 u108 108) u111 111),Z7534,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5425,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u29 Z1506 29),(R Z6745 u7 7),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2529 49),(R (R Z7765 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3505⟩,⟨⟨(R u84 Z970 84),Z5549,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1800,Z6909,Z1800,Z1800⟩,Z2736,Z3826⟩,⟨⟨Z1195,Z5708,Z1195,Z1195⟩,⟨Z1966,(R Z7125 u7 7),Z1966,Z1966⟩,(R u113 Z2933 113),Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4490,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1231,Z5750,Z1231,Z1231⟩,⟨(R u8 Z2043 8),Z7233,(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2986⟩,⟨⟨(R Z295 u72 72),Z5096,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u12 Z1416 12),Z6250,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2326 109),(R Z7636 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5458,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z6822 u108 108),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2588 49),(R (R (R Z7826 u64 64) u108 108) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3617⟩,⟨⟨(R u84 Z1035 84),Z5604,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1832,Z6987,Z1832,Z1832⟩,Z2781,Z3878⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4538,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1287 93),Z5811,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,(R (R Z7319 u64 64) u128 128),Z2136,Z2136⟩,(R u127 Z3026 127)⟩,⟨⟨(R (R u8 (R Z375 u7 7) 8) u16 16),Z5134,(R (R u8 (R Z375 u7 7) 8) u16 16),(R (R u8 (R Z375 u7 7) 8) u16 16)⟩,⟨(R u84 Z1454 84),Z6478,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2363 109),(R (R Z7684 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3395⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),Z5495,(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u80 Z1644 80),(R (R Z6855 u64 64) u128 128),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2634,Z3677⟩,⟨⟨Z1111,Z5640,Z1111,Z1111⟩,⟨Z1857,(R (R (R Z7021 u64 64) u108 108) u128 128),Z1857,Z1857⟩,(R Z2836 u103 103),Z4162⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4596,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1347,Z5978,Z1347,Z1347⟩,⟨Z2197,Z7383,Z2197,Z2197⟩,Z3061⟩,⟨⟨(R u12 Z475 12),Z5174,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1487 93),(R (R Z6626 u64 64) u128 128),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2514 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3464⟩,⟨⟨(R u84 Z920 84),Z5532,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1737,(R Z6887 u7 7),Z1737,Z1737⟩,(R u84 Z2672 84),Z3741⟩,⟨⟨Z1148,Z5670,Z1148,Z1148⟩,⟨Z1943,(R (R Z7100 u7 7) u108 108),Z1943,Z1943⟩,Z2872,Z4334⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4678,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1385,(R Z6106 u7 7),Z1385,Z1385⟩,⟨(R u12 Z2246 12),(R (R Z7556 u64 64) u128 128),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z5433,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1510 29),Z6759,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2549 113),(R Z7776 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3536⟩,⟨⟨(R u84 Z1018 84),Z5557,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1815,(R (R Z6931 u64 64) u128 128),Z1815,Z1815⟩,Z2754,Z3832⟩,⟨⟨Z1199,Z5714,Z1199,Z1199⟩,⟨Z1972,(R (R (R Z7144 u7 7) u64 64) u128 128),Z1972,Z1972⟩,Z2946,Z4415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4442,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1205,Z5722,Z1205,Z1205⟩,⟨(R u39 Z1989 39),(R (R (R Z7169 u7 7) u64 64) u128 128),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2965⟩,⟨⟨(R u8 Z262 8),Z4714,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1395,(R Z6134 u7 7),Z1395,Z1395⟩,⟨(R u12 Z2262 12),(R (R Z7577 u64 64) u128 128),(R u12 Z2262 12),(R u12 Z2262 12)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u12 Z568 12),Z5440,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1531 93),Z6774,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2554 113),(R (R Z7795 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3564⟩,⟨⟨(R u84 Z1024 84),Z5581,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1821,Z6961,Z1821,Z1821⟩,Z2769,Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4507,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1240 84),Z5775,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u112 Z2070 112),Z7242,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2991⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z5109,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u12 Z1425 12),Z6354,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2336 45),Z7646,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3320⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5466,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),Z6839,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2603 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3633⟩,⟨⟨(R u84 Z1040 84),Z5611,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1837,Z6995,Z1837,Z1837⟩,Z2786,Z4138⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4555,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1321,Z5847,Z1321,Z1321⟩,⟨Z2171,Z7344,Z2171,Z2171⟩,Z3033⟩,⟨⟨(R u65 Z434 65),Z5148,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1470 29),Z6538,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2490 49),Z7703,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3434⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z5506,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6863 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2652 u20 20),Z3688⟩,⟨⟨Z1128,Z5653,Z1128,Z1128⟩,⟨Z1867,(R Z7037 u7 7),Z1867,Z1867⟩,Z2847,Z4176⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4611,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1356,(R Z6002 u108 108),Z1356,Z1356⟩,⟨(R Z2212 u47 47),(R (R Z7397 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z506 u76 76),Z5181,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1496 93),(R (R Z6730 u64 64) u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2519 113),(R Z7741 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3491⟩,⟨⟨Z936,Z5539,Z936,Z936⟩,⟨Z1760,(R Z6893 u7 7),Z1760,Z1760⟩,(R u113 Z2708 113),Z3771⟩,⟨⟨(R Z1172 u7 7),Z5689,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1950,(R Z7110 u7 7),Z1950,Z1950⟩,(R Z2888 u128 128),Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4458,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u8 Z1215 8),Z5735,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R u39 (R Z2003 u7 7) 39) u47 47),(R (R Z7187 u64 64) u128 128),(R (R u39 (R Z2003 u7 7) 39) u47 47),(R (R u39 (R Z2003 u7 7) 39) u47 47)⟩,Z2976⟩,⟨⟨Z281,Z5088,Z281,Z281⟩,⟨Z1406,(R Z6154 u7 7),Z1406,Z1406⟩,⟨(R u45 Z2306 45),(R (R Z7611 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u12 Z575 12),Z5445,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1535 93),Z6801,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2558 113),Z7803,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3575⟩,⟨⟨(R u84 Z1028 84),Z5588,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1825,(R (R Z6970 u64 64) u128 128),Z1825,Z1825⟩,Z2774,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4516,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1254,Z5784,Z1254,Z1254⟩,⟨(R u45 Z2084 45),(R (R Z7264 u64 64) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2995⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z5117,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1440,Z6418,Z1440,Z1440⟩,⟨(R u112 (R u109 Z2356 109) 112),(R (R Z7659 u64 64) u128 128),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3335⟩,⟨⟨(R Z696 u13 13),Z5471,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R Z1627 u16 16),Z6843,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2614 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3644⟩,⟨⟨(R u93 Z1070 93),Z5618,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,Z7003,Z1845,Z1845⟩,(R u127 Z2815 127),Z4147⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4566,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1328,Z5860,Z1328,Z1328⟩,⟨Z2182,Z7351,Z2182,Z2182⟩,(R u127 Z3042 127)⟩,⟨⟨(R u65 Z447 65),Z5154,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1476 29),Z6570,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2506 113),(R Z7712 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5518,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6873 u64 64) u128 128),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2662,Z3719⟩,⟨⟨Z1141,Z5659,Z1141,Z1141⟩,⟨Z1871,(R Z7057 u7 7),Z1871,Z1871⟩,Z2859,Z4183⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4658,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1360,Z6034,Z1360,Z1360⟩,⟨Z2235,(R (R Z7511 u64 64) u128 128),Z2235,Z2235⟩,Z3087⟩,⟨⟨(R Z511 u76 76),Z5420,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1502 29),(R Z6740 u7 7),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),(R (R (R Z7753 u64 64) u108 108) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩,⟨⟨(R u84 Z967 84),Z5545,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1765,(R Z6897 u7 7),Z1765,Z1765⟩,(R u113 Z2726 113),Z3797⟩,⟨⟨Z1190,Z5702,Z1190,Z1190⟩,⟨Z1960,(R Z7115 u7 7),Z1960,Z1960⟩,(R u113 Z2921 113),Z4379⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4478,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1223 u20 20),Z5741,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u39 Z2036 39),Z7227,(R u39 Z2036 39),(R u39 Z2036 39)⟩,Z2983⟩,⟨⟨Z292,Z5092,Z292,Z292⟩,⟨Z1411,Z6194,Z1411,Z1411⟩,⟨(R u109 Z2317 109),Z7633,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u12 Z585 12),Z5454,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1555 29),(R (R Z6817 u64 64) u128 128),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2578 49),(R (R Z7816 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3614⟩,⟨⟨(R u84 Z1032 84),Z5598,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1829,Z6977,Z1829,Z1829⟩,Z2778,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4529,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1267 29),Z5803,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2121 109),Z7278,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2999⟩,⟨⟨(R u8 Z369 8),Z5124,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u84 Z1448 84),Z6462,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2360 109),(R (R (R Z7672 u64 64) u108 108) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3373⟩,⟨⟨(R u80 Z712 80),Z5478,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6850,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,Z2626,Z3671⟩,⟨⟨Z1095,Z5634,Z1095,Z1095⟩,⟨Z1851,(R (R Z7015 u64 64) u128 128),Z1851,Z1851⟩,(R u127 Z2822 127),Z4154⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4583,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1343,Z5954,Z1343,Z1343⟩,⟨(R Z2186 u108 108),(R Z7370 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3054⟩,⟨⟨Z466,Z5161,Z466,Z466⟩,⟨(R u93 Z1484 93),(R Z6602 u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3460⟩,⟨⟨(R Z905 u20 20),Z5528,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1723,(R (R Z6882 u64 64) u128 128),Z1723,Z1723⟩,(R u84 Z2669 84),Z3733⟩,⟨⟨Z1145,Z5666,Z1145,Z1145⟩,⟨(R Z1920 u103 103),(R (R (R Z7067 u7 7) u64 64) u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2867,Z4322⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4666,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1381,(R Z6074 u108 108),Z1381,Z1381⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7538 u64 64) u128 128),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u12 Z522 12),Z5427,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1507 29),(R (R (R Z6747 u7 7) u64 64) u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2530 49),(R Z7769 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3506⟩,⟨⟨Z979,Z5553,Z979,Z979⟩,⟨(R Z1812 u103 103),Z6912,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2748,Z3827⟩,⟨⟨Z1196,Z5710,Z1196,Z1196⟩,⟨Z1967,(R (R (R Z7127 u7 7) u64 64) u128 128),Z1967,Z1967⟩,(R u113 Z2934 113),Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4491,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1232 84),Z5758,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u8 Z2046 8),Z7234,(R u8 Z2046 8),(R u8 Z2046 8)⟩,Z2987⟩,⟨⟨(R Z296 u72 72),Z5098,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1417,Z6254,Z1417,Z1417⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z7640,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5460,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6823,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2589 49),(R (R (R Z7829 u64 64) u108 108) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3618⟩,⟨⟨(R u84 Z1036 84),Z5605,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1833,(R (R Z6991 u64 64) u128 128),Z1833,Z1833⟩,Z2782,Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4539,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1293 93),Z5812,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2144,(R (R Z7331 u64 64) u128 128),Z2144,Z2144⟩,Z3028⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u16 16),Z5138,(R (R u8 (R Z377 u7 7) 8) u16 16),(R (R u8 (R Z377 u7 7) 8) u16 16)⟩,⟨(R u84 Z1457 84),(R (R Z6490 u64 64) u128 128),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2364 109),(R (R Z7686 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3397⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z5496,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u80 Z1646 80),(R Z6856 u108 108),(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2639,Z3679⟩,⟨⟨Z1114,Z5641,Z1114,Z1114⟩,⟨Z1860,(R (R Z7026 u64 64) u128 128),Z1860,Z1860⟩,Z2840,Z4163⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4598,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1349,Z5982,Z1349,Z1349⟩,⟨Z2198,(R (R Z7387 u64 64) u128 128),Z2198,Z2198⟩,Z3066⟩,⟨⟨Z478,Z5175,Z478,Z478⟩,⟨(R u93 Z1489 93),(R (R (R Z6650 u64 64) u108 108) u128 128),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),Z7733,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3465⟩,⟨⟨(R u84 Z921 84),Z5533,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1749,(R Z6888 u7 7),Z1749,Z1749⟩,(R u84 Z2673 84),Z3756⟩,⟨⟨Z1149,Z5674,Z1149,Z1149⟩,⟨Z1945,(R (R (R Z7106 u7 7) u64 64) u128 128),Z1945,Z1945⟩,Z2876,Z4342⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4682,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1386,(R Z6114 u7 7),Z1386,Z1386⟩,⟨(R u12 Z2251 12),(R (R Z7563 u64 64) u128 128),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z5434,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1527 93),(R (R Z6763 u64 64) u128 128),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2550 113),(R (R (R Z7781 u64 64) u108 108) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3540⟩,⟨⟨(R u84 Z1020 84),Z5569,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1817 u103 103),Z6946,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2757,Z3847⟩,⟨⟨Z1200,Z5715,Z1200,Z1200⟩,⟨Z1974,(R (R (R Z7151 u7 7) u64 64) u128 128),Z1974,Z1974⟩,Z2956,Z4422⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22483 ok22483)
